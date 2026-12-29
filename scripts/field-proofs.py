#!/usr/bin/env python3
"""为《记忆消除场通论》嵌入、回读并核对独立的 Lean 工程。"""

from __future__ import annotations

import argparse
import re
import subprocess
import tempfile
import zipfile
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
ARCHIVE = "FieldModel.zip"
# 只沿两个入口的本地 import 收集源码，不打包工作目录、草稿或依赖缓存。
LOCAL_IMPORT = re.compile(
    rb"^(?:public\s+)?import\s+(?:all\s+)?((?:FieldModel|Checks)(?:\.\w+)*)\b", re.M
)


def sources() -> dict[str, bytes]:
    index = (LEAN / "INDEX.txt").read_text(encoding="utf-8-sig")
    files = {"00-索引.txt": index.encode("utf-8-sig")}
    todo = ["FieldModel", "Checks"]
    while todo:
        name = todo.pop().replace(".", "/") + ".lean"
        if name in files:
            continue
        path = LEAN / name
        if path.resolve() != path:
            raise ValueError(f"证明源码不能是符号链接：{name}")
        files[name] = path.read_bytes()
        todo.extend(m.decode("ascii") for m in LOCAL_IMPORT.findall(files[name]))
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        files[name] = (LEAN / name).read_bytes()
    return files


def write_zip(path: Path, files: dict[str, bytes]) -> None:
    with zipfile.ZipFile(path, "w") as archive:
        for name in sorted(files):
            # 固定时间戳、权限与顺序，避免构建机器的文件属性进入附件。
            info = zipfile.ZipInfo(name)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, files[name], zipfile.ZIP_DEFLATED, compresslevel=9)


def verify(pdf: Path, work: Path, files: dict[str, bytes], extract: Path | None = None) -> None:
    listing = subprocess.check_output(["pdfdetach", "-list", pdf], text=True).splitlines()
    if listing[1:] != [f"1: {ARCHIVE}"]:
        raise ValueError(f"{pdf} 应仅含一个 {ARCHIVE}，实际为 {listing}")
    copy = work / "extracted.zip"
    subprocess.run(["pdfdetach", "-save", "1", "-o", copy, pdf], check=True)
    with zipfile.ZipFile(copy) as archive:
        if sorted(archive.namelist()) != sorted(files):
            raise ValueError("附证文件清单与当前工程不一致")
        for name, data in files.items():
            if archive.getinfo(name).file_size != len(data) or archive.read(name) != data:
                raise ValueError(f"附证内容与当前工程不一致：{name}")
        if extract is not None:
            extract.mkdir(parents=True, exist_ok=False)
            archive.extractall(extract)
    print(f"附证核对通过：{ARCHIVE}，共 {len(files)} 个文件")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    attach = commands.add_parser("attach", help="嵌入证明包，校验后写入分发文件")
    attach.add_argument("pdf", type=Path)
    attach.add_argument("output", type=Path)
    check = commands.add_parser("check", help="核对成品附件与当前源码")
    check.add_argument("pdf", type=Path)
    check.add_argument("--extract", type=Path, help="校验成功后解压到新目录")
    args = parser.parse_args()
    files = sources()
    if args.command == "check":
        with tempfile.TemporaryDirectory() as tmp:
            verify(args.pdf.resolve(), Path(tmp), files, args.extract)
        return

    # 先写到同一文件系统的临时目录，失败不覆盖上一份成品。
    with tempfile.TemporaryDirectory(dir=args.output.parent, prefix=".tmp_proofs_") as tmp:
        work = Path(tmp).resolve()
        write_zip(work / ARCHIVE, files)
        result = work / "book.pdf"
        subprocess.run(["pdfattach", args.pdf.resolve(), ARCHIVE, result], cwd=work, check=True)
        verify(result, work, files)
        result.replace(args.output)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, zipfile.BadZipFile, subprocess.CalledProcessError) as error:
        raise SystemExit(f"数学附证处理失败：{error}")
