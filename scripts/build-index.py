#!/usr/bin/env python3
"""按 PDF 现状校正指定书目的书末索引页码（就近重定位，不重选页）。

用法：
    python3 scripts/build-index.py books/mooncity          # 只报告，不改文件
    python3 scripts/build-index.py books/mooncity --write  # 回填 backmatter.tex
    python3 scripts/build-index.py guanghan                # 简写书目录名亦可

原理：索引是编者挑过的，不能按「出现即收录」重算——那样高频词条目会失控膨胀。
所以保留原有选页，只做校正：对索引给出的每一个页码，在 ±WINDOW 页范围里找真正
出现该词的那一页，取最近的一个；范围内找不到就丢弃并报告。之后合并连续页为区间。

正文页码与 PDF 页的偏移由「印刷页 1」自动探测，避免写死；索引自身页面从扫描范围
剔除，否则会出现「索引指向索引」。
"""
import argparse
import io
import os
import re
import subprocess
from pathlib import Path

WINDOW = 10  # 默认允许的页码漂移范围


def sh(*args):
    return subprocess.run(args, capture_output=True, text=True).stdout


def resolve_book_dir(spec: str) -> Path:
    p = Path(spec)
    if p.is_dir():
        return p
    alt = Path("books") / spec
    if alt.is_dir():
        return alt
    raise SystemExit(f"找不到书籍目录：{spec}（亦未找到 {alt}）")


def resolve_pdf(book_dir: Path, explicit_pdf: str | None) -> Path:
    if explicit_pdf:
        p = Path(explicit_pdf)
        if not p.is_file():
            raise SystemExit(f"找不到指定的 PDF：{p}")
        return p

    build_sh = book_dir / "build.sh"
    if build_sh.is_file():
        txt = build_sh.read_text(encoding="utf-8", errors="ignore")
        m = re.search(r'^DIST="([^"]+)"', txt, re.M)
        if m:
            dist = book_dir / m.group(1)
            if dist.is_file():
                return dist

    main_pdf = book_dir / "main.pdf"
    if main_pdf.is_file():
        return main_pdf

    pdfs = sorted(p for p in book_dir.glob("*.pdf"))
    if len(pdfs) == 1:
        return pdfs[0]
    raise SystemExit(
        f"在 {book_dir} 中找不到已编译的 PDF，请先运行 ./build.sh 或通过 --pdf 指定。"
    )


def page_count(pdf: Path) -> int:
    m = re.search(r"Pages:\s+(\d+)", sh("pdfinfo", str(pdf)))
    if not m:
        raise SystemExit(f"无法读取 PDF 页数：{pdf}")
    return int(m.group(1))


def page_text(pdf: Path, n: int) -> str:
    return sh("pdftotext", "-f", str(n), "-l", str(n), str(pdf), "-")


def detect_offset(pdf: Path, pages: int) -> int:
    """找印刷页 1 对应的 PDF 页：该页末行为「1」。"""
    for p in range(1, min(pages, 40) + 1):
        lines = [l.strip() for l in page_text(pdf, p).strip().split("\n") if l.strip()]
        if lines and lines[-1] == "1":
            return p - 1
    raise SystemExit("无法判定印刷页码偏移（未找到末行为「1」的页）")


def fmt(pages):
    """[1,2,3,5] → '1—3、5'"""
    if not pages:
        return ""
    out, i = [], 0
    while i < len(pages):
        j = i
        while j + 1 < len(pages) and pages[j + 1] == pages[j] + 1:
            j += 1
        out.append(str(pages[i]) if j == i else f"{pages[i]}—{pages[j]}")
        i = j + 1
    return "、".join(out)


def relocate(old_pages, found_pages, window: int):
    """把旧的页码逐个挪到附近的真实出现页。

    按「距离最近者优先」贪心分配，避免先处理的旧页码把后面更贴近的那一页占掉，
    造成本可对上的条目被误丢。
    """
    pairs = []
    for p in old_pages:
        for q in found_pages:
            if abs(q - p) <= window:
                pairs.append((abs(q - p), p, q))
    pairs.sort()
    used_q, assigned, lost = set(), {}, []
    for _, p, q in pairs:
        if p in assigned or q in used_q:
            continue
        assigned[p] = q
        used_q.add(q)
    for p in old_pages:
        if p not in assigned:
            lost.append(p)
    return sorted(assigned.values()), lost


def main():
    ap = argparse.ArgumentParser(
        description="按 PDF 现状校正指定书目的 \\idx 索引页码（就近重定位，不重选页）。"
    )
    ap.add_argument(
        "book",
        help="目标书籍目录路径或 books/ 下的目录名（例如 books/mooncity 或 mooncity）",
    )
    ap.add_argument("--pdf", help="显式指定 PDF 路径（默认读取 build.sh 中的 DIST 或 main.pdf）")
    ap.add_argument("--tex", help="显式指定索引源码路径（默认为 <book>/backmatter.tex）")
    ap.add_argument("--window", type=int, default=WINDOW, help=f"允许的页码漂移范围（默认 ±{WINDOW} 页）")
    ap.add_argument("--write", action="store_true", help="将校正结果回填至索引源码")
    args = ap.parse_args()

    book_dir = resolve_book_dir(args.book)
    tex_path = Path(args.tex) if args.tex else book_dir / "backmatter.tex"
    if not tex_path.is_file():
        raise SystemExit(f"找不到索引源码：{tex_path}")
    pdf_path = resolve_pdf(book_dir, args.pdf)

    tex = io.open(tex_path, encoding="utf-8").read()
    entries = re.findall(r"\\idx\{([^}]*)\}\{([^}]*)\}", tex)
    if not entries:
        raise SystemExit(f"{tex_path} 中没有找到任何 \\idx 条目")

    total = page_count(pdf_path)
    off = detect_offset(pdf_path, total)
    texts = {p: page_text(pdf_path, p) for p in range(off + 1, total + 1)}

    # 索引自身所占的印刷页（跳过），以页首独立标题「索 引」起算
    def is_index_page(text: str) -> bool:
        lines = [l.strip() for l in text.splitlines() if l.strip()]
        if not lines:
            return False
        return bool(
            re.fullmatch(r"索\s*引", lines[0])
            or (len(lines) >= 2 and lines[0] == "索" and lines[1] == "引")
        )

    idx_start = min(
        (p - off for p, t in texts.items() if is_index_page(t)),
        default=10 ** 6,
    )

    changes, missing, dropped = [], [], []
    for name, old in entries:
        found = sorted({p - off for p, t in texts.items() if p - off < idx_start and name in t})
        if not found:
            missing.append(name)
            continue
        olds = []
        for part in old.split("、"):
            part = part.strip()
            if "—" in part:
                a, b = part.split("—")
                olds.extend(range(int(a), int(b) + 1))
            elif part.isdigit():
                olds.append(int(part))
        olds = sorted(set(olds))
        kept, lost = relocate(olds, found, args.window)
        if lost:
            dropped.append((name, lost))
        new = fmt(kept)
        if new != old:
            changes.append((name, old, new))

    print(f"目标：{tex_path}  ←  {pdf_path}（共 {total} 页，正文偏移 {off}）")
    for name, old, new in changes:
        print(f"{name}: {old} → {new}")
    print(f"\n共 {len(entries)} 条，需要改 {len(changes)} 条。")
    if missing:
        print("正文中未出现、未改动的条目：", "、".join(missing))
    if dropped:
        print("旧页码在 ±%d 页内找不到对应内容、已丢弃：" % args.window)
        for name, lost in dropped:
            print("   ", name, lost)

    if args.write and changes:
        for name, old, new in changes:
            tex = tex.replace(f"\\idx{{{name}}}{{{old}}}", f"\\idx{{{name}}}{{{new}}}")
        io.open(tex_path, "w", encoding="utf-8").write(tex)
        print("已回填", tex_path)


if __name__ == "__main__":
    main()
