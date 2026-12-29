#!/usr/bin/env python3
"""
check-docs.py — 全仓 Markdown 文档结构、链接、档号与排版自动校验脚本

校验范围（跳过 .git / ignores / .github / texmf / node_modules / .lake）：
  [ERROR] 1. 相对 Markdown 链接有效性（文件／目录存在性）
  [ERROR] 2. 跨文档与文内 § 节次引用有效性（含 ### 子节名与编号列表项）
  [ERROR] 3. Markdown 表格列数与分隔行规范性（含损坏分隔行拦截）
  [ERROR] 4. archives/ 档号总表查重、ФВ-1963 精确占号、已停用号拦截、
             TeX 编号覆盖率（剥离 LaTeX 排版宏与大小写归一化）与专题库双向一致性
  [ERROR] 5. worldview/ 架构边界（禁止单书档号泄漏、禁止单篇核心术语表、
             正式篇禁止常规未定细节节、禁止已停用旧总览文件名）
  [WARN ] 6. GFM 加粗 **...** 边界合法性（CommonMark 左右边界规则）
  [WARN ] 7. worldview/ 公元前纪年写全检查（防止缩写「前 NNN 年」）

用法：
  python3 scripts/check-docs.py            # 存在 ERROR 时返回非零退出码
  python3 scripts/check-docs.py --strict   # 存在 ERROR 或 WARN 时均返回非零退出码
  python3 scripts/check-docs.py --json     # 以 JSON 格式输出全部检查结果
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import unicodedata
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parent.parent
SKIP_DIRS = {".git", "ignores", ".github", "texmf", "node_modules", ".lake", "__pycache__"}
RULE_META_FILES = {
    "AGENTS.md",
    "worldview/AGENTS.md",
    "archives/AGENTS.md",
    "books/AGENTS.md",
    "docs/排版与写作手册.md",
}
THEMATIC_ARCHIVES = {
    "archives/月面与静海七号.md",
    "archives/记忆消除场实证与样本.md",
    "archives/中国史物证与工程复原.md",
}
# 仅允许在待新编的 68 页留档稿 books/warthunder/ 中保留其既有旧误编号；
# 其余各卷及任何新卷复用已停用编号一律报错。
LEGACY_TEX_DEPRECATED_ALLOWLIST: dict[str, set[str]] = {
    "books/warthunder/ch1.tex": {"I-1234"},
    "books/warthunder/ch2.tex": {"P.2515"},
    "books/warthunder/backmatter.tex": {"I-1234", "P.2515", "П.2515"},
}

CN_NUMS = "零一二三四五六七八九十"


@dataclass
class Issue:
    severity: str  # "ERROR" or "WARN"
    category: str
    file: str
    line: int
    message: str


def rel_str(path: Path) -> str:
    return path.resolve().relative_to(ROOT).as_posix()


def iter_md_files() -> list[Path]:
    result = []
    for p in sorted(ROOT.rglob("*.md")):
        if any(part in SKIP_DIRS for part in p.relative_to(ROOT).parts):
            continue
        result.append(p)
    return result


def iter_tex_files() -> list[Path]:
    books_dir = ROOT / "books"
    if not books_dir.exists():
        return []
    return sorted(
        p for p in books_dir.rglob("*.tex")
        if not any(part in SKIP_DIRS for part in p.relative_to(ROOT).parts)
    )


def strip_inline_code(line: str) -> str:
    return re.sub(r"`[^`]*`", lambda m: " " * len(m.group(0)), line)


def iter_non_code_lines(text: str) -> Iterable[tuple[int, str]]:
    in_fence = False
    for idx, line in enumerate(text.splitlines(), 1):
        stripped = line.lstrip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_fence = not in_fence
            continue
        if not in_fence:
            yield idx, line


# ---------------------------------------------------------------------------
# 1. Relative Markdown link validation
# ---------------------------------------------------------------------------
LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")


def check_links(md_files: list[Path]) -> tuple[list[Issue], int]:
    issues: list[Issue] = []
    total = 0
    for p in md_files:
        text = p.read_text(encoding="utf-8")
        rpath = rel_str(p)
        for lineno, line in iter_non_code_lines(text):
            # Mask inline code spans (`...`) with placeholders of the same length so
            # `[`foo.md`](foo.md)` keeps its link target while `` `[a](b)` `` is ignored.
            cleaned = re.sub(r"`[^`\n]*`", lambda m: "X" * len(m.group(0)), line)
            for m in LINK_RE.finditer(cleaned):
                raw_target = m.group(1).strip()
                if not raw_target:
                    continue
                if raw_target.startswith(("<", '"', "'")):
                    raw_target = raw_target.strip("<>\"'")
                if raw_target.startswith(
                    ("http://", "https://", "mailto:", "file://", "ftp://", "tel:", "#")
                ):
                    continue
                target_path = raw_target.split()[0].split("#")[0]
                if not target_path:
                    continue
                total += 1
                resolved = (p.parent / target_path).resolve()
                if not resolved.exists():
                    issues.append(
                        Issue(
                            "ERROR",
                            "links",
                            rpath,
                            lineno,
                            f"断链: `{raw_target}` 不存在",
                        )
                    )
    return issues, total


# ---------------------------------------------------------------------------
# 2. Section (§) reference validation
# ---------------------------------------------------------------------------
def parse_md_structure(path: Path) -> tuple[set[str], dict[str, set[str]]]:
    text = path.read_text(encoding="utf-8")
    h2s: set[str] = set()
    subs: dict[str, set[str]] = {}
    cur_h2: str | None = None
    for _, line in iter_non_code_lines(text):
        m2 = re.match(
            r"^##\s+([零一二三四五六七八九十]+|[0-9]+|附录)(?:[\s　、.．]|$)", line
        )
        if m2:
            cur_h2 = m2.group(1)
            h2s.add(cur_h2)
            subs.setdefault(cur_h2, set())
            continue
        m3 = re.match(r"^###\s+(.+)$", line)
        if m3 and cur_h2:
            title = m3.group(1).strip()
            subs[cur_h2].add(title)
            m3_num = re.match(
                r"^([零一二三四五六七八九十]+|[0-9]+(?:\.[0-9]+)?)(?:[\s　、.．]|$)",
                title,
            )
            if m3_num:
                tok = m3_num.group(1)
                subs[cur_h2].add(tok)
                if "." in tok:
                    subs[cur_h2].add(tok.split(".", 1)[1])
            continue
        ml = re.match(r"^([0-9]+)\.\s+", line)
        if ml and cur_h2:
            num_str = ml.group(1)
            subs[cur_h2].add(num_str)
            if cur_h2 == "零":
                n = int(num_str)
                if 1 <= n <= 10:
                    subs[cur_h2].add("铁律" + CN_NUMS[n])
            continue
        mq = re.match(r"^>\s*(提示|注)(?:[\s（(:：]|$)", line)
        if mq and cur_h2:
            subs[cur_h2].add(mq.group(1))
    return h2s, subs


SEC_REF_RE = re.compile(
    r"§([零一二三四五六七八九十]+|[0-9]+)(?:\.([0-9]+)|·([零一二三四五六七八九十]+|[0-9]+|铁律[一二三四五六七八九十]+|[\u4e00-\u9fff]{2,10}))?(?:\s*[—–\-]\s*([0-9]+))?"
)


def resolve_section_target(cur_file: Path, line: str, pos: int) -> Path:
    prefix = line[:pos]
    clause = re.split(r"[。；;]|本篇|详见本篇|另见本篇", prefix)[-1]

    bt_matches = list(re.finditer(r"`([^`\n]+\.md)`", clause))
    link_matches = list(re.finditer(r"\]\(([^)]+\.md)\)", clause))

    best_match = None
    best_kind = None
    best_end = -1
    if link_matches and link_matches[-1].end() > best_end:
        best_match = link_matches[-1]
        best_kind = "link"
        best_end = best_match.end()
    if bt_matches and bt_matches[-1].end() > best_end:
        best_match = bt_matches[-1]
        best_kind = "backtick"
        best_end = best_match.end()

    if best_match is None:
        return cur_file

    between = clause[best_end:]
    if re.search(r"[）)]\s*[^（(]*[（(]", between):
        return cur_file
    if re.search(r"§[^）)]*[）)]", between):
        return cur_file

    rel_target = best_match.group(1).strip()
    if best_kind == "backtick":
        cand_root = (ROOT / rel_target).resolve()
        if cand_root.exists():
            return cand_root
    cand = (cur_file.parent / rel_target).resolve()
    if cand.exists():
        return cand
    return cur_file


def check_sections(md_files: list[Path]) -> tuple[list[Issue], int]:
    issues: list[Issue] = []
    cache: dict[Path, tuple[set[str], dict[str, set[str]]]] = {}
    checked = 0

    def get_struct(path: Path) -> tuple[set[str], dict[str, set[str]]]:
        rp = path.resolve()
        if rp not in cache:
            cache[rp] = parse_md_structure(rp)
        return cache[rp]

    for p in md_files:
        rpath = rel_str(p)
        if rpath in RULE_META_FILES:
            continue
        text = p.read_text(encoding="utf-8")
        for lineno, line in iter_non_code_lines(text):
            if "§" not in line:
                continue
            for m in SEC_REF_RE.finditer(line):
                if m.start() > 0 and line[m.start() - 1] == "§":
                    continue
                main_s = m.group(1)
                dot_sub = m.group(2)
                mid_sub = m.group(3)
                range_end = m.group(4)

                if main_s.isdigit() and int(main_s) >= 20:
                    continue

                target = resolve_section_target(p, line, m.start())
                h2s, subs = get_struct(target)
                checked += 1

                sub_s = dot_sub or mid_sub
                ok = main_s in h2s
                if ok and sub_s is not None:
                    sub_set = subs.get(main_s, set())
                    ok = sub_s in sub_set or (
                        dot_sub is not None and f"{main_s}.{dot_sub}" in sub_set
                    )
                if ok and range_end is not None:
                    ok = range_end in h2s

                if not ok:
                    ref_txt = m.group(0)
                    issues.append(
                        Issue(
                            "ERROR",
                            "sections",
                            rpath,
                            lineno,
                            f"节次引用 `{ref_txt}` 在 `{rel_str(target)}` 中未找到对应标题或条目",
                        )
                    )
    return issues, checked


# ---------------------------------------------------------------------------
# 3. Markdown table column consistency & malformed separator detection
# ---------------------------------------------------------------------------
def split_md_row(line: str) -> list[str]:
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|"):
        s = s[:-1]
    cells: list[str] = []
    cur: list[str] = []
    in_code = False
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s) and s[i + 1] == "|" and not in_code:
            cur.append("|")
            i += 2
            continue
        if ch == "`":
            in_code = not in_code
            cur.append(ch)
            i += 1
            continue
        if ch == "|" and not in_code:
            cells.append("".join(cur))
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    cells.append("".join(cur))
    return cells


SEP_CELL_RE = re.compile(r"^\s*:?-{3,}:?\s*$")


def looks_like_broken_separator(cells: list[str]) -> bool:
    """Detect a pipe-table row that was intended as a Markdown separator but is malformed."""
    if not cells:
        return False
    has_dash_like = any(re.search(r"-{2,}", c) for c in cells)
    mostly_sep = sum(
        1 for c in cells if SEP_CELL_RE.match(c) or re.match(r"^\s*[:\-]+\S*$", c)
    )
    return has_dash_like and mostly_sep >= max(1, len(cells) // 2)


def check_tables_in_text(rpath: str, text: str) -> tuple[list[Issue], int]:
    issues: list[Issue] = []
    table_count = 0
    block: list[tuple[int, str]] = []

    def flush_block() -> None:
        nonlocal table_count
        if len(block) < 2:
            block.clear()
            return
        header_cols = len(split_md_row(block[0][1]))
        sep_cells = split_md_row(block[1][1])
        valid_sep = all(SEP_CELL_RE.match(c) for c in sep_cells)
        if not valid_sep:
            if looks_like_broken_separator(sep_cells):
                table_count += 1
                issues.append(
                    Issue(
                        "ERROR",
                        "tables",
                        rpath,
                        block[1][0],
                        f"表格分隔行格式错误: `{block[1][1].strip()}`",
                    )
                )
                if len(sep_cells) != header_cols:
                    issues.append(
                        Issue(
                            "ERROR",
                            "tables",
                            rpath,
                            block[1][0],
                            f"表格分隔行列数 ({len(sep_cells)}) 与表头 ({header_cols}) 不一致",
                        )
                    )
                for lno, row_line in block[2:]:
                    cols = len(split_md_row(row_line))
                    if cols != header_cols:
                        issues.append(
                            Issue(
                                "ERROR",
                                "tables",
                                rpath,
                                lno,
                                f"表格行列数 ({cols}) 与表头 ({header_cols}) 不一致",
                            )
                        )
            block.clear()
            return

        table_count += 1
        if len(sep_cells) != header_cols:
            issues.append(
                Issue(
                    "ERROR",
                    "tables",
                    rpath,
                    block[1][0],
                    f"表格分隔行列数 ({len(sep_cells)}) 与表头 ({header_cols}) 不一致",
                )
            )
        for lno, row_line in block[2:]:
            cols = len(split_md_row(row_line))
            if cols != header_cols:
                issues.append(
                    Issue(
                        "ERROR",
                        "tables",
                        rpath,
                        lno,
                        f"表格行列数 ({cols}) 与表头 ({header_cols}) 不一致",
                    )
                )
        block.clear()

    in_fence = False
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            flush_block()
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if stripped.startswith("|") and stripped.endswith("|") and stripped.count("|") >= 2:
            block.append((lineno, line))
        else:
            flush_block()
    flush_block()

    return issues, table_count


def check_tables(md_files: list[Path]) -> tuple[list[Issue], int]:
    issues: list[Issue] = []
    total = 0
    for p in md_files:
        iss, cnt = check_tables_in_text(rel_str(p), p.read_text(encoding="utf-8"))
        issues.extend(iss)
        total += cnt
    return issues, total


# ---------------------------------------------------------------------------
# 4. Archives registry uniqueness, exact ФВ-1963 occupancy, deprecated-ID
#    guardrails, TeX coverage (LaTeX-stripped & case-normalized), bidirectional
# ---------------------------------------------------------------------------
_NA = r"(?<![A-Za-z0-9])"
_NZ = r"(?![A-Za-z0-9])"

TEX_ID_PATTERNS = [
    re.compile(r"ФВ-\d{4}-\d+", re.IGNORECASE),
    re.compile(rf"{_NA}VFS-(?:(?:EA|EU|ME|AN|LUN)-)?\d{{4}}-\d+{_NZ}", re.IGNORECASE),
    re.compile(r"МАРХИ-\d{4}-\d+", re.IGNORECASE),
    re.compile(r"МГУ-ГЕО-\d{4}-\d+", re.IGNORECASE),
    re.compile(r"П\.2515", re.IGNORECASE),
    re.compile(rf"{_NA}P\.2515{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}I-1234{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}71YLT\d+:\d+{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}1937HL:\d+{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}87ZL:\d+{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}LJ6-P\d+{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}LJ-\d+{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}LP-\d+{_NZ}", re.IGNORECASE),
    re.compile(r"Э-\d+", re.IGNORECASE),
    re.compile(rf"{_NA}MARE-TRANQ-07{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}MT-07{_NZ}", re.IGNORECASE),
    re.compile(rf"{_NA}TK-9{_NZ}", re.IGNORECASE),
]

LATEX_INLINE_WRAPPER_RE = re.compile(
    r"\\(?:textsc|texttt|textsf|textbf|textit|emph|mbox|textrm|mathrm)\{([^{}]*)\}"
)


def normalize_tex_line(line: str) -> str:
    """Strip TeX comments and inline typography wrappers while preserving line positions."""
    code_part = re.split(r"(?<!\\)%", line, maxsplit=1)[0]
    prev = None
    cur = code_part
    for _ in range(4):
        if cur == prev:
            break
        prev = cur
        cur = LATEX_INLINE_WRAPPER_RE.sub(r"\1", cur)
    return cur.replace("~", " ")


def canonicalize_id(raw_id: str) -> str:
    """Normalize both Latin and Cyrillic letters to uppercase while keeping scripts distinct."""
    return raw_id.strip().upper()


def parse_guanghan_occupied_tails(moon_text: str) -> tuple[set[int], list[Issue]]:
    """Parse and strictly validate the 45 occupied ФВ-1963 slip/doubtful tail numbers in 月面与静海七号.md §二."""
    issues: list[Issue] = []
    seen_tails: dict[int, int] = {}
    slip_count = 0
    doubtful_count = 0
    table_rows = 0
    in_sec2 = False

    def record_tail(raw_tok: str, lineno: int, label: str) -> bool:
        tok = raw_tok.strip()
        if not re.fullmatch(r"\d{2}", tok):
            issues.append(
                Issue(
                    "ERROR",
                    "archives",
                    "archives/月面与静海七号.md",
                    lineno,
                    f"《广寒宫残简》占号表 {label} 尾号非法或缺失: `{tok}`（须为两位数字 11–91）",
                )
            )
            return False
        val = int(tok)
        if not (11 <= val <= 91):
            issues.append(
                Issue(
                    "ERROR",
                    "archives",
                    "archives/月面与静海七号.md",
                    lineno,
                    f"《广寒宫残简》占号表 {label} 尾号越界: `{tok}`（允许范围 11–91）",
                )
            )
            return False
        if val in seen_tails:
            issues.append(
                Issue(
                    "ERROR",
                    "archives",
                    "archives/月面与静海七号.md",
                    lineno,
                    f"《广寒宫残简》占号表出现重复尾号: `{tok}`（首次见第 {seen_tails[val]} 行）",
                )
            )
            return False
        seen_tails[val] = lineno
        return True

    for lineno, line in iter_non_code_lines(moon_text):
        if line.startswith("## 二、"):
            in_sec2 = True
            continue
        if in_sec2 and line.startswith("## "):
            break
        if not in_sec2:
            continue
        s = line.strip()
        if not (s.startswith("|") and s.endswith("|")):
            continue
        cells = [c.strip() for c in split_md_row(line)]
        if len(cells) < 7 or cells[0].startswith(("简次", "---", ":---")):
            continue
        table_rows += 1

        # Left half: 简一..简十九
        left_label = cells[0].strip()
        if left_label.startswith("简"):
            slip_count += 1
            raw_left = cells[1].strip().strip("`")
            record_tail(raw_left, lineno, left_label)

        # Right half: 简二十..简三十七 or **存疑八条**
        right_label = cells[5].strip()
        raw_right = cells[6].strip().strip("`")
        if "存疑" in right_label:
            parts = [p.strip() for p in re.split(r"[,，]", raw_right) if p.strip()]
            if not parts:
                issues.append(
                    Issue(
                        "ERROR",
                        "archives",
                        "archives/月面与静海七号.md",
                        lineno,
                        "《广寒宫残简》占号表存疑条目缺失尾号列表",
                    )
                )
            for part in parts:
                doubtful_count += 1
                record_tail(part, lineno, "存疑条目")
        elif right_label.startswith("简"):
            slip_count += 1
            record_tail(raw_right, lineno, right_label)

    if table_rows == 0:
        issues.append(
            Issue(
                "ERROR",
                "archives",
                "archives/月面与静海七号.md",
                1,
                "缺失《广寒宫残简》§二 占号明细表，无法校验 ФВ-1963 占号范围",
            )
        )
    else:
        if slip_count != 37:
            issues.append(
                Issue(
                    "ERROR",
                    "archives",
                    "archives/月面与静海七号.md",
                    22,
                    f"《广寒宫残简》占号表残简条数为 {slip_count}，与既定 37 片不符",
                )
            )
        if doubtful_count != 8:
            issues.append(
                Issue(
                    "ERROR",
                    "archives",
                    "archives/月面与静海七号.md",
                    22,
                    f"《广寒宫残简》占号表存疑条数为 {doubtful_count}，与既定 8 条不符",
                )
            )
        if len(seen_tails) != 45 and not issues:
            issues.append(
                Issue(
                    "ERROR",
                    "archives",
                    "archives/月面与静海七号.md",
                    22,
                    f"《广寒宫残简》占号表唯一尾号总数为 {len(seen_tails)}，与既定 45 件不符",
                )
            )

    return set(seen_tails.keys()), issues


def parse_archive_registry(
    reg_text: str | None = None, moon_text: str | None = None
) -> tuple[dict[str, dict], list[Issue], int]:
    issues: list[Issue] = []
    reg_path = ROOT / "archives" / "档案编号总表.md"
    if reg_text is None:
        if not reg_path.exists():
            return {}, [
                Issue("ERROR", "archives", "archives/档案编号总表.md", 1, "缺失全仓档号总表")
            ], 0
        reg_text = reg_path.read_text(encoding="utf-8")

    moon_path = ROOT / "archives" / "月面与静海七号.md"
    if moon_text is None:
        moon_text = moon_path.read_text(encoding="utf-8") if moon_path.exists() else ""
    guanghan_tails, tail_issues = parse_guanghan_occupied_tails(moon_text)
    issues.extend(tail_issues)

    registry: dict[str, dict] = {}
    table_entries = 0
    cur_sec = ""

    for lineno, line in iter_non_code_lines(reg_text):
        m2 = re.match(r"^##\s+(.+)$", line)
        if m2:
            cur_sec = m2.group(1)
            continue
        if cur_sec.startswith("一、"):
            continue
        s = line.strip()
        if not (s.startswith("|") and s.endswith("|")):
            continue
        cells = [c.strip() for c in split_md_row(line)]
        if not cells or cells[0].startswith(("编号", "旧编号", "---", ":---")):
            continue
        ids_in_col0 = re.findall(r"`([^`]+)`", cells[0])
        if not ids_in_col0:
            continue

        deprecated = cur_sec.startswith("五、") or ("已停用" in cells[1])
        thematic_links = [f"archives/{t}" for t in re.findall(r"\]\(([^)]+\.md)\)", cells[-1])]

        # Handle range row `ФВ-1963-11` 至 `ФВ-1963-91` strictly via parsed §二 occupied tails
        # (never silently fall back to bare endpoints when the detail table is missing).
        if (
            len(ids_in_col0) == 2
            and "至" in cells[0]
            and canonicalize_id(ids_in_col0[0]) == "ФВ-1963-11"
            and canonicalize_id(ids_in_col0[1]) == "ФВ-1963-91"
        ):
            table_entries += 1
            for tail in sorted(guanghan_tails):
                aid = f"ФВ-1963-{tail:02d}"
                if aid in registry:
                    issues.append(
                        Issue(
                            "ERROR",
                            "archives",
                            "archives/档案编号总表.md",
                            lineno,
                            f"重复登记档号: `{aid}`（首次见第 {registry[aid]['line']} 行）",
                        )
                    )
                else:
                    registry[aid] = {
                        "line": lineno,
                        "deprecated": deprecated,
                        "thematic": thematic_links,
                        "check_tokens": [f"`{tail:02d}`", "ФВ-1963-11"],
                        "from_guanghan_range": True,
                    }
            continue

        for raw_aid in ids_in_col0:
            aid = canonicalize_id(raw_aid)
            table_entries += 1
            if aid in registry:
                issues.append(
                    Issue(
                        "ERROR",
                        "archives",
                        "archives/档案编号总表.md",
                        lineno,
                        f"重复登记档号: `{aid}`（首次见第 {registry[aid]['line']} 行）",
                    )
                )
            else:
                registry[aid] = {
                    "line": lineno,
                    "deprecated": deprecated,
                    "thematic": thematic_links,
                    "check_tokens": [raw_aid],
                    "from_guanghan_range": False,
                }

    return registry, issues, table_entries


def check_tex_text_ids(
    rpath: str, text: str, registry: dict[str, dict]
) -> tuple[list[Issue], set[str]]:
    issues: list[Issue] = []
    seen: set[str] = set()
    allowed_deprecated = LEGACY_TEX_DEPRECATED_ALLOWLIST.get(rpath, set())

    for lineno, line in enumerate(text.splitlines(), 1):
        norm = normalize_tex_line(line)
        for pat in TEX_ID_PATTERNS:
            for m in pat.finditer(norm):
                tid = canonicalize_id(m.group(0))
                seen.add(tid)
                entry = registry.get(tid)
                if entry is None:
                    issues.append(
                        Issue(
                            "ERROR",
                            "archives",
                            rpath,
                            lineno,
                            f"正文出现未在 `archives/档案编号总表.md` 登记的编号: `{tid}`",
                        )
                    )
                elif entry["deprecated"] and tid not in allowed_deprecated:
                    issues.append(
                        Issue(
                            "ERROR",
                            "archives",
                            rpath,
                            lineno,
                            f"正文误用已停用／旧版误引编号: `{tid}`（参见 `archives/档案编号总表.md` §五）",
                        )
                    )
    return issues, seen


def check_archives() -> tuple[list[Issue], dict[str, int]]:
    registry, issues, table_entries = parse_archive_registry()
    stats = {
        "registered_entries": table_entries,
        "expanded_ids": len(registry),
        "tex_ids_checked": 0,
    }
    if not registry:
        return issues, stats

    # 4a. Check all TeX archive IDs against exact active/deprecated registry
    seen_tex_ids: set[str] = set()
    for tp in iter_tex_files():
        rpath = rel_str(tp)
        iss, seen = check_tex_text_ids(rpath, tp.read_text(encoding="utf-8"), registry)
        issues.extend(iss)
        seen_tex_ids.update(seen)
    stats["tex_ids_checked"] = len(seen_tex_ids)

    # 4b. Forward check: every active registered ID appears in its linked thematic archive(s)
    thematic_texts: dict[str, str] = {}
    for rel_t in THEMATIC_ARCHIVES:
        tp = ROOT / rel_t
        if tp.exists():
            thematic_texts[rel_t] = tp.read_text(encoding="utf-8")

    checked_range_once = False
    for aid, info in registry.items():
        if info["deprecated"]:
            continue
        if info["from_guanghan_range"]:
            if checked_range_once:
                continue
            checked_range_once = True
        for rel_t in info["thematic"]:
            if rel_t not in thematic_texts:
                continue
            txt = thematic_texts[rel_t]
            if not any(tok in txt for tok in info["check_tokens"]):
                issues.append(
                    Issue(
                        "ERROR",
                        "archives",
                        "archives/档案编号总表.md",
                        info["line"],
                        f"已登记档号 `{aid}` 指向 `{rel_t}`，但目标专题库中未检索到该编号",
                    )
                )

    # 4c. Reverse check: every virtual archive ID in thematic archives is registered
    for rel_t, txt in thematic_texts.items():
        for lineno, line in iter_non_code_lines(txt):
            for pat in TEX_ID_PATTERNS:
                for m in pat.finditer(line):
                    tid = canonicalize_id(m.group(0))
                    if tid not in registry:
                        issues.append(
                            Issue(
                                "ERROR",
                                "archives",
                                rel_t,
                                lineno,
                                f"专题库出现未在总表登记的编号: `{tid}`",
                            )
                        )

    return issues, stats


# ---------------------------------------------------------------------------
# 5. Worldview layer boundaries & hygiene
# ---------------------------------------------------------------------------
WORLDVIEW_FORBIDDEN_ID_RE = re.compile(
    r"(?:ФВ-\d{4}-\d+|VFS-(?:(?:EA|EU|ME|AN|LUN)-)?\d{4}-\d+|МАРХИ-\d{4}-\d+|МГУ-ГЕО-\d{4}-\d+|LJ6-P\d+|71YLT\d+:\d+|1937HL:\d+|87ZL:\d+|Э-14)",
    re.IGNORECASE,
)


def check_worldview_boundaries(md_files: list[Path]) -> list[Issue]:
    issues: list[Issue] = []
    for p in md_files:
        rpath = rel_str(p)
        text = p.read_text(encoding="utf-8")

        if rpath not in RULE_META_FILES:
            for lineno, line in iter_non_code_lines(text):
                if "总览与基础设定.md" in line or "总纲与编年.md" in line:
                    issues.append(
                        Issue(
                            "ERROR",
                            "boundaries",
                            rpath,
                            lineno,
                            "出现已更名的旧板块总览文件名（应使用对应目录 README.md）",
                        )
                    )

        if not rpath.startswith("worldview/") or rpath == "worldview/AGENTS.md":
            continue

        is_draft = rpath.startswith("worldview/drafts/")
        for lineno, line in iter_non_code_lines(text):
            m_id = WORLDVIEW_FORBIDDEN_ID_RE.search(line)
            if m_id:
                issues.append(
                    Issue(
                        "ERROR",
                        "boundaries",
                        rpath,
                        lineno,
                        f"世界观层泄漏单书虚构档号 `{m_id.group(0)}`（应归口至 archives/ 并以外链引用）",
                    )
                )

            if rpath != "worldview/术语表.md" and re.match(
                r"^#{2,3}\s+(核心术语|通史核心术语)\b", line
            ):
                issues.append(
                    Issue(
                        "ERROR",
                        "boundaries",
                        rpath,
                        lineno,
                        "分篇内存在冗余「核心术语」节（应统一归口至 worldview/术语表.md）",
                    )
                )

            if not is_draft and re.match(r"^##\s+.*(未定细节|未设定)", line):
                issues.append(
                    Issue(
                        "ERROR",
                        "boundaries",
                        rpath,
                        lineno,
                        f"正式世界观文档保留常规未设定节 `{line.strip()}`（请遵循开放世界默认，逻辑缺环移入 plans/设定待解清单.md，黑箱改标「刻意留白（绝对黑箱）」）",
                    )
                )

    return issues


# ---------------------------------------------------------------------------
# 6. Style warnings: GFM bold flanking & full BCE dates in worldview/
# ---------------------------------------------------------------------------
def _is_punct(ch: str) -> bool:
    if not ch:
        return False
    cat = unicodedata.category(ch)
    return cat.startswith("P") or cat.startswith("S")


def _is_ws(ch: str) -> bool:
    return (not ch) or ch.isspace()


def check_gfm_bold(md_files: list[Path]) -> list[Issue]:
    issues: list[Issue] = []
    for p in md_files:
        rpath = rel_str(p)
        text = p.read_text(encoding="utf-8")
        for lineno, line in iter_non_code_lines(text):
            clean = re.sub(r"`[^`]*`", lambda m: "X" * len(m.group(0)), line)
            clean = re.sub(
                r"\$\$[^$]*\$\$|\$[^$]*\$", lambda m: "X" * len(m.group(0)), clean
            )
            for m in re.finditer(r"\*\*([^*\n]+?)\*\*", clean):
                s, e = m.start(), m.end()
                inner = m.group(1)
                prev_ch = clean[s - 1] if s > 0 else ""
                first_in = inner[0]
                last_in = inner[-1]
                next_ch = clean[e] if e < len(clean) else ""
                left_ok = (not _is_ws(first_in)) and (
                    not _is_punct(first_in) or _is_ws(prev_ch) or _is_punct(prev_ch)
                )
                right_ok = (not _is_ws(last_in)) and (
                    not _is_punct(last_in) or _is_ws(next_ch) or _is_punct(next_ch)
                )
                if not (left_ok and right_ok):
                    snippet = line[max(0, s - 6) : min(len(line), e + 6)]
                    issues.append(
                        Issue(
                            "WARN",
                            "gfm-bold",
                            rpath,
                            lineno,
                            f"GFM 加粗边界可能渲染失效: `...{snippet}...`",
                        )
                    )
    return issues


ABBREV_BCE_RE = re.compile(
    r"(?<!公元)(?<!以)(?<!之)(?<!此)(?<!距今)前\s*(?:"
    r"\d{1,2},\d{3}(?:\s*(?:年|[—–\-至]))?(?!\s*[人名片枚条座个件批层卷页次米吨])"
    r"|\d{1,5}\s*(?:年|[—–\-至])"
    r")"
)


def check_full_bce_in_text(rpath: str, text: str) -> list[Issue]:
    issues: list[Issue] = []
    for lineno, line in iter_non_code_lines(text):
        clean = strip_inline_code(line)
        for m in ABBREV_BCE_RE.finditer(clean):
            issues.append(
                Issue(
                    "WARN",
                    "bce-date",
                    rpath,
                    lineno,
                    f"公元前年份缩写 `{m.group(0).strip()}`（worldview/ 要求写全「公元前」）",
                )
            )
    return issues


def check_full_bce(md_files: list[Path]) -> list[Issue]:
    issues: list[Issue] = []
    for p in md_files:
        rpath = rel_str(p)
        if not rpath.startswith("worldview/") or rpath == "worldview/AGENTS.md":
            continue
        issues.extend(check_full_bce_in_text(rpath, p.read_text(encoding="utf-8")))
    return issues


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main() -> int:
    parser = argparse.ArgumentParser(description="全仓 Markdown 与档案一致性自动校验")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="将 WARN 同样视作失败（返回退出码 1）",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="以 JSON 格式输出检查详情",
    )
    args = parser.parse_args()

    md_files = iter_md_files()
    all_issues: list[Issue] = []

    link_issues, link_total = check_links(md_files)
    sec_issues, sec_total = check_sections(md_files)
    tbl_issues, tbl_total = check_tables(md_files)
    arch_issues, arch_stats = check_archives()
    bnd_issues = check_worldview_boundaries(md_files)
    bold_issues = check_gfm_bold(md_files)
    bce_issues = check_full_bce(md_files)

    all_issues.extend(link_issues)
    all_issues.extend(sec_issues)
    all_issues.extend(tbl_issues)
    all_issues.extend(arch_issues)
    all_issues.extend(bnd_issues)
    all_issues.extend(bold_issues)
    all_issues.extend(bce_issues)

    errors = [x for x in all_issues if x.severity == "ERROR"]
    warns = [x for x in all_issues if x.severity == "WARN"]

    if args.json:
        payload = {
            "summary": {
                "md_files": len(md_files),
                "relative_links": link_total,
                "section_refs": sec_total,
                "tables": tbl_total,
                "registered_archive_entries": arch_stats["registered_entries"],
                "expanded_archive_ids": arch_stats["expanded_ids"],
                "tex_archive_ids_checked": arch_stats["tex_ids_checked"],
                "errors": len(errors),
                "warnings": len(warns),
            },
            "issues": [asdict(x) for x in all_issues],
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        print(
            f"[check-docs] 扫描 {len(md_files)} 份 Markdown | "
            f"相对链接 {link_total} | 节次引用 {sec_total} | 表格 {tbl_total} | "
            f"档号表条目 {arch_stats['registered_entries']}（展开 {arch_stats['expanded_ids']} 项，核对 TeX 编号 {arch_stats['tex_ids_checked']}）"
        )
        for item in all_issues:
            print(
                f"  [{item.severity:5s}] [{item.category}] "
                f"{item.file}:{item.line} — {item.message}"
            )
        print(f"[check-docs] 结果: {len(errors)} ERROR, {len(warns)} WARN")

    if errors:
        return 1
    if args.strict and warns:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
