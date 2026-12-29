#!/usr/bin/env python3
"""SyntaxGuard: lexical hazards that silently swallow declarations.

SG1  Unclosed block comment `/-` (no matching `-/`) — a real incident let a
     batch of theorems be absorbed into a docstring (правило в README.md, раздел «Работа с репозиторем»).
SG2  Nested duplicate `namespace X` inside `namespace X` — the same FQN is
     declared twice; later `end` pairing becomes ambiguous.
SG3  `sorry` / `sorryAx` in code (not in comments/docstrings) of a live
     (non-quarantine) module — CI must fail on a forgotten hole.
SG4  A declaration (`theorem`/`def`/`structure`/...) sitting INSIDE a closed
     comment block: SG1 stays silent (the `/-` is matched), but the declaration
     never compiles, so a "proved" claim becomes false. Incident: a theorem was
     appended before the closing `-/` of a `/-!` section and silently dropped
     (`Hagi/Unified/IdealModel.lean`, caught only by Inventory theorem count).

Run `python scripts/SyntaxGuard.py`: SYNTAXGUARD: PASS / FAIL.
"""
import re
import sys
from pathlib import Path

from _shared import BENCH_PREFIX, RESEARCH_PREFIX, lean_files

ROOT = Path(__file__).resolve().parent.parent
NL = chr(10)
QUOTE = chr(34)
BACKSLASH = chr(92)


def scan(text: str):
    """Single pass. Returns (unclosed_block, code_line_mask).
    mask[i] is True when line i is real code (outside block/line comments
    and string literals)."""
    n = len(text)
    i = 0
    depth = 0
    in_str = False
    in_line_comment = False
    mask = []
    cur_code = False
    while i < n:
        c = text[i]
        if c == NL:
            mask.append(cur_code and not in_line_comment and depth == 0 and not in_str)
            in_line_comment = False
            cur_code = False
            i += 1
            continue
        if in_line_comment:
            i += 1
            continue
        if in_str:
            if c == BACKSLASH:
                i += 2
                continue
            if c == QUOTE:
                in_str = False
            i += 1
            continue
        if depth > 0:
            # inside a block comment only the closer matters; a `--` here is text
            if text.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            if text.startswith("/-", i):
                depth += 1
                i += 2
                continue
            i += 1
            continue
        if text.startswith("--", i):
            in_line_comment = True
            i += 2
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if c == QUOTE:
            in_str = True
            cur_code = True
            i += 1
            continue
        cur_code = True
        i += 1
    mask.append(cur_code and not in_line_comment and depth == 0 and not in_str)
    return depth != 0, mask


NS_RE = re.compile(r"^namespace\s+([\w.]+)")
END_RE = re.compile(r"^end\s+([\w.]+)")
SORRY_RE = re.compile(r"\bsorry\b|sorryAx")
# SG4: объявление, попавшее ВНУТРЬ закрытого блока комментария. Блок закрыт (-/ есть),
# поэтому SG1 молчит, а теорема/def не компилируется — «доказано» становится ложным.
SWALLOWED_DECL_RE = re.compile(r"^\s*(theorem|lemma|def|structure|class|abbrev|instance|inductive|alias)\s+\w")


def check_file(text: str):
    bad = []
    unclosed, mask = scan(text)
    if unclosed:
        bad.append("SG1 unclosed block comment /-")
    stack = []
    for ln, (l, code) in enumerate(zip(text.splitlines(), mask), 1):
        if not code:
            continue
        l2 = l.split("--", 1)[0].strip()
        m = NS_RE.match(l2)
        if m:
            name = m.group(1)
            if name in stack:
                bad.append(f"SG2 L{ln}: namespace {name} nested inside itself")
            stack.append(name)
            continue
        m = END_RE.match(l2)
        if m:
            name = m.group(1)
            while stack and stack.pop() != name:
                pass
            continue
        if SORRY_RE.search(l2):
            bad.append(f"SG3 L{ln}: sorry")
    # SG4: объявление внутри блока комментария. Считаем «в комментарии» СВОИМ проходом,
    # не через `mask`: та короче текста (scan не добивает хвост), и на ней SG4 давал
    # ложные срабатывания (проверено на MuonEpsGain: mask 1312 против 1315 строк).
    depth = 0
    for ln, l in enumerate(text.splitlines(), 1):
        start_depth = depth
        i, nn = 0, len(l)
        in_line = False
        while i < nn:
            if in_line:
                break
            if text.startswith("/-", 0) and l[i:i + 2] == "/-":
                depth += 1; i += 2; continue
            if l[i:i + 2] == "-/":
                depth = max(0, depth - 1); i += 2; continue
            if l[i:i + 2] == "--" and depth == 0:
                in_line = True; break
            i += 1
        if start_depth > 0 or (depth > start_depth):
            if SWALLOWED_DECL_RE.match(l):
                bad.append(f"SG4 L{ln}: declaration inside a comment block")
    return bad


def main() -> int:
    bad = []
    for f in lean_files(ROOT / "Hagi"):
        rel = f.relative_to(ROOT).as_posix()
        if rel.startswith(BENCH_PREFIX) or rel.startswith(RESEARCH_PREFIX):
            continue
        text = f.read_text(encoding="utf-8", errors="replace")
        for b in check_file(text):
            bad.append(f"{rel}: {b}")
    if bad:
        print("SYNTAXGUARD: FAIL")
        for b in bad:
            print("  " + b)
        return 1
    print("SYNTAXGUARD: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
