#!/usr/bin/env python3
"""DocLang: доля русскоязычных docstring-блоков в Hagi (без External/Research/Benchmarks).

Правило R6 (report-only, порог настраивается): docstring `/-- … -/` считается
русскоязычным, если ≥ 30 % букв — кириллица. Модульные комментарии `/-! … -/`
учитываются наравне с docstring (это тоже документация).
Run `python scripts/DocLang.py [--fail-below PCT] [--list]`: DOCLANG: PASS/FAIL.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / "Hagi"
SKIP = ("External", "Research", "Benchmarks")
CYR = re.compile(r"[А-Яа-яЁё]")
LAT = re.compile(r"[A-Za-z]")


def blocks(text):
    for m in re.finditer(r"/--(.*?)-/|/-!(.*?)-/", text, re.S):
        yield m.group(1) if m.group(1) is not None else m.group(2)


def is_russian(b):
    c, l = len(CYR.findall(b)), len(LAT.findall(b))
    letters = c + l
    if letters < 4:
        return True  # формулы/имена — нейтральны
    return c / letters >= 0.3


def main():
    pct = 0.0
    files = []
    if "--fail-below" in sys.argv:
        pct = float(sys.argv[sys.argv.index("--fail-below") + 1])
    total = ru = 0
    bad = []
    for f in sorted(ROOT.rglob("*.lean")):
        rel = f.relative_to(ROOT)
        if rel.parts[0] in SKIP:
            continue
        text = f.read_text(encoding="utf-8", errors="ignore")
        b = list(blocks(text))
        r = sum(1 for x in b if is_russian(x))
        total += len(b)
        ru += r
        if len(b) - r:
            bad.append((len(b) - r, str(rel).replace("\\", "/")))
    share = 100.0 * ru / total if total else 100.0
    print(f"DOCLANG: docstring-блоки {ru}/{total} русскоязычны ({share:.1f} %)")
    if "--list" in sys.argv:
        for n, f in sorted(bad, reverse=True):
            print(f"  {n:4d}  {f}")
    if pct and share < pct:
        print("DOCLANG: FAIL")
        return 1
    print("DOCLANG: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
