#!/usr/bin/env python3
"""WarnLint: compiler-warning budget over the CI build log (`.tmp/ci_build.txt`).

Lake replays warnings for cached modules, so the log is complete on every run.
Categories (regex on `warning: <file>:<line>:<col>: <msg>`):
  - docstring : "doc-strings should end with a single space or newline" — must be 0
                (fixed once, cycle 476; these are mechanical and hide real signal)
  - unused    : "automatically included section variable(s) unused"     — shrinking baseline
  - linewidth : "exceeds the 100 character limit"                      — shrinking baseline
Never blocks on a missing log (the build gate does); PASS if no category grows.
Usage: python scripts/WarnLint.py [--update]
  WARNLINT: PASS (docstring 0, unused N/BL, linewidth M/BL)
  WARNLINT: FAIL (unused +k)   -> fix or run --update with a justification in the commit.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LOG = ROOT / ".tmp" / "ci_build.txt"
BASE = ROOT / "scripts" / "warnlint_baseline.txt"

CATS = {
    "docstring": re.compile(r"doc-strings should end with a single space or newline"),
    "unused": re.compile(r"automatically included section variable\(s\) unused"),
    "linewidth": re.compile(r"exceeds the 100 character limit"),
}
LINE = re.compile(r"^warning: (\S+?):(\d+):(\d+): (.*)$")


def counts():
    out = {k: 0 for k in CATS}
    seen = set()
    if not LOG.exists():
        return None
    for line in LOG.read_text(encoding="utf-8", errors="replace").splitlines():
        m = LINE.match(line)
        if not m:
            continue
        key = (m.group(1), m.group(2), m.group(3), m.group(4))
        if key in seen:
            continue
        seen.add(key)
        for k, rx in CATS.items():
            if rx.search(m.group(4)):
                out[k] += 1
    return out


def read_baseline():
    d = {"docstring": 0, "unused": 0, "linewidth": 0}
    if BASE.exists():
        for line in BASE.read_text(encoding="utf-8").splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                d[k.strip()] = int(v.strip())
    return d


def main():
    c = counts()
    if c is None:
        print("WARNLINT: FAIL (no build log)")
        return 1
    if "--update" in sys.argv:
        BASE.write_text("".join(f"{k}={c[k]}\n" for k in CATS), encoding="utf-8")
        print(f"WARNLINT: wrote baseline ({', '.join(f'{k} {c[k]}' for k in CATS)})")
        return 0
    b = read_baseline()
    bad = []
    if c["docstring"] != 0:
        bad.append(f"docstring {c['docstring']} (must be 0)")
    for k in ("unused", "linewidth"):
        if c[k] > b[k]:
            bad.append(f"{k} +{c[k] - b[k]}")
    if bad:
        print(f"WARNLINT: FAIL ({'; '.join(bad)})")
        return 1
    print(f"WARNLINT: PASS (docstring 0, unused {c['unused']}/{b['unused']}, "
          f"linewidth {c['linewidth']}/{b['linewidth']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
