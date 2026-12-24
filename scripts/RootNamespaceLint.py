#!/usr/bin/env python3
"""RootNamespaceLint: no top-level declaration may live outside a `Hagi.*` namespace.

A file that merely *contains* `namespace Hagi.X` passes NsLint even if half of its
theorems sit in the root namespace (measured: 9 theorems in MuonRmsMatch.lean). This
lint tracks the namespace stack line by line (namespace / end, nesting-aware) and
flags every DECL_RE declaration whose innermost open namespace is not `Hagi.*`.

Run `python scripts/RootNamespaceLint.py`: ROOTNSLINT: PASS while the violation set
does not exceed the shrinking rootnslint_baseline.txt; `--update` rewrites the baseline.
"""
import os
import re
import sys
from pathlib import Path

from _shared import (BENCH_PREFIX, DECL_RE, LEGACY_PREFIX, RESEARCH_PREFIX,
                     lean_files, read_baseline, strip_comments)

ROOT = Path(__file__).resolve().parent.parent / "Hagi"
BASELINE = os.path.join(os.path.dirname(__file__), "rootnslint_baseline.txt")
NS_RE = re.compile(r"^namespace\s+([\w.]+)")
END_RE = re.compile(r"^end\s+([\w.]+)")
KW_RE = re.compile(
    r"^(?:set_option\s+[^\n]*?\sin\s+)?"
    r"(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(theorem|lemma|def|structure|abbrev|instance|inductive|class)\s+"
    r"([A-Za-z_][A-Za-z0-9_'!?]*)"
)


def violations():
    out = []
    for p in lean_files(ROOT):
        rel = p.relative_to(ROOT.parent).as_posix()
        if (rel.startswith(LEGACY_PREFIX) or rel == "Hagi/Legacy.lean"
                or rel.startswith(BENCH_PREFIX) or rel == "Hagi/Benchmarks.lean"
                or rel.startswith(RESEARCH_PREFIX) or rel == "Hagi/Research.lean"):
            continue
        stack = []
        for n, raw in enumerate(strip_comments(p.read_text(encoding="utf-8", errors="replace")).splitlines(), 1):
            line = raw.strip()
            m = NS_RE.match(line)
            if m:
                stack.append(m.group(1))
                continue
            m = END_RE.match(line)
            if m:
                name = m.group(1)
                # `end X` closes the innermost namespace whose full name is X
                # or whose last component is X; never a namespace that merely
                # *ends with* the string X (e.g. `end Gap` must not close
                # `Hagi.Probability.TotalCorrelationGap`).
                hit = None
                for i in range(len(stack) - 1, -1, -1):
                    if stack[i] == name or stack[i].endswith("." + name):
                        hit = i
                        break
                if hit is not None:
                    del stack[hit:]
                continue
            d = KW_RE.match(line)
            if d and not any(s == "Hagi" or s.startswith("Hagi.") for s in stack):
                out.append(f"{rel}:{n} {d.group(1)} {d.group(2)} ns={stack[-1] if stack else 'ROOT'}")
    return out


def main() -> int:
    update = "--update" in sys.argv
    v = violations()
    if update or not os.path.exists(BASELINE):
        with open(BASELINE, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(v) + "\n")
        print(f"ROOTNSLINT: wrote baseline ({len(v)} violations)")
        return 0
    base = read_baseline(BASELINE)
    # номер строки в ключе не учитывается: перевод комментариев сдвигает строки,
    # а та же декларация в корневом пространстве — не новое нарушение.
    # формат записи: "<файл>:<строка> <вид> <имя> ns=<пространство>"
    def stable_key(rec):
        head, ns = rec.rsplit(" ", 1)
        where, decl = head.split(" ", 1)
        fname = where.rsplit(":", 1)[0]
        return (fname, decl, ns)

    base_keys = {stable_key(b) for b in base}
    new_extra = sorted(x for x in v if stable_key(x) not in base_keys)
    if new_extra:
        print(f"ROOTNSLINT: FAIL ({len(v)} violations, baseline {len(base)}, +{len(new_extra)} new)")
        for x in new_extra[:20]:
            print("  " + x)
        return 1
    print(f"ROOTNSLINT: PASS ({len(v)} violations vs baseline {len(base)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
