#!/usr/bin/env python3
"""Negative fixtures for SyntaxGuard: each hazard MUST be reported.
Run `python scripts/TestSyntaxGuard.py`: SYNTAXGUARD-TESTS: PASS / FAIL."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import SyntaxGuard as G  # noqa: E402

OK = "namespace A\ntheorem t : True := trivial\nend A\n"

CASES = [
    ("unclosed block comment swallows a theorem",
     "/- doc\ntheorem hidden : True := trivial\n", "SG1"),
    ("nested duplicate namespace",
     "namespace A\nnamespace A\ntheorem t : True := trivial\nend A\nend A\n", "SG2"),
    ("sorry in code",
     "namespace A\ntheorem t : True := by sorry\nend A\n", "SG3"),
    ("sorryAx in code",
     "namespace A\ntheorem t : True := by exact sorryAx _\nend A\n", "SG3"),
    # SG4: блок ЗАКРЫТ (SG1 молчит), но объявление поглощено комментарием —
    # исторический инцидент (теорема вставлена до закрывающего -/ в секции /-!)
    ("closed comment block swallows a theorem",
     "/-! ## Sec\n/-- doc -/\ntheorem trapped : True := trivial\n\ntext\n-/\n", "SG4"),
    ("closed comment block swallows a def",
     "/-\ndef helper := 1\n-/\n", "SG4"),
]

CLEAN = [
    ("sorry only inside a docstring is fine",
     "/- 0 sorry in the release. -/\nnamespace A\ntheorem t : True := trivial\nend A\n"),
    ("`--` line inside a block comment does not eat the closer",
     "/-- Doc: -- note\n    gap: x. -/\nstructure S where\n  f : Nat\n"),
    ("string literal with /- is fine",
     'namespace A\ndef s : String := "/-"\nend A\n'),
    ("declaration after a closed section is fine",
     "/-! ## Sec\n\ntext\n-/\n\ntheorem free : True := trivial\n"),
]


def main() -> int:
    bad = []
    for name, text, tag in CASES:
        msgs = G.check_file(text)
        if not any(tag in m for m in msgs):
            bad.append(f"missed: {name} -> {msgs}")
    for name, text in CLEAN:
        msgs = G.check_file(text)
        if msgs:
            bad.append(f"false positive: {name} -> {msgs}")
    if bad:
        print("SYNTAXGUARD-TESTS: FAIL")
        for b in bad:
            print("  " + b)
        return 1
    print(f"SYNTAXGUARD-TESTS: PASS ({len(CASES)} hazards caught, {len(CLEAN)} clean)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
