"""Isolated verifier for Lean proof candidates (the `Verify` function of a BONUS-style search).

A candidate is Lean source text.  It is written to its own temporary directory, compiled with
`lake env lean` from the project root, and accepted only if
  * the compiler reports no error located IN THE CANDIDATE,
  * the text contains no `sorry`,
  * every declared theorem/lemma/def depends only on axioms from an allow list
    (`propext`, `Classical.choice`, `Quot.sound`).
An error located elsewhere (toolchain, lakefile, environment) is a HARNESS FAULT: it is
reported as such and never passes for a rejection of the candidate.
The project tree is never modified: the candidate lives in a temp dir, deleted afterwards.
Each run returns its wall-clock seconds - the candidate's cost, the quantity a bias-optimal
search budgets by.

Usage:
    python scripts/bonus_lean/verify.py             # self-test on three fixed candidates
    python scripts/bonus_lean/verify.py FILE.lean   # verify one file, print a JSON report
"""
from __future__ import annotations

import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_BIN = pathlib.Path(r"C:\Users\shmid\lean-toolchains\lean-4.37.1-windows\bin")
LAKE = str(LEAN_BIN / "lake.exe")
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
AXIOM_LINE = re.compile(r"^\s*'([^']+)' depends on axioms: \[(.*)\]", re.M)
DECL = re.compile(r"^(?:theorem|lemma|def)\s+([A-Za-z_][\w'.]*)", re.M)
TIMEOUT_S = 600


def _lean_env() -> dict:
    env = dict(os.environ)
    p = str(LEAN_BIN)
    if p not in env.get("PATH", ""):
        env["PATH"] = p + ";" + env.get("PATH", "")
    return env


def _run(path: pathlib.Path) -> tuple[int, str]:
    r = subprocess.run([LAKE, "env", "lean", str(path)], cwd=ROOT, env=_lean_env(),
                       capture_output=True, text=True, encoding="utf-8", errors="replace",
                       timeout=TIMEOUT_S)
    return r.returncode, r.stdout + r.stderr


def verify(text: str, name: str = "cand") -> dict:
    """Compile `text` in isolation; return `{ok, reason, seconds, axioms}`."""
    t0 = time.perf_counter()
    if re.search(r"\bsorry\b", text):
        return {"ok": False, "reason": "contains `sorry`", "seconds": 0.0, "axioms": {}}
    tmp = pathlib.Path(tempfile.mkdtemp(prefix="bonus_lean_"))
    try:
        names = list(dict.fromkeys(DECL.findall(text)))
        # Audit lines go INTO the candidate file: a separate file could not import it without
        # the temp dir on LEAN_PATH.
        audit = "\n".join(f"#print axioms {n}" for n in names)
        f = tmp / f"{name}.lean"
        f.write_text(text + ("\n" + audit + "\n" if names else ""), encoding="utf-8")
        try:
            code, out = _run(f)
        except subprocess.TimeoutExpired:
            return {"ok": False, "reason": f"timeout after {TIMEOUT_S}s",
                    "seconds": time.perf_counter() - t0, "axioms": {}}
        lines = out.splitlines()
        cand_errors = [l for l in lines if "error" in l and str(f) in l]
        foreign = [l for l in lines if "error" in l and str(f) not in l]
        if foreign or (code != 0 and not cand_errors):
            return {"ok": False, "reason": "HARNESS FAULT: " + (foreign[0] if foreign else "exit != 0")[:200],
                    "seconds": time.perf_counter() - t0, "axioms": {}}
        if cand_errors:
            return {"ok": False, "reason": cand_errors[0][:200],
                    "seconds": time.perf_counter() - t0, "axioms": {}}
        axioms: dict[str, list[str]] = {}
        for m in AXIOM_LINE.finditer(out):
            axioms[m.group(1)] = [x.strip() for x in m.group(2).split(",")]
        bad = {k: v for k, v in axioms.items() if any(x not in ALLOWED_AXIOMS for x in v)}
        if bad or (names and len(axioms) != len(set(names))):
            return {"ok": False, "reason": "unexpected axioms or unaudited names",
                    "seconds": time.perf_counter() - t0, "axioms": axioms}
        return {"ok": True, "reason": "verified", "seconds": time.perf_counter() - t0,
                "axioms": axioms}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


GOOD = """import Mathlib
open scoped BigOperators
theorem cand_sum_two : (∑ k ∈ Finset.range 2, (k : ℝ)) = 1 := by norm_num
"""
SORRY = """import Mathlib
theorem cand_gap : (1 : ℝ) = 1 := by sorry
"""
FALSE = """import Mathlib
theorem cand_false : (1 : ℝ) = 2 := by rfl
"""


def self_test() -> int:
    cases = [("good", GOOD, True), ("sorry", SORRY, False), ("false", FALSE, False)]
    failed = 0
    for name, text, want in cases:
        r = verify(text, name)
        ok = r["ok"] == want and not r["reason"].startswith("HARNESS")
        failed += not ok
        print(f"{'PASS' if ok else 'FAIL'}  {name:<6} want ok={want!s:<5} got ok={r['ok']!s:<5} "
              f"{r['seconds']:6.2f}s  {r['reason'][:60]}  axioms={r['axioms']}")
    print(f"self-test: {len(cases) - failed}/{len(cases)} passed; candidates never touch the tree")
    return 1 if failed else 0


if __name__ == "__main__":
    if len(sys.argv) > 1:
        p = pathlib.Path(sys.argv[1])
        r = verify(p.read_text(encoding="utf-8"), p.stem)
        print(json.dumps(r, ensure_ascii=False, indent=1))
        sys.exit(0 if r["ok"] else 1)
    sys.exit(self_test())
