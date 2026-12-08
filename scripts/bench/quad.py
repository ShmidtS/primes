"""Benches семейства `quad` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    _write_text,
    lean_step,
    rat
)


def _proof(name_suffix, ok):
    thm = "valid" if ok else "invalid"
    val = "true" if ok else "false"
    head = (f"theorem bench_traj_{thm} :\n"
            f"    checkTrajectory benchStart{name_suffix} "
            f"benchTrajectory{name_suffix} = {val} := by\n"
            "  simp only [checkTrajectory, checkStep, "
            f"benchStart{name_suffix}, benchTrajectory{name_suffix}, "
            "Bool.and_eq_true, decide_eq_true_eq]\n"
            "  norm_num\n")
    if ok:
        return head
    return (f"set_option linter.unusedSimpArgs false in\n" + head)

def emit_lean(path, start, traj, name_suffix="", ok=True):
    _write_text(path, "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStart{name_suffix} : \u211a := {rat(start)}\n\n"
                      f"def benchTrajectory{name_suffix} : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in traj)
                      + "]\n\n"
                      f"#eval checkTrajectory benchStart{name_suffix} "
                      f"benchTrajectory{name_suffix}\n\n"
                      + _proof(name_suffix, ok))

def emit_bad(path, start, traj):
    """Negative control: inflate the last drop beyond actual descent."""
    bad = [dict(d) for d in traj]
    last = bad[-1]
    last["drop"] = last["drop"] + F(1)  # drop > obj - obj' -> must fail
    emit_lean(path, start, bad, name_suffix="_bad", ok=False)
