"""Benches семейства `continual` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    CL_D,
    CL_STEPS,
    _write_text,
    cl_certified_loop,
    cl_complement_projector,
    cl_gs_basis,
    cl_mse,
    cl_split,
    corpus_abort,
    lean_step,
    rat,
    rd_load_dataset
)


def continual_run(ledger_path, steps=CL_STEPS):
    """Full continual scenario: phase 1 on A, phase 2 on B both
    ways (naive vs GPM)."""
    pts = rd_load_dataset(ledger_path)
    if len(pts) < 100:
        corpus_abort(
            f"expected 100+ real points, got {len(pts)}",
            hint="continual")
    A, B = cl_split(pts)
    basis = cl_gs_basis([x for x, _ in A])
    assert 0 < len(basis) < CL_D, \
        "ABORT: need 0 < rank(span A) < 4 for a nontrivial " \
        "complement (few-shot PIN)"
    Q = cl_complement_projector(basis)
    w0 = [F(0)] * CL_D
    traj1, tel1, wA = cl_certified_loop(w0, A, B, steps)
    lossA_after1 = cl_mse(wA, A)
    trajN, telN, wN = cl_certified_loop(wA, B, A, steps)
    lossA_naive = cl_mse(wN, A)
    trajG, telG, wG = cl_certified_loop(wA, B, A, steps, Q=Q,
                                        ortho_data=A)
    lossA_gpm = cl_mse(wG, A)
    assert lossA_gpm == lossA_after1, \
        "ABORT: GPM phase must preserve loss_A exactly"
    return {
        "startA": cl_mse(w0, A), "traj1": traj1, "tel1": tel1,
        "startB": cl_mse(wA, B), "trajN": trajN, "telN": telN,
        "trajG": trajG, "telG": telG,
        "lossA_after1": lossA_after1,
        "lossB_before2": cl_mse(wA, B),
        "lossB_naive": trajN[-1]["obj'"],
        "lossB_gpm": trajG[-1]["obj'"],
        "lossA_naive": lossA_naive, "lossA_gpm": lossA_gpm,
        "forget_naive": lossA_naive - lossA_after1,
        "forget_gpm": lossA_gpm - lossA_after1,
        "rankA": len(basis), "n_A": len(A), "n_B": len(B),
        "n_points": len(pts), "wA": wA, "wN": wN, "wG": wG,
    }

def emit_lean_cont(path, res, witness_steps=4):
    """Witness: three literal trajectories (phase 1 on A,
    phase 2 naive on B, phase 2 GPM on B) + #eval checkTrajectory
    + valid theorems; header documents FULL counts honestly."""
    blocks = [("A", res["startA"], res["traj1"]),
              ("BN", res["startB"], res["trajN"]),
              ("BG", res["startB"], res["trajG"])]
    out = ["-- continual bench witness (real unified_ledger "
           "data).\n"
           f"-- task A: {res['n_A']} pts (rank {res['rankA']}), "
           f"task B: {res['n_B']} pts; FULL accepted steps: "
           f"phase1={len(res['traj1'])}, naive="
           f"{len(res['trajN'])}, gpm={len(res['trajG'])}; "
           "first machine-checked prefixes below.\n"
           "-- GPM phase preserves loss_A EXACTLY "
           "(Hagi.Theory.ContinualBench.gpm_bench_bridge;\n"
           "-- numeric telemetry: loss_A before/after GPM phase "
           "are equal Fractions).\n"
           "import Hagi.Runtime.CertChecker\n"
           "import Hagi.Theory.Continual\n\n"
           "open Hagi.Runtime\n\n"]
    for name, start, traj in blocks:
        ds = [dict(d) for d in traj[:witness_steps]]
        out.append(f"def benchStartC485{name} : \u211a := "
                   f"{rat(start)}\n\n"
                   f"def benchTrajectoryC485{name} : List "
                   "Hagi.Runtime.CertStepData :=\n"
                   + "[\n" + ",\n".join(lean_step(d) for d in ds)
                   + "\n]\n\n"
                   f"#eval checkTrajectory benchStartC485{name} "
                   f"benchTrajectoryC485{name}\n\n"
                   f"theorem continual_bench_{name.lower()}_valid "
                   ":\n"
                   f"    checkTrajectory benchStartC485{name} "
                   f"benchTrajectoryC485{name} = true := by\n"
                   "  set_option linter.unusedSimpArgs false in\n"
                   "  simp only [checkTrajectory, checkStep, "
                   f"benchStartC485{name}, "
                   f"benchTrajectoryC485{name}, "
                   "Bool.and_eq_true, decide_eq_true_eq]\n"
                   "  norm_num\n\n")
    out.append("#check @Hagi.Theory.ContinualBench.gpm_bench_bridge\n")
    _write_text(path, ("".join(out)))
