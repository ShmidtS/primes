"""Benches семейства `real_data` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    CE_SKIPPED_KEYS,
    RD_EPS,
    RD_ETA,
    RD_H,
    RD_NPAR,
    RD_STEPS,
    _write_text,
    check_step,
    corpus_abort,
    lean_step,
    rat,
    rd_forward,
    rd_init,
    rd_load_dataset,
    rd_mse,
    rd_snap,
    rd_split
)


def rd_concentration(p, pts, cfix):
    """Numerical application of the Hoeffding-63
    two-sided bound on the FIXED final model. Per-point losses
    l_i are exact; L = max l_i (data-dependent bound, pin);
    u_i = l_i/L in [0,1]. For holdout size m the with-
    replacement bound 2*exp(-2 m eps^2) upper-bounds the actual
    without-replacement holdout sampling (Serfling/Hoeffding:
    sampling w/o replacement is at least as concentrated).
    eps* = smallest eps with bound <= 0.05 (float bisection,
    report-only); the certified content stays the trajectory.
    Returns (L, eps_star, bound_scaled, actual_gap_exact)."""
    import math
    ls = [(rd_forward(p, x, cfix) - y) ** 2 for _, x, y in pts]
    L = max(ls)
    pop = sum(ls, F(0)) / F(len(ls))
    hold_ls = [ls[i] for i in range(len(ls)) if i % 5 == 4]
    hold = sum(hold_ls, F(0)) / F(len(hold_ls))
    gap = abs(hold - pop)          # exact Fraction
    m = len(hold_ls)
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if 2 * math.exp(-2 * m * mid * mid) <= 0.05:
            hi = mid
        else:
            lo = mid
    return L, hi, hi * float(L), gap

def real_data_run(ledger_path, steps=RD_STEPS):
    """Real-dataset certified trunk training: guarded fd-gradient
    snap steps admitted only by measured drop > 0."""
    pts = rd_load_dataset(ledger_path)
    if len(pts) < 100:
        corpus_abort(
            f"expected 100+ real points, got {len(pts)}",
            hint="real-data")
    train, hold = rd_split(pts)
    cfix = max(sum((abs(v) for v in x), F(0))
               for _, x, _ in pts) + RD_EPS
    p = rd_init()
    raw, tel = [], {"holds": [], "steps": [], "model": {
        "trunk": "x/CFIX (L1-surrogate, dataset-level constant) "
                 "-> Linear W1 -> ReLU -> Linear W2",
        "head": "linear Wh (scalar)", "params": RD_NPAR,
        "grad": "forward finite differences h=1/1000 (Fraction)",
        "step": "snap_{1/1000}(theta - (1/10)*g_fd)",
        "guarantee": "per-step MEASURED drop > 0 + guarded "
                     "rollback",
        # Ledger entries skipped by the null-ce filter
        "corpus_ce_skipped": len(CE_SKIPPED_KEYS)}}
    obj0 = rd_mse(p, train, cfix)
    for t in range(steps):
        obj, risk = rd_mse(p, train, cfix), rd_mse(p, hold, cfix)
        gfd = []
        for k in range(RD_NPAR):
            q = list(p)
            q[k] = q[k] + RD_H
            gfd.append((rd_mse(q, train, cfix) - obj) / RD_H)
        cand = [rd_snap(p[k] - RD_ETA * gfd[k])
                for k in range(RD_NPAR)]
        obj2, risk2 = rd_mse(cand, train, cfix), \
            rd_mse(cand, hold, cfix)
        drop = obj - obj2
        if drop > 0:
            rec = {"obj": obj, "obj'": obj2, "drop": drop,
                   "risk": risk, "risk'": risk2}
            raw.append(rec)
            tel["steps"].append({"t": t, "drop": drop})
            p = cand
        else:
            tel["holds"].append({"t": t, "drop": drop,
                                 "reason": "drop <= 0: HOLD, "
                                           "rolled back"})
    n = len(raw)
    assert n > 0, "ABORT: real-data committed no steps"
    for t, d in enumerate(raw):
        d["budget"] = F(n - t) / n
        d["budget'"] = F(n - t - 1) / n
    for a, b in zip(raw, raw[1:]):
        assert a["obj'"] == b["obj"], "ABORT: obj chain broken"
    for d in raw:
        if not check_step(d):
            sys.exit(f"ABORT: real-data step failed certified "
                     f"admission: {d}")
    L, eps_star, bound_scaled, gap = rd_concentration(
        p, pts, cfix)
    stats = {
        "n_points": len(pts), "n_train": len(train),
        "n_holdout": len(hold), "source": ledger_path,
        "train_mse_before": str(obj0),
        "train_mse_final": str(raw[-1]["obj'"]),
        "holdout_mse_before": str(raw[0]["risk"]),
        "holdout_mse_final": str(raw[-1]["risk'"]),
        "concentration": {
            "theorem": "Hoeffding-63 two-sided, w/o-replacement "
                       "sampling upper-bounded by the with-"
                       "replacement form",
            "L_max_loss": str(L), "m_holdout": len(hold),
            "delta": 0.05, "eps_star": eps_star,
            "bound_scaled": bound_scaled,
            "actual_gap": str(gap),
            "actual_le_bound": gap <= F(int(bound_scaled * 10**6),
                                         10**6)}}
    return obj0, raw, tel, stats, p

def emit_lean_real(path, start, traj, witness_steps=4,
                   full_steps=None):
    """Witness: literal trajectory of the FIRST witness_steps
    accepted steps + #eval checkTrajectory (+ valid theorem);
    the header documents the FULL accepted-step count honestly
    (task form: first N steps machine-checked)."""
    ds = [dict(d) for d in traj[:witness_steps]]
    full = full_steps if full_steps is not None else len(traj)
    _write_text(path, "-- real-dataset trunk bench witness.\n"
                      f"-- FULL accepted trajectory: {full} steps; the "
                      f"first {len(ds)} are machine-checked below\n"
                      "-- (checkTrajectory over a prefix validates the "
                      "chain start, every admission and chaining).\n"
                      "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartReal : \u211a := {rat(start)}\n\n"
                      "def benchTrajectoryReal : List "
                      "Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in ds)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartReal "
                      "benchTrajectoryReal\n\n"
                      "theorem real_bench_valid :\n"
                      "    checkTrajectory benchStartReal "
                      "benchTrajectoryReal = true := by\n"
                      "  set_option linter.unusedSimpArgs false in\n"
                      "  simp only [checkTrajectory, checkStep, "
                      "benchStartReal, benchTrajectoryReal, "
                      "Bool.and_eq_true, decide_eq_true_eq]\n"
                      "  norm_num\n")
