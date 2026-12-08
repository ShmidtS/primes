"""Benches семейства `agem_vs_ranktrunc` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    CL_D,
    CL_ETA,
    CL_STEPS,
    _load_corpus,
    _write_text,
    check_step,
    cl_apply,
    cl_certified_loop,
    cl_complement_projector,
    cl_grad,
    cl_gs_basis,
    cl_mse,
    cl_snap,
    cl_split,
    corpus_abort,
    lean_step,
    rat
)
from bench.mini_hagi3 import (
    mh3_resid
)


AGN_EPS = F(1, 10) # rank-trunc tolerance (PIN)
AGN_STEPS = 24          # PIN: probe-measured — at 6 steps the

def agn_agem_step(g, g_old, d):
    """Exact-Fraction agemStep: free when
    <g, g_old> >= 0, else one Gram-Schmidt iteration.
    Returns (direction, conflict_flag)."""
    dot = sum((g[i] * g_old[i] for i in range(d)), F(0))
    if dot >= 0:
        return list(g), False
    gg = sum((g_old[i] * g_old[i] for i in range(d)), F(0))
    return [g[i] - dot / gg * g_old[i] for i in range(d)], True

def agn_run(ledger_path, steps=AGN_STEPS):
    """Phase 1 on A (shared), phase 2 on B by BOTH
    continual mechanisms; per-arm certified trajectories and
    the honest comparison table."""
    pts = _load_corpus(ledger_path)
    A, B = cl_split(pts)
    d = CL_D
    basis = cl_gs_basis([x for x, _ in A])
    assert 0 < len(basis) < d, \
        "ABORT: need 0 < rank(span A) < 4 (few-shot PIN)"

    # phase 1 (shared by both arms — fairness)
    traj1, tel1, wA = cl_certified_loop([F(0)] * d, A, B,
                                        CL_STEPS)
    lossA_after1 = cl_mse(wA, A)
    mseB0 = cl_mse(wA, B)

    # ---------- arm 1: rank-trunc relaxed GPM ----------
    r = len(basis)
    energy = [sum((sum((b[i] * x[i] for i in range(d)), F(0))
                   ** 2 for x, _ in A), F(0)) for b in basis]
    order = sorted(range(r), key=lambda j: energy[j],
                   reverse=True)
    kept_for, tail2max = {}, []
    for k in range(r + 1):
        kept_for[k] = [basis[j] for j in order[:k]]
        tail2max.append(max(
            [sum((t * t for t in mh3_resid(x, kept_for[k], d)),
                 F(0)) for x, _ in A] + [F(0)]))
    kmin = next((k for k in range(r)
                 if tail2max[k] <= AGN_EPS ** 2), None)
    if kmin is None:
        corpus_abort("no k < rank within eps-budget "
                     "on live corpus", hint="agem-vs-ranktrunc")
    Qk = cl_complement_projector(kept_for[kmin])

    w = list(wA)
    rt_raw, rt_holds, rt_relaxed = [], [], 0
    rt_max_forget_out = F(0)
    for _ in range(steps):
        g = cl_grad(w, B)
        delta = cl_apply(Qk, cl_snap([-CL_ETA * t for t in g]))
        cand = [w[i] + delta[i] for i in range(d)]
        nrm2 = sum((t * t for t in delta), F(0))
        for x, _ in A:        # rank_trunc_forgetting_bound
            tail = mh3_resid(x, kept_for[kmin], d)
            tail2 = sum((t * t for t in tail), F(0))
            dx = sum((delta[i] * x[i] for i in range(d)), F(0))
            assert dx * dx <= nrm2 * tail2, \
                "ABORT: rank-trunc forgetting bound violated"
            if abs(dx) > rt_max_forget_out:
                rt_max_forget_out = abs(dx)
        o0, o1 = cl_mse(w, B), cl_mse(cand, B)
        if o1 < o0:
            rt_raw.append({"obj": o0, "obj'": o1,
                           "drop": o0 - o1,
                           "risk": cl_mse(w, A),
                           "risk'": cl_mse(cand, A)})
            if any(delta):
                rt_relaxed += 1
            w = cand
        else:
            rt_holds.append({"drop": o0 - o1,
                             "reason": "drop <= 0: HOLD "
                                       "(rank-trunc arm)"})
    rt_forget = cl_mse(w, A) - lossA_after1
    rt_progress = sum((s["drop"] for s in rt_raw), F(0))

    # ---------- arm 2: A-GEM (agemStep) ----------
    w = list(wA)
    ag_raw, ag_holds = [], []
    conflicts, free_steps = 0, 0
    conflict_interf = []          # d . g_old on conflicts (>= 0)
    for _ in range(steps):
        g = cl_grad(w, B)
        g_old = cl_grad(w, A)
        dd, conflict = agn_agem_step(g, g_old, d)
        if conflict:
            conflicts += 1
            interf = sum((dd[i] * g_old[i] for i in range(d)),
                         F(0))
            assert interf >= 0, \
                "ABORT: agemStep interference < 0 (theorem " \
                "violated)"
            conflict_interf.append(interf)
        else:
            free_steps += 1
        delta = cl_snap([-CL_ETA * t for t in dd])
        cand = [w[i] + delta[i] for i in range(d)]
        o0, o1 = cl_mse(w, B), cl_mse(cand, B)
        if o1 < o0:
            ag_raw.append({"obj": o0, "obj'": o1,
                          "drop": o0 - o1,
                          "risk": cl_mse(w, A),
                          "risk'": cl_mse(cand, A)})
            w = cand
        else:
            ag_holds.append({"drop": o0 - o1,
                             "reason": "drop <= 0: HOLD "
                                       "(A-GEM arm)"})
    ag_forget = cl_mse(w, A) - lossA_after1
    ag_progress = sum((s["drop"] for s in ag_raw), F(0))

    # ---------- certify both trajectories ----------
    for name, raw in (("rank-trunc", rt_raw), ("agem", ag_raw)):
        assert raw, f"ABORT: {name} arm committed no steps"
        n = len(raw)
        for t, dd_ in enumerate(raw):
            dd_["budget"] = F(n - t) / n
            dd_["budget'"] = F(n - t - 1) / n
            if not check_step(dd_):
                sys.exit(f"ABORT: {name} step {t} failed "
                         f"certified admission: {dd_}")
        for a, b in zip(raw, raw[1:]):
            assert a["obj'"] == b["obj"], \
                f"ABORT: {name} obj chain broken"

    return {
        "n_points": len(pts), "n_A": len(A), "n_B": len(B),
        "rankA": r, "steps": steps, "eps": str(AGN_EPS),
        "phase1": {"n_steps": len(traj1),
                   "lossA_after": str(lossA_after1)},
        "rank_trunc": {
            "k": kmin, "rank": r,
            "tail2max_by_k": [str(t) for t in tail2max],
            "committed": len(rt_raw), "holds": len(rt_holds),
            "relaxed_steps": rt_relaxed,
            "B_progress": str(rt_progress),
            "B_progress_float": float(rt_progress),
            "forgetA": str(rt_forget),
            "forgetA_float": float(rt_forget),
            "max_forget_out": str(rt_max_forget_out),
            "traj": rt_raw, "holds_detail": rt_holds},
        "agem": {
            "committed": len(ag_raw), "holds": len(ag_holds),
            "conflicts": conflicts, "free_steps": free_steps,
            "conflict_interference_min": (
                str(min(conflict_interf))
                if conflict_interf else "n/a (no conflicts)"),
            "B_progress": str(ag_progress),
            "B_progress_float": float(ag_progress),
            "forgetA": str(ag_forget),
            "forgetA_float": float(ag_forget),
            "traj": ag_raw, "holds_detail": ag_holds},
        "mseB0": str(mseB0),
    }

def emit_lean_agn(path, res, witness_steps=3):
    """Witness: both arm trajectories (prefix, header
    documents FULL counts) + #eval x2 + valid theorems +
    negative control (inflated last AGEM drop -> false) +
    #check of the two theorems the arms instantiate."""
    blocks = [("RT", res["rank_trunc"]["traj"]),
              ("AG", res["agem"]["traj"])]
    starts = {"RT": blocks[0][1][0]["obj"],
              "AG": blocks[1][1][0]["obj"]}
    out = ["-- A-GEM vs rank-trunc continual witness "
           "(real unified_ledger data).\n"
           f"-- shared phase-1 wA (lossA {res['phase1']['lossA_after']}); "
           "FULL accepted steps: "
           f"rank-trunc={len(blocks[0][1])}, "
           f"agem={len(blocks[1][1])}; first "
           f"{witness_steps} machine-checked prefixes below.\n"
           "-- arms differ ONLY in the step-direction "
           "mechanism (same wA, B data, steps, eta, grid).\n"
           "import Hagi.Runtime.CertChecker\n"
           "import Hagi.Theory.Continual\n\n"
           "open Hagi.Runtime\n\n"]
    for name, traj in blocks:
        ds = [dict(d) for d in traj[:witness_steps]]
        out.append(
            f"def benchStartC508{name} : \u211a := "
            f"{rat(starts[name])}\n\n"
            f"def benchTrajectoryC508{name} : List "
            "Hagi.Runtime.CertStepData :=\n[\n"
            + ",\n".join(lean_step(d) for d in ds)
            + "\n]\n\n"
            f"#eval checkTrajectory benchStartC508{name} "
            f"benchTrajectoryC508{name}\n\n"
            f"theorem agn_traj_{name.lower()}_valid :\n"
            f"    checkTrajectory benchStartC508{name} "
            f"benchTrajectoryC508{name} = true := by\n"
            "  set_option linter.unusedSimpArgs false in\n"
            "  simp only [checkTrajectory, checkStep, "
            f"benchStartC508{name}, "
            f"benchTrajectoryC508{name}, "
            "Bool.and_eq_true, decide_eq_true_eq]\n"
            "  norm_num\n\n")
    # negative: inflated last AGEM drop -> checker rejects
    bad = [dict(d) for d in blocks[1][1][:witness_steps]]
    bad[-1]["drop"] = bad[-1]["drop"] + F(1)
    out.append(
        "def benchStartC508AGBad : \u211a := "
        f"{rat(starts['AG'])}\n\n"
        "def benchTrajectoryC508AGBad : List "
        "Hagi.Runtime.CertStepData :=\n[\n"
        + ",\n".join(lean_step(d) for d in bad)
        + "\n]\n\n"
        "#eval checkTrajectory benchStartC508AGBad "
        "benchTrajectoryC508AGBad\n\n"
        "theorem agn_traj_ag_invalid :\n"
        "    checkTrajectory benchStartC508AGBad "
        "benchTrajectoryC508AGBad = false := by\n"
        "  set_option linter.unusedSimpArgs false in\n"
        "  simp only [checkTrajectory, checkStep, "
        "benchStartC508AGBad, benchTrajectoryC508AGBad, "
        "Bool.and_eq_true, decide_eq_true_eq]\n"
        "  norm_num\n\n")
    out.append("#check @Hagi.Theory.GPMRelaxed."
               "agem_step_nonneg_interf\n"
               "#check @Hagi.Theory.GPMRelaxed."
               "rank_trunc_forgetting_bound\n")
    _write_text(path, ("".join(out)))
