"""Benches семейства `mini_hagi` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    CL_D,
    MH_ETA,
    _write_text,
    check_step,
    cl_snap,
    cl_split,
    corpus_abort,
    lean_step,
    mh_grad,
    mh_load_dataset,
    mh_mse,
    rat,
    rd_snap,
    round_tern
)
from bench.grow import (
    admission_margin
)
from bench.grow_stop import (
    GS_DELTA,
    GS_LAM,
    GS_THRESH
)


MH_GRID = F(1, 10000)      # CLM-family snap grid
MH_A_STEPS = 4
MH_C_STEPS = 4
MH_E_STEPS = 4
MH_QUANT_FT = 1

def mh_canon(w, A, B):
    """The canonical objective: mean MSE over the live tasks."""
    return (mh_mse(w, A) + mh_mse(w, B)) / F(2)

def mh_gs_basis(vs, d):
    """Dim-generic exact rational Gram-Schmidt."""
    basis = []
    for v in vs:
        u = list(v)
        for b in basis:
            dq = sum((u[i] * b[i] for i in range(d)), F(0))
            nb = sum((b[i] * b[i] for i in range(d)), F(0))
            u = [u[i] - dq / nb * b[i] for i in range(d)]
        if any(u):
            basis.append(u)
    return basis

def mh_complement_projector(basis, d):
    """Q = I - sum u u^T/(u.u), dim-generic."""
    Q = [[F(1) if i == j else F(0) for j in range(d)]
         for i in range(d)]
    for u in basis:
        nb = sum((u[i] * u[i] for i in range(d)), F(0))
        for i in range(d):
            for j in range(d):
                Q[i][j] -= u[i] * u[j] / nb
    return Q

def mh_tern_quantize(w):
    """Dim-generic ternary jump: pattern on the {-1,0,1}
    grid from s0 = max|w|, LS-optimal s = (sum q.w)/(sum q.q)."""
    s0 = max(abs(t) for t in w) or F(1)
    q = [round_tern(t / s0) for t in w]
    qq = sum((t * t for t in q), F(0))
    if qq == 0:
        return [F(0)] * len(w), F(0), q, s0
    s = sum((q[i] * w[i] for i in range(len(w))), F(0)) / qq
    return [s * t for t in q], s, q, s0

def mini_hagi_run(ledger_path):
    """The unified 5-phase certified cycle on the real corpus.
    Returns (start_obj, [accepted steps], telemetry, stats)."""
    pts = mh_load_dataset(ledger_path)
    if not pts:
        corpus_abort("live corpus empty (no ledger key has a "
                     ".bin)", hint="mini-hagi")
    A, B = cl_split(pts)
    holdA, holdB = cl_split([(kk, x, y) for i, (kk, x, y)
                            in enumerate(pts) if i % 5 == 4])
    if not (A and B and holdA and holdB):
        corpus_abort(
            f"degenerate split on {len(pts)} points "
            f"(|A|={len(A)}, |B|={len(B)}, "
            f"|holdA|={len(holdA)}, |holdB|={len(holdB)}): "
            "tasks/holdout must be non-empty",
            hint="mini-hagi")

    hA, hB = holdA, holdB      # extended alongside the grow

    def risk(w):
        return (mh_mse(w, hA) + mh_mse(w, hB)) / F(2)

    w = [F(0)] * CL_D
    raw, tel = [], {"phases": [], "holds": [], "admissions": [],
                    "rejects": [], "stop": None, "outcomes": {}}

    def certified_step(phase, wcur, cand, A_, B_, extra=None):
        """Guarded admission on the CANONICAL objective."""
        o0, o1 = mh_canon(wcur, A_, B_), mh_canon(cand, A_, B_)
        if o1 < o0:
            raw.append({"phase": phase, "obj": o0, "obj'": o1,
                        "drop": o0 - o1,
                        "risk": risk(wcur), "risk'": risk(cand),
                        **(extra or {})})
            return cand
        tel["holds"].append({"phase": phase, "drop": o0 - o1,
                             "reason": "canonical drop <= 0: "
                                       "HOLD, rolled back"})
        return wcur

    # --- (A) TRUNK-TRAIN on task 1 (trunk-train form)
    obj0 = mh_canon(w, A, B)
    for t in range(MH_A_STEPS):
        g = mh_grad(w, A)
        cand = cl_snap([w[i] - MH_ETA * g[i]
                        for i in range(len(w))], MH_GRID)
        w = certified_step("A-trunk", w, cand, A, B)
    tel["phases"].append({"phase": "A-trunk",
                          "mseA": str(mh_mse(w, A)),
                          "mseB": str(mh_mse(w, B)),
                          "canonical": str(mh_canon(w, A, B))})

    # --- (B) GROW: fiber candidate x5 = snap(x0*x1)
    def ext(data):
        return [(x + [rd_snap(x[0] * x[1])], y) for x, y in data]

    Ax, Bx, hA, hB = A, B, holdA, holdB   # 4-dim baseline
    we = list(w)
    Axt, Bxt = ext(A), ext(B)
    wet = w + [F(0)]
    assert mh_canon(wet, Axt, Bxt) == mh_canon(w, A, B), \
        "ABORT: grow broke the obj chain (w||0 must preserve OBJ)"
    g = mh_grad(wet, Axt + Bxt)
    cand = list(wet)
    cand[-1] = wet[-1] - MH_ETA * g[-1]   # only_last 
    cand = cl_snap(cand, MH_GRID)
    o0, o1 = mh_canon(wet, Axt, Bxt), mh_canon(cand, Axt, Bxt)
    gain = o0 - o1
    margin = admission_margin(gain, F(0), F(0))  # eps = 0
    if margin > 0:
        raw.append({"phase": "B-grow", "obj": o0, "obj'": o1,
                    "drop": gain,
                    "risk": (mh_mse(wet, ext(holdA))
                             + mh_mse(wet, ext(holdB))) / F(2),
                    "risk'": (mh_mse(cand, ext(holdA))
                              + mh_mse(cand, ext(holdB))) / F(2),
                    "margin": margin})
        we, Ax, Bx, hA, hB = cand, Axt, Bxt, \
            ext(holdA), ext(holdB)
        tel["admissions"].append(
            {"phase": "B-grow", "margin": str(margin),
             "fiber": "x5 = snap_{1/1000}(x0*x1)",
             "decision": "ADMIT"})
    else:
        tel["rejects"].append(
            {"phase": "B-grow", "margin": str(margin),
             "decision": "REJECT (model unchanged, 4 features)"})
    d = len(we)
    mseA_afterB = mh_mse(we, Ax)
    tel["phases"].append({"phase": "B-grow", "dim": d,
                          "mseA": str(mseA_afterB),
                          "mseB": str(mh_mse(we, Bx)),
                          "canonical": str(
                              mh_canon(we, Ax, Bx))})

    # --- (C) CONTINUAL: task 2 with GPM (naive arm = telemetry)
    basis = mh_gs_basis([x for x, _ in Ax], d)
    assert 0 < len(basis) < d, \
        "ABORT: need 0 < rank(span A) < dim for a complement"
    Q = mh_complement_projector(basis, d)

    def applyQ(v):
        return [sum((v[k] * Q[k][j] for k in range(d)), F(0))
                for j in range(d)]

    wn = list(we)                    # naive arm (telemetry)
    for t in range(MH_C_STEPS):
        g = mh_grad(wn, Bx)
        cand = cl_snap([wn[i] - MH_ETA * g[i]
                        for i in range(d)], MH_GRID)
        o0, o1 = mh_mse(cand, Bx), mh_mse(wn, Bx)
        if o1 < o0:
            wn = cand
    forgetting_naive = mh_mse(wn, Ax) - mseA_afterB

    wg = list(we)                    # GPM arm (the trace)
    for t in range(MH_C_STEPS):
        g = mh_grad(wg, Bx)
        delta = applyQ(cl_snap([-MH_ETA * t2 for t2 in g],
                               MH_GRID))
        for x, _ in Ax:              # gpmOrth, exact
            assert sum((delta[i] * x[i] for i in range(d)),
                       F(0)) == 0, \
                "ABORT: gpmOrth violated (projection bug)"
        cand = [wg[i] + delta[i] for i in range(d)]
        assert mh_mse(cand, Ax) == mh_mse(wg, Ax), \
            "ABORT: loss_A moved under a GPM step"
        o0, o1 = mh_canon(wg, Ax, Bx), mh_canon(cand, Ax, Bx)
        if o1 < o0:
            raw.append({"phase": "C-gpm", "obj": o0, "obj'": o1,
                        "drop": o0 - o1, "risk": risk(wg),
                        "risk'": risk(cand)})
            wg = cand
        else:
            tel["holds"].append({"phase": "C-gpm",
                                 "drop": o0 - o1,
                                 "reason": "canonical drop <= 0: "
                                           "HOLD (GPM arm)"})
    forgetting_gpm = mh_mse(wg, Ax) - mseA_afterB
    assert forgetting_gpm == 0, \
        "ABORT: GPM forgetting must be EXACTLY zero"
    tel["phases"].append({"phase": "C-gpm",
                          "mseA": str(mh_mse(wg, Ax)),
                          "mseB": str(mh_mse(wg, Bx)),
                          "canonical": str(
                              mh_canon(wg, Ax, Bx))})
    tel["outcomes"]["forgetting_naive"] = str(forgetting_naive)
    tel["outcomes"]["forgetting_gpm"] = str(forgetting_gpm)

    # --- (D) QUANT: ternary jump on the head weights
    wq, s, q, s0 = mh_tern_quantize(wg)
    o0, o1 = mh_canon(wg, Ax, Bx), mh_canon(wq, Ax, Bx)
    if o1 < o0:
        raw.append({"phase": "D-quant", "obj": o0, "obj'": o1,
                    "drop": o0 - o1, "risk": risk(wg),
                    "risk'": risk(wq)})
        wg = wq
        tel["admissions"].append(
            {"phase": "D-quant", "decision": "ADMIT",
             "scale": str(s),
             "pattern": [str(t2) for t2 in q]})
        for t in range(MH_QUANT_FT):
            g = mh_grad(wg, Ax + Bx)
            cand = cl_snap([wg[i] - MH_ETA * g[i]
                            for i in range(d)], MH_GRID)
            wg = certified_step("D-quant-ft", wg, cand, Ax, Bx)
    else:
        tel["holds"].append({"phase": "D-quant", "drop": o0 - o1,
                             "reason": "quant jump drop <= 0: "
                                       "HOLD (honest reject)"})
    tel["phases"].append({"phase": "D-quant",
                          "mseA": str(mh_mse(wg, Ax)),
                          "mseB": str(mh_mse(wg, Bx)),
                          "canonical": str(
                              mh_canon(wg, Ax, Bx))})

    # --- (E) STOP: Ville anytime detector on canonical holdout
    h0 = risk(wg)
    D = F(0)
    fired = False
    refused = 0
    for t in range(MH_E_STEPS):
        g = mh_grad(wg, Ax + Bx)
        cand = cl_snap([wg[i] - MH_ETA * g[i]
                        for i in range(d)], MH_GRID)
        r1 = risk(cand)
        D_new = r1 - h0
        if GS_LAM * D_new >= GS_THRESH:   # conservative Ville
            fired = True
            refused += 1
            tel["holds"].append({"phase": "E-stop",
                                 "reason": "Ville stop fired: "
                                           "candidate refused"})
            continue
        o0, o1 = mh_canon(wg, Ax, Bx), mh_canon(cand, Ax, Bx)
        if o1 < o0:
            raw.append({"phase": "E-stop", "obj": o0, "obj'": o1,
                        "drop": o0 - o1, "risk": risk(wg),
                        "risk'": r1})
            wg = cand
            D = D_new
        else:
            tel["holds"].append({"phase": "E-stop",
                                 "drop": o0 - o1,
                                 "reason": "canonical drop <= 0: "
                                           "HOLD"})
    tel["stop"] = {"detector": "Ville, lam*D >= "
                               "1/delta - 1 (conservative)",
                   "lam": str(GS_LAM), "delta": str(GS_DELTA),
                   "fired": fired, "refused": refused,
                   "D_final": str(D)}
    tel["phases"].append({"phase": "E-stop",
                          "mseA": str(mh_mse(wg, Ax)),
                          "mseB": str(mh_mse(wg, Bx)),
                          "canonical": str(
                              mh_canon(wg, Ax, Bx))})

    n = len(raw)
    assert n > 0, "ABORT: mini-hagi committed no steps"
    o_final = mh_canon(wg, Ax, Bx)
    for t, dd in enumerate(raw):
        dd["budget"] = F(n - t) / n
        dd["budget'"] = F(n - t - 1) / n
    for a, b in zip(raw, raw[1:]):
        assert a["obj'"] == b["obj"], "ABORT: obj chain broken"
    for dd in raw:
        if not check_step(dd):
            sys.exit(f"ABORT: mini-hagi step failed certified "
                     f"admission: {dd}")
    stats = {
        "n_points": len(pts), "n_A": len(A), "n_B": len(B),
        "n_holdout": len(holdA) + len(holdB),
        "source": ledger_path, "dim_final": d,
        "rank_spanA": len(basis),
        "grow_admitted": any(a["phase"] == "B-grow"
                             for a in tel["admissions"]),
        "quant_admitted": any(a["phase"] == "D-quant"
                              for a in tel["admissions"]),
        "canonical_start": str(obj0),
        "canonical_final": str(o_final),
        "total_drop": str(obj0 - o_final),
        "model": "linear head over the fixed byte-feature "
                 "trunk (real-data family), canonical obj = "
                 "(MSE_A + MSE_B)/2, admission ONLY by measured "
                 "canonical drop > 0",
        "theorem": "Hagi.Theory.MiniHagi."
                   "mini_hagi_gpm_canonical_descent",
    }
    return obj0, raw, tel, stats

def emit_lean_mini(path, start, traj, witness_steps=3):
    """Witness: the literal mini-HAGI trajectory prefix +
    #eval checkTrajectory + norm_num theorem; header documents
    the FULL counts honestly."""
    ds = [dict(d) for d in traj[:witness_steps]]
    phases = ", ".join(sorted({d["phase"] for d in traj}))
    _write_text(path, "-- mini-HAGI witness (real unified_ledger "
                      "data).\n"
                      f"-- FULL accepted steps: {len(traj)}; phases: "
                      f"{phases};\n-- first {len(ds)} machine-checked "
                      "steps below. Canonical obj = (MSE_A + MSE_B)/2 "
                      "(exact Fractions).\n"
                      "import Hagi.Runtime.CertChecker\n"
                      "import Hagi.Theory.MiniHagi\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartMini : \u211a := {rat(start)}\n\n"
                      "def benchTrajectoryMini : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in ds)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartMini "
                      "benchTrajectoryMini\n\n"
                      "theorem mini_hagi_bench_valid :\n"
                      "    checkTrajectory benchStartMini "
                      "benchTrajectoryMini = true := by\n"
                      "  simp only [checkTrajectory, checkStep, "
                      "benchStartMini, benchTrajectoryMini, "
                      "Bool.and_eq_true, decide_eq_true_eq]\n"
                      "  norm_num\n\n"
                      "#check @Hagi.Theory.MiniHagi."
                      "mini_hagi_gpm_canonical_descent\n")

def emit_bad_mini(path, start, traj, witness_steps=3):
    """Negative: inflated declared drop on the last witness
    step; the checker must reject (theorem = false)."""
    ds = [dict(d) for d in traj[:witness_steps]]
    ds[-1]["drop"] = ds[-1]["drop"] + F(1)
    _write_text(path, "-- mini-HAGI NEGATIVE witness: the last "
                      "declared drop is inflated by 1; the certified "
                      "checker must reject.\n"
                      "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartMiniBad : \u211a := "
                      f"{rat(start)}\n\n"
                      "def benchTrajectoryMiniBad : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in ds)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartMiniBad "
                      "benchTrajectoryMiniBad\n\n"
                      "theorem mini_hagi_bench_invalid :\n"
                      "    checkTrajectory benchStartMiniBad "
                      "benchTrajectoryMiniBad = false := by\n"
                      "  simp only [checkTrajectory, checkStep, "
                      "benchStartMiniBad, benchTrajectoryMiniBad, "
                      "Bool.and_eq_true, decide_eq_true_eq]\n"
                      "  norm_num\n")
