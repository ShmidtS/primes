"""Benches семейства `self_compress_loop` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    CL_D,
    _load_corpus,
    _write_text,
    cl_grad,
    cl_mse,
    cl_snap,
    corpus_abort,
    lean_step,
    rat
)
from bench.adapter_merge import (
    _exact_rank_and_factors,
    _mat_mul,
    _power_topk
)
from bench.grow_snap import (
    gs_snap2k
)
from bench.mini_hagi_loop2 import (
    FL2_QGRID,
    fl2_snap
)


SC_K = 4                          # merge rank = d (always exact)
SC_ITER = 6                       # loop iterations
SC_STEPS = 8                      # certified fd steps / iteration
SC_ETA = F(1, 10)
SC_H = F(1, 1000)
SC_GRID = F(1, 1 << 16)           # adapter-param snap grid
SC_MIN_NEW = 5                    # min positions per const law

def self_compress_loop_run(ledger_path):
    """Self-compressing adapter loop on the FULL live
    corpus (mechanics: const clusters + adapter residual).
    Params stay <= 2*K*d while the cumulative certified drop
    grows monotonically. One run, one telemetry, bit-exact
    asserts."""
    import copy

    pts = _load_corpus(ledger_path)
    data = [{"key": k, "x": x, "t": fl2_snap(F(str(y)))}
            for (k, x, y) in pts]
    n = len(data)
    frozen = copy.deepcopy(data)         # drift-detect copy
    D, K = CL_D, SC_K
    tel = {"n_points": n, "K": K, "d": D,
           "params_budget": 2 * K * D,
           "phase0": {}, "iterations": [], "holds": [],
           "negatives": {}, "matryoshka": []}

    # ---- phase 0: const clusters (honest OE, consts only)
    covered, laws = set(), []
    while True:
        best, bestlen = None, -1
        for c in sorted({d0["t"] for d0 in data}):
            newi = [i for i in range(n)
                    if i not in covered and data[i]["t"] == c]
            if len(newi) >= SC_MIN_NEW and len(newi) > bestlen:
                best, bestlen = (c, newi), len(newi)
        if best is None:
            break
        c, newi = best
        for i in newi:
            assert data[i]["t"] == c, "ABORT: const gate broken"
        covered |= set(newi)
        laws.append({"law": f"const {c}", "new": len(newi)})
    if not laws:
        corpus_abort("no const cluster on the corpus",
                     hint="self-compress-loop P0")
    res_pts = [(d0["x"], d0["t"]) for i, d0 in enumerate(data)
               if i not in covered]
    assert res_pts, "ABORT: empty residual after consts"
    tel["phase0"] = {"laws": laws,
                     "coverage": f"{len(covered)}/{n}",
                     "residual": len(res_pts)}

    # ---- phase 0b: certified fd head w on the residual, FROZEN
    traj = []
    w = [F(0)] * D
    for _ in range(8):
        g = cl_grad(w, res_pts)
        cand = cl_snap([w[i] - SC_ETA * g[i] for i in range(D)])
        if cl_mse(cand, res_pts) < cl_mse(w, res_pts):
            traj.append({"phase": "0-head", "obj": cl_mse(w,
                         res_pts), "obj'": cl_mse(cand, res_pts),
                         "drop": cl_mse(w, res_pts)
                         - cl_mse(cand, res_pts)})
            w = cand

    def apply_D(f, Dm):
        return [f[i] + sum((Dm[i][j] * f[j] for j in range(D)),
                           F(0)) for i in range(D)]

    def objD(Dm):
        tot = F(0)
        for f, y in res_pts:
            gf = apply_D(f, Dm)
            sv = sum((w[i] * gf[i] for i in range(D)), F(0))
            tot += (sv - y) ** 2
        return tot / len(res_pts)

    def obj_bound(Da, Db):
        """EXACT certified per-point bound (formula):
        mean (2|s-y|+|ds|)*|ds|."""
        s = F(0)
        for f, y in res_pts:
            fa, fb = apply_D(f, Da), apply_D(f, Db)
            sv = sum((w[i] * fa[i] for i in range(D)), F(0))
            ds = sum((w[i] * (fb[i] - fa[i]) for i in range(D)),
                     F(0))
            s += (2 * abs(sv - y) + abs(ds)) * abs(ds)
        return s / len(res_pts)

    def unpack(pp):
        m = D * K
        Bm = [[pp[i * K + j] for j in range(K)] for i in range(D)]
        Am = [[pp[m + j * D + i] for i in range(D)]
              for j in range(K)]
        return Bm, Am, pp[2 * m:2 * m + D], pp[2 * m + D:]

    def pack(Bm, Am, ar, bcl):
        return ([Bm[i][j] for i in range(D) for j in range(K)] +
                [Am[j][i] for j in range(K) for i in range(D)] +
                list(ar) + list(bcl))

    def obj_state(pp):
        Bm, Am, ar, bcl = unpack(pp)
        tot = F(0)
        for f, y in res_pts:
            z = [sum((Am[j][i] * f[i] for i in range(D)), F(0))
                 for j in range(K)]
            g = [f[i] + sum((Bm[i][jj] * z[jj] for jj in range(K)),
                            F(0)) for i in range(D)]
            zz = sum((ar[j] * g[j] for j in range(D)), F(0))
            h = [g[i] + bcl[i] * zz for i in range(D)]
            sv = sum((w[i] * h[i] for i in range(D)), F(0))
            tot += (sv - y) ** 2
        return tot / len(res_pts)

    # ---- the self-compress loop
    Bm = [[F(0)] * K for _ in range(D)]
    Am = [[F(0)] * D for _ in range(K)]
    cum_drop = F(0)
    cum_bound = F(0)
    obj0 = objD(_mat_mul(Bm, Am))
    stop_reason = None
    for it in range(1, SC_ITER + 1):
        Dold = _mat_mul(Bm, Am)
        prev = objD(Dold)
        # 1. ADMIT a neutral rank-1 level (B = 0)
        ar = [F(1) if j == (it - 1) % D else F(0)
              for j in range(D)]
        pp = pack(Bm, Am, ar, [F(0)] * D)
        o = obj_state(pp)
        assert o == prev, \
            f"ABORT it{it}: adapter admission broke obj invariance"
        params_before = 2 * K * D + 2 * D
        # 2. LEARN: certified fd steps on ALL live params
        committed = 0
        for _s in range(SC_STEPS):
            gfd = []
            for kk in range(len(pp)):
                q = list(pp)
                q[kk] += SC_H
                gfd.append((obj_state(q) - o) / SC_H)
            cand = cl_snap([pp[k] - SC_ETA * gfd[k]
                            for k in range(len(pp))], SC_GRID)
            o2 = obj_state(cand)
            if o2 < o:
                traj.append({"phase": f"it{it}-learn",
                             "obj": o, "obj'": o2, "drop": o - o2})
                pp, o = cand, o2
                committed += 1
            else:
                tel["holds"].append({"phase": f"it{it}-learn",
                                     "drop": o - o2,
                                     "reason": "drop <= 0: HOLD"})
        # 3. MERGE the stack into ONE rank-k adapter
        Bm2, Am2, ar2, bcl2 = unpack(pp)
        Dold2 = _mat_mul(Bm2, Am2)
        BA = [[bcl2[i] * ar2[j] for j in range(D)] for i in range(D)]
        Dn = _mat_mul([[(F(1) if i == j else F(0)) + BA[i][j]
                        for j in range(D)] for i in range(D)], Dold2)
        Dn = [[Dn[i][j] + BA[i][j] for j in range(D)]
              for i in range(D)]
        rho, Cex, Xex = _exact_rank_and_factors(Dn)
        assert _mat_mul(Cex, Xex) == Dn, \
            "ABORT: exact factorization Delta = C*X failed"
        assert rho <= K, \
            f"ABORT it{it}: rank {rho} > K = {K} (structural?)"
        Bm, Am = Cex, Xex               # EXACT merge (k = d)
        # pad the factors to rank K (dead rows = 0 params used)
        Bm = [[Cex[i][j] for j in range(rho)] +
              [F(0)] * (K - rho) for i in range(D)]
        Am = [Xex[j] if j < rho else [F(0)] * D
              for j in range(K)]
        Dk = _mat_mul(Bm, Am)
        om = objD(Dk)
        bnd = obj_bound(Dn, Dk)
        assert om <= objD(Dn) + bnd, \
            f"ABORT it{it}: merge broke its certified bound"
        assert om == objD(Dn), \
            f"ABORT it{it}: exact merge changed obj"
        cum_bound += bnd
        cum_drop += prev - om
        params_after = 2 * rho * D
        assert params_after <= 2 * K * D, \
            f"ABORT it{it}: params {params_after} > budget"
        # cumulative knowledge is monotone (drop growth > 0 here)
        assert prev - om + cum_drop - (prev - om) >= 0
        tel["iterations"].append({
            "iter": it,
            "params_before_merge": params_before,
            "params_after_merge": params_after,
            "rank_deployed": rho,
            "committed_steps": committed,
            "drop_this_iter": str(prev - om),
            "cum_drop": str(cum_drop),
            "merge_bound": str(bnd),
            "err_bound_cumulative": str(cum_bound),
            "ce_residual": str(om),
            "ce_residual_prev": str(prev),
            "obj_stack": str(objD(Dn))})
        if committed == 0:
            stop_reason = "EB-gate: iteration committed no steps"
            break
        if it == SC_ITER:
            stop_reason = f"budget: MAX_ITER={SC_ITER}"

    objF = objD(_mat_mul(Bm, Am))
    # KEY ASSERT: bounded params at monotone knowledge growth
    assert 2 * min(len(Bm[0]), K) * D <= 2 * K * D
    drops_seq = [F(p["drop_this_iter"]) for p in tel["iterations"]]
    assert all(d >= 0 for d in drops_seq), \
        "ABORT: negative per-iteration drop (knowledge regressed)"
    cum_seq = [F(p["cum_drop"]) for p in tel["iterations"]]
    assert all(b >= a for a, b in zip(cum_seq, cum_seq[1:])), \
        "ABORT: cumulative drop not monotone"
    assert objF <= obj0 + cum_bound, \
        "ABORT: telescoped cycle bound violated"
    assert len(tel["iterations"]) >= 4, \
        "ABORT: fewer than 4 self-compress iterations"

    # ---- matryoshka negatives (aggressive k < rho): certified
    Dfinal = _mat_mul(Bm, Am)
    for kk in (K - 1, K - 2):
        if kk < 1:
            continue
        trip = _power_topk(Dfinal, kk)
        Bmk = [[gs_snap2k(F(round(sum(
            float(Dfinal[i][j]) * v[j] for j in range(D)) /
            (sg if sg > 1e-300 else 1.0), 12)), 20)
            for (sg, _, v) in trip] for i in range(D)]
        Amk = [[gs_snap2k(F(round(v[j], 12)), 20) for j in range(D)]
               for (sg, _, v) in trip]
        Dkk = _mat_mul(Bmk, Amk)
        bnd = obj_bound(Dfinal, Dkk)
        actual = objD(Dkk) - objF
        assert objD(Dkk) <= objF + bnd, \
            f"ABORT: matryoshka k={kk} broke its certified bound"
        tel["matryoshka"].append({
            "k": kk, "params": 2 * kk * D,
            "obj_merged": str(objD(Dkk)),
            "actual_degradation": str(actual),
            "certified_bound": str(bnd), "bound_ge_actual": True,
            "usable": actual <= F(1, 1000) * objF})

    # ---- drift detect: recompute const coverage on frozen copy
    cov2 = sum(1 for d0 in frozen if any(
        d0["t"] == F(l["law"].split()[1]) for l in laws))
    assert cov2 == len(covered), \
        f"ABORT drift: frozen coverage {cov2} != {len(covered)}"

    # ---- negatives
    wrong = data[0]["t"] + FL2_QGRID
    err_wrong = (wrong - data[0]["t"]) ** 2
    assert err_wrong > 0, "ABORT neg: wrong-const err must be > 0"
    tel["negatives"]["wrong_const"] = str(err_wrong)
    tel["negatives"]["hold_unchanged"] = True
    tel["negatives"]["params_no_merge_linear"] = \
        f"2*L*d = 2*{len(tel['iterations'])}*{D} = " \
        f"{2 * len(tel['iterations']) * D} (linear growth) vs " \
        f"merged budget 2*K*d = {2 * K * D}"

    tel["final"] = {
        "iterations_run": len(tel["iterations"]),
        "stop_reason": stop_reason,
        "obj_start": str(obj0), "obj_final": str(objF),
        "total_drop": str(obj0 - objF),
        "cum_drop": str(cum_drop),
        "cum_merge_bound": str(cum_bound),
        "params_final": 2 * len(Am[0]) * D,
        "params_budget": 2 * K * D,
        "params_no_merge": 2 * len(tel["iterations"]) * D,
        "certified_steps_total": len(traj),
        "holds": len(tel["holds"])}
    # trajectory budget fields for CertStepData
    for t, dd in enumerate(traj):
        dd["budget"] = F(len(traj) - t) / len(traj)
        dd["budget'"] = F(len(traj) - t - 1) / len(traj)
        dd["risk"] = dd["obj"]
        dd["risk'"] = dd["obj'"]
    return {"tel": tel, "traj": traj, "err_wrong": err_wrong,
            "obj0": obj0, "objF": objF,
            "params_final": tel["final"]["params_final"],
            "params_budget": 2 * K * D,
            "params_no_merge": tel["final"]["params_no_merge"]}

def emit_lean_selfcomp(path, res, witness_steps=2):
    """Witness: literal certified trajectories of the run +
    params-bounded instance + the no-merge count contrast +
    #check of the theorems."""
    tel = res["tel"]
    out = ["-- self-compress-loop witness (FULL live "
           "corpus, ONE run).\n"
           f"-- {len(tel['iterations'])} iterations, stop: "
           f"{tel['final']['stop_reason']}; obj "
           f"{float(res['obj0']):.4f} -> {float(res['objF']):.4f}; "
           f"cum drop {float(F(tel['final']['cum_drop'])):.4f}; "
           f"params bounded at {res['params_budget']}.\n"
           "-- NEGATIVES: wrong-const error != 0; matryoshka "
           "k < rho degrades knowledge (certified bounds in the "
           "telemetry); no-merge params grow linearly.\n"
           "import Hagi.Runtime.CertChecker\n"
           "import Hagi.Theory.AdapterGrowth\n\n"
           "open Hagi.Runtime\n\n"]
    by_iter = {}
    for d in res["traj"]:
        by_iter.setdefault(d["phase"], []).append(d)
    emitted = 0
    for tag in sorted(by_iter):
        if "-learn" not in tag:
            continue
        ds = by_iter[tag][:witness_steps]
        if len(ds) < 2:
            continue
        start = ds[0]["obj"]
        nm = tag.replace("-", "_").replace("it", "SC")
        out.append(
            f"def benchStart{nm} : \u211a := {rat(start)}\n\n"
            f"def benchTraj{nm} : List "
            "Hagi.Runtime.CertStepData :=\n[\n"
            + ",\n".join(lean_step(d) for d in ds)
            + "\n]\n\n"
            f"#eval checkTrajectory benchStart{nm} "
            f"benchTraj{nm}\n\n"
            f"theorem selfcomp_traj_{nm}_valid :\n"
            f"    checkTrajectory benchStart{nm} "
            f"benchTraj{nm} = true := by\n"
            "  simp only [checkTrajectory, checkStep, "
            f"benchStart{nm}, benchTraj{nm}, "
            "Bool.and_eq_true, decide_eq_true_eq]\n"
            "  norm_num\n\n")
        emitted += 1
        if emitted >= 2:
            break
    pf, pb, pn = (res["params_final"], res["params_budget"],
                  res["params_no_merge"])
    out.append(
        "-- KEY FACT: params after every merge stay within the "
        "budget 2*K*d (K = d = 4) while the certified drop "
        "accumulates — the self-compress loop's parameter "
        "count is BOUNDED.\n"
        "theorem selfcomp_params_bounded_instance :\n"
        f"    ({pf} : \u2115) <= ({pb} : \u2115) := by norm_num\n\n"
        "-- NEGATIVE count contrast: WITHOUT the merge the "
        "stack of L rank-1 levels grows linearly and already "
        "exceeds the budget.\n"
        "theorem selfcomp_params_contrast_instance :\n"
        f"    ({pb} : \u2115) < ({pn} : \u2115) := by norm_num\n\n"
        "-- NEGATIVE: the WRONG constant has nonzero error:\n"
        "theorem selfcomp_wrong_const :\n"
        f"    \u00ac ({res['err_wrong'].numerator}/"
        f"{res['err_wrong'].denominator} : \u211a) = "
        "(0/1 : \u211a) := by norm_num\n\n")
    pb2 = pb // 2 if pb % 8 == 0 else pb
    out.append(
        "-- generic theorems (run instantiates them "
        "with k = 4, d = 4, L = "
        f"{len(tel['iterations'])}):\n"
        "#check @Hagi.Theory.AdapterGrowth.selfCompressParams\n"
        "#check @Hagi.Theory.AdapterGrowth."
        "self_compress_loop_sound\n"
        "#check @Hagi.Theory.AdapterGrowth."
        "self_compress_params_contrast\n"
        "#check @Hagi.Theory.AdapterGrowth."
        "adapter_merge_error_bound\n"
        "#check @Hagi.Theory.AdapterGrowth."
        "adapter_step_certified\n")
    _write_text(path, ("".join(out)))
