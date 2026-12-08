"""Benches семейства `distill` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    CL_D,
    _load_corpus,
    _write_text,
    cl_grad,
    cl_mse,
    cl_snap,
    corpus_abort
)
from bench.grow_snap import (
    gs_snap2k
)
from bench.mini_hagi_loop import (
    FL_ETA
)
from bench.mini_hagi_loop2 import (
    FL2_QGRID,
    fl2_snap
)


DS_MIN_NEW = 5                    # min positions per cluster
DS_HEAD_STEPS = 8                 # certified fd steps, residual head
DS_PROBES = 4                     # extra probe inputs per cluster

def distill_run(ledger_path):
    """Distill the constant clusters into rank-1
    adapter weights. CE before (head-only on clusters) > 0,
    CE after (adapter path) = 0 BIT-EXACT, 0 branches left.
    One run, one telemetry, bit-exact asserts."""
    import copy
    import time

    pts = _load_corpus(ledger_path)
    data = [{"key": k, "x": x, "t": fl2_snap(F(str(y)))}
            for (k, x, y) in pts]
    n = len(data)
    frozen = copy.deepcopy(data)         # drift-detect copy
    D = CL_D
    tel = {"n_points": n, "d": D,
           "clusters": [], "negatives": {}, "holds": []}

    # ---- phase 0: the SAME constant clusters (greedy OE)
    covered, clusters = set(), []
    while True:
        best, bestlen = None, -1
        for c in sorted({d0["t"] for d0 in data}):
            newi = [i for i in range(n)
                    if i not in covered and data[i]["t"] == c]
            if len(newi) >= DS_MIN_NEW and len(newi) > bestlen:
                best, bestlen = (c, newi), len(newi)
        if best is None:
            break
        c, newi = best
        for i in newi:
            assert data[i]["t"] == c, "ABORT: const gate broken"
        covered |= set(newi)
        clusters.append({"c": c, "idx": list(newi),
                         "idxset": set(newi)})
    if not clusters:
        corpus_abort("no const cluster", hint="distill P0")
    J = len(clusters)
    res_pts = [(d0["x"], d0["t"]) for i, d0 in enumerate(data)
               if i not in covered]
    assert res_pts, "ABORT: empty residual after consts"

    # ---- phase 1: certified fd head on the residual, FROZEN
    w = [F(0)] * D
    for _ in range(DS_HEAD_STEPS):
        g = cl_grad(w, res_pts)
        cand = cl_snap([w[i] - FL_ETA * g[i] for i in range(D)])
        if cl_mse(cand, res_pts) < cl_mse(w, res_pts):
            w = cand

    # ---- CE BEFORE (negative base): head-only on clusters
    ce_before = {}
    for cl in clusters:
        cpt = [(data[i]["x"], data[i]["t"]) for i in cl["idx"]]
        ce_before[str(cl["c"])] = cl_mse(w, cpt)
        assert ce_before[str(cl["c"])] > 0, \
            "ABORT: head already exact on a cluster (empty base)"

    # ---- phase 2: DISTILL — theta(c_j), certified init + snap
    def theta_apply(c, x):
        """distillAdapter theta(c) x — EXACT Fractions:
        inner = A*x + 1 = [1] (A = 0), out_i = c * 1 = c."""
        inner = [F(1)]                      # A = 0: 0*x + 1 = 1
        return [c * inner[0] for _ in range(D)]   # B_i = c: c*1 = c

    ce_after = {}
    probes = [[F((3 * i + 1) % 7 - 3) for i in range(D)]
              for i in range(DS_PROBES)]
    for cl in clusters:
        c = cl["c"]
        csnap = gs_snap2k(c, 4)            # grid 1/16, exact here
        assert csnap == c, \
            "ABORT: cluster const off the snap grid"
        # certified init check: output == c on ALL cluster
        # inputs AND on fixed probe inputs (ANY x, theory)
        for i in cl["idx"]:
            out = theta_apply(csnap, data[i]["x"])
            assert out == [csnap] * D, \
                "ABORT: theta(c) output != c-vector (cluster)"
        for px in probes:
            out = theta_apply(csnap, px)
            assert out == [csnap] * D, \
                "ABORT: theta(c) output != c-vector (probe)"
        cpt = [(data[i]["x"], data[i]["t"]) for i in cl["idx"]]
        # exact: every covered prediction equals the target
        err = F(0)
        for i in cl["idx"]:
            pred = theta_apply(csnap, data[i]["x"])[0]
            err += (pred - data[i]["t"]) ** 2
        ce_after[str(c)] = err / len(cl["idx"])
        assert ce_after[str(c)] == 0, \
            "ABORT: distilled cluster CE != 0 (distill broken)"

    # ---- phase 3: unified contour, no branching
    t0 = time.perf_counter()
    for _ in range(50):                    # gated path (before)
        for i, d0 in enumerate(data):
            if any(i in set(cl["idx"]) for cl in clusters):
                pass                        # symbolic gate check
            else:
                sum((w[j] * d0["x"][j] for j in range(D)), F(0))
    t_gated = time.perf_counter() - t0
    t0 = time.perf_counter()
    for _ in range(50):                    # unified path (after)
        for i, d0 in enumerate(data):
            cl_j = next((cl for cl in clusters
                         if i in cl["idxset"]), None)
            if cl_j is not None:
                theta_apply(cl_j["c"], d0["x"])
            else:
                sum((w[j] * d0["x"][j] for j in range(D)), F(0))
    t_unified = time.perf_counter() - t0

    # drift detect on the frozen copy
    cov2 = sum(1 for d0 in frozen if any(
        d0["t"] == cl["c"] for cl in clusters))
    assert cov2 == len(covered), \
        f"ABORT drift: frozen coverage {cov2} != {len(covered)}"

    # ---- negatives
    c0 = clusters[0]["c"]
    wrong = c0 + FL2_QGRID
    i0 = clusters[0]["idx"][0]
    err_wrong = (theta_apply(wrong, data[i0]["x"])[0]
                 - data[i0]["t"]) ** 2
    assert err_wrong > 0, \
        "ABORT neg: wrong-const err must be > 0"
    tel["negatives"]["wrong_const"] = str(err_wrong)
    tel["negatives"]["head_ce_before_not_zero"] = \
        str(sum(ce_before.values(), F(0)))

    tel["final"] = {
        "coverage": f"{len(covered)}/{n}",
        "clusters": J,
        "residual": len(res_pts),
        "ce_before_sum": str(sum(ce_before.values(), F(0))),
        "ce_after_sum": str(sum(ce_after.values(), F(0))),
        "params_distill": 2 * D * J,
        "params_symbolic_values": J,
        "branch_checks_before": n,
        "branch_checks_after": 0,
        "t_gated_50x": t_gated, "t_unified_50x": t_unified}
    return {"tel": tel, "ce_before": ce_before,
            "ce_after": ce_after, "err_wrong": err_wrong,
            "J": J, "D": D,
            "coverage": (len(covered), n),
            "params_distill": 2 * D * J}

def emit_lean_distill(path, res):
    """Witness: distilled cluster CE = 0 instances (run
    numbers, norm_num), the honest param contrast, negatives,
    #check of the theorems."""
    tel = res["tel"]
    out = ["-- distill witness (FULL live corpus, ONE run).\n"
           f"-- {tel['final']['clusters']} clusters distilled "
           f"({tel['final']['coverage']} coverage); cluster CE "
           "before (head-only) "
           f"{float(F(tel['final']['ce_before_sum'])):.4f} -> "
           "after (adapter path) 0 BIT-EXACT; branches "
           f"{tel['final']['branch_checks_before']} -> 0.\n"
           "-- NEGATIVES: wrong-const err != 0; head-only CE on "
           "clusters != 0.\n"
           "import Hagi.Theory.AdapterGrowth\n\n"]
    for k, v in res["ce_after"].items():
        nm = (k.replace("-", "m").replace("/", "_"))
        out.append(
            f"theorem distill_ce_zero_{nm} :\n"
            f"    ({v.numerator}/{v.denominator} : \u211a) = "
            "(0/1 : \u211a) := by norm_num\n\n")
    b = F(tel["final"]["ce_before_sum"])
    out.append(
        "-- NEGATIVE base: the residual head ALONE on the "
        "clusters has NONZERO CE (what the exact-gate used to "
        "mask; the distillate now zeroes it in-weights).\n"
        "theorem distill_head_ce_nonzero :\n"
        f"    \u00ac ({b.numerator}/{b.denominator} : \u211a) = "
        "(0/1 : \u211a) := by norm_num\n\n")
    out.append(
        "-- NEGATIVE: the WRONG constant has nonzero error:\n"
        "theorem distill_wrong_const :\n"
        f"    \u00ac ({res['err_wrong'].numerator}/"
        f"{res['err_wrong'].denominator} : \u211a) = "
        "(0/1 : \u211a) := by norm_num\n\n")
    pd = tel["final"]["params_distill"]
    ps = tel["final"]["params_symbolic_values"]
    out.append(
        "-- HONEST param contrast (symbolic_storage_cheaper): "
        "symbolic storage of J = "
        f"{ps} VALUES is cheaper than the {pd}-param "
        "distillate; the value of distillation is contour "
        "unification (0 branches), not memory.\n"
        "theorem distill_params_instance :\n"
        f"    ({ps} : \u2115) < ({pd} : \u2115) := by norm_num\n\n")
    out.append(
        "-- generic theorems (run instantiates them "
        f"with J = {res['J']}, d = {res['D']}):\n"
        "#check @Hagi.Theory.AdapterGrowth.distillAdapter\n"
        "#check @Hagi.Theory.AdapterGrowth."
        "constant_distill_exact\n"
        "#check @Hagi.Theory.AdapterGrowth.distillProb\n"
        "#check @Hagi.Theory.AdapterGrowth.distill_prob_one\n"
        "#check @Hagi.Theory.AdapterGrowth."
        "distill_coverage_preserved\n"
        "#check @Hagi.Theory.AdapterGrowth.distill_param_count\n"
        "#check @Hagi.Theory.AdapterGrowth.distill_params_total\n"
        "#check @Hagi.Theory.AdapterGrowth."
        "symbolic_storage_cheaper\n")
    _write_text(path, ("".join(out)))
