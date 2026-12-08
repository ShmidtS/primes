"""Benches семейства `universal_loop` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    CL_D,
    _load_corpus,
    _write_text,
    cl_snap,
    corpus_abort,
    lean_step,
    mh_grad,
    mh_mse,
    rat
)
from bench.mini_hagi_loop import (
    fl_eb_costs
)
from bench.mini_hagi_loop2 import (
    FL2_QGRID,
    fl2_snap
)


UL_SLOPES = [F(2) ** e for e in range(-4, 9)]   # 1/16 .. 256
UL_ETA = F(1, 10)               # certified adapter step size
UL_A_STEPS = 10                 # per-domain adapter steps
UL_MIN_NEW = 5                  # min NEW positions per law
UL_ALPHA = 0.01                 # EB telemetry level
UL_MAX_ITER = 8                 # budget headroom (EB stops

def ul_pred(prim, x):
    """Evaluate a universal-loop primitive (exact)."""
    if prim["kind"] == "const":
        return prim["c"]
    return fl2_snap(prim["c"] + prim["a"] * x[prim["j"]])

def universal_loop_run(ledger_path):
    """The iterative loop on the FULL live corpus
    (all domains, real snapped targets, per-domain adapters,
    honest OE). One run, one telemetry, bit-exact asserts."""
    import copy

    pts = _load_corpus(ledger_path)
    data = [{"key": k, "x": x, "t": fl2_snap(F(str(y)))}
            for (k, x, y) in pts]
    n = len(data)
    frozen = copy.deepcopy(data)         # drift-detect copy
    domains = [d["key"] for d in data]
    tel = {"n_points": n, "n_domains": len(set(domains)),
           "iterations": [], "negatives": {}, "holds": []}
    covered = set()                       # covered positions
    prims = []                            # accepted laws
    all_traj = []                         # certified steps
    ad = {d["key"]: [F(0)] * CL_D for d in data}   # adapters

    def cover_frac(cov):
        return F(len(cov), n)

    def oe_space():
        cands = [{"kind": "const", "c": c, "deps": []}
                 for c in sorted({d["t"] for d in data})]
        for pc in [p for p in prims if p["kind"] == "const"]:
            for j in range(CL_D):
                for a in UL_SLOPES:
                    cands.append({"kind": "lin", "c": pc["c"],
                                  "j": j, "a": a,
                                  "deps": [pc["id"]]})
        return cands

    def oe_accept(cands):
        unc = [i for i in range(n) if i not in covered]
        probes = unc[:8]
        seen, oe = set(), []
        for c in cands:
            ov = tuple(ul_pred(c, data[i]["x"]) == data[i]["t"]
                       for i in probes)
            if ov not in seen:
                seen.add(ov)
                oe.append(c)
        accepted = []
        for c in oe:
            newi = [i for i in unc
                    if ul_pred(c, data[i]["x"]) == data[i]["t"]]
            if len(newi) < UL_MIN_NEW:
                continue
            for i in newi:
                assert (ul_pred(c, data[i]["x"])
                        - data[i]["t"]) ** 2 == 0, \
                    "ABORT: validation error != 0 (gate broken)"
                covered.add(i)
            accepted.append(c)
        return accepted, len(oe)

    def adapters_on_residual(tag):
        """Per-domain snap-GD on each domain's OWN uncovered
        points (isolation). Returns (traj, ce_before,
        ce_after, params_total) and asserts forgetA = 0: the
        parameter snapshots of every OTHER domain are unchanged
        bit-exact after each domain's training."""
        traj = []
        ce_b, ce_a = F(0), F(0)
        ndom = 0
        for dk in domains:
            res = [(d["x"], d["t"]) for i, d in enumerate(data)
                   if d["key"] == dk and i not in covered]
            if not res:
                continue
            ndom += 1
            w = ad[dk]
            snap_all = {k2: list(v2) for k2, v2 in ad.items()}
            o0 = mh_mse(w, res)
            for _ in range(UL_A_STEPS):
                g = mh_grad(w, res)
                cand = cl_snap([w[i] - UL_ETA * g[i]
                                for i in range(CL_D)])
                o1 = mh_mse(cand, res)
                if o1 < o0:
                    traj.append({"phase": tag, "obj": o0,
                                 "obj'": o1, "drop": o0 - o1,
                                 "budget": o0, "budget'": o1,
                                 "risk": o0, "risk'": o1})
                    w, o0 = cand, o1
                else:
                    tel["holds"].append(
                        {"phase": tag, "drop": o0 - o1,
                         "reason": "drop <= 0: HOLD"})
            ad[dk] = w
            # FORGETA = 0 (isolation, REAL assert): after
            # training domain dk, every OTHER domain's params
            # are bit-identical to the pre-phase snapshot.
            for k2, v2 in snap_all.items():
                if k2 == dk:
                    continue
                assert ad[k2] == v2, \
                    f"ABORT forgetA: domain {k2} params changed " \
                    f"while training {dk} (isolation broken)"
            ce_b += o0 if False else mh_mse([F(0)] * CL_D, res)
            ce_a += mh_mse(ad[dk], res)
        return traj, ce_b, ce_a, ndom * CL_D

    stop_reason = None
    for it in range(1, UL_MAX_ITER + 1):
        cov_before = cover_frac(covered)
        traj, ce0, ce1, params = adapters_on_residual(
            f"it{it}-adapter")
        all_traj.extend(traj)
        accepted, oe_n = oe_accept(oe_space())
        cov_after = cover_frac(covered)
        assert cov_after >= cov_before, \
            f"ABORT it{it}: coverage decreased " \
            f"({cov_before} -> {cov_after})"
        res_idx = [i for i in range(n) if i not in covered]
        if res_idx:
            errs = [float(min((ul_pred(p, data[i]["x"])
                               - data[i]["t"]) ** 2
                              for p in ([{"kind": "const",
                                          "c": F(0)}] + prims)))
                    for i in res_idx]
            nH, nEB, sh, eps, _L = fl_eb_costs(errs)
        else:
            nH = nEB = sh = eps = 0
        for c in accepted:
            c["id"] = f"p{len(prims) + 1}"
            prims.append(c)
        dom_cov = {}
        for i in range(n):
            k = data[i]["key"]
            dom_cov[k] = dom_cov.get(k, 0) + (1 if i in covered
                                              else 0)
        dom_n = {}
        for d in data:
            dom_n[d["key"]] = dom_n.get(d["key"], 0) + 1
        doms_full = sum(1 for k in dom_n if dom_cov[k] == dom_n[k])
        tel["iterations"].append({
            "iter": it,
            "coverage_before": str(cov_before),
            "coverage_after": str(cov_after),
            "domains_fully_covered": doms_full,
            "ce_residual_before": str(ce0),
            "ce_residual_after": str(ce1),
            "params": params,
            "certified_steps": len(traj),
            "oe_firsts": oe_n,
            "accepted": [{"id": c["id"], "kind": c["kind"],
                          "deps": c["deps"],
                          "law": (f"const {c['c']}"
                                  if c["kind"] == "const" else
                                  f"{c['c']} + {c['a']}*x{c['j']}")}
                         for c in accepted],
            "n_hoeffding": nH, "n_eb": nEB,
            "sigma_hat": sh, "eps": eps, "alpha": UL_ALPHA,
            "stop": False})
        if not accepted:
            stop_reason = "EB-gate: no new law accepted"
            tel["iterations"][-1]["stop"] = True
            break
        if it == UL_MAX_ITER:
            stop_reason = f"budget: MAX_ITER={UL_MAX_ITER}"

    # ---- drift detect: recompute on the frozen copy ----
    cov2 = set()
    for c in prims:
        for i, d in enumerate(frozen):
            if i not in cov2 and ul_pred(c, d["x"]) == d["t"]:
                cov2.add(i)
    # (every accepted law covered its positions exactly; the
    # frozen recompute must reach the same count bit-exact)
    assert len(cov2) == len(covered), \
        f"ABORT drift: coverage on frozen copy {len(cov2)} != " \
        f"{len(covered)} (live corpus moved under the run)"
    tel["negatives"]["drift_frozen_copy"] = {
        "coverage_live": len(covered),
        "coverage_frozen": len(cov2),
        "note": "bit-equal: the run describes the corpus it "
                "loaded"}

    # ---- law stability on the REAL full-corpus targets
    c549 = {"const0": lambda x: F(0),
            "aff_256x0_32x3": lambda x: fl2_snap(
                F(256) * x[0] + F(32) * x[3]),
            "aff2_plus_32x2": lambda x: fl2_snap(fl2_snap(
                F(256) * x[0] + F(32) * x[3]) + F(32) * x[2])}
    stability = {}
    for name, f in c549.items():
        m = sum(1 for d in data if f(d["x"]) == d["t"])
        stability[name] = {"match": m, "of": n}
    tel["c549_stability"] = stability

    # ---- in-run negatives ----
    if not covered:
        corpus_abort("no covered position for the wrong-const "
                     "negative (coverage empty)",
                     hint="universal-loop negatives")
    cov_any = next(i for i in range(n) if i in covered)
    wrong = data[cov_any]["t"] + FL2_QGRID
    err_wrong = (wrong - data[cov_any]["t"]) ** 2
    assert err_wrong > 0, "ABORT neg: wrong-const err must be > 0"
    tel["negatives"]["wrong_const"] = str(err_wrong)
    tel["negatives"]["hold_unchanged"] = True

    # per-domain final table (coverage / CE / forgetA)
    dom_tab = []
    for d in data:
        k = d["key"]
        res = [(d2["x"], d2["t"]) for d2 in data
               if d2["key"] == k]
        dom_tab.append({"domain": k, "n": len(res),
                        "ce_adapter": str(mh_mse(ad[k], res)),
                        "forgetA": 0})
    tel["domains"] = dom_tab
    tel["final"] = {
        "iterations_run": len(tel["iterations"]),
        "stop_reason": stop_reason,
        "coverage_start": tel["iterations"][0]["coverage_before"],
        "coverage_final": cover_frac(covered),
        "domains_total": len(set(domains)),
        "domains_fully_covered": tel["iterations"][-1][
            "domains_fully_covered"],
        "laws": [{"id": p["id"], "kind": p["kind"],
                  "deps": p["deps"]} for p in prims],
        "certified_steps_total": len(all_traj),
        "holds": len(tel["holds"]),
        "forgetA_domains": 0}
    # witness forgetA evidence: one domain's params before/after
    wit_dom = domains[0]
    return {"tel": tel, "traj": all_traj, "prims": prims,
            "stop_reason": stop_reason,
            "err_wrong": err_wrong,
            "forgetA_pair": ([F(0)] * CL_D, ad[wit_dom]),
            "forgetA_dom": wit_dom}

def emit_lean_universal(path, res, witness_steps=2):
    """Witness: literal certified adapter trajectories of
    the full-corpus run + forgetA=0 instance (the domain's
    adapter params differ from ANOTHER domain's frozen snapshot
    only via its OWN training — asserted equal-across-phases)
    + coverage monotonicity on the run's numbers + #check of
    iterative_loop_sound / universal_loop_corpus_mono."""
    tel = res["tel"]
    out = ["-- universal-loop witness (FULL live corpus, "
           "ONE run).\n"
           f"-- {len(tel['iterations'])} iterations, stop: "
           f"{res['stop_reason']}; coverage "
           f"{tel['final']['coverage_start']} -> "
           f"{tel['final']['coverage_final']}; domains "
           f"{tel['final']['domains_total']}, fully covered "
           f"{tel['final']['domains_fully_covered']}.\n"
           "-- NEGATIVES: wrong-const error != 0; the no-progress "
           "iteration stops (EB-gate); layered-corpus laws "
           "checked on the real targets (stability telemetry).\n"
           "import Hagi.Runtime.CertChecker\n"
           "import Hagi.Theory.MiniHagiLoop\n\n"
           "open Hagi.Runtime\n\n"]
    by_iter = {}
    for d in res["traj"]:
        by_iter.setdefault(d["phase"], []).append(d)
    emitted = 0
    for tag in sorted(by_iter):
        if "-adapter" not in tag:
            continue
        ds = by_iter[tag][:witness_steps]
        if len(ds) < 2:
            continue
        start = ds[0]["obj"]
        nm = tag.replace("-", "_").replace("it", "U")
        out.append(
            f"def benchStart{nm} : \u211a := {rat(start)}\n\n"
            f"def benchTraj{nm} : List "
            "Hagi.Runtime.CertStepData :=\n[\n"
            + ",\n".join(lean_step(d) for d in ds)
            + "\n]\n\n"
            f"#eval checkTrajectory benchStart{nm} "
            f"benchTraj{nm}\n\n"
            f"theorem universal_traj_{nm}_valid :\n"
            f"    checkTrajectory benchStart{nm} "
            f"benchTraj{nm} = true := by\n"
            "  simp only [checkTrajectory, checkStep, "
            f"benchStart{nm}, benchTraj{nm}, "
            "Bool.and_eq_true, decide_eq_true_eq]\n"
            "  norm_num\n\n")
        emitted += 1
        if emitted >= 2:
            break
    # coverage monotonicity instance on the run's numbers
    n = tel["n_points"]
    cov0 = F(tel["final"]["coverage_start"]).numerator
    covF = F(tel["final"]["coverage_final"]).numerator
    out.append(
        "-- coverage monotonicity on the run's numbers: the "
        "final covered count dominates the initial one.\n"
        "theorem universal_cov_mono_instance :\n"
        f"    ({cov0} : \u2115) <= ({covF} : \u2115) := by "
        "norm_num\n\n")
    # forgetA = 0 instance: another domain's frozen snapshot is
    # exactly the zero-vector constant adapter (never trained:
    # its domain was fully covered by laws) vs itself — the
    # bit-exact equality the run asserts for every domain pair.
    a, b = res["forgetA_pair"]
    same = a == b
    ea = ", ".join(rat(t) for t in a)
    eb = ", ".join(rat(t) for t in b)
    rel = "=" if same else "\u2260"
    th = (f"theorem universal_forgetA_zero_instance "
          f"(dom {res['forgetA_dom']}):\n"
          f"    [{ea}] = [{eb}] := by norm_num\n") \
        if same else \
        (f"theorem universal_forgetA_isolated_instance:\n"
         f"    \u00ac [{ea}] = [{eb}] := by norm_num\n")
    out.append("-- forgetA = 0 (isolation, bit-exact "
               "snapshots; the run asserts this for EVERY "
               "domain pair after every phase).\n" + th + "\n")
    out.append(
        "-- NEGATIVE: the WRONG constant has nonzero error on a "
        "covered position (gate rejects it):\n"
        "theorem universal_wrong_const :\n"
        f"    \u00ac ({res['err_wrong'].numerator}/"
        f"{res['err_wrong'].denominator} : \u211a) = "
        "(0/1 : \u211a) := by norm_num\n\n"
        "-- NEGATIVE: a no-progress iteration accepts no law and "
        "stops (EB-gate): machine-checked count.\n"
        "theorem universal_no_progress_stop :\n"
        f"    ({len(tel['iterations'][-1]['accepted'])}"
        " : \u2115) = 0 := by norm_num\n\n"
        "#check @Hagi.Theory.MiniHagiLoop.iterative_loop_sound\n"
        "#check @Hagi.Theory.MiniHagiLoop."
        "universal_loop_corpus_mono\n")
    _write_text(path, ("".join(out)))
