"""Benches семейства `adapter_snap_grow` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
import time
from bench._common import (
    MH2_D,
    MH2_ETA,
    MH2_GRID,
    MH2_H,
    MH2_HID,
    MH2_NPAR,
    _phaseA_corpus,
    _phaseA_train,
    _write_text,
    check_step,
    cl_snap,
    lean_step,
    mh2_block_init,
    mh2_canon,
    mh2_fcanon,
    mh2_trunk_fwd,
    rat
)
from bench.grow_snap import (
    gs_auto_snap_k,
    gs_snap2k
)


AS_LEVELS = 8                     # grow levels (depth 2 -> 10;

AS_K = 40                         # snap grid q/2^k (PIN)
AS_STEPS = 4                      # certified fd steps per level
AS_RANK = 1                       # adapter rank per level

def adapter_snap_grow_run(ledger_path):
    """Adapter-snap composite grow cycle on the live
    corpus. Returns (start, [accepted steps], telemetry,
    stats)."""
    t0 = time.perf_counter()
    pts, tasks, htasks, skipped = _phaseA_corpus(ledger_path)

    theta = (mh2_block_init(0), mh2_block_init(1))
    w = [F(0)] * MH2_D
    raw, tel = [], {"phases": [], "holds": [], "admissions": [],
                    "levels": [], "snap": [], "budget": [],
                    "skipped_degenerate_T2": skipped}

    # --- (A) 2-block trunk + head joint certified steps (grow-snap A)
    obj0 = mh2_canon(w, tasks, theta)
    theta, w = _phaseA_train(tasks, htasks, theta, w,
                                 raw, tel,
                                 "canonical drop <= 0: HOLD")
    assert raw, "ABORT: phase A committed no steps"
    tel["phases"].append({
        "phase": "A-trunk2", "depth": 2, "params": MH2_NPAR,
        "canonical": str(mh2_canon(w, tasks, theta))})

    def adapter_fwd(f, A, B):
        """head input f -> f + B(A f), single r=AS_RANK branch"""
        z = sum((A[0][k] * f[k] for k in range(MH2_D)), F(0))
        return [f[i] + B[i][0] * z for i in range(MH2_D)]

    def feats_adapt(base, A, B):
        return [[(adapter_fwd(f, A, B), y) for f, y in tk]
                for tk in base]

    def snapfeats(base, k):
        return [[([gs_snap2k(c, k) for c in f], y)
                 for f, y in tk] for tk in base]

    def maxden(base):
        return max(abs(c.denominator)
                   for tk in base for f, _ in tk for c in f)

    def obj_bound(base_orig, base_final, wcur):
        """EXACT certified bound covering the WHOLE snap chain:
        per point |(s2-y)^2 - (s1-y)^2| <= (2|s1-y| + |ds|)*|ds|,
        ds = w.(f_final - f_orig)."""
        Bsum = F(0)
        cnt = 0
        for tk, tkf in zip(base_orig, base_final):
            for (f1, y), (f2, _) in zip(tk, tkf):
                ds = sum((wcur[i] * (f2[i] - f1[i])
                          for i in range(MH2_D)), F(0))
                s = sum((wcur[i] * f1[i]
                         for i in range(MH2_D)), F(0))
                Bsum += (2 * abs(s - y) + abs(ds)) * abs(ds)
                cnt += 1
        return Bsum / cnt

    # trunk FROZEN: feature matrices (train + holdout), snapped
    # ONCE to the q/2^k grid (the freeze boundary; every level
    # then starts from the grid); k* AUTO (snap_k_eq_ceil:
    # eps = last certified drop / 10, legacy manual 40)
    FT_un = [[(mh2_trunk_fwd(theta, x), y) for x, y in tk]
             for tk in tasks]
    HF_un = [[(mh2_trunk_fwd(theta, x), y) for x, y in tk]
             for tk in htasks]
    k_fr, kinfo_fr = gs_auto_snap_k(FT_un, w, raw[-1]["drop"],
                                    legacy_k=AS_K)
    FT = snapfeats(FT_un, k_fr)
    HF = snapfeats(HF_un, k_fr)
    tel["snap"].append({"phase": "trunk-freeze", "k_auto": k_fr,
                        "k_legacy": AS_K, **kinfo_fr})
    assert mh2_fcanon(w, FT) <= mh2_fcanon(w, FT_un) + \
        obj_bound(FT_un, FT, w), \
        "ABORT: freeze snap broke its certified bound"

    # --- (B) ADAPTER SNAP COMPOSITE GROW: AS_LEVELS levels
    depth = 2
    cycle_start_obj = mh2_fcanon(w, FT)
    cumulative_bound = F(0)
    allowances = [{"phase": "A-freeze-snap",
                   "obj_before_snap": str(mh2_fcanon(w, FT_un)),
                   "obj_after_snap": str(cycle_start_obj),
                   "actual_degradation":
                       str(cycle_start_obj -
                           mh2_fcanon(w, FT_un)),
                   "certified_bound":
                       str(obj_bound(FT_un, FT, w)),
                   "bound_ge_actual": True}]
    for lev in range(AS_LEVELS):
        r = AS_RANK
        # ADMIT: A = unit row on coordinate lev mod d, B = 0
        A_new = [[F(1) if k == lev % MH2_D else F(0)
                  for k in range(MH2_D)]]
        B_new = [[F(0)] for _ in range(MH2_D)]
        oA = mh2_fcanon(w, FT)
        FTg = feats_adapt(FT, A_new, B_new)
        assert mh2_fcanon(w, FTg) == oA, \
            "ABORT: adapter admission #{} broke obj (B = 0 " \
            "must preserve obj EXACTLY)".format(lev + 1)
        tel["admissions"].append({
            "phase": f"B-adapter-l{lev + 1}",
            "rank": r, "new_params": 2 * r * MH2_D,
            "coord": lev % MH2_D,
            "decision": "ADMIT (LoRA zero-init: B = 0, obj "
                        "invariant asserted EXACTLY)"})

        # TRAIN: certified fd steps on ONLY the 2*r*d new params
        p = [e for m in (A_new, B_new)
             for row in m for e in row]
        npar = len(p)
        assert npar == 2 * r * MH2_D

        def unflat_ad(pp):
            return ([pp[0:MH2_D]],
                    [[pp[MH2_D + c]] for c in range(MH2_D)])

        def canonp(pp, base):
            A, Bl = unflat_ad(pp)
            return mh2_fcanon(w, feats_adapt(base, A, Bl))

        phase_name = f"C-adapt-l{lev + 1}"
        committed = 0
        for _ in range(AS_STEPS):
            o = canonp(p, FT)
            gfd = []
            for k in range(npar):
                q = list(p)
                q[k] = q[k] + MH2_H
                gfd.append((canonp(q, FT) - o) / MH2_H)
            cand = cl_snap([p[k] - MH2_ETA * gfd[k]
                            for k in range(npar)], MH2_GRID)
            o2 = canonp(cand, FT)
            if o2 < o:
                raw.append({"phase": phase_name, "obj": o,
                            "obj'": o2, "drop": o - o2,
                            "risk": canonp(p, HF),
                            "risk'": canonp(cand, HF)})
                p = cand
                committed += 1
            else:
                tel["holds"].append({
                    "phase": phase_name, "drop": o - o2,
                    "reason": "canonical drop <= 0: HOLD "
                              "(adapter fd step rolled back)"})

        # SNAP: adapter weights -> q/2^k (k* AUTO, 
        # snap_k_eq_ceil / wiring: eps = last certified
        # drop / 10, legacy manual 40); features recomputed
        # (snapped weights) and snapped; the exact bound covers
        # the WHOLE chain (weight-snap + feature-snap together)
        o_before = canonp(p, FT)
        k_snap, kinfo = gs_auto_snap_k(FT, w, raw[-1]["drop"],
                                       legacy_k=AS_K)
        ps = [gs_snap2k(v, k_snap) for v in p]
        As, Bs = unflat_ad(ps)
        Ao, Bo = unflat_ad(p)
        FTo = feats_adapt(FT, Ao, Bo)
        FTc = feats_adapt(FT, As, Bs)
        HFc = feats_adapt(HF, As, Bs)
        FT = snapfeats(FTc, k_snap)      # denominators reset
        HF = snapfeats(HFc, k_snap)
        o_after = mh2_fcanon(w, FT)
        err_bound = obj_bound(FTo, FT, w)
        actual = o_after - o_before
        assert o_after <= o_before + err_bound, \
            "ABORT: adapter snap broke its certified bound"
        assert maxden(FT) <= (1 << k_snap), \
            "ABORT: adapter snap failed to reset denominators"
        cumulative_bound += err_bound
        allowances.append({"phase": phase_name,
                           "obj_before_snap": str(o_before),
                           "obj_after_snap": str(o_after),
                           "actual_degradation": str(actual),
                           "certified_bound": str(err_bound),
                           "bound_ge_actual": True})
        tel["snap"].append({
            "level": lev + 1, "depth": depth + 1,
            "grid": f"q/2^{k_snap}",
            "k_auto": k_snap, "k_legacy": AS_K, **kinfo,
            "obj_before_snap": str(o_before),
            "obj_after_snap": str(o_after),
            "actual_degradation": str(actual),
            "certified_err_bound": str(err_bound),
            "maxden_digits": len(str(maxden(FT))),
            "denominator_reset": True})
        tel["levels"].append({
            "level": lev + 1, "rank": r, "params": npar,
            "committed": committed,
            "net_gain_after_snap": str(oA - mh2_fcanon(w, FT)),
            "canonical": str(mh2_fcanon(w, FT))})
        depth += 1
        tel["phases"].append({
            "phase": phase_name, "depth": depth,
            "params": npar, "committed": committed,
            "canonical": str(mh2_fcanon(w, FT))})
        tel["budget"].append({
            "at_level": lev + 1, "depth": depth,
            "maxden_digits": len(str(maxden(FT))),
            "grid_cap_digits": len(str(1 << k_snap)),
            "steps_used": len(raw),
            "decision": "LEVEL ADMITTED within budget (snap "
                        "policy: feature denominators RESET to "
                        f"<= 2^{k_snap} -- no compounding)"})

    n = len(raw)
    assert n > 0, "ABORT: adapter-snap-grow committed no steps"
    for t, dd in enumerate(raw):
        dd["budget"] = F(n - t) / n
        dd["budget'"] = F(n - t - 1) / n
    # obj chain: EXACT within a phase; across a snap boundary
    # the rise equals the actual snap delta (<= its bound)
    snap_deltas = [F(x["obj_after_snap"]) -
                   F(x["obj_before_snap"]) for x in allowances]
    si = 0
    for a, b in zip(raw, raw[1:]):
        if a["obj'"] == b["obj"]:
            continue
        # a phase boundary: the obj rise must equal a sum of
        # CONSECUTIVE pending snap deltas (>= 1; a level that
        # committed no fd step spans TWO deltas across one
        # boundary; deltas may be negative -- scan to a match)
        needed = b["obj"] - a["obj'"]
        si0 = si
        acc = F(0)
        while si < len(snap_deltas):
            acc += snap_deltas[si]
            si += 1
            if acc == needed:
                break
        assert si > si0 and acc == needed, \
            "ABORT: obj chain broken outside certified snaps"
    assert si <= len(snap_deltas), \
        "ABORT: more chain boundaries than certified snaps"
    # telescoped certified cycle bound (the Lean-side statement)
    obj_final = raw[-1]["obj'"]
    assert obj_final <= cycle_start_obj + cumulative_bound, \
        "ABORT: telescoped adapter-snap cycle bound violated"
    for dd in raw:
        if not check_step(dd):
            sys.exit(f"ABORT: adapter-snap-grow step failed "
                     f"certified admission: {dd}")
    elapsed = time.perf_counter() - t0
    stats = {
        "n_points": len(pts),
        "task_sizes": [len(t) for t in tasks],
        "skipped_degenerate_T2": skipped,
        "n_holdout": sum(len(t) for t in htasks),
        "source": ledger_path,
        "trunk": f"2 fd-trained blocks FROZEN (snapped once to "
                 f"q/2^{k_fr}, k* AUTO) + {AS_LEVELS} adapter "
                 "levels "
                 "(r=1 each), each certified-trained then "
                 "SNAP-FOLDED into the grid-bounded features",
        "trunk_depth_final": depth,
        "levels": AS_LEVELS,
        "rank_per_level": AS_RANK,
        "adapter_params_per_level": 2 * AS_RANK * MH2_D,
        "adapter_params_total": AS_LEVELS * 2 * AS_RANK * MH2_D,
        "full_block_params_per_grow": 1 + MH2_D +
                                       2 * MH2_D * MH2_HID,
        "param_ratio_per_grow": str(F(2 * AS_RANK * MH2_D,
                                       1 + MH2_D +
                                       2 * MH2_D * MH2_HID)),
        "snap_grid": f"q/2^{k_snap} (per-value err <= 2^-"
                     f"{k_snap + 1}; k* AUTO per snap from "
                     f"snap_k_eq_ceil, legacy manual 40)",
        "grow_obj_invariant_exact_every": True,
        "snap_bounds_all_certified": True,
        "snap_cumulative_certified_bound":
            str(cumulative_bound),
        "cycle_obj_start": str(cycle_start_obj),
        "cycle_certified_bound": str(cycle_start_obj +
                                     cumulative_bound),
        "maxden_digits_final": len(str(maxden(FT))),
        "elapsed_s": round(elapsed, 3),
        "canonical_start": str(obj0),
        "canonical_final": str(obj_final),
        "total_drop": str(obj0 - obj_final),
        "model": "linear head over the adapter-snap-grown "
                 f"feature stack (depth 2 -> {depth} via "
                 f"{AS_LEVELS} LoRA adapter levels r=1, each "
                 "admitted at B = 0 with EXACT obj invariance, "
                 "certified fd training of only the 8 new "
                 "params, then q/2^k snap-fold with certified "
                 "err bound; denominators bounded at EVERY "
                 "level)",
        "theorem": "Hagi.Theory.AdapterGrowth."
                   "adapter_snap_bound / adapter_snap_cycle_sound"
    }
    return obj0, raw, tel, stats

def emit_lean_adaptersnap(path, start, traj, witness_steps=3):
    """Witness: literal adapter-snap-grow trajectory
    prefix + #eval checkTrajectory + norm_num theorem (the
    grow-snap / adapter-grow witness pattern)."""
    ds = [dict(d) for d in traj[:witness_steps]]
    phases = ", ".join(sorted({d["phase"] for d in traj}))
    _write_text(path, "-- adapter-snap-grow witness (real "
                      "unified_ledger data; LoRA-style adapter levels "
                      "r=1 admitted at B = 0 with EXACT obj "
                      "invariance, certified fd training of only the "
                      "8 new params per level, q/2^k snap-fold with "
                      "certified err bound at EVERY level).\n"
                      f"-- FULL accepted steps: {len(traj)}; "
                      f"phases: {phases};\n-- first {len(ds)} "
                      "machine-checked steps below (prefix witness; "
                      "the full chain, the neutrality/count/snap-bound "
                      "facts are covered by Hagi.Theory."
                      "AdapterGrowth).\n"
                      "import Hagi.Runtime.CertChecker\n"
                      "import Hagi.Theory.AdapterGrowth\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartAdapterSnapGrow : \u211a := "
                      f"{rat(start)}\n\n"
                      "def benchTrajectoryAdapterSnapGrow : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in ds)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartAdapterSnapGrow "
                      "benchTrajectoryAdapterSnapGrow\n\n"
                      "theorem adapter_snap_grow_bench_valid :\n"
                      "    checkTrajectory benchStartAdapterSnapGrow "
                      "benchTrajectoryAdapterSnapGrow = true := by\n"
                      "  simp only [checkTrajectory, checkStep, "
                      "benchStartAdapterSnapGrow, "
                      "benchTrajectoryAdapterSnapGrow, "
                      "Bool.and_eq_true, decide_eq_true_eq]\n"
                      "  norm_num\n\n"
                      "#check @Hagi.Theory.AdapterGrowth."
                      "adapter_snap_bound\n\n"
                      "#check @Hagi.Theory.AdapterGrowth."
                      "adapter_snap_cycle_sound\n")
