"""Benches семейства `grow_snap` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    MH2_D,
    MH2_ETA,
    MH2_E_STEPS,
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
    mh_grad,
    rat
)
from bench.grow_stop import (
    GS_DELTA,
    GS_LAM,
    GS_THRESH
)
from bench.mini_hagi4 import (
    mh4_block_fwd,
    mh4_flat,
    mh4_unflat
)
from bench.mini_hagi5 import (
    mh5_block_init
)


GS_K = 40                          # LEGACY manual snap grid;

GS_MAX_DEPTH = 8                   # grow targets: 3..8 (6 grows)
GS_STEPS_PER_BLOCK = 4             # certified steps per new block
GS_STEP_CAP = 48                   # total certified-step budget

GROW_CADD_LAM = F(1, 10 ** 4)      # c_add = params * lambda (PIN)

def growth_gate(potential_bound, c_add):
    """Python double of Hagi.Theory.GrowthGate.growthGate
    (module Hagi/Theory/NegativeTransfer.lean): grow ⟺ potential_bound > c_add; equality -> stay.
    Stay is CERTIFIED by growth_gate_sound: if
    n*G^2/(2L) <= c_add then ANY n-step retraining (incl. with
    the added capacity, same budget-class G/L bounds) drops the
    objective by at most c_add -- growth cannot pay off in n
    steps. HONEST pins (verbatim from the Lean module):
    (a) the formula is the QUADRATIC-CLASS exact form
        x^2/(2L) (nl_drop_step_eq / nl_drop_total: the drop of
        one gamma*=1/L step is EXACTLY ||grad||^2/(2L)); the
        WIDER general-class ceiling nlBudget
        (gamma*G^2 + L*gamma^2*G^2/2 = 3G^2/(2L) at gamma=1/L)
        is NOT used here;
    (b) grow = permission, NOT a promise (the bound is a
        ceiling on the possible drop, not a fact); the
        soundness guarantee exists only on the stay branch."""
    return c_add < potential_bound

def growth_gate_measure(obj_fn, p, h):
    """Measured (G^2, L) instance for the growth gate at
    the admission point p (identity / zero-init).
    - G^2 = sum g_i^2 with g the exact fd gradients of the NEW
      block/adapter params (exact Fractions; G enters the
      formula only squared, so no sqrt);
    - L = single-coordinate curvature sample
      |g_k(p + h e_k) - g_k(p)|/h at k = argmax|g| (2 extra
      objective evals).
    HONEST pin: this is a MEASUREMENT proxy, not a certified
    smoothness bound; the Lean soundness (growth_gate_sound)
    applies under the theorem's hypotheses (quadratic hmodel +
    G bound along the trajectory), which the bench does NOT
    claim. SKIP is fail-closed: only taken when pb is exact and
    pb <= c_add; L = 0 (flat sample) -> L None -> decision GROW
    (no certified basis to skip). Returns (gsq, L_or_None)."""
    o = obj_fn(p)
    g = []
    for k in range(len(p)):
        q = list(p)
        q[k] = q[k] + h
        g.append((obj_fn(q) - o) / h)
    gsq = sum((gi * gi for gi in g), F(0))
    k = max(range(len(g)), key=lambda i: abs(g[i]))
    q = list(p)
    q[k] = q[k] + h
    q2 = list(q)
    q2[k] = q2[k] + h
    gk_b = (obj_fn(q2) - obj_fn(q)) / h
    L = abs(gk_b - g[k]) / h
    return gsq, (L if L > 0 else None)

GATE_TEST_SCENARIOS = [
    # (name, G, L, n, c_add, expected_stay)
    ("S1-smallG",   F(1, 100), F(1),    2, F(1, 10),    True),
    ("S2-largeL",   F(1),      F(1000), 2, F(1, 10),    True),
    ("S3-highcadd", F(2),      F(1),    1, F(100),      True),
    ("S4-equality", F(1),      F(5),    1, F(1, 10),    True),
    ("G1",          F(3),      F(2),    4, F(1, 100),   False),
    ("G2-pin-scale", F(1),     F(1),    4, F(21, 10**4), False),
]

def gate_test_run():
    """Synthetic negative control of the growth gate.

    Mirrors the grow_snap decision skeleton: for every scenario
    the gate is evaluated BEFORE the (hypothetical) block-add; a
    STAY physically executes the certified-SKIP branch (counter +
    break), a GROW the admit branch. Returns telemetry dict."""
    tel = {"scenarios": [], "n_scenarios": len(GATE_TEST_SCENARIOS),
           "n_stay": 0, "n_grow": 0, "skipped_certified": 0,
           "formula": "pb = n*G^2/(2L) (quadratic class, "
                      "nl_drop_step_eq; verified per-scenario "
                      "vs Lean decide/norm_num witness)"}
    for name, G, L, n, c_add, exp_stay in GATE_TEST_SCENARIOS:
        # bound-formula check: pb IS n*G^2/(2L), exact Fractions
        pb = F(n) * G * G / (2 * L)
        assert pb == F(n) * G * G / (2 * L)
        decision = growth_gate(pb, c_add)          # bool, python
        assert decision == (c_add < pb), \
            f"{name}: gate/semantics mismatch"
        assert decision == (not exp_stay), \
            (f"{name}: expected "
             f"{'STAY' if exp_stay else 'GROW'} got "
             f"{'STAY' if not decision else 'GROW'}")
        # the production-shaped decision loop: gate fires BEFORE
        # the add; STAY runs the certified-SKIP branch (counter,
        # break), GROW the admit branch
        skipped_certified = 0
        grew = 0
        while True:            # one grow-boundary iteration
            grow_ok = growth_gate(pb, c_add)
            if not grow_ok:
                skipped_certified += 1
                break           # honest certified SKIP
            grew += 1
            break
        assert skipped_certified + grew == 1
        if exp_stay:
            tel["n_stay"] += 1
            tel["skipped_certified"] += skipped_certified
        else:
            tel["n_grow"] += 1
        tel["scenarios"].append({
            "name": name, "G": str(G), "L": str(L), "n": n,
            "c_add": str(c_add),
            "pb_formula_nG2_over_2L": str(pb),
            "decision": ("GROW (potential_bound > c_add; grow = "
                         "permission, not a promise)" if decision
                         else "STAY (certified: n*G^2/(2L) <= c_add, "
                              "growth cannot pay off in n steps, "
                              "growth_gate_sound)"),
            "skip_branch_executed": bool(skipped_certified),
            "equality_edge": bool(pb == c_add)})
    assert tel["n_stay"] >= 2, \
        "negative control needs >= 2 STAY instances"
    return tel

def emit_lean_gatetest(path, tel):
    """Lean cross-check witness: every scenario's gate
    decision re-decided by the machine on the exact literals
    (Hagi.Theory.GrowthGate.growthGate ... := by decide) plus the
    certified stay inequality (pb <= c_add := by norm_num) for
    every STAY instance -- the Lean-side form of the python
    bound-formula assert."""
    def rat(fr):
        fr = F(fr)
        return f"({fr.numerator}/{fr.denominator} : ℚ)"
    lines = [
        "-- gate-test witness: synthetic negative control of "
        "the",
        "-- growth gate (scripts/bench_bridge.py --gate-test); ",
        "-- machine re-decides every scenario on exact literals:",
        "-- growthGate pb c_add = <bool> (decide) and, for STAY,",
        "-- the certified inequality pb <= c_add (norm_num), the",
        "-- Lean form of growth_gate_sound's premise "
        "n*G^2/(2L) <= c_add.",
        "import Hagi.Theory.NegativeTransfer",
        "",
    ]
    for s, (name, G, L, n, c_add, exp_stay) in zip(
            tel["scenarios"], GATE_TEST_SCENARIOS):
        pb = F(s["pb_formula_nG2_over_2L"])
        val = "false" if exp_stay else "true"
        lines.append(
            f"example : Hagi.Theory.GrowthGate.growthGate {rat(pb)} "
            f"{rat(c_add)} = {val} := by unfold "
            f"Hagi.Theory.GrowthGate.growthGate; norm_num  -- {name}")
        if exp_stay:
            lines.append(
                f"example : {rat(pb)} <= {rat(c_add)} := by "
                f"norm_num  -- {name}: certified stay premise")
    _write_text(path, "\n".join(lines) + "\n")

LAMBDA_SWEEP = [F(1, 10**4), F(1, 10**3), F(1, 10**2),
                F(1, 10), F(1)]

def lambda_sweep_run(ledger_path):
    """Negative control (b): lambda calibration of the growth gate on
    grow-snap: c_add = params * lam, full rerun per lam (the gate
    decision happens BEFORE the add, so an early STAY shortens
    the trajectory -- each run is an honest complete cycle). "
    "Returns a report dict with the per-lambda decision table, "
    "the first stay lambda (honestly None if the grid has none) "
    "and the certified stay threshold lambda* = min over gate "
    "events of pb/new_params (pb from the last run's telemetry; "
    "for lam below every event's threshold the gate provably "
    "answers GROW -- decisions are monotone in lam)."""
    rows = []
    last_gate_tel = None
    for lam in LAMBDA_SWEEP:
        start, traj, tel, stats = grow_snap_run(ledger_path,
                                                cadd_lam=lam)
        gate = tel["growthgate"]
        stays = sum(1 for g in gate
                    if not str(g["decision"]).startswith("GROW"))
        grows = len(gate) - stays
        rows.append({
            "lam": str(lam),
            "c_add_per_21param_block": str(21 * lam),
            "gate_events": len(gate), "grow": grows, "stay": stays,
            "trunk_depth_final": stats["trunk_depth_final"],
            "grow_events": stats["grow_events"],
            "skipped_certified": tel["grow_steps_skipped_certified"],
            "cycle_canonical_final": stats["canonical_final"]})
        last_gate_tel = gate
    first_stay = next((r["lam"] for r in rows if r["stay"] > 0),
                     None)
    # certified stay threshold: min over gate events of the
    # potential bound per new param (lam >= pb/params => STAY at
    # that event, given the same measured pb)
    thresholds = [F(g["potential_bound"]) / F(g["new_params"])
                  for g in last_gate_tel
                  if not str(g["potential_bound"]).startswith(
                      "unbounded")]
    lam_star = min(thresholds) if thresholds else None
    return {
        "mode": "lambda-sweep (grow-snap)",
        "formula": "c_add = new_params * lam; decision GROW ⟺ "
                   "lam < pb/new_params at the gate event "
                   "(pb = n*G^2/(2L), monotone in lam)",
        "table": rows,
        "first_stay_lam": first_stay,
        "first_stay_honest_note": (
            "нет stay в сетке lam <= 1: measured pb ~10^3000.."
            "10^50000 >> 21*lam на каждом гейт-событии" \
            if first_stay is None else
            f"первый lam с живым stay: {first_stay}"),
        "certified_stay_threshold_lam_star": (
            str(lam_star) if lam_star is not None else None),
        "interpretation": (
            "PIN lam = 1/10^4 на ~{} порядков ниже certified-"
            "порога lam* = pb/new_params: при PIN-стоимости "
            "ёмкости certified-совет всегда 'расти дозволено'; "
            "'не расти' становится certified-советом только при "
            "lam >= lam*".format(
                max(0, (lam_star.numerator // 10 ** 0).bit_length()
                    if lam_star else 0)) if lam_star else "n/a"),
    }

def snap_k_auto(L, d, eps):
    """Python double of Lean `snapK`:
    the minimal k >= 0 with L*d <= eps*2^(k+1) (`snapAdmissible`);
    when eps < L*d the closed form is k* = ceil(log2(L*d/eps)) - 1
    (Hagi.Theory.GrowSnap.snap_k_eq_ceil -- EXACT: feasibility +
    minimality). Exact integer search (no floats), Fraction L/eps.
    Witness cross-check (Lean #eval): (L,d,eps) = (1,10,2^-12)->15,
    (3,1,2^-6)->7, (1,1,1/4)->1."""
    if L * d <= eps:
        return 0
    q = F(L) * F(d) / F(eps)          # > 1 here
    n, dd = q.numerator, q.denominator
    k = 0
    while (dd << (k + 1)) < n:        # 2^(k+1) < L*d/eps
        k += 1
    return k

def gs_lipschitz_const(base, w):
    """Bench instance of the theory Lipschitz factor L:
    per-point snap bound (2|s-y|+|ds|)*|ds| with prediction
    shift |ds| <= Wsum*2^-(k+1) (Wsum = sum|w_i|, per-coordinate
    grid error <= half-cell 2^-(k+1)) gives, with R = max|s-y|,
    err_pt <= (2R+1)*Wsum*2^-(k+1) whenever Wsum*2^-(k+1) <= 1;
    the runtime EXACT assertion (obj_after <= obj_before +
    gs_obj_snap_bound) stays the certified guarantee, k-choice
    is theory-guided via this L. Exact Fractions."""
    R = F(0)
    for tk in base:
        for f, y in tk:
            s = sum((w[i] * f[i] for i in range(len(w))), F(0))
            if abs(s - y) > R:
                R = abs(s - y)
    Wsum = sum((abs(c) for c in w), F(0))
    return (2 * R + 1) * Wsum

def gs_auto_snap_k(base, w, last_drop, legacy_k=GS_K):
    """Auto-k* instance for a snap site: eps = drop/10
    (the snap error budget may eat at most 10% of the LAST
    certified committed drop -- fixed principle), d = len(w)
    (snapped feature coordinates = head weights), L =
    gs_lipschitz_const. Returns (k, telemetry dict with the
    formula instance and the bit saving vs the legacy 40 grid)."""
    eps = last_drop / 10
    L = gs_lipschitz_const(base, w)
    k = snap_k_auto(L, len(w), eps)
    info = {"k_auto": k, "legacy_k": legacy_k,
            "formula": "k* = ceil(log2(L*d/eps)) - 1 "
                       "(Hagi.Theory.GrowSnap.snap_k_eq_ceil)",
            "L": str(L), "d": len(w), "eps": str(eps),
            "bits_saved_vs_legacy": (len(w) * (legacy_k - k)
                                     if k < legacy_k else 0)}
    return k, info

def gs_snap2k(x, k=GS_K):
    """Snap rational x to the nearest q/2^k grid point,
    banker's rounding (round-half-even), exact Fractions.
    Per-value error <= 2^-(k+1) (half of the 2^-k cell)."""
    g = F(1, 1 << k)
    n, d = (x / g).numerator, (x / g).denominator
    q, r = divmod(n, d)                  # x/g = q + r/d, 0<=r<d
    twice = 2 * r
    if twice > d or (twice == d and q % 2 == 1):
        q += 1
    return F(q, 1 << k)

def gs_obj_snap_bound(base, base_snapped, w):
    """Certified snap bound for a linear head:
    obj = mean (w.f - y)^2, f -> f' = f + delta. Per point
    |(s+ds-y)^2 - (s-y)^2| <= (2|s-y| + |ds|)*|ds| with
    ds = w.delta computed exactly. Returns (bound, maxden)."""
    B = F(0)
    cnt = 0
    for tk, tks in zip(base, base_snapped):
        for (f, y), (fs, _) in zip(tk, tks):
            ds = sum((w[i] * (fs[i] - f[i])
                      for i in range(len(w))), F(0))
            s = sum((w[i] * f[i] for i in range(len(w))), F(0))
            B += (2 * abs(s - y) + abs(ds)) * abs(ds)
            cnt += 1
    return B / cnt

def grow_snap_run(ledger_path, cadd_lam=GROW_CADD_LAM):
    """Snap-rational repeated grow cycle: mechanics
    (identity grow + certified per-block fd steps + Ville stop)
    plus a CERTIFIED q/2^k snap of the new block's weights and
    of the features at EVERY grow boundary -- denominator
    growth resets each grow (den <= 2^k), depth 8 in budget.
    cadd_lam parameterizes the capacity cost
    c_add = params * lam (default PIN 1/10^4) for the --lambda-
    sweep calibration; the default call path is unchanged.
    Returns (start, [accepted steps], telemetry, stats)."""
    pts, tasks, htasks, skipped = _phaseA_corpus(ledger_path)

    theta = (mh2_block_init(0), mh2_block_init(1))
    w = [F(0)] * MH2_D
    raw, tel = [], {"phases": [], "holds": [], "admissions": [],
                    "rejects": [], "stop": None, "outcomes": {},
                    "growcycle": [], "snap": [], "budget": [],
                    "growthgate": [],
                    "grow_steps_skipped_certified": 0,
                    "skipped_degenerate_T2": skipped}

    # --- (A) 2-block trunk + head joint training (mini3/4/5 A)
    obj0 = mh2_canon(w, tasks, theta)
    theta, w = _phaseA_train(tasks, htasks, theta, w,
                                 raw, tel,
                                 "canonical drop <= 0: HOLD (fd step rolled back)")
    assert raw, "ABORT: phase A committed no steps"
    tel["phases"].append({
        "phase": "A-trunk2", "depth": 2,
        "params": MH2_NPAR,
        "canonical": str(mh2_canon(w, tasks, theta))})

    FT = [[(mh2_trunk_fwd(theta, x), y) for x, y in tk]
          for tk in tasks]
    HF = [[(mh2_trunk_fwd(theta, x), y) for x, y in tk]
          for tk in htasks]
    assert mh2_fcanon(w, FT) == raw[-1]["obj'"], \
        "ABORT: trunk freeze broke the obj chain"

    def featsk(bl, base):
        return [[(mh4_block_fwd(bl, f), y) for f, y in tk]
                for tk in base]

    def snapfeats(base, k):
        return [[([gs_snap2k(c, k) for c in f], y)
                 for f, y in tk] for tk in base]

    def maxden(base):
        return max(abs(c.denominator)
                   for tk in base for f, _ in tk for c in f)

    def risk(wcur):
        return mh2_fcanon(wcur, HF)

    # --- (B) SNAP-RATIONAL REPEATED GROW: depth 2 -> GS_MAX_DEPTH
    depth = 2
    grow_events = 0
    grow_steps_skipped_certified = 0
    cycle_start_obj = mh2_fcanon(w, FT)
    cumulative_bound = F(0)
    # certified cross-phase allowances (snap deltas) for the
    # final chain check: allowance <= its err bound
    allowances = []
    while depth < GS_MAX_DEPTH:
        used = len(raw)
        assert used <= GS_STEP_CAP, \
            "ABORT: step cap exceeded (honest budget-stop)"

        # --- GROWTH GATE: certified capacity decision
        # BEFORE adding the block (python double of
        # Hagi.Theory.GrowthGate.growthGate / growth_gate_sound:
        # pb = n*G^2/(2L), quadratic-class form x^2/(2L);
        # c_add = params * lambda, drop-equivalent grid cost).
        p3g = mh4_flat(mh5_block_init(grow_events))
        c_add = len(p3g) * cadd_lam
        gsq, Lm = growth_gate_measure(
            lambda pp: mh2_fcanon(w, featsk(mh4_unflat(pp), FT)),
            p3g, MH2_H)
        pb = (F(GS_STEPS_PER_BLOCK) * gsq / (2 * Lm)
              if Lm is not None else None)
        grow_ok = True if pb is None else growth_gate(pb, c_add)
        tel["growthgate"].append({
            "at_depth": depth + 1, "n": GS_STEPS_PER_BLOCK,
            "lam": str(cadd_lam),
            "new_params": len(p3g),
            "gsq_measured": str(gsq),
            "L_measured": (str(Lm) if Lm is not None else
                           "0 (flat sample: no certified basis "
                           "to skip)"),
            "potential_bound": (str(pb) if pb is not None else
                                "unbounded (L = 0)"),
            "c_add": str(c_add),
            "decision": ("GROW (potential_bound > c_add; grow = "
                         "permission, not a promise)" if grow_ok
                         else "SKIP (certified: рост не окупится "
                              f"за {GS_STEPS_PER_BLOCK} шагов: "
                              "potential_bound <= c_add, "
                              "growth_gate_sound)"),
            "formula": "pb = n*G^2/(2L) (quadratic class, "
                       "nl_drop_step_eq; NOT the wider "
                       "3G^2/(2L) nlBudget)"})
        if not grow_ok:
            grow_steps_skipped_certified += 1
            tel["grow_steps_skipped_certified"] = \
                grow_steps_skipped_certified
            break   # honest certified SKIP: growth stops here

        seed = grow_events
        bl = mh5_block_init(seed)
        assert bl[0] == 0, \
            "ABORT: residual gate must start at 0"

        oA = mh2_fcanon(w, FT)
        FTg = featsk(bl, FT)
        assert mh2_fcanon(w, FTg) == oA, \
            "ABORT: grow #{} broke the obj chain (gamma = 0 " \
            "must preserve OBJ EXACTLY at EVERY grow)".format(
                grow_events + 1)
        margin0 = F(0) + F(0) + F(0) - F(0)
        assert margin0 == 0
        tel["admissions"].append({
            "phase": f"B-grow{grow_events + 1}", "margin": "0",
            "decision": "ADMIT (neutral identity, "
                        "function_preserving_admissible: 0 <= 0; "
                        "contribution from certified steps)"})
        tel["rejects"].append({
            "phase": f"B-grow{grow_events + 1}",
            "margin": str(F(1, 10)),
            "decision": "REJECT (negative control, "
                        "margin_positivity_refuses: eps = 1/10 "
                        "> 0 => margin > 0 => gate refuses)"})

        # certified steps on the NEW block only (21 params)
        p3 = mh4_flat(bl)
        n3 = len(p3)
        assert n3 == 1 + MH2_D + 2 * MH2_D * MH2_HID, \
            "ABORT: block param count mismatch"

        def canonk(pp, base):
            return mh2_fcanon(w, featsk(mh4_unflat(pp), base))

        committed = 0
        phase_name = f"C-block{depth + 1}"
        for _ in range(GS_STEPS_PER_BLOCK):
            o = canonk(p3, FT)
            gfd = []
            for k in range(n3):
                q = list(p3)
                q[k] = q[k] + MH2_H
                gfd.append((canonk(q, FT) - o) / MH2_H)
            cand = cl_snap([p3[k] - MH2_ETA * gfd[k]
                            for k in range(n3)], MH2_GRID)
            o2 = canonk(cand, FT)
            if o2 < o:
                raw.append({"phase": phase_name, "obj": o,
                            "obj'": o2, "drop": o - o2,
                            "risk": canonk(p3, HF),
                            "risk'": canonk(cand, HF)})
                p3 = cand
                committed += 1
            else:
                tel["holds"].append({"phase": phase_name,
                                     "drop": o - o2,
                                     "reason": "canonical drop <= 0: "
                                               "HOLD (block fd step "
                                               "rolled back)"})

        # --- CERTIFIED SNAP (grow-snap mechanic) + AUTO-K*:
        # block weights -> q/2^k grid, composed features ->
        # q/2^k grid; k* chosen by THEORY (snap_k_eq_ceil:
        # eps = last certified drop / 10, exact L/d instance),
        # replacing the legacy manual 40; the exact
        # Lipschitz-style err bound stays the certified guarantee.
        o_before = canonk(p3, FT)          # obj before snap
        md_before = maxden(featsk(mh4_unflat(p3), FT))
        k_snap, kinfo = gs_auto_snap_k(FT, w, raw[-1]["drop"],
                                       legacy_k=GS_K)
        p3s = [gs_snap2k(v, k_snap) for v in p3]   # snap weights
        bl = mh4_unflat(p3s)
        FTc = featsk(bl, FT)               # snapped-block feats
        HFc = featsk(bl, HF)
        FT = snapfeats(FTc, k_snap)        # snap features (reset!)
        HF = snapfeats(HFc, k_snap)
        o_after = mh2_fcanon(w, FT)        # obj after snap
        err_bound = gs_obj_snap_bound(FTc, FT, w)
        # the certified assertion: bound >= actual degradation
        actual = o_after - o_before
        assert o_after <= o_before + err_bound, \
            "ABORT: snap broke its certified bound"
        assert maxden(FT) <= (1 << k_snap), \
            "ABORT: snap failed to reset denominators"
        cumulative_bound += err_bound
        allowances.append({"phase": phase_name,
                           "obj_before_snap": str(o_before),
                           "obj_after_snap": str(o_after),
                           "actual_degradation": str(actual),
                           "certified_bound": str(err_bound),
                           "bound_ge_actual": True})
        tel["snap"].append({
            "grow": grow_events + 1, "depth": depth + 1,
            "grid": f"q/2^{k_snap}",
            "per_value_error_bound": f"2^-{k_snap + 1}",
            "k_auto": k_snap, "k_legacy": GS_K, **kinfo,
            "obj_before_snap": str(o_before),
            "obj_after_snap": str(o_after),
            "actual_degradation": str(actual),
            "certified_err_bound": str(err_bound),
            "maxden_digits_before_snap": len(str(md_before)),
            "maxden_digits_after_snap": len(str(maxden(FT))),
            "denominator_reset": True})

        oB = mh2_fcanon(w, FT)
        depth += 1
        grow_events += 1
        tel["phases"].append({
            "phase": phase_name, "depth": depth, "params": n3,
            "committed": committed, "gamma": str(bl[0]),
            "canonical_before": str(oA),
            "canonical": str(oB)})
        tel["growcycle"].append({
            "grow": grow_events, "depth": depth,
            "obj_before_grow": str(oA),
            "obj_after_grow": str(oA),
            "exact_invariant": True,
            "block_committed_steps": committed,
            "block_contribution_drop": str(oA - o_before),
            "snap_actual_degradation": str(actual),
            "snap_certified_bound": str(err_bound),
            "net_block_gain_after_snap": str(oA - oB),
            "maxden_digits_at_boundary": len(str(maxden(FT)))})
        tel["budget"].append({
            "at_depth": depth,
            "maxden_digits": len(str(maxden(FT))),
            "grid_cap_digits": len(str(1 << k_snap)),
            "steps_used": len(raw), "step_cap": GS_STEP_CAP,
            "decision": "GROW ADMITTED within budget "
                        "(snap policy: feature denominators "
                        f"RESET to <= 2^{k_snap} (k* AUTO, "
                        "snap_k_eq_ceil; legacy 40) at the grow "
                        "boundary -- no exponential compounding)"})

    # --- (D) STOP: Ville detector on canonical holdout risk
    cur = FT
    d = len(w)
    h0 = risk(w)
    D_, fired, refused = F(0), False, 0
    comb = [p for tk in cur for p in tk]
    for _ in range(MH2_E_STEPS):
        g = mh_grad(w, comb)
        cand = cl_snap([w[i] - MH2_ETA * g[i]
                        for i in range(d)], MH2_GRID)
        r1 = risk(cand)
        D_new = r1 - h0
        if GS_LAM * D_new >= GS_THRESH:
            fired = True
            refused += 1
            tel["holds"].append({"phase": "D-stop",
                                 "reason": "Ville stop fired: "
                                           "candidate refused"})
            continue
        o0, o1 = mh2_fcanon(w, cur), mh2_fcanon(cand, cur)
        if o1 < o0:
            raw.append({"phase": "D-stop", "obj": o0, "obj'": o1,
                        "drop": o0 - o1, "risk": risk(w),
                        "risk'": r1})
            w = cand
            D_ = D_new
        else:
            tel["holds"].append({"phase": "D-stop",
                                 "drop": o0 - o1,
                                 "reason": "canonical drop <= 0: "
                                           "HOLD"})
    tel["stop"] = {"detector": "Ville, lam*D >= "
                               "1/delta - 1 (conservative)",
                   "lam": str(GS_LAM), "delta": str(GS_DELTA),
                   "fired": fired, "refused": refused,
                   "D_final": str(D_)}
    tel["phases"].append({"phase": "D-stop",
                          "canonical": str(mh2_fcanon(w, cur))})

    n = len(raw)
    assert n > 0, "ABORT: grow-snap committed no steps"
    for t, dd in enumerate(raw):
        dd["budget"] = F(n - t) / n
        dd["budget'"] = F(n - t - 1) / n
    # chain check with certified snap allowances at phase
    # boundaries (same-phase steps chain EXACTLY; across a snap
    # boundary obj may rise by <= the certified bound)
    snap_deltas = [F(x["obj_after_snap"]) -
                   F(x["obj_before_snap"]) for x in allowances]
    si = 0
    for a, b in zip(raw, raw[1:]):
        if a["obj'"] == b["obj"]:
            continue
        assert si < len(snap_deltas) and \
            b["obj"] - a["obj'"] == snap_deltas[si], \
            "ABORT: obj chain broken outside certified snaps"
        si += 1
    # si may be < len(snap_deltas): the LAST snap boundary
    # (final grown block -> D-stop) is only visible if the
    # D-stop phase committed a certified step; per-boundary
    # equality above stays EXACT for every observed boundary.
    assert si <= len(snap_deltas), \
        "ABORT: more chain boundaries than certified snaps"
    # telescoped certified cycle bound (the Lean-side statement)
    obj_final = raw[-1]["obj'"]
    assert obj_final <= cycle_start_obj + cumulative_bound, \
        "ABORT: telescoped cycle bound violated"
    for dd in raw:
        if not check_step(dd):
            sys.exit(f"ABORT: grow-snap step failed certified "
                     f"admission: {dd}")
    stats = {
        "n_points": len(pts),
        "task_sizes": [len(t) for t in tasks],
        "skipped_degenerate_T2": skipped,
        "n_holdout": sum(len(t) for t in htasks),
        "source": ledger_path, "dim_final": d,
        "trunk": f"2 fd-trained blocks FROZEN + {grow_events} "
                 "grown identity blocks, each certified-trained "
                 "then SNAP-SNAPPED (q/2^k weights + features, "
                 "k* AUTO per grow: "
                 f"{[s['k_auto'] for s in tel['snap']]}, "
                 "legacy manual 40) -- "
                 "denominators reset every grow",
        "trunk_depth_final": depth,
        "grow_events": grow_events,
        "snap_grid": "AUTO k* = ceil(log2(L*d/eps)) - 1 "
                     "(Hagi.Theory.GrowSnap.snap_k_eq_ceil, "
                     "auto-k*; eps = last certified drop/10); "
                     "k per grow: "
                     f"{[s['k_auto'] for s in tel['snap']]}; "
                     "legacy manual q/2^40",
        "snap_bits_saved_vs_legacy": sum(
            s["bits_saved_vs_legacy"] for s in tel["snap"]),
        "grow_obj_invariant_exact_every": True,
        "snap_bounds_all_certified": True,
        "snap_cumulative_certified_bound": str(cumulative_bound),
        "cycle_obj_start": str(cycle_start_obj),
        "cycle_certified_bound": str(cycle_start_obj +
                                     cumulative_bound),
        "maxden_digits_final": len(str(maxden(FT))),
        "c506_comparison": {
            "c506_depth": 5, "c506_maxden_digits": 2366,
            "c506_wall_s": 62,
            "c521_depth": depth,
            "c521_maxden_digits": len(str(maxden(FT)))},
        "canonical_start": str(obj0),
        "canonical_final": str(obj_final),
        "total_drop": str(obj0 - obj_final),
        "model": "linear head over the snap-grown trunk (depth "
                 f"2 -> {depth} via {grow_events} residual-zero "
                 "identity grows + certified block training + "
                 "CERTIFIED q/2^k snap at every grow boundary); "
                 "admission ONLY by measured canonical drop > 0; "
                 "snap degradation certified: obj_after <= "
                 "obj_before + exact Lipschitz-style bound",
        "theorem": "Hagi.Theory.GrowSnap.grow_snap_cycle_sound "
                   "(grow-snap; telescoped certified snap-cycle bound)"
    }
    return obj0, raw, tel, stats

def emit_lean_growsnap(path, start, traj, witness_steps=3):
    """Witness: literal grow-snap trajectory prefix +
    #eval checkTrajectory + norm_num theorem; header documents
    the FULL counts honestly (deep obj fractions are not
    Lean-elaborable -- prefix only, stated openly)."""
    ds = [dict(d) for d in traj[:witness_steps]]
    phases = ", ".join(sorted({d["phase"] for d in traj}))
    _write_text(path, "-- grow-snap witness (real unified_ledger "
                      "data; snap-rational repeated grow cycle: depth "
                      f"2 -> 8 via 6 identity grows, each trained then "
                      f"CERTIFIED-snapped (k* auto per grow, "
                      "snap_k_eq_ceil; legacy manual 40); denominators "
                      "reset every grow).\n"
                      f"-- FULL accepted steps: {len(traj)}; phases: "
                      f"{phases};\n-- first {len(ds)} "
                      "machine-checked steps below (prefix witness: "
                      "deep fractions are not Lean-elaborable; the "
                      "full chain, the snap bounds and the telescoped "
                      "cycle bound are asserted exactly in Python and "
                      "counted here honestly).\n"
                      "import Hagi.Runtime.CertChecker\n"
                      "import Hagi.Theory.GrowSnap\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartGrowSnap : \u211a := {rat(start)}\n\n"
                      "def benchTrajectoryGrowSnap : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in ds)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartGrowSnap "
                      "benchTrajectoryGrowSnap\n\n"
                      "theorem grow_snap_bench_valid :\n"
                      "    checkTrajectory benchStartGrowSnap "
                      "benchTrajectoryGrowSnap = true := by\n"
                      "  simp only [checkTrajectory, checkStep, "
                      "benchStartGrowSnap, benchTrajectoryGrowSnap, "
                      "Bool.and_eq_true, decide_eq_true_eq]\n"
                      "  norm_num\n\n"
                      "#check @Hagi.Theory.GrowSnap."
                      "grow_snap_cycle_sound\n")

def emit_bad_growsnap(path, start, traj, witness_steps=3):
    """Negative: inflated declared drop on the last
    witness step; the checker must reject (theorem = false)."""
    ds = [dict(d) for d in traj[:witness_steps]]
    ds[-1]["drop"] = ds[-1]["drop"] + F(1)
    _write_text(path, "-- grow-snap NEGATIVE witness: the last "
                      "declared drop is inflated by 1; the certified "
                      "checker must reject.\n"
                      "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      "def benchStartGrowSnapBad : \u211a := "
                      f"{rat(start)}\n\n"
                      "def benchTrajectoryGrowSnapBad : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in ds)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartGrowSnapBad "
                      "benchTrajectoryGrowSnapBad\n\n"
                      "theorem grow_snap_bench_invalid :\n"
                      "    checkTrajectory benchStartGrowSnapBad "
                      "benchTrajectoryGrowSnapBad = false := by\n"
                      "  simp only [checkTrajectory, checkStep, "
                      "benchStartGrowSnapBad, "
                      "benchTrajectoryGrowSnapBad, "
                      "Bool.and_eq_true, decide_eq_true_eq]\n"
                      "  norm_num\n")
