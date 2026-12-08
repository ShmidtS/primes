"""Benches семейства `adapter_transfer` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    CL_D,
    FIXED_LR,
    cl_snap,
    corpus_abort,
    mh_grad,
    mh_load_dataset,
    mh_mse,
    mh_pred
)
from bench.mini_hagi_loop2 import (
    fl2_snap
)
from bench.universal_loop import (
    UL_ETA
)


TR_STEPS = 30                  # equal certified budget per arm
TR_ETA = UL_ETA                # certified adapter step size
TR_MIN_PTS = 5                 # min cluster size to be a domain

# AUTO WARM/COLD TRANSFER GATE (--mode adapter-transfer-auto)
#
# Practical application of the H-metric boundary rule via a deterministic
# probe-A/B gate: before task B, run
# PROBE_STEPS (2-4) certified snap-GD steps from the warm init
# theta = w_A (COPY - rollback semantics: the source
# slot is never touched, bit-exact assert) and from the cold
# init 0; choose the arm with the STRICTLY smaller probe AUC
# (exact Fractions, no thresholds, no estimates - the
# hybridSelect pattern on two measured numbers; tie goes
# to cold). Then run the FULL certified cycle of the CHOSEN
# arm (cold reference arm kept for the T1/T2/T3 verdict).
#
# HONESTY PINS (fail-closed, inherited):
# - mh_mse is QUADRATIC in w: err(theta) - err(0) =
#   theta.H.theta - 2 theta.b with H = mean(xx^T) PSD,
#   b = mean(t x) = H t_hat - so the k=0 gate IS EXACTLY the
#   Boundary 2<theta, t_hat> > |theta|^2 in the H-metric
#   (Hagi.Theory.AutoTransferGate.gate_char: at |1-2*eta| > 0
#   the probe budget does NOT blur the boundary,
#   transfer_helps_budget). Telemetry reports the exact
#   boundary gap 2*theta.b - theta.H.theta per pair.
# - probe NEVER commits: state w_A is snapshotted and asserted
#   bit-exact after probing (rollback: state never moved).
# - corpus: the live C:/HAGI_v2 ledger has since shrunk
#   (116 -> 35 live points); the default --data is the pinned
#   Snapshot that reproduces the exact 6-domain
#   corpus (pre-registered honesty pin, telemetry field
#   "corpus": "pinned-snapshot").
# - adversarial pair (synthetic): targets
#   t = -1 * (w_A . x) on the closest pair's xs - the boundary
#   gap is (1 + 2c) * theta.H.theta > 0 (theta.H.theta >= 0,
#   H PSD), so the gate MUST choose cold (gate_adversarial_cold).
ATG_PROBE_STEPS = 2            # probe steps per arm (2-4)
ATG_ADV_C = F(1)               # adversarial scale c (t = -c*theta.x)
ATG_LEDGER = (".tmp/C566/corpus/unified_ledger.json")

def auto_lr(dts):
    """Certified auto step gamma* = 1/L on the
    quadratic mh_mse objective (exact Fractions). Python
    twin of Hagi.Theory.NegativeTransfer.nl_drop_optimal
    Guaranteed drop: nlDrop (1/L) L G = G^2/(2*L) - the guaranteed
    drop is maximal at gamma* = 1/L. L = 2*trace(Hbar),
    Hbar = mean(xx^T) PSD (lambda_max <= trace, never
    tuned). Returns (gamma, L); fail-closed on L = 0 (the
    hL : 0 < L premise)."""
    n = len(dts)
    trace_h = sum((x[i] * x[i] for x, _ in dts
                   for i in range(CL_D)), F(0)) / F(n)
    lr_l = F(2) * trace_h
    assert lr_l > 0, \
        "ABORT auto_lr: degenerate domain (L = 0)"
    return F(1) / lr_l, lr_l

def atg_quadratic_form(dts, w):
    """Exact H-metric values for the boundary telemetry:
    (w.H.w, w.b) with H = mean(xx^T), b = mean(t x) - so
    err(w) = w.H.w - 2 w.b + const and the boundary gap
    2 w.b - w.H.w decides warm (gap > 0) vs cold (gap <= 0)."""
    n = len(dts)
    hww = sum((w[i] * w[j] * sum((d[0][i] * d[0][j] for d in dts),
                                 F(0))
               for i in range(CL_D) for j in range(CL_D)),
              F(0)) / F(n)
    wb = sum((w[i] * sum((d[1] * d[0][i] for d in dts), F(0))
              for i in range(CL_D)), F(0)) / F(n)
    return hww, wb

def adapter_transfer_auto_run(ledger_path):
    """Probe-A/B auto warm/cold transfer gate on the same
    pre-registered pairs + one adversarial pair;
    full certified cycle of the CHOSEN arm; forgetA bit-exact
    assert; boundary telemetry."""
    data = [{"x": x, "t": fl2_snap(F(str(y)))}
            for (_, x, y) in mh_load_dataset(ledger_path)]
    assert len(data) > 0, "ABORT: corpus empty"
    ces = [d["t"] for d in data]
    rng = max(ces) - min(ces)
    assert rng > 0, "ABORT: degenerate corpus (single ce)"
    by_t = {}
    for d in data:
        by_t.setdefault(d["t"], []).append(d["x"])
    doms = sorted(t for t in by_t if len(by_t[t]) >= TR_MIN_PTS)
    if len(doms) < 2:
        corpus_abort(f"need >=2 domains, got {len(doms)}",
                     hint="adapter-transfer-auto")
    pts = {t: [(d["x"], d["t"]) for d in data if d["t"] == t]
           for t in doms}
    mean_x = {t: [sum((x[i] for x in by_t[t]), F(0))
                  / F(len(by_t[t])) for i in range(CL_D)]
              for t in doms}

    def dist(a, b):
        l1 = sum(abs(mean_x[a][i] - mean_x[b][i])
                 for i in range(CL_D))
        return l1 + abs(a - b) / rng

    pairs = sorted((dist(a, b), a, b)
                   for i, a in enumerate(doms)
                   for b in doms[i + 1:])
    sel = [pairs[0], pairs[len(pairs) // 2], pairs[-1]]

    def train(w0, dts, steps=TR_STEPS):
        """K certified snap-GD steps (commit only drop > 0).
        Step gamma = 1/L measured (auto_lr, the
        certified optimal step of nl_drop_optimal)
        unless --fixed-lr keeps the old constant TR_ETA.
        Per-step telemetry: measured drop vs the bound
        G^2/(2L) (G = ||grad|| at step start; the bound may
        be loose - shown, honest)."""
        gamma, lr_l = ((TR_ETA, None) if FIXED_LR
                       else auto_lr(dts))
        w = list(w0)
        o0 = mh_mse(w, dts)
        traj = [{"step": 0, "obj": o0}]
        for st in range(1, steps + 1):
            prev = o0
            g = mh_grad(w, dts)
            cand = cl_snap([w[i] - gamma * g[i]
                            for i in range(CL_D)])
            o1 = mh_mse(cand, dts)
            if o1 < o0:
                w, o0 = cand, o1
            entry = {"step": st, "obj": o0,
                     "drop": str(prev - o0)}
            if lr_l is not None:
                g2 = sum((c * c for c in g), F(0))
                entry["gamma"] = str(gamma)
                entry["drop_bound_G2_over_2L"] = \
                    str(g2 / (F(2) * lr_l))
            traj.append(entry)
        return w, o0, traj

    def lr_tel(dts):
        """Telemetry: gamma_auto = 1/L (nl_drop_optimal)
        vs the old constant TR_ETA = 1/10 on this domain."""
        if FIXED_LR:
            return {"mode": "fixed-lr (--fixed-lr)",
                    "gamma_used": str(TR_ETA)}
        gamma_d, lr_l = auto_lr(dts)
        return {"mode": "auto 1/L (nl_drop_optimal)",
                "gamma_used": str(gamma_d),
                "gamma_old_constant": str(TR_ETA),
                "L_2traceH": str(lr_l)}


    def probe(w0, dts):
        """ATG_PROBE_STEPS rollback probe steps on a COPY of w0
        (no commit, the source state never moves)."""
        _, _, traj = train(list(w0), dts, ATG_PROBE_STEPS)
        return sum((d["obj"] for d in traj), F(0))

    tel = {"mode": "adapter-transfer-auto",
           "corpus": ("pinned-snapshot" if ledger_path == ATG_LEDGER
                      else ledger_path),
           "n_points": len(data), "n_domains": len(doms),
           "probe_steps": ATG_PROBE_STEPS,
           "gate_rule": ("warm iff probe_auc_warm < "
                         "probe_auc_cold (exact Fractions, "
                         "tie->cold; H-metric boundary at k=0)"),
           "steps_budget": TR_STEPS, "pairs": []}

    for d0, A, B in sel:
        ptsA, ptsB = pts[A], pts[B]
        # source adapter A trained ONCE per pair, frozen
        wA = train([F(0)] * CL_D, ptsA, TR_STEPS)[0]
        snapA = list(wA)
        # --- PROBE A/B (rollback): no commit, no mutation
        auc_pw = probe(wA, ptsB)
        auc_pc = probe([F(0)] * CL_D, ptsB)
        gate = "warm" if auc_pw < auc_pc else "cold"
        hww, wb = atg_quadratic_form(ptsB, wA)
        gap0 = 2 * wb - hww # k=0 boundary 
        assert wA == snapA, \
            "ABORT probe rollback: source adapter A mutated " \
            "during probe (rollback broken)"
        # --- FULL certified cycle: chosen arm + cold reference
        _, fc, cc, tc = (lambda r: (r[0], r[1], len(r[2]), r[2]))(
            train([F(0)] * CL_D, ptsB))
        cold_auc = sum((d["obj"] for d in tc), F(0))
        chosen_init = list(wA) if gate == "warm" else [F(0)] * CL_D
        wS, fS, tS = train(chosen_init, ptsB)
        chosen_auc = sum((d["obj"] for d in tS), F(0))
        assert wA == snapA, \
            "ABORT forgetA: source adapter A mutated during " \
            "domain-B training (isolation broken)"
        verdict = "T1-positive" if chosen_auc < cold_auc else \
            "T2-negative" if chosen_auc > cold_auc else "T3-none"
        tel["pairs"].append({
            "A": str(A), "B": str(B), "dist": str(d0),
            "kind": "real",
            "lr": lr_tel(ptsB),
            "probe": {"auc_warm": str(auc_pw),
                      "auc_cold": str(auc_pc),
                      "gate": gate},
            "boundary_k0": {"gap_2tb_minus_tHt": str(gap0),
                            "warm_side": gap0 > 0},
            "chosen": {"arm": gate, "final_ce": str(fS),
                       "auc": str(chosen_auc),
                       "steps_drop_vs_bound": [
                           {"step": d["step"],
                            "obj": str(d["obj"]),
                            "drop": d.get("drop"),
                            "bound_G2_over_2L":
                                d.get(
                                    "drop_bound_G2_over_2L")}
                           for d in tS]},
            "cold_ref": {"final_ce": str(fc),
                         "auc": str(cold_auc)},
            "verdict": verdict})

    # --- adversarial pair (synthetic: t = -c*theta.x)
    d0, A, B = sel[0]
    wA = train([F(0)] * CL_D, pts[A], TR_STEPS)[0]
    pts_adv = [(x, -ATG_ADV_C * mh_pred(wA, x))
               for (x, _) in pts[B]]
    snapA = list(wA)
    auc_pw = probe(wA, pts_adv)
    auc_pc = probe([F(0)] * CL_D, pts_adv)
    gate = "warm" if auc_pw < auc_pc else "cold"
    hww, wb = atg_quadratic_form(pts_adv, wA)
    gap0 = 2 * wb - hww
    assert wA == snapA, "ABORT probe rollback (adversarial)"
    _, fc, _, tc = (lambda r: (r[0], r[1], None, r[2]))(
        train([F(0)] * CL_D, pts_adv))
    cold_auc = sum((d["obj"] for d in tc), F(0))
    chosen_init = list(wA) if gate == "warm" else [F(0)] * CL_D
    wS, fS, tS = train(chosen_init, pts_adv)
    chosen_auc = sum((d["obj"] for d in tS), F(0))
    tel["pairs"].append({
        "A": str(A), "B": "adversarial(-theta.x)",
        "dist": str(d0), "kind": "adversarial",
        "lr": lr_tel(pts_adv),
        "probe": {"auc_warm": str(auc_pw),
                  "auc_cold": str(auc_pc), "gate": gate},
        "boundary_k0": {"gap_2tb_minus_tHt": str(gap0),
                        "warm_side": gap0 > 0},
        "chosen": {"arm": gate, "final_ce": str(fS),
                   "auc": str(chosen_auc),
                   "steps_drop_vs_bound": [
                           {"step": d["step"],
                            "obj": str(d["obj"]),
                            "drop": d.get("drop"),
                            "bound_G2_over_2L":
                                d.get(
                                    "drop_bound_G2_over_2L")}
                           for d in tS]},
        "cold_ref": {"final_ce": str(fc), "auc": str(cold_auc)},
        "verdict": ("gate-cold (expected, synthetic)"
                    if gate == "cold" else
                    "UNEXPECTED warm (H degenerate?)")})

    v = [p["verdict"] for p in tel["pairs"][:3]]
    tel["final"] = {
        "real_pairs": 3, "verdicts": v,
        "t1_pairs": v.count("T1-positive"),
        "gates": [p["probe"]["gate"] for p in tel["pairs"]],
        "adversarial_gate": tel["pairs"][-1]["probe"]["gate"],
        "forgetA": 0,
        "probe_rollback_exact": True}
    return {"tel": tel}

def nl_budget(gamma, L, G):
    """The certified per-step budget, the VERBATIM Lean
    formula Hagi.Theory.NegativeTransfer.nlBudget:
    nlBudget gamma L G = gamma*G^2 + L*gamma^2*G^2/2
    (exact Fractions)."""
    return gamma * G ** 2 + L * gamma ** 2 * G ** 2 / F(2)

def certified_transfer_gate(start_gap, n, gamma, L, G):
    """Certified warm/cold transfer decision on the
    MEASURED start gap.

    Lean grounding (Hagi.Theory.NegativeTransfer):
    - smooth_obj_transfer_bound: for an L-smooth objective with
      gradient bound G along the trajectory, after n GD steps
      f(z) - n*nlBudget <= f(nlRun n z) <= f(z);
    - sufficient_negative_transfer: f(thetaA) - f(0) >
      n*nlBudget => warm is STRICTLY worse than cold after the
      equal n-step budget (certified negative transfer).

    Decision: warm is allowed iff start_gap <= n*nlBudget;
    otherwise certified-cold (the warm arm is CERTIFIED to end
    worse). Conservative in the smooth world (NOT iff):
    start_gap <= threshold permits warm without promising
    benefit; the exact quadratic iff is the boundary.
    """
    budget = nl_budget(gamma, L, G)
    threshold = F(n) * budget
    certified_neg = start_gap > threshold
    return {
        "decision": "cold-certified" if certified_neg else "warm",
        "threshold": threshold,
        "budget": budget,
        "certified_negative_transfer": certified_neg,
        "rule": ("warm iff start_gap <= n*nlBudget "
                 "(sufficient_negative_transfer; "
                 "nlBudget gamma L G = gamma*G^2 "
                 "+ L*gamma^2*G^2/2)"),
    }

def transfer_gate_certified_run(ledger_path):
    """Certified start-gap transfer gate on the 
    pre-registered pairs + adversarial pair; exact measured
    start_gap vs the Lean-budget threshold; two-level
    (quad-iff + smooth-sufficient) telemetry;
    full certified cycle of the gate-chosen arm; forgetA
    bit-exact assert."""
    data = [{"x": x, "t": fl2_snap(F(str(y)))}
            for (_, x, y) in mh_load_dataset(ledger_path)]
    assert len(data) > 0, "ABORT: corpus empty"
    ces = [d["t"] for d in data]
    rng = max(ces) - min(ces)
    assert rng > 0, "ABORT: degenerate corpus (single ce)"
    by_t = {}
    for d in data:
        by_t.setdefault(d["t"], []).append(d["x"])
    doms = sorted(t for t in by_t if len(by_t[t]) >= TR_MIN_PTS)
    if len(doms) < 2:
        corpus_abort(f"need >=2 domains, got {len(doms)}",
                     hint="transfer-gate-certified")
    pts = {t: [(d["x"], d["t"]) for d in data if d["t"] == t]
           for t in doms}
    mean_x = {t: [sum((x[i] for x in by_t[t]), F(0))
                  / F(len(by_t[t])) for i in range(CL_D)]
              for t in doms}

    def dist(a, b):
        l1 = sum(abs(mean_x[a][i] - mean_x[b][i])
                 for i in range(CL_D))
        return l1 + abs(a - b) / rng

    pairs = sorted((dist(a, b), a, b)
                   for i, a in enumerate(doms)
                   for b in doms[i + 1:])
    sel = [pairs[0], pairs[len(pairs) // 2], pairs[-1]]

    def train(w0, dts, steps=TR_STEPS):
        """K certified snap-GD steps (commit only drop > 0).
        Step gamma = 1/L measured (auto_lr, the
        certified optimal step of nl_drop_optimal)
        unless --fixed-lr keeps the old constant TR_ETA.
        Per-step telemetry: measured drop vs the bound
        G^2/(2L) (G = ||grad|| at step start; the bound may
        be loose - shown, honest)."""
        gamma, lr_l = ((TR_ETA, None) if FIXED_LR
                       else auto_lr(dts))
        w = list(w0)
        o0 = mh_mse(w, dts)
        traj = [{"step": 0, "obj": o0, "w": list(w)}]
        for st in range(1, steps + 1):
            prev = o0
            g = mh_grad(w, dts)
            cand = cl_snap([w[i] - gamma * g[i]
                            for i in range(CL_D)])
            o1 = mh_mse(cand, dts)
            if o1 < o0:
                w, o0 = cand, o1
            entry = {"step": st, "obj": o0, "w": list(w),
                     "drop": str(prev - o0)}
            if lr_l is not None:
                g2 = sum((c * c for c in g), F(0))
                entry["gamma"] = str(gamma)
                entry["drop_bound_G2_over_2L"] = \
                    str(g2 / (F(2) * lr_l))
            traj.append(entry)
        return w, o0, traj

    def grad_norm2(w, dts):
        g = mh_grad(w, dts)
        return sum((c * c for c in g), F(0))

    tel = {"mode": "transfer-gate-certified",
           "corpus": ("pinned-snapshot" if ledger_path == ATG_LEDGER
                      else ledger_path),
           "n_points": len(data), "n_domains": len(doms),
           "lr_mode": ("fixed-lr" if FIXED_LR
                        else "auto 1/L"),
           "gamma_old_constant": str(TR_ETA),
           "n": TR_STEPS,
           "gate_rule": ("warm iff start_gap = f(thetaA) - f(0) "
                         "<= n*nlBudget (certified; nlBudget "
                         "gamma L G = gamma*G^2 + L*gamma^2*G^2/2 "
                         "verbatim from Lean); quad level: "
                         "iff gap0 = 2*w.b - w.H.w"),
           "steps_budget": TR_STEPS, "pairs": []}

    for d0, A, B in sel:
        ptsA, ptsB = pts[A], pts[B]
        wA = train([F(0)] * CL_D, ptsA, TR_STEPS)[0]
        snapA = list(wA)
        # --- honest start gap: exact f(thetaA) - f(0) on B
        f_warm0 = mh_mse(wA, ptsB)
        f_cold0 = mh_mse([F(0)] * CL_D, ptsB)
        start_gap = f_warm0 - f_cold0
        # --- L: 2*trace(Hbar) (PSD lambda_max <= trace, exact)
        nB = F(len(ptsB))
        traceH = sum((sum((x[i] * x[i] for x, _ in ptsB), F(0))
                      for i in range(CL_D)), F(0)) / nB
        L_bound = F(2) * traceH
        # Gamma actually used by train on this pair's
        # domain points (auto 1/L unless --fixed-lr)
        gamma_b, _ = ((TR_ETA, None) if FIXED_LR
                      else auto_lr(ptsB))
        # --- G: measured max ||grad|| over REALIZED warm/cold
        # trajectories (honest premise hG for the realized run)
        _, _, trajW = train(list(wA), ptsB)
        _, _, trajC = train([F(0)] * CL_D, ptsB)
    # G premise: measured max ||grad||^2 over the REALIZED
    # trajectories (exact Fractions); satisfies the hG premise
    # "||grad|| <= G" for the realized run. Since nlBudget uses
    # G only via G^2, the budget is evaluated with the EXACT
    # squared value (no irrational sqrt on rationals).
        G2 = max(max(grad_norm2(d["w"], ptsB)
                     for d in trajW),
                 max(grad_norm2(d["w"], ptsB)
                     for d in trajC))
        # nlBudget needs G (as a number) with G^2 exact: since the
        # only occurrences of G are G^2, evaluate the budget with
        # the EXACT squared value by substituting G^2 := G2:
        budget_step = (gamma_b * G2
                       + L_bound * gamma_b ** 2 * G2 / F(2))
        threshold = F(TR_STEPS) * budget_step
        certified_neg = start_gap > threshold
        gate = "cold-certified" if certified_neg else "warm"
        assert wA == snapA, \
            "ABORT gate rollback: source adapter A mutated "
        # --- quad level (H-metric iff) telemetry
        hww, wb = atg_quadratic_form(ptsB, wA)
        gap0 = 2 * wb - hww
        quad_gate = "warm" if gap0 > 0 else "cold"
        # --- premise check: gamma <= 2/L
        prem_ok = gamma_b <= F(2) / L_bound
        # --- full certified cycle of the gate-chosen arm
        chosen_init = (list(wA) if gate == "warm"
                       else [F(0)] * CL_D)
        wS, fS, tS = train(chosen_init, ptsB)
        chosen_auc = sum((d["obj"] for d in tS), F(0))
        _, fc, tc = train([F(0)] * CL_D, ptsB)
        cold_auc = sum((d["obj"] for d in tc), F(0))
        assert wA == snapA, \
            "ABORT forgetA: source adapter A mutated during " \
            "domain-B training (isolation broken)"
        verdict = "T1-positive" if chosen_auc < cold_auc else \
            "T2-negative" if chosen_auc > cold_auc else "T3-none"
        tel["pairs"].append({
            "A": str(A), "B": str(B), "dist": str(d0),
            "kind": "real",
            "start_gap": {"f_warm0": str(f_warm0),
                          "f_cold0": str(f_cold0),
                          "gap": str(start_gap)},
            "smooth_premises": {
                "L_bound_2traceH": str(L_bound),
                "G2_max_grad_norm2": str(G2),
                "gamma_le_2_over_L": prem_ok,
                "n": TR_STEPS, "gamma": str(gamma_b)},
            "lr": {"mode": ("fixed-lr" if FIXED_LR
                              else "auto 1/L ("
                                   "nl_drop_optimal)"),
                   "gamma_used": str(gamma_b),
                   "gamma_old_constant": str(TR_ETA)},
            "certified_gate": {
                "budget_step": str(budget_step),
                "threshold_n_budget": str(threshold),
                "gate": gate,
                "certified_negative_transfer": certified_neg},
            "quad_gate_c572": {"gap_2tb_minus_tHt": str(gap0),
                               "gate": quad_gate},
            "chosen": {"arm": gate, "final_ce": str(fS),
                       "auc": str(chosen_auc),
                       "steps_drop_vs_bound": [
                           {"step": d["step"],
                            "drop": d.get("drop"),
                            "bound_G2_over_2L":
                                d.get(
                                    "drop_bound_G2_over_2L")}
                           for d in tS]},
            "cold_ref": {"final_ce": str(fc), "auc": str(cold_auc)},
            "verdict": verdict})

    # --- adversarial pair (synthetic: t = -c*theta.x)
    d0, A, B = sel[0]
    wA = train([F(0)] * CL_D, pts[A], TR_STEPS)[0]
    pts_adv = [(x, -ATG_ADV_C * mh_pred(wA, x))
               for (x, _) in pts[B]]
    snapA = list(wA)
    f_warm0 = mh_mse(wA, pts_adv)
    f_cold0 = mh_mse([F(0)] * CL_D, pts_adv)
    start_gap = f_warm0 - f_cold0
    nB = F(len(pts_adv))
    traceH = sum((sum((x[i] * x[i] for x, _ in pts_adv), F(0))
                  for i in range(CL_D)), F(0)) / nB
    L_bound = F(2) * traceH
    gamma_adv, _ = ((TR_ETA, None) if FIXED_LR
                  else auto_lr(pts_adv))
    _, _, trajW = train(list(wA), pts_adv)
    _, _, trajC = train([F(0)] * CL_D, pts_adv)
    G2 = max(max(grad_norm2(d["w"], pts_adv) for d in trajW),
             max(grad_norm2(d["w"], pts_adv) for d in trajC))
    budget_step = (gamma_adv * G2
                   + L_bound * gamma_adv ** 2 * G2 / F(2))
    threshold = F(TR_STEPS) * budget_step
    certified_neg = start_gap > threshold
    gate = "cold-certified" if certified_neg else "warm"
    assert wA == snapA, "ABORT gate rollback (adversarial)"
    hww, wb = atg_quadratic_form(pts_adv, wA)
    gap0 = 2 * wb - hww
    quad_gate = "warm" if gap0 > 0 else "cold"
    prem_ok = gamma_adv <= F(2) / L_bound
    chosen_init = (list(wA) if gate == "warm" else [F(0)] * CL_D)
    wS, fS, tS = train(chosen_init, pts_adv)
    chosen_auc = sum((d["obj"] for d in tS), F(0))
    _, fc, tc = train([F(0)] * CL_D, pts_adv)
    cold_auc = sum((d["obj"] for d in tc), F(0))
    tel["pairs"].append({
        "A": str(A), "B": "adversarial(-theta.x)",
        "dist": str(d0), "kind": "adversarial",
        "start_gap": {"f_warm0": str(f_warm0),
                      "f_cold0": str(f_cold0),
                      "gap": str(start_gap)},
        "smooth_premises": {
            "L_bound_2traceH": str(L_bound),
            "G2_max_grad_norm2": str(G2),
            "gamma_le_2_over_L": prem_ok,
            "n": TR_STEPS, "gamma": str(gamma_adv)},
        "lr": {"mode": ("fixed-lr" if FIXED_LR
                          else "auto 1/L ("
                               "nl_drop_optimal)"),
               "gamma_used": str(gamma_adv),
               "gamma_old_constant": str(TR_ETA)},
        "certified_gate": {
            "budget_step": str(budget_step),
            "threshold_n_budget": str(threshold),
            "gate": gate,
            "certified_negative_transfer": certified_neg},
        "quad_gate_c572": {"gap_2tb_minus_tHt": str(gap0),
                           "gate": quad_gate},
        "chosen": {"arm": gate, "final_ce": str(fS),
                   "auc": str(chosen_auc)},
        "cold_ref": {"final_ce": str(fc), "auc": str(cold_auc)},
        "verdict": ("gate-cold (expected, synthetic)"
                    if gate != "warm" else
                    "UNEXPECTED warm (H degenerate?)")})

    v = [p["verdict"] for p in tel["pairs"][:3]]
    tel["final"] = {
        "real_pairs": 3, "verdicts": v,
        "certified_gates": [p["certified_gate"]["gate"]
                            for p in tel["pairs"]],
        "quad_gates": [p["quad_gate_c572"]["gate"]
                       for p in tel["pairs"]],
        "adversarial_gate": tel["pairs"][-1][
            "certified_gate"]["gate"],
        "forgetA": 0,
        "rollback_exact": True}
    return {"tel": tel}

def adapter_transfer_run(ledger_path):
    """Warm-start (copy of a trained domain-A adapter)
    vs cold (zero) init for domain-B training, on the live
    corpus const clusters; equal certified budgets, forgetA
    bit-exact assert, pre-registered pair closeness."""
    data = [{"x": x, "t": fl2_snap(F(str(y)))}
            for (_, x, y) in mh_load_dataset(ledger_path)]
    assert len(data) > 0, "ABORT: live corpus empty"
    ces = [d["t"] for d in data]
    rng = max(ces) - min(ces)
    assert rng > 0, "ABORT: degenerate corpus (single ce)"

    # domains = const clusters (>= TR_MIN_PTS points)
    by_t = {}
    for d in data:
        by_t.setdefault(d["t"], []).append(d["x"])
    doms = sorted(t for t in by_t if len(by_t[t]) >= TR_MIN_PTS)
    if len(doms) < 2:
        corpus_abort(f"need >=2 domains, got {len(doms)}",
                     hint="adapter-transfer")
    pts = {t: [(d["x"], d["t"]) for d in data if d["t"] == t]
           for t in doms}
    mean_x = {t: [sum((x[i] for x in by_t[t]), F(0))
                  / F(len(by_t[t])) for i in range(CL_D)]
              for t in doms}

    def dist(a, b):
        l1 = sum(abs(mean_x[a][i] - mean_x[b][i])
                 for i in range(CL_D))
        return l1 + abs(a - b) / rng

    pairs = sorted((dist(a, b), a, b)
                   for i, a in enumerate(doms)
                   for b in doms[i + 1:])
    sel = [pairs[0], pairs[len(pairs) // 2], pairs[-1]]

    def train(w0, dts):
        """K certified snap-GD steps (commit only drop > 0)."""
        w = list(w0)
        o0 = mh_mse(w, dts)
        traj = [{"step": 0, "obj": o0}]
        commits, holds = 0, 0
        for st in range(1, TR_STEPS + 1):
            g = mh_grad(w, dts)
            cand = cl_snap([w[i] - TR_ETA * g[i]
                            for i in range(CL_D)])
            o1 = mh_mse(cand, dts)
            if o1 < o0:
                w, o0 = cand, o1
                commits += 1
            else:
                holds += 1
            traj.append({"step": st, "obj": o0})
        return w, o0, commits, holds, traj

    tel = {"mode": "adapter-transfer",
           "n_points": len(data), "n_domains": len(doms),
           "domains": [{"ce": str(t), "n": len(by_t[t])}
                       for t in doms],
           "metric": "L1(mean_x) + |ce_A-ce_B|/range",
           "steps_budget": TR_STEPS, "pairs": [],
           "forgetA_pair": None}

    for d0, A, B in sel:
        ptsA, ptsB = pts[A], pts[B]
        # source adapter A (trained ONCE per pair, frozen)
        wA, _, cA, hA, tA = train([F(0)] * CL_D, ptsA)
        snapA = list(wA)
        # arm cold: neutral zero init 
        _, fc, cc, hc, tc = train([F(0)] * CL_D, ptsB)
        # arm warm: init = COPY of trained A
        wW, fw, cw, hw, tw = train(list(wA), ptsB)
        # forgetA = 0 (REAL assert): the frozen original A is
        # bit-exact unchanged after B's warm training
        assert wA == snapA, \
            "ABORT forgetA: source adapter A mutated during " \
            "domain-B training (isolation broken)"
        auc_c = sum((d["obj"] for d in tc), F(0))
        auc_w = sum((d["obj"] for d in tw), F(0))
        verdict = "T1-positive" if auc_w < auc_c else \
            "T2-negative" if auc_w > auc_c else "T3-none"
        # poisoned negative: A trained on NEGATED targets -> init B
        wP, _, _, _, _ = train([F(0)] * CL_D,
                               [(x, -A) for (x, _) in ptsA])
        _, fp, cp, hp, tp = train(list(wP), ptsB)
        tel["pairs"].append({
            "A": str(A), "B": str(B), "dist": str(d0),
            "dist_f": float(d0),
            "cold": {"final_ce": str(fc), "commits": cc,
                     "holds": hc, "auc": str(auc_c),
                     "traj": [str(d["obj"]) for d in tc]},
            "warm": {"final_ce": str(fw), "commits": cw,
                     "holds": hw, "auc": str(auc_w),
                     "init_ce": str(tw[0]["obj"]),
                     "traj": [str(d["obj"]) for d in tw]},
            "poisoned": {"final_ce": str(fp), "commits": cp,
                         "holds": hp,
                         "auc": str(sum((d["obj"] for d in tp),
                                        F(0))),
                         "traj": [str(d["obj"]) for d in tp]},
            "source_A": {"final_ce": str(mh_mse(wA, ptsA)),
                         "commits": cA, "holds": hA,
                         "w": [str(v) for v in wA]},
            "verdict": verdict})
        if tel["forgetA_pair"] is None:
            tel["forgetA_pair"] = ([str(v) for v in snapA],
                                   [str(v) for v in wA])

    v = [p["verdict"] for p in tel["pairs"]]
    tel["final"] = {
        "pairs": len(sel), "verdicts": v,
        "t1_pairs": v.count("T1-positive"),
        "t2_pairs": v.count("T2-negative"),
        "t3_pairs": v.count("T3-none"),
        "forgetA": 0}
    return {"tel": tel}
