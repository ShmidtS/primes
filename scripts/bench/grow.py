"""Benches семейства `grow` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    XS,
    YS,
    _write_text,
    check_step,
    lean_step,
    rat
)


GROW_LAMM = F(1, 4)     # cost exchange weight (explicit parameter)
GROW_LAMR = F(1, 4)     # risk exchange weight (explicit parameter)
GROW_EPS = F(1, 100)    # admission safety slack
XHO_GROW, YHO_GROW = F(4), F(9)   # holdout point (not in train)

def grow_loss(w, feats):
    """MSE of the linear model on the feature columns `feats`
    (each column: 3 train values + 1 holdout value in position 3)."""
    n = F(len(XS))
    return sum(((sum((wi * f[i] for wi, f in zip(w, feats)), F(0))
                 - YS[i]) ** 2 for i in range(len(XS))), F(0)) / n

def grow_grad(w, feats):
    """Exact rational gradient of grow_loss (train part)."""
    n = F(len(XS))
    g = [F(0)] * len(w)
    for i in range(len(XS)):
        r = sum((wi * f[i] for wi, f in zip(w, feats)), F(0)) - YS[i]
        for j, f in enumerate(feats):
            g[j] += F(2) * r * f[i]
    return [t / n for t in g]

def grow_smooth(feats):
    """Frobenius smoothness estimate ||X||^2_F (BlockSmooth
    pattern): sum of squared train feature entries -- sets eta = 1/L."""
    return sum((f[i] ** 2 for f in feats
                for i in range(len(XS))), F(0))

def grow_holdout_risk(w, feats):
    """Holdout risk: squared error on the held-out point
    (column position 3 — the holdout value of each feature)."""
    pred = sum((wi * f[3] for wi, f in zip(w, feats)), F(0))
    return (pred - YHO_GROW) ** 2

def admission_margin(gain, dcost, drisk):
    """lamM*dCost + lamR*dRisk + eps - gain (positive => REJECT:
    the Lean criterion blockGainOk needs the excess <= 0)."""
    return (GROW_LAMM * dcost + GROW_LAMR * drisk + GROW_EPS
            - gain)

def grow_run(base_steps=1, grown_steps=1):
    """Certified growth cycle: base certified steps, ONE growth
    candidate (feature x^2) decided by the exact admission
    criterion, certified steps on the grown model, then a costly
    zero-gain candidate REJECTED (HOLD). Every emitted step passes
    the inline check_step mirror; any failure aborts."""
    feats0 = [list(XS) + [XHO_GROW]]   # base column + holdout value
    w = [F(0)]
    raw = []
    admissions = []
    hist = [tuple(w)]

    x2 = [x * x for x in XS] + [XHO_GROW * XHO_GROW]  # feature x^2

    def do_step(phase, feats, wcur, extra=None, only_last=False):
        L = grow_smooth([feats[-1]]) if only_last \
            else grow_smooth(feats)
        eta = F(1) / L
        obj = grow_loss(wcur, feats)
        risk = grow_holdout_risk(wcur, feats)
        g = grow_grad(wcur, feats)
        if only_last:
            # candidate step: the base is FROZEN, only the new
            # block's weight moves (lm_head_safeStep_lt shape:
            # trunk fixed, head updated)
            w2 = list(wcur)
            w2[-1] = wcur[-1] - eta * g[-1]
        else:
            w2 = [wcur[j] - eta * g[j] for j in range(len(wcur))]
        obj2 = grow_loss(w2, feats)
        risk2 = grow_holdout_risk(w2, feats)
        d = {"phase": phase, "obj": obj, "obj'": obj2,
             "drop": obj - obj2, "risk": risk, "risk'": risk2}
        if extra:
            d.update(extra)
        return d, w2

    # phase 1: base certified steps
    for t in range(base_steps):
        d, w2 = do_step("base", feats0, w)
        raw.append(d)
        w = w2
        hist.append(tuple(w))

    # growth candidate 1: feature x^2 (informative)
    featsG = [feats0[0], x2]
    dcost = F(2)                       # one weight + one KV column
    d, w2 = do_step("grow-candidate", featsG, [w[0], F(0)],
                    extra={"candidate": "x^2"}, only_last=True)
    gain, drisk = d["drop"], d["risk'"] - d["risk"]
    margin = admission_margin(gain, dcost, drisk)
    admissions.append({"candidate": "x^2", "gain": gain,
                       "dCost": dcost, "dRisk": drisk,
                       "margin_excess": margin,
                       "admitted": bool(margin <= 0)})
    if margin <= 0:
        if not (0 < d["drop"] and d["drop"] <= d["obj"]
                - d["obj'"] and 0 <= d["risk'"]):
            sys.exit(f"ABORT: grow step failed certified "
                     f"admission: {d}")
        raw.append(d)
        w = w2
        hist.append(tuple(w))
        # phase 3: certified steps on the GROWN model
        for t in range(grown_steps):
            d, w2 = do_step("grown", featsG, w)
            raw.append(d)
            w = w2
            hist.append(tuple(w))
    else:
        admissions[-1]["reason"] = (
            "margin > 0: HOLD, model unchanged (Hagi.Theory."
            "BlockAdmission noBlockAdmissionWithoutMargin)")

    # growth candidate 2: noise feature orthogonal to the current
    # residual (exact zero gradient => zero certified gain)
    r = [YS[i] - sum((wi * f[i] for wi, f in zip(w, featsG)), F(0))
         for i in range(len(XS))]
    gcol = [r[1], -r[0], F(0), F(0)]   # orthogonal to r, holdout 0
    featsN = [feats0[0], x2, gcol]
    dcost2 = F(2)
    d2, _ = do_step("grow-candidate", featsN, list(w) + [F(0)],
                    extra={"candidate": "noise"}, only_last=True)
    gain2, drisk2 = d2["drop"], d2["risk'"] - d2["risk"]
    margin2 = admission_margin(gain2, dcost2, drisk2)
    admissions.append({"candidate": "noise", "gain": gain2,
                       "dCost": dcost2, "dRisk": drisk2,
                       "margin_excess": margin2,
                       "admitted": bool(margin2 <= 0),
                       "reason": "zero gradient (orthogonal to "
                                 "residual): measured gain = 0, "
                                 "cost > 0 => REJECT "
                                 "(costly_zero_gain_block_refused)"})
    # REJECT: nothing emitted, model unchanged (refuse_safe shape)

    # fill budget fields over the ACCEPTED steps, re-verify each
    n = F(len(raw))
    for t, dd in enumerate(raw):
        dd["budget"] = (F(len(raw) - t) / n) if n else F(0)
        dd["budget'"] = (F(len(raw) - t - 1) / n) if n else F(0)
        if not check_step(dd):
            sys.exit(f"ABORT: grow step {t} ({dd['phase']}) "
                     f"failed certified admission: {dd}")
    return raw[0]["obj"], raw, admissions, hist

def _proof_grow(prefix, ok):
    thm = "valid" if ok else "invalid"
    val = "true" if ok else "false"
    return (f"theorem grow_traj_{thm}{prefix} :\n"
            f"    checkTrajectory benchStartGrow{prefix} "
            f"benchTrajectoryGrow{prefix} = {val} := by\n"
            "  set_option linter.unusedSimpArgs false in\n"
            "  simp only [checkTrajectory, checkStep, "
            f"benchStartGrow{prefix}, benchTrajectoryGrow{prefix}, "
            "Bool.and_eq_true, decide_eq_true_eq]\n"
            "  norm_num\n")

def emit_lean_grow(path, start, traj, reject=None):
    """Witness: literal trajectory + #eval + norm_num theorem,
    plus (if `reject` given) the machine-checked ADMISSION REFUSAL
    of the costly zero-gain candidate: the criterion inequality is
    FALSE on the exact measured literals."""
    with open(path, "w", encoding="utf-8") as f:
        f.write("import Hagi.Runtime.CertChecker\n\n"
                "open Hagi.Runtime\n\n"
                f"def benchStartGrow : ℚ := {rat(start)}\n\n"
                "def benchTrajectoryGrow : "
                "List Hagi.Runtime.CertStepData :=\n"
                + "[\n" + ",\n".join(lean_step(d) for d in traj)
                + "\n]\n\n"
                "#eval checkTrajectory benchStartGrow "
                "benchTrajectoryGrow\n\n")
        f.write(_proof_grow("", True))
        if reject is not None:
            f.write(
                "\n/-- Machine-checked refusal of the costly "
                "zero-gain candidate (negative (c)): the "
                "admission criterion\nlamM·Δcost + lamR·Δrisk + "
                "ε_cert ≤ gain is FALSE on the exact measured "
                "literals, so\nblockAdmissionRule refuses "
                "(Hagi.Theory.BlockAdmission."
                "noBlockAdmissionWithoutMargin). -/\n"
                "theorem grow_reject_margin :\n"
                "    ¬ ((1/4 : ℚ) * "
                f"{rat(reject['dCost'])} + (1/4 : ℚ) * "
                f"{rat(reject['dRisk'])} + {rat(GROW_EPS)}"
                f"\n        ≤ {rat(reject['gain'])}) := by\n"
                "  norm_num\n")
    print(f"written: {path}", file=sys.stderr)

def emit_bad_grow(path, start, traj):
    """Negative: inflated declared drop — the checker must
    reject the trajectory."""
    bad = [dict(d) for d in traj]
    bad[-1]["drop"] = bad[-1]["drop"] + F(1)
    _write_text(path, "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartGrowBad : ℚ := {rat(start)}\n\n"
                      "def benchTrajectoryGrowBad : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in bad)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartGrowBad "
                      "benchTrajectoryGrowBad\n\n"
                  + (_proof_grow("Bad", False)))
