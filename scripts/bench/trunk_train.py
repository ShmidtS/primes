"""Benches семейства `trunk_train` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    _write_text,
    check_step,
    lean_step,
    rat
)


TT_K, TT_HID = 3, 2                    # classes / hidden units
TT_EPS = F(1, 1000)                    # L1-norm epsilon (rational)
TT_H = F(1, 1000)                      # finite-difference step
TT_ETA = F(1, 10)                      # joint step size
TT_GRID = F(1, 1000)                   # candidate snap grid
TT_STEPS = 4                           # default joint steps
TT_XTR, TT_YTR = [F(1), F(2), F(3)], [0, 1, 0]   # repeat label!
TT_XHO, TT_YHO = F(1), 2               # holdout point
TT_NPAR = 1 + TT_HID + TT_K * TT_HID + TT_K * TT_K  # = 18

def tt_init():
    """Initial (g, W1, W2, Wh) parameters, all on the 1/1000 grid
    (W1, W2 small random-free fractions; Wh starts at identity
    scaled 1/2 so the head is non-trivial but small)."""
    g = F(1)
    W1 = [F(1, 2), F(-1, 3)]
    W2 = [[F(1, 2), F(1, 4)], [F(-1, 4), F(1, 2)],
          [F(1, 4), F(-1, 3)]]
    Wh = [[F(1, 2) if c == c2 else F(0) for c2 in range(TT_K)]
          for c in range(TT_K)]
    return (g, W1, W2, Wh)

def tt_flat(theta):
    g, W1, W2, Wh = theta
    return [g] + list(W1) + [e for row in W2 for e in row] \
        + [e for row in Wh for e in row]

def tt_unflat(p):
    i = 1
    W1 = p[i:i + TT_HID]
    i += TT_HID
    W2 = [p[i + c * TT_HID:i + (c + 1) * TT_HID]
          for c in range(TT_K)]
    i += TT_K * TT_HID
    Wh = [p[i + c * TT_K:i + (c + 1) * TT_K] for c in range(TT_K)]
    return (p[0], W1, W2, Wh)

def tt_logits(theta, x, head=None):
    """Forward pass: L1-rms-surrogate norm -> W1 -> ReLU -> W2 ->
    (head Wh if given, else the model's own head). Exact
    Fractions."""
    g, W1, W2, Wh = theta
    v = g * x / (abs(x) + TT_EPS)
    r = [max(W1[j] * v, F(0)) for j in range(TT_HID)]
    t = [sum((W2[c][j] * r[j] for j in range(TT_HID)), F(0))
         for c in range(TT_K)]
    H = Wh if head is None else head
    return [sum((H[c][c2] * t[c2] for c2 in range(TT_K)), F(0))
            for c in range(TT_K)]

def tt_point_loss(theta, x, y):
    z = tt_logits(theta, x)
    S = sum((c * c for c in z), F(0))
    return F(1) - z[y] ** 2 / S

def tt_train_loss(theta):
    n = F(len(TT_XTR))
    return sum((tt_point_loss(theta, x, y)
                for x, y in zip(TT_XTR, TT_YTR)), F(0)) / n

def tt_holdout_risk(theta):
    return tt_point_loss(theta, TT_XHO, TT_YHO)

def tt_fd_grad(theta):
    """Forward finite-difference gradient over all 18 parameters
    (exact Fractions; h = 1/1000)."""
    p = tt_flat(theta)
    o = tt_train_loss(theta)
    g = []
    for k in range(len(p)):
        q = list(p)
        q[k] = q[k] + TT_H
        g.append((tt_train_loss(tt_unflat(q)) - o) / TT_H)
    return g

def tt_snap(p):
    """Snap every parameter to the 1/1000 rational grid (round to
    nearest grid point; exact Fractions)."""
    out = []
    for t in p:
        n = t / TT_GRID
        r = (n.numerator + n.denominator // 2) // n.denominator \
            if n >= 0 else -((-n.numerator + n.denominator // 2)
                             // n.denominator)
        out.append(F(r) * TT_GRID)
    return out

def tt_logit_range(theta):
    """R = sup over train points of (max_c z_c - min_c z_c)."""
    return max(max(tt_logits(theta, x)) - min(tt_logits(theta, x))
               for x in TT_XTR)

def tt_trunk_disp(theta_old, theta_new):
    """dd = sup over train points / classes of the logit shift
    caused by the TRUNK change ALONE (new trunk, OLD head) — the
    measured displacement binder, computed directly."""
    _, _, _, old_head = theta_old
    return max(abs(a - b)
               for x in TT_XTR
               for a, b in zip(tt_logits(theta_new, x, old_head),
                               tt_logits(theta_old, x, old_head)))

def trunk_train_run(steps=TT_STEPS):
    """Joint certified trunk+head training: each step is a guarded
    fd-gradient snap step; commit only on measured drop > 0.
    Returns (start_obj, [accepted steps], telemetry, final theta)."""
    theta = tt_init()
    raw, tel = [], {"holds": [], "steps": [], "model": {
        "trunk": "L1-rms-surrogate -> Linear W1 -> ReLU -> "
                 "Linear W2 (nonlinear, mlp atom)",
        "head": "linear Wh", "params": TT_NPAR,
        "grad": "forward finite differences h=1/1000 (Fraction)",
        "step": "snap_{1/1000}(theta - (1/10)*g_fd) joint",
        "guarantee": "per-step MEASURED drop > 0 + guarded "
                     "rollback; A/R/dd telemetry advisory "}}
    obj0 = tt_train_loss(theta)
    for t in range(steps):
        obj, risk = tt_train_loss(theta), tt_holdout_risk(theta)
        gfd = tt_fd_grad(theta)
        p = tt_flat(theta)
        cand = tt_snap([p[k] - TT_ETA * gfd[k]
                        for k in range(TT_NPAR)])
        theta2 = tt_unflat(cand)
        obj2, risk2 = tt_train_loss(theta2), \
            tt_holdout_risk(theta2)
        drop = obj - obj2
        # Telemetry (advisory; NOT the admission criterion)
        A = -sum((gfd[k] * (cand[k] - p[k])
                  for k in range(TT_NPAR)), F(0))
        R = tt_logit_range(theta2)
        dd = tt_trunk_disp(theta, theta2)
        rec = {"obj": obj, "obj'": obj2, "drop": drop,
               "risk": risk, "risk'": risk2,
               "A": A, "R": R, "dd": dd,
               "R*dd": R * dd}
        if drop > 0:
            theta = theta2
            raw.append(rec)
            tel["steps"].append({"t": t, "drop": drop, "A": A,
                                 "R": R, "dd": dd,
                                 "advisory_strict":
                                     2 * R * dd < 2 * A * A})
        else:
            tel["holds"].append({"t": t, "drop": drop,
                                 "reason": "drop <= 0: HOLD, "
                                           "parameters rolled "
                                           "back (guarded)"})
    # budget fill over accepted steps + obj-chain re-verify
    n = len(raw)
    assert n > 0, "ABORT: trunk-train committed no steps"
    for t, d in enumerate(raw):
        d["budget"] = F(len(raw) - t) / n
        d["budget'"] = F(len(raw) - t - 1) / n
    for a, b in zip(raw, raw[1:]):
        assert a["obj'"] == b["obj"], "ABORT: obj chain broken"
    for d in raw:
        if not check_step(d):
            sys.exit(f"ABORT: trunk-train step failed certified "
                     f"admission: {d}")
    return obj0, raw, tel, theta

def emit_lean_trunk(path, start, traj, bad=False):
    """Witness: literal trunk-training trajectory + #eval
    checkTrajectory + a norm_num theorem (trunk_bench_valid), or
    the negative control (inflated drop — the checker must
    reject)."""
    ds = [dict(d) for d in traj]
    name, thm = ("benchTrajectoryTrunkBad", "trunk_bench_invalid") \
        if bad else ("benchTrajectoryTrunk", "trunk_bench_valid")
    if bad:
        ds[-1]["drop"] = ds[-1]["drop"] + F(1)
    _write_text(path, "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartTrunk : \u211a := {rat(start)}\n\n"
                      f"def {name} : List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in ds)
                      + "\n]\n\n"
                      f"#eval checkTrajectory benchStartTrunk {name}\n\n"
                      f"theorem {thm} :\n"
                      f"    checkTrajectory benchStartTrunk {name} = "
                      f"{'false' if bad else 'true'} := by\n"
                      "  set_option linter.unusedSimpArgs false in\n"
                      "  simp only [checkTrajectory, checkStep, "
                      "benchStartTrunk, "
                      f"{name}, Bool.and_eq_true, decide_eq_true_eq]\n"
                      "  norm_num\n")
