"""Benches семейства `ef21` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    _write_text,
    check_step,
    lean_step,
    rat,
    round_tern
)
from bench.cert_ce import (
    CE_K,
    ce_L,
    ce_grad,
    ce_holdout_risk,
    ce_train_loss
)


EF21_S = F(1, 5)           # fixed ternary scale (exact Fraction;

EF21_W0 = [F(2), F(1), F(2)]   # ef21-mode initial weights

EF21_STEPS_DEFAULT = 20

def ef21_tern_vec(v, s=EF21_S):
    """Fixed-scale ternary vector quantizer s·roundTern(v/s)
    (the qTernVec pattern; NOT LS-optimal — fixed recursive
    contract, see the module pins)."""
    return [round_tern(t / s) * s for t in v]

def train_ef21(steps):
    """EF21 in-step quantized certified loop.

    Every step: exact gradient g, message m = g + e, compressed
    direction d = tern(m), trial weights θ − η·d. Admitted only if
    the measured drop > 0 and the full check_step mirror passes;
    otherwise HOLD (θ, e unchanged) logged in `rejects`.
    Returns (start_obj, [accepted steps], rejects, states, stats)."""
    w = list(EF21_W0)
    e = [F(0)] * CE_K
    states = [tuple(w)]
    raw = []
    rejects = []
    eta = F(1) / ce_L()
    accepted = 0

    for t in range(steps):
        obj, risk = ce_train_loss(w), ce_holdout_risk(w)
        g = ce_grad(w)
        m = [g[c] + e[c] for c in range(CE_K)]
        d = ef21_tern_vec(m)
        w2 = [w[c] - eta * d[c] for c in range(CE_K)]
        obj2, risk2 = ce_train_loss(w2), ce_holdout_risk(w2)
        drop = obj - obj2
        step = {"phase": "ef21-step", "obj": obj, "obj'": obj2,
                "drop": drop, "risk": risk, "risk'": risk2,
                "t": t, "quantized_d": d,
                "residual_norm2": sum((m[c] - d[c]) ** 2
                                      for c in range(CE_K))}
        if drop > 0:
            # accepted: error feedback consumed, weights move
            e = [m[c] - d[c] for c in range(CE_K)]
            raw.append(step)
            states.append(tuple(w2))
            w = w2
            accepted += 1
        else:
            # HOLD: weights AND residual unchanged (trial burned)
            rejects.append({**step,
                            "reason": "drop <= 0: HOLD, weights and "
                                      "residual unchanged, step "
                                      "excluded (ef21_reject_hold)"})

    n = F(len(raw))
    for t, d_ in enumerate(raw):
        d_["budget"] = (F(len(raw) - t) / n) if n else F(0)
        d_["budget'"] = (F(len(raw) - t - 1) / n) if n else F(0)
        if not check_step(d_):
            sys.exit(f"ABORT: ef21 step {t} failed certified "
                     f"admission: {d_}")
    stats = {"total_trials": steps, "accepted": accepted,
             "rejected": len(rejects),
             "reject_rate": (F(len(rejects), steps) if steps
                             else F(0)),
             "eta": eta, "scale": EF21_S}
    if not raw:
        sys.exit("ABORT: no accepted ef21 steps — trajectory empty")
    return raw[0]["obj"], raw, rejects, states, stats

def _proof_ef21(name_suffix, ok):
    thm = "valid" if ok else "invalid"
    val = "true" if ok else "false"
    head = (f"theorem ef21_traj_{thm} :\n"
            f"    checkTrajectory benchStartEF21{name_suffix} "
            f"benchTrajectoryEF21{name_suffix} = {val} := by\n"
            "  simp only [checkTrajectory, checkStep, "
            f"benchStartEF21{name_suffix}, "
            f"benchTrajectoryEF21{name_suffix}, "
            "Bool.and_eq_true, decide_eq_true_eq]\n"
            "  norm_num\n")
    if ok:
        return head
    return ("set_option linter.unusedSimpArgs false in\n" + head)

def emit_lean_ef21(path, start, traj, rejects):
    """Witness: literal trajectory + #eval + norm_num theorem,
    plus the reject control: the FIRST rejected trial's measured
    drop is <= 0, so its CertStepData can never pass checkStep
    (ef21_reject_hold) — machine-checked on the exact literals."""
    with open(path, "w", encoding="utf-8") as f:
        f.write("import Hagi.Runtime.CertChecker\n\n"
                "open Hagi.Runtime\n\n"
                f"def benchStartEF21 : \u211a := {rat(start)}\n\n"
                "def benchTrajectoryEF21 : "
                "List Hagi.Runtime.CertStepData :=\n["
                + ",\n".join(lean_step(d) for d in traj)
                + "\n]\n\n"
                "#eval checkTrajectory benchStartEF21 "
                "benchTrajectoryEF21\n\n")
        f.write(_proof_ef21("", True))
        if rejects:
            r = rejects[0]
            # the identity hold record the trainer WOULD emit:
            # weights unchanged => obj' = obj, drop = measured drop
            f.write(
                "\n/- Reject control: the first rejected "
                "trial's measured\ndrop is <= 0 (a compressed step "
                "that does not descend — with coarse\nquantization "
                "possibly NEGATIVE), so the identity hold record "
                "can never pass\ncheckStep: the machine-checked "
                "reason rejected steps are excluded from\nthe "
                "trajectory (Hagi.Theory.EF21InStep.ef21_reject_hold). "
                "-/\n"
                "theorem ef21_rejected_drop :\n"
                f"    ({rat(r['drop'])} : \u211a) <= 0 := by\n"
                "  norm_num\n")
    print(f"written: {path}", file=sys.stderr)

def emit_bad_ef21(path, start, traj):
    """Negative control: inflate the last declared drop beyond
    the actual descent — the checker must reject the trajectory."""
    bad = [dict(d) for d in traj]
    bad[-1]["drop"] = bad[-1]["drop"] + F(1)
    _write_text(path, "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartEF21Bad : \u211a := {rat(start)}\n\n"
                      "def benchTrajectoryEF21Bad : "
                      "List Hagi.Runtime.CertStepData :=\n["
                      + ",\n".join(lean_step(d) for d in bad)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartEF21Bad "
                      "benchTrajectoryEF21Bad\n\n"
                      + _proof_ef21("Bad", False))
