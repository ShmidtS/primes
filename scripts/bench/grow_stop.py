"""Benches семейства `grow_stop` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import sys
from bench._common import (
    XS,
    _write_text,
    check_step,
    lean_step,
    rat
)
from bench.grow import (
    XHO_GROW,
    grow_grad,
    grow_holdout_risk,
    grow_loss,
    grow_smooth
)


GS_LAM = F(8)        # detector weight lambda (exact Fraction)
GS_DELTA = F(1, 4)   # anytime false-stop budget delta
GS_THRESH = F(1) / GS_DELTA - F(1)  # conservative rational threshold
GS_DMAX = 11         # candidate blocks (x/3)^d, d = 2..GS_DMAX

def gs_stop_fires(d_cum):
    """The executable rational stop rule (Lean holdoutStopRule):
    stopThreshold delta <= lam * D. Conservative subset of the
    e-value crossing {exp(lam*D) >= 1/delta} (Ville)."""
    return GS_THRESH <= GS_LAM * d_cum

def grow_stop_run(base_steps=2, grown_steps=4):
    """Certified growth with the anytime holdout stop: base steps,
    then normalized polynomial blocks decided by the margin
    (pass-through parameters here -- the honest gap) AND the
    Ville stop. Once the stop fires, later blocks are logged as
    refused (reason STOP) and NOTHING is emitted for them."""
    feats = [list(XS) + [XHO_GROW]]
    w = [F(0)]
    raw = []
    admissions = []

    def do_step(phase, feats, wcur, extra=None, only_last=False):
        L = grow_smooth([feats[-1]]) if only_last \
            else grow_smooth(feats)
        eta = F(1) / L
        obj = grow_loss(wcur, feats)
        risk = grow_holdout_risk(wcur, feats)
        g = grow_grad(wcur, feats)
        if only_last:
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

    for t in range(base_steps):
        d, w2 = do_step("base", feats, w)
        raw.append(d)
        w = w2

    h0 = grow_holdout_risk(w, feats)
    stopped = False
    stop_rec = None
    for dd in range(2, GS_DMAX + 1):
        c = [x ** dd / F(3) ** dd for x in XS] \
            + [(XHO_GROW / F(3)) ** dd]
        feats2 = feats + [c]
        d, w2 = do_step("grow-candidate", feats2, list(w) + [F(0)],
                        extra={"candidate": f"(x/3)^{dd}"},
                        only_last=True)
        gain = d["drop"]
        # Margin with pass-through parameters: the gate itself
        # would admit (positive certified gain) -- honest gap
        rec = {"candidate": f"(x/3)^{dd}", "gain": gain,
               "holdout": grow_holdout_risk(w2, feats2),
               "D": grow_holdout_risk(w2, feats2) - h0,
               "admitted": False, "reason": ""}
        if stopped:
            rec["reason"] = ("STOP already fired: admitWithStop "
                             "blocks every later block "
                             "(stop_blocks_admission)")
            admissions.append(rec)
            continue
        if not (0 < d["drop"] and d["drop"] <= d["obj"] - d["obj'"]
                and 0 <= d["risk'"]):
            sys.exit(f"ABORT: grow-stop candidate step failed "
                     f"certified check: {d}")
        raw.append(d)
        w, feats = w2, feats2
        # grown certified steps on the extended model
        for t in range(grown_steps):
            d, w2 = do_step("grown", feats, w)
            raw.append(d)
            w = w2
        h = grow_holdout_risk(w, feats)
        d_cum = h - h0
        rec["admitted"] = True
        rec["holdout"] = h
        rec["D"] = d_cum
        rec["lamD"] = GS_LAM * d_cum
        rec["margin_excess"] = -gain
        if gs_stop_fires(d_cum):
            stopped = True
            rec["stopped"] = True
            rec["reason"] = ("STOP: lam*D >= 1/delta - 1 => e-value "
                             ">= 1/delta (stop_implies_evalue); "
                             "false-stop prob <= delta (Ville, "
                             "grow_stop_sound)")
            stop_rec = dict(rec)
        else:
            rec["stopped"] = False
        admissions.append(rec)

    if not stopped:
        sys.exit("ABORT: honest overfitting scenario did not fire "
                 "the anytime stop -- tune GS_LAM/GS_DELTA")

    n = F(len(raw))
    for t, dd in enumerate(raw):
        dd["budget"] = (F(len(raw) - t) / n) if n else F(0)
        dd["budget'"] = (F(len(raw) - t - 1) / n) if n else F(0)
        if not check_step(dd):
            sys.exit(f"ABORT: grow-stop step {t} ({dd['phase']}) "
                     f"failed certified admission: {dd}")
    return raw[0]["obj"], raw, admissions, h0, stop_rec

def _proof_grow_stop(prefix, ok):
    thm = "valid" if ok else "invalid"
    val = "true" if ok else "false"
    return (f"theorem growstop_traj_{thm}{prefix} :\n"
            f"    checkTrajectory benchStartGrowStop{prefix} "
            f"benchTrajectoryGrowStop{prefix} = {val} := by\n"
            "  set_option linter.unusedSimpArgs false in\n"
            "  simp only [checkTrajectory, checkStep, "
            f"benchStartGrowStop{prefix}, "
            f"benchTrajectoryGrowStop{prefix}, "
            "Bool.and_eq_true, decide_eq_true_eq]\n"
            "  norm_num\n")

def emit_lean_grow_stop(path, start, traj, stop_rec, blocked):
    """Witness: literal trajectory + #eval + norm_num theorem,
    the machine-checked STOP (the rational rule fired on the exact
    literals) and the negative: the FIRST blocked candidate had a
    POSITIVE measured gain -- without the stop the cycle would have
    continued (no_stop_admits)."""
    _write_text(path, "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartGrowStop : \u211a := {rat(start)}\n\n"
                      "def benchTrajectoryGrowStop : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in traj)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartGrowStop "
                      "benchTrajectoryGrowStop\n\n"
                  + (_proof_grow_stop("", True))
                  + "\n/-- Machine-checked STOP: the conservative "
                      "rational rule fired --\n1/delta - 1 <= lam * D on the "
                      "exact measured literals, hence the e-value\ncrossed "
                      "1/delta (stop_implies_evalue) and admission is "
                      "blocked for every later\nblock "
                      "(Hagi.Theory/Statistics, AnytimeHoldoutStop section). -/\n"
                      "theorem growstop_fired :\n"
                      f"    {rat(GS_THRESH)} <= {rat(GS_LAM)} * "
                      f"{rat(stop_rec['D'])} := by\n"
                      "  norm_num\n"
                  + "\n/-- Negative (cycle would continue without the "
                      "stop): the FIRST blocked\ncandidate has POSITIVE "
                      "measured certified gain -- the margin alone would\n"
                      "admit it (no_stop_admits). The stop is the ONLY "
                      "reason growth halted. -/\n"
                      "theorem growstop_blocked_would_admit :\n"
                      f"    0 < {rat(blocked['gain'])} := by\n"
                      "  norm_num\n")

def emit_bad_grow_stop(path, start, traj):
    """Negative control: inflated declared drop -- the checker
    must reject the trajectory."""
    bad = [dict(d) for d in traj]
    bad[-1]["drop"] = bad[-1]["drop"] + F(1)
    _write_text(path, "import Hagi.Runtime.CertChecker\n\n"
                      "open Hagi.Runtime\n\n"
                      f"def benchStartGrowStopBad : \u211a := {rat(start)}\n\n"
                      "def benchTrajectoryGrowStopBad : "
                      "List Hagi.Runtime.CertStepData :=\n"
                      + "[\n" + ",\n".join(lean_step(d) for d in bad)
                      + "\n]\n\n"
                      "#eval checkTrajectory benchStartGrowStopBad "
                      "benchTrajectoryGrowStopBad\n\n"
                  + (_proof_grow_stop("Bad", False)))
