"""Benches семейства `vs_trainer` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
import json
from bench.cert_sandwich import (
    CS_D,
    CS_ETA,
    CS_K,
    CS_NM,
    CS_NM_EVAL_MAX,
    CS_STEPS,
    CS_W0,
    CS_WGRID,
    cs_grad_log,
    cs_load_dataset,
    cs_logits,
    cs_obj,
    cs_snap,
    cs_terms_nm
)


SELFLOOP_DEFAULT = ("C:/HAGI_v2/experiments/"
                    "selfloop_result.json")

def vs_trainer_run(ledger_path, selfloop_path, steps=CS_STEPS):
    """Certified-prediction evaluation of mini-HAGI on
    holdout models of the real trainer. Returns (stats, w)."""
    pts, med = cs_load_dataset(ledger_path)
    assert len(pts) > 0, "ABORT: no usable real points"
    data = [(x, 0 if y <= med else 1) for _, x, y in pts]
    train = [d for i, d in enumerate(data) if i % 5 != 4]
    hold = [(k, d[0], d[1]) for i, (k, d) in
            enumerate(zip([p[0] for p in pts], data)) if i % 5 == 4]
    w = list(CS_W0)
    committed, holds = 0, []
    for t in range(steps):
        g = cs_grad_log(w, train)
        mx = max(abs(v) for v in g)
        cand = [cs_snap(w[k] - CS_ETA * g[k] / mx, CS_WGRID)
                for k in range(CS_K * CS_D)]
        o1, o2 = cs_obj(w, train), cs_obj(cand, train)
        if o2 is not None and o2 < o1:
            w = cand
            committed += 1
        else:
            holds.append({"t": t, "reason":
                          "range guard or drop <= 0: HOLD"})
    rows, n_cert, n_ok, n_sm_ok = [], 0, 0, 0
    import math
    nm_used_all = []
    for k, x, y in hold:
        # Adaptive band tightening: double the EVAL-time
        # denominator n = m from CS_NM until the normalized
        # class bands are disjoint (Lean: bernoulliLower_mono /
        # expUpper_base_mono — larger nm, narrower certified
        # band), bounded by the CS_NM_EVAL_MAX denominator
        # budget. Training certificate stays at fixed CS_NM.
        z = cs_logits(w, x)
        nm, sep, loN, hiN = CS_NM, [], None, None
        while nm <= CS_NM_EVAL_MAX:
            t = cs_terms_nm(z, nm)
            if t is not None:
                lo, hi = t
                slo, shi = sum(lo, F(0)), sum(hi, F(0))
                loN = [lo[c] / shi for c in range(CS_K)]
                hiN = [hi[c] / slo for c in range(CS_K)]
                sep = [c for c in range(CS_K)
                       if all(hiN[a] < loN[c]
                              for a in range(CS_K) if a != c)]
                if len(sep) == 1:
                    break
            nm *= 2
        nm_used_all.append(nm if nm <= CS_NM_EVAL_MAX else None)
        if len(sep) != 1:
            rows.append({"key": k, "certified": False,
                         "reason": "bands overlap",
                         "nm_eval_tried_max": min(nm, CS_NM_EVAL_MAX),
                         "bands": ([[float(loN[c]), float(hiN[c])]
                                    for c in range(CS_K)]
                                   if loN is not None else None),
                         "true_softmax_argmax": z.index(max(z))})
            continue
        pred = sep[0]
        n_cert += 1
        n_ok += (pred == y)
        n_sm_ok += (pred == z.index(max(z)))
        rows.append({"key": k, "certified": True, "pred": pred,
                     "label": y, "correct": pred == y,
                     "nm_eval": nm,
                     "bands": [[float(loN[c]), float(hiN[c])]
                               for c in range(CS_K)],
                     "true_softmax_argmax": z.index(max(z)),
                     "agrees_softmax": pred == z.index(max(z)),
                     "bands_exact": [[str(loN[c]), str(hiN[c])]
                                     for c in range(CS_K)]})
    sl = {"rounds": None, "commits": None, "actions": None}
    try:
        with open(selfloop_path, encoding="utf-8") as f:
            doc = json.load(f)
        rounds = doc.get("rounds")
        assert rounds, "no rounds in selfloop telemetry"
        acts = []
        for r in rounds:
            gate = r.get("gate")
            assert gate and "action" in gate, \
                "selfloop round missing gate.action"
            acts.append(gate["action"])
        sl = {"rounds": len(rounds), "commits": acts.count("COMMIT"),
              "actions": acts}
    except FileNotFoundError:
        sl["error"] = "selfloop_result.json not found"
    stats = {
        "mode": "vs-trainer", "n_points": len(pts),
        "n_train": len(train), "n_holdout": len(hold),
        "train_committed_steps": committed,
        "train_holds": holds,
        "n_certified": n_cert,
        "n_certified_correct": n_ok,
        "adaptive": {"start": CS_NM, "max": CS_NM_EVAL_MAX,
                     "nm_eval_used": nm_used_all},
        "accuracy_certified": (f"{n_ok}/{n_cert}"
                               if n_cert else "0/0"),
        "agreement_with_true_softmax": (
            f"{n_sm_ok}/{n_cert}" if n_cert else "0/0"),
        "holdout": rows,
        "selfloop": sl,
        "theorem": "Hagi.Theory.TrainerBenchmark."
                   "certified_forecast_sound",
        "source": ledger_path,
    }
    return stats, w
