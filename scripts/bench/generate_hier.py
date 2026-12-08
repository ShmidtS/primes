"""Benches семейства `generate_hier` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench.adaptive_span import (
    _cov_step_starts,
    adaptive_span
)


def hier_span(n, w=64, m=64):
    """Hierarchical block windows for ANY n, peak <= m.

    Lean grounding (Hagi.Theory.CoverageReading):
    - hierStarts n B w s with B = w*(m-1), s = w (exact budget:
      (B-w)/s + 2 = m, hier_peak_window_budget premise);
    - hier_covers_any_n (0 < B, 0 < s <= w): full coverage of
      every byte i < n with no upper bound on n;
    - per-block starts = _cov_step_starts(hierBlockLen n B j)
      (covStartsStep twin) shifted by j*B.

    Returns dict with blocks, per_block window counts, total,
    peak (max per-block, <= m), and covered (per-block check).
    """
    assert w > 0 and m >= 3, "ABORT: need w > 0, m >= 3"
    B = w * (m - 1)
    s = w
    assert (B - w) // s + 2 == m, "ABORT: budget formula broken"
    num_blocks = (n + B - 1) // B
    per_block = []
    covered = True
    for j in range(num_blocks):
        lj = min(B, n - j * B)             # hierBlockLen n B j
        starts = _cov_step_starts(lj, w, s)
        per_block.append(len(starts))
        # interval-equivalent of hier_covers_any_n on this block:
        # first window at 0, gaps <= w, last window reaches lj.
        if starts[0] > 0 or starts[-1] + w < lj \
                or any(starts[k + 1] - starts[k] > w
                       for k in range(len(starts) - 1)):
            covered = False
    peak = max(per_block)
    assert covered, "ABORT: coverage hole (hier_covers_any_n)"
    assert peak <= m, \
        f"ABORT: peak {peak} > m {m} (hier_peak_window_budget)"
    return {"n": n, "w": w, "m": m, "B": B, "s": s,
            "blocks": num_blocks, "per_block": per_block,
            "total": sum(per_block), "peak": peak,
            "covered": covered}

def generate_hier_run():
    """Telemetry: hier_span vs one-level adaptive-span.

    Pre-registered instances n = 540 / 4032 / 8128 / 100000
    (w = m = 64, B = 4032, s = 64). Each row: blocks, total/peak
    windows, covered verdict (hierStarts formulas), and the REAL
    one-level adaptive_span verdict next to it (OK with stride and
    window count, or honest INFEASIBLE past n > 4032).

    Cross-check: pinned Lean witness numbers (Lean #eval hierStarts
    8128 4032 64 64):
    blocks 3, per-block windows [63, 63, 1], peak 63 -- asserted
    at runtime against the python twin (fail-closed).
    """
    W, MS = 64, 64
    cases = [540, 4032, 8128, 100000]
    # Lean #eval witness: block window counts + peak.
    LEAN_WITNESS = {8128: ([63, 63, 1], 63)}
    rows = []
    for n in cases:
        h = hier_span(n, W, MS)
        if n in LEAN_WITNESS:
            lw, lpeak = LEAN_WITNESS[n]
            assert h["per_block"] == lw and h["peak"] == lpeak, \
                f"ABORT: python hierStarts != Lean witness {n}"
        s, starts = adaptive_span(n, W, MS) # real verdict
        rows.append({
            "n": n,
            "blocks": h["blocks"],
            "per_block": h["per_block"],
            "total_windows": h["total"],
            "peak_windows": h["peak"],
            "hier_covered": h["covered"],
            "single_level": ("OK" if s is not None else
                              "INFEASIBLE"),
            "single_level_stride": s,
            "single_level_windows": (None if starts is None
                                      else len(starts)),
        })
    # PASS: every instance covered with peak <= m via the
    # hierarchy; the one-level verdict flips to INFEASIBLE exactly
    # past the honest boundary n > w + (m-2)*w = 4032.
    ok = all(r["hier_covered"] is True and r["peak_windows"] <= MS
             and ((r["single_level"] == "OK"
                   and r["n"] <= W + (MS - 2) * W)
                  or (r["single_level"] == "INFEASIBLE"
                      and r["n"] > W + (MS - 2) * W))
             for r in rows)
    return {"mode": "generate-hier", "w": W, "m": MS,
            "B": W * (MS - 1), "s": W,
            "rule": ("blocks B = w(m-1), stride s = w; coverage by "
                     "hier_covers_any_n (any n), peak <= m by "
                     "hier_peak_window_budget ((B-w)/s+2 = m); "
                     "removes the one-level adaptive-span "
                     "INFEASIBLE boundary n > w+(m-2)*w (one-level adaptive span)"),
            "rows": rows, "verdict": "PASS" if ok else "FAIL"}

def cost_regime_w(regime, n, w_max, a=1, c=1, alpha=2):
    """Certified choice of the window width w by the 
    cost regime rule. Python twin of the WindowTradeoff theorems
    (Hagi/Theory/CoverageReading.lean):

    Model: totalCost(w) = ceil(n/w) * c(w), reads ceil(n/w) is
    the Lean `(n+w-1)/w` of every theorem below.

    - regime 'fixed' (a): c(w) = c -- `windowCost_fixed_mono`:
      totalCost = c*ceil(n/w) is monotone NONINCREASING in w
      (`ceil_div_anti`) => the certified rule is w = w_max
      (widening the window strictly saves reads).
    - regime 'linear' (b): c(w) = c*w -- `windowCost_linear_
      bounds` / `windowCost_linear_near_const`:
      n <= w*ceil(n/w) <= n+w-1, so totalCost = c*(w*ceil(n/w))
      lives in [c*n, c*(n+w)) -- a NEAR-CONST corridor whose gap
      is < c*w; w is cost-FREE (telegraphed freely, default 64;
      precision/context depth decides, not economy).
    - regime 'mixed' (c): c(w) = a + c*w^alpha, integer
      alpha > 1. For alpha = 2 (the default) the real optimum
      w* = (a/(c*(alpha-1)))^(1/alpha) = sqrt(a/c) is now a
      LEAN THEOREM (Hagi/Theory/CoverageReading.lean):
      `mixedCost_relax_min` (AM-GM per-read
      relaxation a/w + c*w >= 2*sqrt(a*c)),
      `mixedCost_relax_min_eq` (equality at w = sqrt(a/c)),
      `mixedCost_lower` (discrete totalCost = ceil(n/w)*(a +
      c*w^2) >= 2*n*sqrt(a*c) via ceil bridge). For integer
      alpha != 2 the root stays an honest Real sketch (not a
      Lean clause). Pure c*w^alpha has no interior optimum;
      the mixed cost has the interior optimum
        w* = (a/(c*(alpha-1)))^(1/alpha)
      (Real arithmetic). Here: real root reported as telemetry,
      the integer w chosen is the exact-Fraction argmin over
      the root neighbourhood {1..w_max} clamped -- every cost
      compared is EXACT rational arithmetic.

    Returns dict: chosen w, rule id, reads, total cost (exact
    Fraction), corridor bounds, per-w comparison table.
    """
    assert regime in ("fixed", "linear", "mixed"), \
        f"ABORT: unknown cost regime {regime!r}"
    assert w_max > 0 and n > 0, "ABORT: need n > 0, w_max > 0"
    a, c, alpha = F(a), F(c), F(alpha)
    assert a > 0 and c > 0, "ABORT: need a > 0, c > 0"

    def reads(w):
        return (n + w - 1) // w          # Lean (n+w-1)/w

    def total(w):
        if regime == "fixed":            # c(w) = c
            return c * reads(w)
        if regime == "linear":           # c(w) = c*w
            return c * (w * reads(w))
        return reads(w) * (a + c * F(w) ** alpha)   # a+c*w^alpha

    wv = [16, 64, 256] + [w_max]
    wv = sorted({w for w in wv if 0 < w})
    compare = [{"w": w, "reads": reads(w),
                "total_cost": str(total(w))} for w in wv]

    if regime == "fixed":
        # windowCost_fixed_mono: monotone nonincreasing => w_max
        chosen = w_max
        rule = ("fixed: windowCost_fixed_mono -- c(w)=c, "
                "totalCost = c*ceil(n/w) monotone nonincreasing "
                "(ceil_div_anti) => certified w = w_max")
        corridor = None
        w_star = None
    elif regime == "linear":
        # near-const corridor [c*n, c*(n+w)); w telegraphed free
        chosen = 64
        rule = ("linear: windowCost_linear_bounds / _near_const "
                "-- c(w)=c*w, totalCost in [c*n, c*(n+w)), gap "
                "< c*w => w cost-free (telegraphed freely, "
                "default 64; precision decides)")
        corridor = [str(c * n), str(c * (n + chosen))]
        w_star = None
    else:
        assert alpha > 1, "ABORT: mixed regime needs alpha > 1"
        ratio = a / (c * (alpha - 1))   # exact Fraction
        w_star = float(ratio) ** (1.0 / float(alpha))  # telemetry
        # exact integer argmin over root neighbourhood, clamped
        lo = max(1, min(w_max, int(w_star) - 2))
        hi = max(1, min(w_max, int(w_star) + 3))
        chosen = min(range(lo, hi + 1), key=total)
        rule = ("mixed: Lean theorems (WindowTradeoff, "
                "freeze 8844) -- c(w)=a+c*w^2, "
                "mixedCost_relax_min (a/w+c*w >= 2*sqrt(ac)), "
                "mixedCost_relax_min_eq (w* = sqrt(a/c)), "
                "mixedCost_lower (totalCost >= 2*n*sqrt(ac)); "
                "integer w = exact-Fraction argmin near the "
                "certified root" if alpha == 2 else
                ("mixed: alpha != 2 -- HONEST Real sketch (NOT "
                 "a Lean clause; alpha=2 is the certified "
                 "case) -- c(w)=a+c*w^alpha, w* = (a/(c*"
                 "(alpha-1)))^(1/alpha); integer w = "
                 "exact-Fraction argmin near the real root"))
        corridor = None

    t = total(chosen)
    res = {"regime": regime, "n": n, "w_max": w_max,
           "a": str(a), "c": str(c), "alpha": str(alpha),
           "w_chosen": chosen, "rule": rule,
           "reads": reads(chosen), "total_cost": str(t),
           "w_star": w_star, "corridor": corridor,
           "w_compare": compare}
    # fail-closed checks: the Lean theorem facts must hold
    if regime == "fixed":
        assert all(t <= F(r["total_cost"]) for r in compare), \
            "ABORT: windowCost_fixed_mono violated (w_max)"
    if regime == "linear":
        lo_c, hi_c = c * n, c * (n + chosen)
        assert lo_c <= t < hi_c, \
            "ABORT: windowCost_linear_bounds corridor violated"
        # windowCost_linear_near_const: any w1 w2 gap < c*w1
        for r in compare:
            w1 = r["w"]
            assert t <= F(r["total_cost"]) + c * (chosen - 1) \
                and F(r["total_cost"]) <= t + c * (w1 - 1), \
                "ABORT: windowCost_linear_near_const violated"
    if regime == "mixed":
        assert t <= min(F(r["total_cost"]) for r in compare), \
            "ABORT: mixed chosen w not argmin vs witness w set"
    return res
