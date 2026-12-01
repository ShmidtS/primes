# PROPOSAL 43 — Clipped empirical-Bernstein radius: half the radius, same certificate

## Observation (from the code agent's own numbers, 426c206 / 49f0136)

`paired_margin_eb` uses `b = max|d|` with a heavy tail (up to 24.5 nat), so the
bias term `2·b·L/n` dominates the radius. Recomputed (`scripts/audit_constants.py`,
σ² = 1.6, α = 0.05/Bonf):

- **b**: 3.0; **Bonf**: 16; **r @164**: 0.686; **r @975**: 0.224; **r @2776**: 0.123
- **b**: 3.0; **Bonf**: 201; **r @164**: 0.859; **r @975**: **0.273**; **r @2776**: 0.148
- **b**: 24.5; **Bonf**: 16; **r @164**: 2.380; **r @975**: 0.509; **r @2776**: 0.223
- **b**: 24.5; **Bonf**: 201; **r @164**: 3.217; **r @975**: **0.669**; **r @2776**: 0.288

The "full Bonferroni is blind" result (sensitivity 0.65 nat at 975 windows) is
the tail of `b`, not Bonferroni: the table's `b = 3` rows are the *hypothetical*
case of a bounded difference (0.27 nat with Bonf = 201); clipping reaches part
of that (0.39, below) because its width is `2c`, not `c`. Separately, Bonf = 16 of 201 domains costs `201·0.05/16 = 0.63`
false rollbacks **per check** — the 4 rollbacks of 12 admissions (4ee720f) are
consistent with that, not with real regressions.

## Fix (theory: `PairedGain.clip_abs_le`, `mean_clip_bias_le`)

Clip the paired differences at `c` before the radius:

    r_clip = √(2·σ²_clip·L/n) + 2·c·L/n + mean((|d| − c)₊)

The clipped radius (`admit_false_le_clipped`) is valid with **`b = 2c`** (a
clipped, centred value lies in `[−c − μ', c − μ']`, width `2c`), and the clipped
mean differs from the true mean by at most `mean((|d| − c)₊)` (`mean_clip_bias_le`)
— **measured on the same windows**, not assumed. Recomputed with a tail model
fitted to the book's numbers (σ = 1.6, 1 % exponential tail to 24.5 nat;
`scripts/audit_constants.py`):

- **n**: 975; **Bonf**: 16; **unclipped (b = 24.5)**: 0.509; **best clip c***: 4.0; **clipped radius**: **0.319**
- **n**: 975; **Bonf**: 201; **unclipped (b = 24.5)**: 0.669; **best clip c***: 3.0; **clipped radius**: **0.391**
- **n**: 1385; **Bonf**: 201; **unclipped (b = 24.5)**: 0.500; **best clip c***: 4.0; **clipped radius**: **0.313**

With the current window budget (282 600 / 201 = 1 405 per domain, c976467) and
`c = 3` the full certificate needs `n*(0.25) = 1 474` windows — so the code is
within 5 % of certifying 0.25 nat with Bonferroni over all domains **at the
present cost**; `n*(0.39) = 755`. False rollbacks fall from 0.63 to 0.05 per
check. `c` is not
a constant: `c* = argmin_c radius(2c) + mean((|d| − c)₊)` over the book's own
window differences — compute it once per cycle.

## Patch (`hagi/base/trunk_ops.py: paired_margin_eb`)

```python
def _eb_clip(d, L, n):                                   # c* = argmin_c radius(2c) + tail(c)
    best = None
    for c in (1.0, 1.5, 2.0, 3.0, 4.0, 6.0):
        dc = _np.clip(d, -c, c)
        r = _np.sqrt(2.0 * dc.var(ddof=1) * L / n) + 2.0 * (2 * c) * L / n + _np.maximum(0.0, _np.abs(d) - c).mean()
        if best is None or r < best[1]: best = (c, r)
    return best
# in paired_margin_eb:  c, r = _eb_clip(d, L, n);  return r      (b = 2c: admit_false_le_clipped)
```
and set `HAGI_WORST_GATE_BONF=0` (all checked domains) once this is in.

## Test

```python
def test_clipped_radius_is_tighter_and_honest():
    d = heavy_tail_windows()                       # from the book, with |d| up to 24.5
    assert paired_margin_eb(d, n_states=201) < 0.45          # was 0.67 at 975 windows (tail model: 0.39)
    assert abs(d.mean() - np.clip(d, -3, 3).mean()) <= np.maximum(0, np.abs(d) - 3).mean() + 1e-12   # mean_clip_bias_le
```
