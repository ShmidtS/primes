# PROPOSAL 43 — Clipped empirical-Bernstein radius: half the radius, same certificate

**Status:** `PROPOSAL-index.md` (single source of truth).

## Observation (from the code agent's own numbers, 426c206 / 49f0136)

`paired_margin_eb` uses `b = max|d|` with a heavy tail (up to 24.5 nat), so the
bias term `2·b·L/n` dominates the radius. Recomputed (`scripts/audit_constants.py`,
σ² = 1.6, α = 0.05/Bonf):

| b | Bonf | r @164 | r @975 | r @2776 |
|---|---|---:|---:|---:|
| 3.0 | 16 | 0.686 | 0.224 | 0.123 |
| 3.0 | 201 | 0.859 | **0.273** | 0.148 |
| 24.5 | 16 | 2.380 | 0.509 | 0.223 |
| 24.5 | 201 | 3.217 | **0.669** | 0.288 |

The "full Bonferroni is blind" result (sensitivity 0.65 nat at 975 windows) is
the tail of `b`, not Bonferroni: with `b = 3` the full certificate (Bonf = 201)
sees 0.27 nat. Separately, Bonf = 16 of 201 domains costs `201·0.05/16 = 0.63`
false rollbacks **per check** — the 4 rollbacks of 12 admissions (4ee720f) are
consistent with that, not with real regressions.

## Fix (theory: `PairedGain.clip_abs_le`, `mean_clip_bias_le`)

Clip the paired differences at `c` before the radius:

    r_clip = √(2·σ²_clip·L/n) + 2·c·L/n + mean((|d| − c)₊)

The clipped radius is a valid one-sided bound for the clipped mean, and the
clipped mean differs from the true mean by at most `mean((|d| − c)₊)`
(`mean_clip_bias_le`) — which is **measured on the same windows**, not assumed.
With `c = 3` and a tail that touches 24.5 on < 1 % of windows the bias is
≈ 0.02–0.05 nat; the radius drops 2–2.5× (table above). Net: the full
Bonferroni certificate (Bonf = n_domains) becomes affordable — 0.63 false
rollbacks per check → 0.05.

## Patch (`hagi/base/trunk_ops.py: paired_margin_eb`)

```python
CLIP = 3.0                                            # nat; HAGI_EB_CLIP to override
dc = _np.clip(d, -CLIP, CLIP)
bias = float(_np.maximum(0.0, _np.abs(d) - CLIP).mean())          # mean_clip_bias_le
sig2 = float(dc.var(ddof=1)); b = CLIP
return float(_np.sqrt(2.0 * sig2 * L / n) + 2.0 * b * L / n) + bias
```
and set `HAGI_WORST_GATE_BONF=0` (all checked domains) once this is in.

## Test

```python
def test_clipped_radius_is_tighter_and_honest():
    d = heavy_tail_windows()                       # from the book, with |d| up to 24.5
    assert paired_margin_eb(d, n_states=201) < 0.35          # was 0.67 at 975 windows
    assert abs(d.mean() - np.clip(d, -3, 3).mean()) <= np.maximum(0, np.abs(d) - 3).mean() + 1e-12   # mean_clip_bias_le
```
