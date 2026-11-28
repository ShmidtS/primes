# PROPOSAL 41 — f16 per-row scales: −24 % export bytes for +0.0001 nat

**Status:** `PROPOSAL-index.md` (single source of truth).

Measured on the real `quantize_model` path (`scripts/ab_entropy_weights.py`, 60
steps, bits = 2, 21 480 weights):

| item | bytes | share | bit/weight |
|---|---:|---:|---:|
| levels `Q.size·2/8` | 5 370 | 53 % | 2.00 |
| scales, float32 per row (24 weights) | 4 804 | **47 %** | 1.79 |
| export | 10 174 | 100 % | 3.79 |

Scales, not levels, dominate a narrow model. Casting the scales to float16:

| scales | export | OOS CE |
|---|---:|---:|
| float32 | 10 174 B | 3.0326 |
| **float16** | **7 772 B (−24 %)** | **3.0327 (+0.0001)** |

Level entropy coding would give only −3 % (level histogram 0.447/0.288/0.265,
H = 1.538 vs 1.585 bit/weight) — which is why PROPOSAL 37 was reverted: it
optimised the 53 % that cannot shrink, while paying CE.

## Why the scale stays Fisher-optimal

`ResidualVQ.fisher_optimal_scale`: the optimal scale for fixed levels is
`s* = Σ I w q / Σ I q²`; f16 has 10 mantissa bits, so the relative error of
`s*` is ≤ 2⁻¹¹ ≈ 5e-4 — far below the quantisation error of the levels
(≈ Δ/√12 with Δ = 2s/3). Measured: +0.0001 nat.

## Patch

```python
# optimal_lm.quant_per_row, where scs is produced:
scs = scs.astype(np.float16)                 # was float32
# dequant_per_row already casts: par["scales"][:, None].astype(np.float64)
```
`nbytes` follows automatically (`par["scales"].nbytes`). Trajectory-neutral.

## Test

```python
def test_f16_scales_save_bytes_and_ce():
    q32, b32 = quantize_model(m, bits=2); q16 = {n: {**p, "scales": p["scales"].astype(np.float16)} for n, p in q32.items()}
    b16 = sum(p["Q"].size // 4 + p["scales"].nbytes for p in q16.values())
    assert b16 < 0.8 * b32                      # measured −24 %
    assert abs(ce(q16) - ce(q32)) < 0.005       # measured +0.0001
```
