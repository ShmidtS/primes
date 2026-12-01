# PROPOSAL 29: mixed-precision rows by 4× water-filling

## Context

`quant_per_row` spends the same `bits` on every row. Rows differ in what the
quantization error costs: the Fisher-weighted residual of a row (`fisherErr`
with the importance matrix already used by `fisher_opt`) is its contribution.
HAWQ-V2 (arXiv:1911.03852) shows the right sensitivity is the *trace*, i.e.
exactly this summed contribution, and mixed precision by contribution
equalisation is the common core of CET 2026, CLADO 2025 and Houache 2026.

## What is proved

- `fisher_optimal_scale`: for fixed levels the weighted error is a parabola in
  the scale, minimised at `s* = Σ I w q / Σ I q²` — so the per-row contribution
  `c_i = fisherErr_i(s*)` is the right number to allocate on.
- `bit_swap_improves_iff`: with `c_i(b) = c_i·4^{-b}`, moving one bit from
  row `j` to row `i` lowers the total iff `4·c_j < c_i`; the allocation is
  stationary once all contributions are within 4× of each other.

## Synthetic check (rule of LESSONS: simulate before submitting)

Lognormal contributions (σ = 1.5), 512 rows, budget fixed at 2 bits/row
(seed 1): the full 4× water-filling loop (run to stationarity) gives **total
error 0.189× uniform-2** at the same model size, bits 1–4. An earlier figure of
0.757 came from a loop that stopped at the first non-improving (argmax, argmin)
pair — it was a lower bound on the gain, not the stationary allocation.

## Ready-made regression test (numbers verified, run standalone first)

```python
import numpy as np
def alloc_bits(contrib, budget):
    b = np.full(len(contrib), budget // len(contrib)); rem = budget - b.sum()
    for _ in range(rem): b[np.argmax(contrib * 4.0 ** -b)] += 1
    while True:
        c = contrib * 4.0 ** -b; i, j = int(np.argmax(c)), int(np.argmin(c))
        if b[j] <= 1 or not (4 * c[j] < c[i]): return b
        b[i] += 1; b[j] -= 1
def test_alloc_bits_equal_budget_lower_error():
    rng = np.random.default_rng(1); E = rng.lognormal(0.0, 1.5, 512)
    b = alloc_bits(E, 1024)
    assert b.sum() == 1024 and b.min() >= 1 and b.max() <= 6
    assert (E * 4.0 ** -b).sum() < 0.80 * (E * 0.25).sum()   # 0.189 measured (stationary loop)
```

## Measured on HAGI_v2 (scripts/ab_export_quant.py, 60 steps, structured stream, holdout CE)

- **variant**: fp32; **CE**: 2.2485; **bytes**: —; **Δ**: —
- **variant**: trits, uniform (today); **CE**: 3.0326; **bytes**: 10174; **Δ**: +0.78 nat
- **variant**: + gauge balance (25b); **CE**: 3.0337; **bytes**: 10174; **Δ**: no effect (weights already balanced at this scale)
- **variant**: + per-row 2nd stage on `emb`; **CE**: **2.6769**; **bytes**: 11964 (+18 %); **Δ**: **−0.36 nat of the 0.78**

**Scope correction (found by the measurement):** the row-block Hadamard in
`quant_per_row` mixes rows, so a per-row stage count is only consistent where
`rotate_rows=False` — the `emb` table (and any other lookup table). For the
2-D matrices with row rotation, use the global `stages` on the *whole* matrix
or rotate by columns only. The 4× rule on `contrib` is unchanged.

## Budget curve (300 steps, wd 1e-3, `--sweep`): emb rows given a 2nd trit stage

- **rows @2 stages**: 0 (today); **CE**: 4.1109; **bytes**: 10174; **Δ bytes**: —
- **rows @2 stages**: 32; **CE**: 3.3955; **bytes**: 10494; **Δ bytes**: +3 %
- **rows @2 stages**: 64; **CE**: 3.2758; **bytes**: 10814; **Δ bytes**: +6 %
- **rows @2 stages**: **128**; **CE**: **3.1006**; **bytes**: 11454; **Δ bytes**: **+13 %**
- **rows @2 stages**: 256; **CE**: 3.1149; **bytes**: 12734; **Δ bytes**: +25 % (saturates: next gain needs a 3rd stage)

Half of the `emb` rows carry almost all of the recoverable loss (−1.0 of the
2.3 nat quantisation cost for +13 % bytes). The 4× rule picks 81 rows
(CE 3.153) — conservative; the budgeted form `rows2 = min(len, 256)` by
descending contribution is the practical knob. Pick the point on the curve by
the byte budget, not by the rule.

## Minimal diff (fits the existing `quant_per_row(stages=…)` — a per-row stage count)

`quant_per_row` already implements residual stages; mixed precision is a
**per-row** stage count instead of a global one: rows whose contribution
(Fisher-weighted residual at the stage-1 scale) exceeds 4× the smallest get a
second trit stage, the rest stay at one stage. Volume = `(r + k)·c` trits,
`k` = number of two-stage rows.

```python
def quant_per_row_mixed(W, contrib, use_had=True, rotate_rows=True):
    par1, Q1 = quant_per_row(W, bits=2, use_had=use_had, rotate_rows=rotate_rows)  # stage 1 for all
    two = contrib > 4 * contrib.min()                 # 4× rule (bit_swap_improves_iff)
    idx = np.flatnonzero(two)
    if len(idx) == 0: return par1, Q1
    R = W.astype(np.float64) - dequant_per_row(par1, Q1)       # stage-1 residual
    par2, Q2 = quant_per_row(R[idx], bits=2, use_had=False, rotate_rows=False)
    par1["rows2"] = idx.tolist(); par1["par2"] = par2          # dequant adds Q2 rows back
    return par1, np.concatenate([Q1, Q2])
```

`dequant_per_row`: add `R[idx] += Q2 * par2["scales"][:, None]` before the
inverse Hadamard. Export-only: training is untouched (trajectory-neutral).

## Ready-made regression test (numbers verified, run standalone first)

```python
import numpy as np
def alloc_bits(contrib, budget):
    b = np.full(len(contrib), budget // len(contrib)); rem = budget - b.sum()
    for _ in range(rem): b[np.argmax(contrib * 4.0 ** -b)] += 1
    while True:
        c = contrib * 4.0 ** -b; i, j = int(np.argmax(c)), int(np.argmin(c))
        if b[j] <= 1 or not (4 * c[j] < c[i]): return b
        b[i] += 1; b[j] -= 1
def test_alloc_bits_equal_budget_lower_error():
    rng = np.random.default_rng(1); E = rng.lognormal(0.0, 1.5, 512)
    b = alloc_bits(E, 1024)
    assert b.sum() == 1024 and b.min() >= 1 and b.max() <= 6
    assert (E * 4.0 ** -b).sum() < 0.80 * (E * 0.25).sum()   # 0.189 measured (stationary loop)
```

## Minimal diff

```python
def alloc_bits(contrib: np.ndarray, budget: int) -> np.ndarray:   # contrib = fisherErr per row at s*
    b = np.full(len(contrib), budget // len(contrib)); rem = budget - b.sum()
    for _ in range(rem): b[np.argmax(contrib * 4.0 ** -b)] += 1
    while True:                                                    # 4× water-filling
        c = contrib * 4.0 ** -b; i, j = int(np.argmax(c)), int(np.argmin(c))
        if b[j] <= 1 or not (4 * c[j] < c[i]): return b
        b[i] += 1; b[j] -= 1
```

Store `bits` per row in the quant params (`dequant_per_row` already reads
`par`); regression test: CE of the exported model ≤ uniform-2-bit CE at equal
`sum(bits)·rows`, and `bytes(export)` unchanged.

## Extending beyond `emb`: drop the row rotation (`--cols-only`, 300 steps, wd 1e-3)

- **variant**: uniform trits; **CE**: 4.1109; **bytes**: 10174; **Δ bytes**: —; **Δ CE per +kB**: —
- **variant**: emb only, 128 rows @2; **CE**: 3.1006; **bytes**: 11454; **Δ bytes**: +1280; **Δ CE per +kB**: −0.79 /kB
- **variant**: all tables, no row rotation, 579 rows @2; **CE**: **2.9475**; **bytes**: 14040; **Δ bytes**: +3866; **Δ CE per +kB**: −0.30 /kB

Removing the row-block Hadamard makes per-row stages valid on the 2-D matrices
too and recovers a further −0.15 nat, but at ~2.6× worse CE-per-byte than the
`emb`-only step. Order of adoption: (1) `emb`-only, +13 % bytes; (2) if bytes
allow, `--cols-only` on the remaining tables; keep the row rotation for
everything that stays at one stage.

## Exact patch against the current `quantize_model` / `dequant_per_row` (emb-only step 1)

```python
# quantize_model — after `par, Q = quant_per_row(W, ...)`, before `par["Q"] = Q`:
if name == "emb" and HAGI_EMB_ROWS2 > 0:                       # per-row 2nd stage, emb only
    R = W - dequant_per_row(par, Q)                            # stage-1 residual, original space
    contrib = (R ** 2).sum(1); idx = np.argsort(-contrib)[:HAGI_EMB_ROWS2]
    par2, Q2 = quant_per_row(R[idx], bits=bits, use_had=use_had, rotate_rows=False)
    par["rows2"] = idx.tolist(); par["par2"] = par2            # dequant adds these rows back
    Q = np.concatenate([Q, Q2])                                # bytes: Q.size already counts both
# dequant_per_row — right before `if par["use_had"]:` (stage-1 sum already in R):
if "rows2" in par:
    R[par["rows2"]] += dequant_per_row(par["par2"], Q[par["shape"][0] * par["stages"]:])
```

`HAGI_EMB_ROWS2 = 128` (half of the 256 rows: the knee of the measured curve,
−1.0 of 2.3 nat for +13 % bytes). `HAGI_EMB_ROWS2 = 0` disables; export-only,
training untouched. Regression test = `scripts/ab_export_quant.py --steps 60`
row "mixed-precision rows" ≤ "trits no-gauge" − 0.3 nat.
