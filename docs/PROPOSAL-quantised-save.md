# PROPOSAL 42 — Quantised save as the working path (the bytes axis is not wired)

Fact from the code agent (19ce2fe): `quantize_model` is called only from
`choose_emb_rows2`, the dead `ef21_qat` and `arch_bench` — **not from `save()` or
the archiver**; the live model is float32. Everything of 29/29c/29d/41 therefore
improves a bench, not the shipped bytes. `IdealModel.ideal_is_bytes_minimization`
says bytes are the one improvable axis; today that axis is not on the path.

## What

Save the book as `(Q, scales)` (bits = 4 default, 2 optional) and on load
`dequantize_into` an fp32 model for training. Trajectory-neutral for training;
the archive and the checkpoint shrink.

## Why it is safe (`Hagi/Budget/ResidualVQ.lean`)

- `ternCap_idempotent` / `ternCap_fixed_on_levels`: quantised levels are fixed
  points of the quantiser, so re-quantising dequantised weights gives the same
  `Q`; the error of a cycle is the error of one quantisation, not a sum.
- `fisher_optimal_scale`: the scale is the weighted least-squares optimum; f16
  keeps it (41).

## Measured (`scripts/ab_quant_cycles.py`, 60 steps, cycles of quantise → 10 steps)

- **bits**: 2; **CE fp32 continuous**: 2.2485; **after one quantise**: 3.0327 (+0.784); **after 3 quantise→train cycles**: **2.9501 (+0.702)**; **archive**: 7 772 B
- **bits**: 4; **CE fp32 continuous**: 2.2485; **after one quantise**: 2.2860 (+0.0375); **after 3 quantise→train cycles**: **2.2846 (+0.0362)**; **archive**: 13 142 B

Cycles do not accumulate — the model adapts to its own quantiser (QAT for free).
At 4 bits the book costs 13 142 B instead of 87 464 B fp32 (−85 %) for +0.036 nat.

## Honest boundary (`DecisionRule.quant_pays_iff`)

By MDL the quantised save pays off only when `N < N* = 8·ln 2·ΔB/ΔCE`. At 4 bits
on the toy model `N* ≈ 11.4 MB`; the live book is 78 MB, so **MDL alone does not
pay for it** (5e-3 nat saved vs 0.036 lost; `quant_not_pays_of_large_book`). The
proposal is justified by the *volume constraint* of `IdealModel` (minimum bytes
at equal quality — the memory/inference budget), not by MDL; state that budget
explicitly (`MAX_MODEL_BYTES`) and the rule `N*` tells when both agree.

## Patch

```python
# unified.save(): after the float32 checkpoint (kept as the fallback for one cycle)
if QUANTISED_SAVE:
    q, nb = quantize_model(self.model, bits=QUANT_BITS, use_had=True)   # 41: f16 scales
    np.savez(path.with_suffix(".q.npz"), **{f"{n}|Q": p["Q"] for n, p in q.items()},
             **{f"{n}|s": p["scales"] for n, p in q.items()}, meta=np.array([nb]))
# load(): if .q.npz exists -> rebuild par dicts -> dequantize_into(self.model, q)
```

## Test

```python
def test_quantised_save_roundtrips_and_does_not_accumulate():
    q, nb = quantize_model(m, bits=4); dequantize_into(m, q); c1 = ce(m)
    for _ in range(3): q, _ = quantize_model(m, bits=4); dequantize_into(m, q); train(10)
    assert ce(m) <= c1 + 0.01           # measured: 2.2846 <= 2.2860
    assert nb < 0.2 * fp32_bytes        # measured 13 142 vs 87 464
```
