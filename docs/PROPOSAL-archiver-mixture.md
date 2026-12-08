# PROPOSAL 23 — архиватор: арифметическое кодирование по смеси Hedge

> Назначение: подать на вход арифметического кодера смесь из модели, PPM-3 и zlib с весами Hedge.
> Источник истины: код (archiver.py, ступень смешивания) и доказательства модуля `Hagi/Information/MixtureCoding.lean`.

## Постановка

**Алгоритм меняется: ДА — `hagi/models/archiver.py` (ступень смешивания).**

`archiver.py` подаёт арифметическому кодеру только вероятности модели и
проигрывает ~25% сценарию `zlib -9` на типичных потоках. Кодирование по смеси
с весами Hedge хуже лучшего эксперта не более чем на `log K + regret` nat/символ.

## Формулы и якоря Lean

- `mixCE_le_best_regret`: `-log Σ w_k p_k ≤ CE_j - log w_j` для каждого эксперта
  с `w_j > 0`.
- `hedge_negLogW_le`: веса Hedge `w_k = e^{-L_k}/Z` дают
  `-log w_j ≤ (L_j - m) + log K`, поэтому CE смеси отличается от кумулятивного
  loss лучшего эксперта не более чем на `log K` nat (regret через
  `MirrorHedge.mwu_sqrt_bound`).

## Ссылки на код

Минимальный diff (эскиз):

```python
# archiver.py: experts = [model_next_prob, ppm3_next_prob, zlib_byte_prob]
# L[k] += -log(p_k[y]) per symbol; w = softmax(-L)  (Hedge, eta = 1)
# p_mix = sum(w[k] * p_k); arithmetic/range coder on p_mix (exact_roundtrip)
```

zlib как эксперт: взять его вероятности литерал/совпадение LZ77 (или
байтовый fallback порядка 0); привязки нет — веса подстраиваются под поток.
