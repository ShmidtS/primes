# PROPOSAL 21 — масштабирование дельты EB по числу проверок на текущем holdout

> Назначение: разделить бюджет дельты EB между проверками, которые переиспользуют один хвост holdout.
> Источник истины: код HAGI_v2 (unified.py) и доказательства модуля Hagi/Probability/PairedGain.lean.

## Постановка

**Алгоритм меняется: ДА — один аргумент в двух местах вызова (unified.py:548, :916).**

HAGI_v2 414ede5 (PROPOSAL 13) сертифицирует адаптеры через
`paired_margin_eb(d, n_states, delta = 0.01)`. Оценка — на вызов, на хвосте
holdout. Один и тот же хвост переиспользуется между инджестами, поэтому
вероятность того, что *какая-то* проверка за прогон ложно примет, равна
`M·0.01` (`admit_false_union_le`): пусто после 100 проверок.

## Формулы и якоря Lean

Модуль: `Hagi/Probability/PairedGain.lean`

- `prodPq_union_le_sum`: `P(∃ r, A r) ≤ ∑ α r` для проверок с индивидуальными
  уровнями `α r` на одной выборке.
- `delta_budget_scaled`: при `α r = δ₀ / M` сумма `≤ δ₀` для всякого `M`.

## Ссылки на код

Минимальный diff (эскиз):

```python
# unified.py: keep a per-holdout counter of EB checks
#   self._eb_checks = getattr(self, "_eb_checks", 0) + len(cands)
#   delta = DELTA_BUDGET / max(1, self._eb_checks_planned)   # e.g. 0.01 total
#   paired_margin_eb(before - after, n_states=len(cands), delta=delta)
# reset `_eb_checks_planned` / `_eb_checks` whenever the holdout tail changes
# (new domain appended): the new tail is a fresh sample, the budget restarts.
```

Альтернатива без счётчика: тратить `delta = 0.01 / 2^k` на k-ю проверку
(удваивающийся бюджет — сумма всё равно `≤ 0.01`, учёт проще).

## Статус и условия повторного одобрения

Только теория (PENDING).
