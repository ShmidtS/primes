# PROPOSAL 22 — маскировка остатка + выборка батча по важности в train_optimal

> Назначение: не тратить backward на позиции, покрытые ExactBypass, и выбирать окна с оптимальной propensity.
> Источник истины: код (train_optimal в optimal_lm.py) и доказательства модулей `Hagi/Theory/ResidualMasking.lean` и `Hagi/Probability/MirrorHedgeMWU.lean`.

## Постановка

**Алгоритм меняется: ДА — два локальных изменения в `train_optimal` (optimal_lm.py).**

`HagiOptimalLM.train_optimal` обучает каждую позицию с равномерным выбором окон;
позиции, покрытые ExactBypass (p = 1), уже дают CE = 0 и нулевой градиент
логитов (`gradCE_zero_of_onehot`), но их признаки всё ещё прогоняются через
backward. Батч выбирается равномерно, хотя минимизирующая дисперсию
propensity — это `q_b ∝ |ℓ_b|` (`selectedLoss_optimalPropensity_mse`).

## Формулы и якоря Lean

- `gradCE p y c = p c − 1[c = y]`; при one-hot вероятностях каждый градиент
  равен 0 ⇒ обнуление градиентов на покрытых позициях — тождество, а не
  приближение (`ResidualMasking.lean`).
- `masked_saving_frac`: доля сэкономленной работы над градиентом равна `(N − cov)/N`.
- `selectedLoss_optimalPropensity_mse`/`_le`/`_eq_of_mse_eq`: несмещённая
  оценка `g_b / q_b` имеет минимальную дисперсию ровно при `q ∝ |ℓ_b|`;
  `MSE* = B⁻²((Σ‖g_b‖)² − ‖Σ g_b‖²)`.

## Ссылки на код

Минимальный diff (эскиз):

```python
# train_optimal, before the backward pass:
#   mask = (bypass_p >= 1 - 1e-6)           # covered by ExactBypass
#   loss_per_pos = loss_per_pos * (~mask)   # residual masking: gradient 0 anyway
# batch draw:
#   w = np.abs(loss_per_window) + eps        # |ℓ_b| from the previous pass
#   q = w / w.sum()                          # optimal propensity
#   idx = rng.choice(n_windows, size=B, p=q); loss = (loss_b / q[idx]).mean()
```

Честная граница: propensity оптимальна для величин loss *предыдущего*
прохода (устаревает на один шаг); оценка дисперсии верна для текущих
`ℓ_b` только через гарантию MWU (`MirrorHedgeMWU`), а не поточечно.

### Обновление (после того как код вошёл в рабочее дерево)

`bypass_mask` реализован в `optimal_lm.py` (позиции с живой, ни разу не
ошибавшейся записью обхода и числом ≥ `BYPASS_T5_MIN`). Честная граница:
обход добавляет к логиту конечный `boost` (по умолчанию 8), поэтому `p < 1`, и
замаскированный градиент не точно ноль — `masking_residual_boost8`: остаток
равен `σ(−(z+8)) ≤ e⁻⁸ ≈ 3.4e−4`, когда собственный логит модели `z ≥ 0`.
Тождество `gradCE_zero_of_onehot` — это предел `boost → ∞`.

## Статус и условия повторного одобрения

Только теория (PENDING) в части выборки по важности: маскировка остатка
(bypass_mask) реализована в рабочем дереве (не закоммичена); выбор по
важности q ∝ | ℓ_b | всё ещё ожидается.
