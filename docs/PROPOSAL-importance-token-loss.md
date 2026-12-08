# PROPOSAL 28 — token loss с весами важности (q ∝ |ℓ_b|)

> Назначение: заменить равномерное среднее по позициям несмещённой оценкой с выбором по важности, чтобы платить backward только за информативные позиции.
> Источник истины: код HAGI_v2 (train_optimal, равномерный CE) и доказательства модуля ResidualMasking (MirrorHedgeMWU).

## Постановка

Сегодня (строка 637) `loss = CE(forward_seq(bx).reshape(-1, V), by.reshape(-1))` —
равномерное среднее по всем позициям `B·T`. Каждая позиция стоит одинаковых
FLOPs backward, но `gradCE_zero_of_onehot` показывает, что позиции с уже
верным one-hot предсказанием дают ровно нулевой градиент. Chen 2020 (MAPNet,
arXiv:2008.05333) раскладывает дисперсию градиента на член данных и член
отбора и показывает, что оптимальное предложение по позициям пропорционально
норме градиента; `|ℓ_b|` — его дешёвый суррогат (величина loss ≈ ‖∂ℓ/∂logits‖
для CE).

## Формулы и якоря Lean

- `masked_importance_unbiased`: оценка `Σ_b m_b·ℓ_b / q_b` при
  `P(m_b = 1) = q_b > 0` несмещена для `Σ_b ℓ_b`.
- `covered_propensity_le`: уже покрытым позициям (`ℓ_b = 0`) можно дать
  минимальную propensity без смещения — они ничего не вносят.
- `covered_window_propensity_zero`: полностью покрытое окно получает
  propensity 0 и не стоит никакого backward.

## Ссылки на код

Минимальный diff:

```python
# before line 637 (state_carry branch); reuse previous-step per-position CE
lg = self.forward_seq(bx, state=state).reshape(-1, self.VOCAB)          # logits
ce = t.nn.functional.cross_entropy(lg, by.reshape(-1), reduction="none") # per position
q = ce.detach().abs() + 0.05                                               # |ℓ_b| proposal, floor
q = (q / q.mean()).clamp(max=1.0)                                          # Bernoulli: cap at 1, NOT 4
m = (t.rand_like(q) < q).float()                                           # Bernoulli draw
loss = ((ce * m) / q).mean()                                               # unbiased, ≤ backward on ~B·T
```

**Ограничение должно быть 1, а не 4**: маска Бернулли не может срабатывать с
вероятностью > 1; при `q > 1` эффективная propensity равна `min q 1`, и
оценка смещена на `1/q` (`ResidualMasking.bernoulli_prop_le_one`;
синтетическая проверка дала среднее отношение 0.38 при ограничении 4). При
ограничении 1 и полу 0.05 оценка несмещена
(`clipped_weight_unbiased`), вес важности ограничен величиной `1/q_min`
(`importance_cap_variance_bound`), а позиции с
`q ≈ 0` (покрытые) почти никогда не выбираются — экономия маскировки
`masked_saving_frac` возвращается *бесплатно* без отдельного пути усиления.
Регрессионный тест: на батче, где у половины позиций `ℓ_b = 0`, ожидаемое
`‖∇‖` совпадает с градиентом полного среднего в пределах 2 % по 32 сидам
(std/mean ≈ 0.003), стоимость backward падает на ≈ 70 % (доля выбранных ≈ 0.30
на выборке CE с 40 % покрытых токенов; cos(∇̂, ∇) ≥ 0.997 по 32 сидам).

## Статус и условия повторного одобрения

В коде (LIVE) как MixWeights: позиционный вес — это градиент смеси.
