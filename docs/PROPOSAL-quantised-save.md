# PROPOSAL 42 — квантованное сохранение как рабочий путь (ось байт не подключена)

> Назначение: сохранять книгу в квантованном виде и деквантовывать при загрузке, чтобы уменьшить архив и чекпоинт.
> Источник истины: факт от код-агента (quantize_model не вызывается из save и архиватора), доказательства модуля `Hagi/Budget/ResidualVQ.lean` и DecisionRule.quant_pays_iff, измерения scripts/ab_quant_cycles.py.

## Постановка

Факт от код-агента (19ce2fe): `quantize_model` вызывается только из
`choose_emb_rows2`, мёртвого `ef21_qat` и `arch_bench` — **не из `save()` или
архиватора**; живая модель — float32. Значит, всё из 29/29c/29d/41 улучшает
бенчмарк, а не отгружаемые байты. `IdealModel.ideal_is_bytes_minimization`
говорит, что байты — единственная улучшаемая ось; сегодня этой оси на пути
нет.

### Что

Сохранять книгу как `(Q, scales)` (bits = 4 по умолчанию, 2 опционально) и при
загрузке `dequantize_into` модель fp32 для обучения. Нейтрально для
траектории обучения; архив и чекпоинт уменьшаются.

## Формулы и якоря Lean

Почему это безопасно (`Hagi/Budget/ResidualVQ.lean`)

- `ternCap_idempotent` / `ternCap_fixed_on_levels`: квантованные уровни —
  неподвижные точки квантователя, поэтому повторное квантование
  деквантованных весов даёт тот же `Q`; ошибка цикла — это ошибка одного
  квантования, а не сумма.
- `fisher_optimal_scale`: масштаб — взвешенный оптимум наименьших квадратов;
  f16 его сохраняет (41).

## Измерения

Измерено (`scripts/ab_quant_cycles.py`, 60 шагов, циклы квантование → 10 шагов):

| bits | CE fp32 непрерывно | после одного квантования | после 3 циклов квантование→обучение | архив |
| --- | --- | --- | --- | --- |
| 2 | 2.2485 | 3.0327 (+0.784) | **2.9501 (+0.702)** | 7 772 B |
| 4 | 2.2485 | 2.2860 (+0.0375) | **2.2846 (+0.0362)** | 13 142 B |

Циклы не накапливаются — модель адаптируется к собственному квантователю
(QAT бесплатно). При 4 битах книга стоит 13 142 B вместо 87 464 B fp32 (−85 %)
за +0.036 nat.

### Честная граница (`DecisionRule.quant_pays_iff`)

По MDL квантованное сохранение окупается, только когда `N < N* = 8·ln 2·ΔB/ΔCE`.
При 4 битах на игрушечной модели `N* ≈ 11.4 MB`; живая книга — 78 MB, поэтому
**один MDL за это не платит** (5e-3 nat сэкономлено против 0.036 потеряно;
`quant_not_pays_of_large_book`). Предложение оправдано *ограничением объёма*
из `IdealModel` (минимум байт при том же качестве — бюджет памяти/инференса),
а не MDL; задайте этот бюджет явно (`MAX_MODEL_BYTES`), и правило `N*`
покажет, когда оба согласны.

## Ссылки на код

Патч:

```python
# unified.save(): after the float32 checkpoint (kept as the fallback for one cycle)
if QUANTISED_SAVE:
    q, nb = quantize_model(self.model, bits=QUANT_BITS, use_had=True)   # 41: f16 scales
    np.savez(path.with_suffix(".q.npz"), **{f"{n}|Q": p["Q"] for n, p in q.items()},
             **{f"{n}|s": p["scales"] for n, p in q.items()}, meta=np.array([nb]))
# load(): if .q.npz exists -> rebuild par dicts -> dequantize_into(self.model, q)
```

### Тест

```python
def test_quantised_save_roundtrips_and_does_not_accumulate():
    q, nb = quantize_model(m, bits=4); dequantize_into(m, q); c1 = ce(m)
    for _ in range(3): q, _ = quantize_model(m, bits=4); dequantize_into(m, q); train(10)
    assert ce(m) <= c1 + 0.01           # measured: 2.2846 <= 2.2860
    assert nb < 0.2 * fp32_bytes        # measured 13 142 vs 87 464
```

## Статус и условия повторного одобрения

Готово к коду (READY): MDL платит только ниже явного бюджета объёма.
