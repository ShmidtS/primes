# PROPOSAL 25 — точная калибровка масштабов перед PrimeQuant (arXiv:2611.27889v1)

> Назначение: перед экспортом (и периодически при обучении) точно ребалансировать факторы ранга 1 и нейроны SwiGLU, чтобы сжать динамический диапазон.
> Источник истины: код HAGI_v2 (gauge_balance в optimal_lm.py), доказательства модуля `Hagi/Step/GaugeBalance.lean`, измерения scripts/ab_export_quant.py.

## Постановка

**Алгоритм меняется: ДА — один проход по факторам перед экспортом и периодически во время обучения.**

Некомпактные симметрии масштабирования (LowRankAdapter `B·A`, BigramSkip `B_u·B_v`,
MLA `W_kv_down·[W_uk, W_uv]`, по-нейронно SwiGLU `(W_up,:,j, W_down,j,:)`) позволяют
ланжевеновскому равновесию уплывать вдоль орбиты на бесконечность при малом
weight decay, раздувая динамический диапазон и мешая тернарному квантованию.

## Формулы и якоря Lean

- `rank1_gauge`: `(c•B)·(c⁻¹•A) = B·A` — ребаланс — точное тождество.
- `stock_balance_min` / `stock_balance_attained`: среди `(c·a, b/c)` сумма
  квадратов норм `≥ 2|ab|` с равенством ровно при
  `c = sqrt(|b|/|a|)` — формула из разд. 5.
- `dead_block_out_zero`, `dead_loss_const`: свежий блок роста стартует в
  мёртвом множестве (`W_down = 0`), и его `W_up` получает нулевой градиент,
  пока `W_down` не выйдет из него — прогрев должен быть детерминированным
  сертифицированным шагом.

## Ссылки на код

### 25b. Подключить `gauge_balance` к экспорту (определена, но не вызывается)

HAGI_v2 `0affafb` определяет `gauge_balance(model)` в `optimal_lm.py`, но никто
его не вызывает (`rg "gauge_balance\(" hagi` → только def). Та же судьба, что у
первого `ef21_qat`. Минимальный, нейтральный для траектории diff — калибровка
выполняется на **копии** во время экспорта, обучающие веса не трогаются:


Минимальный diff (эскиз):

```python
def gauge_balance(B, A):            # rank-r factor B·A
    U, s, Vt = np.linalg.svd(B @ A, full_matrices=False)
    r = len(s); U, Vt = U[:, :r], Vt[:r]
    return (U * np.sqrt(s)) , (np.sqrt(s)[:, None] * Vt)   # UᵀU = VVᵀ = diag(s)

def swiglu_balance(W_up, W_down):   # per neuron j
    c = np.sqrt(np.linalg.norm(W_down[j]) / (np.linalg.norm(W_up[:, j]) + 1e-12))
    W_up[:, j] *= c; W_down[j] /= c
```

Запускать `gauge_balance` на каждом факторе и `swiglu_balance` на каждом блоке
непосредственно перед `export_model_prime` и каждые N шагов во время обучения;
изменение логитов должно быть < 1e-12 (регрессионный тест).

```python
def quantize_model(model, bits=4, use_had=True, balance=True):
    if balance:                                   # export-time gauge on a deep copy
        import copy; model = copy.deepcopy(model); model.gauge_balance()
    ...                                           # existing loop unchanged
```

Регрессионный тест (числа проверены по тождеству `rank1_gauge`):

```python
def test_gauge_balance_is_function_preserving():
    m = HagiOptimalLM(d=24, hid=36)                    # any small config
    x = torch.randint(0, 256, (2, 64)); m.eval()
    with torch.no_grad():
        before = m.logits(x); info = m.gauge_balance(); after = m.logits(x)
    assert (after - before).abs().max() < 1e-4         # exact up to fp32 round-off
    assert info["max_log_shift_swiglu"] > 0.1          # it actually rebalanced
    # and the export is tighter: per-row |W| max after balance ≤ before, row-wise
```

## Измерения

Сообщено (прототип, здесь не воспроизводится): ошибка квантования весов −8.8%,
штраф квантования по CE вдвое меньше со слагаемым NTK; доля мёртвой сети 0.70
при λ = 0 против 0.33 при λ = 0.08.

Измерено (scripts/ab_export_quant.py, HAGI_v2, структурированный поток):

| прогон | fp32 | триты без калибровки | триты с калибровкой | уровни клипа (bits=4) без / с | max_log_shift калибровки |
| --- | --- | --- | --- | --- | --- |
| 60 шагов, wd 0 | 2.2485 | 3.0326 | 3.0337 | — | — |
| 60 шагов, bits=4 | 2.2485 | 2.2840 | 2.2840 | 976 / 978 | — |
| 300 шагов, wd 1e-3 | 1.8097 | 4.1109 | 4.1236 | — | swiglu 0.637, bigram 0.046 |

**Ни в одном прогоне нет выигрыша по CE от калибровки и нет сокращения
клип-насыщенных уровней.** Калибровка действительно двигает веса (фактор e^0.64
на SwiGLU), но `_best_mse_scale` (bits=2) и `m/7.5` (bits=4) — *адаптивные
построчные* масштабы, поэтому диапазон строк сжимается вместе с весами, и доля
клипа инвариантна. Механизм `gauge_kills_sat_tail` верен только для
**фиксированного** масштаба; с адаптивными масштабами выигрыш, если он есть,
лежит в динамическом диапазоне между строками (смешивание Адамара), а не в
насыщении.

## Статус и условия повторного одобрения

Принято, не вызывается (UNWIRED): 25b остаётся нейтральной для траектории
страховкой (подключение + тест тождества), а не измеренным выигрышем по CE;
не тратить на неё длинный прогон.
