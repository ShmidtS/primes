# PROPOSAL 37 — QAT со слагаемым кодового размера на охлаждении

> Назначение: на последних шагах обучения добавлять к CE штраф за энтропию гистограммы уровней весов.
> Источник истины: теория — модуль `Hagi/Information/CodedSizeQAT.lean`; источник идеи — cmix-neif-2.0 §4.3 (96 эпох QAT со слагаемым кодового размера весов как охлаждение скорости обучения).

## Постановка

Что

В последние `cool` шагов `train_optimal` добавить

    loss = CE + lam · Σ_rows H(hist of levels of W_row / scale_row),

с дифференцируемой прокси гистограммы уровней (softmax по уровням 2 бит
`{-3,-1,1,3}·s_row` при температуре 0.25). По умолчанию выключено.

## Формулы и якоря Lean

Почему (доказано)

- `prefixCode_ge_entropy`: Крафт `Σ e^{-ℓ_j} ≤ 1` ⇒ `E[ℓ] ≥ H(p)` (Йенсен по log).
  Энтропия уровней — честная нижняя оценка кодовых байт, так что слагаемое
  минимизирует реальную оценку, а не прокси ради прокси.
- `diffEntropyNormal_mono`: для `N(0,σ²)` энтропия равна `log σ + ½log 2πe`,
  возрастает по `σ` — штраф `−H` есть штраф за размах, в ту же сторону, что
  калибровка масштабов (`GaugeBalance.stock_balance_min`), но выведенный из
  объёма. `FisherRowScore.rowFisherScore_isotropic` говорит, где это
  бесплатно: RMS-нормализованные внутренние входы делают счёт Фишера ∝ ‖e‖²,
  так что сжатие σ там не стоит точности квантования.

## Измерения

Измерено (`scripts/ab_qat_codedsize.py`, 60 шагов, cool = 20, игрушечный домен):

| lam | CE fp32 | CE квантованной | байты экспорта | нижняя оценка кодовых байт (H для 2 бит) |
| --- | --- | --- | --- | --- |
| 0 | 2.2485 | 3.0326 | 10174 | 218 B |
| 3e-3 | 2.2421 | 3.0298 | 10174 | 205 B (−6 %) |
| 1e-2 | 2.2497 | **3.0232** | 10174 | **202 B (−7.3 %)** |

Потолок низок при 2 битах (H ≤ 2 бита/вес, 4 уровня); слагаемое важно при
3–4 битах и для контейнера с энтропийным кодированием. Квантованный CE тоже
улучшается (−0.01 nat при lam = 1e-2): более плоские гистограммы уровней
лучше центрированы и для квантователя первой ступени.

## Ссылки на код

Патч (train_optimal, нейтрально для траектории, пока не включено):

```python
QAT_CODED_LAM = float(os.environ.get("HAGI_QAT_CODED_LAM", "0"))   # 1e-2 = on
QAT_CODED_COOL = int(os.environ.get("HAGI_QAT_CODED_COOL", "20"))  # last N steps
LEVELS = t.tensor([-3., -1., 1., 3.])
def coded_entropy(W, tau=0.25):
    s = W.abs().amax(1, keepdim=True).clamp_min(1e-8) / 3.0
    p = t.softmax(-((W / s).unsqueeze(-1) - LEVELS.to(W.device)).abs() / tau, -1)
    m = p.mean(1); return -(m * (m + 1e-12).log()).sum()
# in the step loop:
if QAT_CODED_LAM > 0 and step >= total - QAT_CODED_COOL:
    loss = loss + QAT_CODED_LAM * sum(coded_entropy(p) for p in matrix_params)
```

### Тест

```python
def test_qat_coded_size_lowers_entropy_bound_not_ce():
    assert bytes_a == bytes_b
    assert H_bound_b < H_bound_a            # measured 218 → 202 B
    assert ce_fp32_b <= ce_fp32_a + 0.01    # measured +0.001
```

## Статус и условия повторного одобрения

Откат (REVERTED): измерено ухудшение CE при неизменных байтах; повторно
одобрять только с энтропийным кодером.
