# PROPOSAL 29 — строки смешанной точности методом 4× заполнения водой

> Назначение: давать вторую ступень квантования строкам с наибольшим вкладом Фишера, а не всем подряд.
> Источник истины: код HAGI_v2 (quant_per_row, quantize_model), доказательства ResidualVQ (fisher_optimal_scale, bit_swap_improves_iff), измерения scripts/ab_export_quant.py.

## Постановка

`quant_per_row` тратит одни и те же `bits` на каждую строку. Строки различаются
тем, во что им обходится ошибка квантования: взвешенный по Фишеру остаток
строки (`fisherErr` с матрицей важности, уже используемой `fisher_opt`) — это её
вклад. HAWQ-V2 (arXiv:1911.03852) показывает, что верная чувствительность — это
*след*, то есть ровно эта суммированная величина, а смешанная точность через
выравнивание вкладов — общий стержень CET 2026, CLADO 2025 и Houache 2026.

## Формулы и якоря Lean

- `fisher_optimal_scale`: при фиксированных уровнях взвешенная ошибка —
  парабола по масштабу с минимумом в `s* = Σ I w q / Σ I q²` — поэтому вклад
  строки `c_i = fisherErr_i(s*)` и есть величина, по которой нужно
  распределять.
- `bit_swap_improves_iff`: при `c_i(b) = c_i·4^{-b}` перенос одного бита из
  строки `j` в строку `i` уменьшает сумму iff `4·c_j < c_i`; распределение
  стационарно, когда все вклады отличаются не более чем в 4×.

### Синтетическая проверка (правило LESSONS: сначала смоделировать, потом предлагать)

Логнормальные вклады (σ = 1.5), 512 строк, бюджет фиксирован на 2 бита/строку
(сид 1): полный цикл 4× заполнения водой (до стационарности) даёт **суммарную
ошибку 0.189× от равномерных 2 бит** при том же размере модели, биты 1–4. Более
ранняя цифра 0.757 получена циклом, останавливавшимся на первой неулучшающей
паре (argmax, argmin) — это была нижняя оценка выигрыша, а не стационарное
распределение.

## Ссылки на код

Минимальный diff (встраивается в существующий `quant_per_row(stages=…)` — счёт ступеней на строку)

`quant_per_row` уже реализует ступени по остатку; смешанная точность — это
счёт ступеней **на строку** вместо глобального: строки, вклад которых
(взвешенный по Фишеру остаток при масштабе первой ступени) превышает 4×
наименьший, получают вторую тернарную ступень, остальные остаются на одной.
Объём = `(r + k)·c` тритов, `k` = число двухступенчатых строк.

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

`dequant_per_row`: добавить `R[idx] += Q2 * par2["scales"][:, None]` перед
обратным Адамаром. Только экспорт: обучение не трогается (нейтрально для
траектории).

### Готовый регрессионный тест (числа проверены, сначала запускать отдельно)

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

### Готовый регрессионный тест (числа проверены, сначала запускать отдельно)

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

### Минимальный diff (распределение бит)

```python
def alloc_bits(contrib: np.ndarray, budget: int) -> np.ndarray:   # contrib = fisherErr per row at s*
    b = np.full(len(contrib), budget // len(contrib)); rem = budget - b.sum()
    for _ in range(rem): b[np.argmax(contrib * 4.0 ** -b)] += 1
    while True:                                                    # 4× water-filling
        c = contrib * 4.0 ** -b; i, j = int(np.argmax(c)), int(np.argmin(c))
        if b[j] <= 1 or not (4 * c[j] < c[i]): return b
        b[i] += 1; b[j] -= 1
```

Хранить `bits` на строку в параметрах квантования (`dequant_per_row` уже читает
`par`); регрессионный тест: CE экспортированной модели ≤ CE при равномерных
2 битах при равном `sum(bits)·rows`, и `bytes(export)` не меняется.

### Точный патч для текущих `quantize_model` / `dequant_per_row` (шаг 1 — только emb)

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

`HAGI_EMB_ROWS2 = 128` (половина из 256 строк: колено измеренной кривой,
−1.0 из 2.3 nat за +13 % байт). `HAGI_EMB_ROWS2 = 0` выключает; только экспорт,
обучение не трогается. Регрессионный тест = `scripts/ab_export_quant.py --steps 60`
строка «строки смешанной точности» ≤ «триты без калибровки» − 0.3 nat.

## Измерения

### Измерено на HAGI_v2 (scripts/ab_export_quant.py, 60 шагов, структурированный поток, CE на holdout)

| вариант | CE | байты | Δ |
| --- | --- | --- | --- |
| fp32 | 2.2485 | — | — |
| триты, равномерно (сегодня) | 3.0326 | 10174 | +0.78 nat |
| + калибровка масштабов (25b) | 3.0337 | 10174 | нет эффекта (веса на этом масштабе уже сбалансированы) |
| + вторая ступень на строку для `emb` | **2.6769** | 11964 (+18 %) | **−0.36 nat из 0.78** |

**Уточнение области действия (найдено измерением):** блочный по строкам
Адамар в `quant_per_row` перемешивает строки, поэтому счёт ступеней на строку
согласован только там, где `rotate_rows=False` — таблица `emb` (и любая другая
таблица поиска). Для двумерных матриц с ротацией строк используйте глобальный
`stages` на *всей* матрице или ротацию только по столбцам. Правило 4× по
`contrib` не меняется.

### Кривая бюджета (300 шагов, wd 1e-3, `--sweep`): строки emb получили вторую тернарную ступень

| строк на 2 ступенях | CE | байты | Δ байт |
| --- | --- | --- | --- |
| 0 (сегодня) | 4.1109 | 10174 | — |
| 32 | 3.3955 | 10494 | +3 % |
| 64 | 3.2758 | 10814 | +6 % |
| **128** | **3.1006** | 11454 | **+13 %** |
| 256 | 3.1149 | 12734 | +25 % (насыщается: следующий выигрыш требует третьей ступени) |

Половина строк `emb` несёт почти всю восстановимую потерю (−1.0 из
2.3 nat цены квантования за +13 % байт). Правило 4× выбирает 81 строку
(CE 3.153) — консервативно; практическая ручка — бюджетная форма
`rows2 = min(len, 256)` по убыванию вклада. Точку на кривой выбирайте по
байтовому бюджету, а не по правилу.

### Расширение за пределы `emb`: убрать ротацию строк (`--cols-only`, 300 шагов, wd 1e-3)

| вариант | CE | байты | Δ байт | Δ CE на +kB |
| --- | --- | --- | --- | --- |
| равномерные триты | 4.1109 | 10174 | — | — |
| только emb, 128 строк на 2 ступенях | 3.1006 | 11454 | +1280 | −0.79 /kB |
| все таблицы, без ротации строк, 579 строк на 2 ступенях | **2.9475** | 14040 | +3866 | −0.30 /kB |

Убирание блочного по строкам Адамара делает ступени на строку корректными и на
двумерных матрицах и даёт ещё −0.15 nat, но при ~2.6× худшем CE-на-байт, чем
шаг «только `emb`». Порядок внедрения: (1) только `emb`, +13 % байт; (2) если
байты позволяют, `--cols-only` на остальных таблицах; ротацию строк сохранить
для всего, что остаётся на одной ступени.

## Статус и условия повторного одобрения

В коде (LIVE).
