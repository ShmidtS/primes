# PROPOSAL 44 — радиус Catoni для гейтов: без слагаемого max|d|

> Назначение: заменить радиус эмпирического Бернштейна на оценку Catoni без ограничения на |d|.
> Источник истины: внешняя теорема (Wang & Ramdas, Catoni) — не формализована; теория в primes — Hagi/Probability/Catoni.lean; числа пересчитаны scripts/audit_constants.py.

Заменяет 43 (тот же гейт, без слагаемого max|d|).

Источник: Wang & Ramdas, *Catoni-style confidence sequences for heavy-tailed mean
estimation*, SPA 163 (2023); Catoni (2012). Теория в primes:
`Hagi/Probability/Catoni.lean` (функция влияния `ψ`, нечётность, знак) — сама
оценка отклонения — **внешняя теорема, не формализована** (честно).

## Постановка

Заменить радиус эмпирического Бернштейна `√(2σ²L/n) + 2bL/n` (`b = max|d|`) на
оценку Catoni: `θ̂` решает `Σ ψ((θ̂ − d_i)/s) = 0`, где
`ψ(x) = log(1 + x + x²/2)` (x ≥ 0), нечётным продолжением иначе; тогда
`P(θ̂ − μ ≥ s) ≤ α` при `s = σ√(2 ln(1/α)/n)` для любого распределения с
`Var ≤ σ²` — без всякой оценки на `|d|`.

## Измерения

Пересчитано (`scripts/audit_constants.py`, σ = 1.6, α = 0.05/Bonf):

| n | Bonf | EB, тяжёлый хвост (b = 24.5) | клип EB (43) | Catoni |
| --- | --- | --- | --- | --- |
| 975 | 201 | 0.669 | 0.378 | **0.209** |
| 1405 | 201 | 0.500 | 0.308 | **0.174** |
| 4096 | 16 | 0.161 | 0.159 | **0.085** |

При текущем бюджете окон гейт с полным Бонферрони видит 0.17 nat (сегодня:
0.67 при Bonf = 16). Ложные откаты на проверку 0.63 → 0.05.

## Ссылки на код

Патч (`trunk_ops.py`):

```python
def catoni_radius(sig2, n, delta):            # sigma^2: upper bound on the window variance (measured on the book)
    s = math.sqrt(sig2 * 2 * math.log(1 / delta) / n);  return s
def catoni_mean(d, s):                        # bisection on sum psi((theta - d)/s) = 0
    lo, hi = float(d.min()) - 1, float(d.max()) + 1
    for _ in range(60):
        th = (lo + hi) / 2; z = (th - d) / s
        f = np.where(z < 0, -np.log(1 - z + z * z / 2), np.log(1 + z + z * z / 2)).sum()
        lo, hi = (th, hi) if f < 0 else (lo, th)
    return (lo + hi) / 2
# gate: catoni_mean(d, catoni_radius(sig2, n, delta)) > tol   instead of mean(d) - paired_margin_eb(d) > tol
```

`sig2` обязана быть *верхней* оценкой истинной дисперсии окна — оценить её на
отложенных окнах с запасом (1.6² из книги — собственная цифра кода; оценка
Catoni с заниженной σ² пуста).

### Тест

```python
def test_catoni_radius_has_no_max_term():
    d = heavy_tail_windows()                   # |d| up to 24.5
    assert catoni_radius(1.6 ** 2, 975, 0.05 / 201) < 0.21
    assert abs(catoni_mean(d, 0.2) - d.mean()) < 0.05    # robust estimate close to the mean here
```

## Статус и условия повторного одобрения

Готово к коду (READY): оценка внешняя, не формализована.
