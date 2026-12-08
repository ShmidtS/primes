# PROPOSAL 38 — пороги как формулы: заменить три константы, лежащие ниже радиуса

> Назначение: заменить три константы, противоречащие правилу решения, их точными формулами.
> Источник истины: правило — доказательства Hagi/Unified/DecisionRule.lean; вывод — DERIVED-CONFIG.md §3; σ² = 1.6 — собственная дисперсия оконного CE кода.

## Постановка

Одно правило (`Hagi/Unified/DecisionRule.lean`): действовать iff `ĝ − radius(n, α) > λ·ΔB`.
Три текущие константы ему противоречат; у каждой есть точная замена
(`docs/DERIVED-CONFIG.md` §3).

| константа | код | проблема | замена |
| --- | --- | --- | --- |
| `ANCHOR_SE_MULT` / `ANCHOR_MIN_WINDOWS` | 4.0 / 32 | 4·SE — не гарантия на конечной выборке; радиус при 32 окнах — 1.5–3.0 nat против допуска 0.25 | гейт по `radius(σ², b, n, α)`; `ANCHOR_MIN_WINDOWS = n*(0.25) = ⌈1/rootT²⌉` = 463 (Bonf 1) … 978 (Bonf 16) |
| `ADAPTER_MIN_GAIN` с `ADAPTER_VAL_WINDOWS = 4096` | 0.005 | radius(4096) = 0.073 ≫ 0.005: выигрыши, неотличимые от шума, проходят | либо `n = n*(0.005) = 764 311` окон, либо `MIN_GAIN = radius(n)` (0.073 при 4096) — гейт уже использует `paired_margin_eb`, нужно сдвинуть только пол |
| `choose_emb_rows2(lam)` | 5e-4 | λ — байтовая цена MDL `8·ln 2 / N`; 5e-4 соответствует N ≈ 11 kB, живая книга ≈ 400 kB → λ завышена ≈ в 36×, выбрано слишком мало строк | `lam = 8 * math.log(2) / len(data)` |

## Ссылки на код

Патч:

```python
# unified.py
ANCHOR_MIN_WINDOWS = "auto"     # n*(tol) from the measured window variance
def _anchor_windows_min(self, tol, alpha=0.05, bonf=WORST_GATE_BONF):
    sig2 = self._window_ce_variance(); A = math.sqrt(2 * sig2 * math.log(2 * bonf / alpha)); B = 2 * self.CE_RANGE * math.log(2 * bonf / alpha)
    return math.ceil(1 / ((-A + math.sqrt(A * A + 4 * B * tol)) / (2 * B)) ** 2)   # ⌈1/rootT²⌉
ADAPTER_MIN_GAIN = "radius"     # floor = paired_margin_eb(d, n_states, delta) already computed by the gate
# optimal_lm.py / unified.choose_emb_rows2
lam = 8 * math.log(2) / max(1, sum(len(self._domain_bytes(n, d)) for n, d in self.domains.items()))
```

Нейтрально для траектории, пока не включено; каждое изменение *ужесточает*
гейт или сдвигает развёртку к большему числу строк второй ступени при том же
сертификате.

### Тест

```python
def test_anchor_windows_match_rootT():
    assert U.Unified._anchor_windows_min(m, 0.25) == 463   # σ² = 1.6, b = 3, Bonf 1
def test_mdl_lambda_inverse_data():
    assert abs(U.lam_mdl(400_000) - 1.386e-5) < 1e-8
```

## Статус и условия повторного одобрения

В коде (LIVE).
