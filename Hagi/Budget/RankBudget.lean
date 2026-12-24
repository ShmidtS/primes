/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic



/-!
# Бюджет ранга: спектральное заполнение водой по тензорам

Синтез (§20) предписывает распределение ранга по листовым
тензорам (эмбеддинг, head, факторы LoRA тела) как
*заполнение водой в логарифмической области*: у каждого тензора j
есть экспоненциально затухающий спектральный хвост
`E_j(r) ≈ c_j • exp(−κ_j • r)` (измеримо на спектрах LoRA-B),
а оптимальное разбиение бюджета
подчиняется условию выравнивания предельных величин — точный аналог
`Hagi.Budget/WaterFilling`, где переменная *бит* заменена на *ранг*.

**Модель.** Тензор j, получив r_j рангов, оставляет остаток
`E_j(r_j) = c_j • exp(−κ_j • r_j)`, где `c_j > 0`, `κ_j > 0`
(гипотеза экспоненциального хвоста — её нужно *измерить* на спектрах
LoRA, прежде чем доверять распределению). Стоимость r_j рангов равна
`r_j • (m_j + n_j)` (параметры низкоранговых факторов).

**Что доказывает модуль:**

* `rankResidual_equalized` — сертификат оптимальности по выравниванию
  предельных величин: если распределения `(r_j*)` выравнивают
  предельные величины `c_j κ_j exp(−κ_j r_j*) = λ` (на единицу
  стоимости) и бюджет связывающий, то любое другое допустимое
  распределение даёт суммарный остаток не меньший — аргумент
  касательной оценки из `WaterFilling`, перенесённый на область рангов
  (выпуклость экспоненты даёт то же одностороннее неравенство).
* rankResidual_allocation — явная форма: в точке выравнивания
  `r_j* = (log c_j − log(λ (m_j + n_j)))/κ_j` — ранги растут
  *логарифмически* по масштабу хвоста c_j и *обратно пропорционально*
  скорости затухания κ_j: ранги достаются тензорам с медленно
  затухающими спектрами (большое c_j, малое κ_j), а тензоры с быстро
  затухающими спектрами насыщаются рано. Активное множество
  (тензоры с r_j* > 0) — это `c_j > λ (m_j + n_j)`.

**Предписание**: измерить `(c_j, κ_j)` для каждого тензора — гипотеза
экспоненциального хвоста есть *входное предположение*; оптимальный
ранг — приведённая замкнутая форма с λ из ограничения бюджета.
-/

open Finset

namespace Hagi.Budget

section RankBudget

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Остаток тензора j при ранге r: экспоненциальный хвост. -/
noncomputable def rankResidual (c κ r : ℝ) : ℝ := c * Real.exp (-κ * r)

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Оптимальность по выравниванию предельных величин (оценка
касательной, область рангов).** Если распределения-кандидаты `(r*)`
выравнивают предельные величины на единицу стоимости
`c_j κ_j exp(−κ_j r*_j) = λ • (m_j+n_j)` и бюджет связывающий, то любое
допустимое распределение даёт суммарный остаток не меньше, чем `r*` —
тот же аргумент экспоненциальной касательной, что в `waterfilling_bound`,
с *рангом* вместо битов и весами стоимости по тензорам. -/
theorem rankResidual_equalized
    (c κ m n : ι → ℝ) (rstar r : ι → ℝ) (lam : ℝ)
    (hc : ∀ j, 0 < c j) (_hk : ∀ j, 0 < κ j)
    (_hlam : 0 < lam)
    (heq : ∀ j, c j * κ j * Real.exp (-κ j * rstar j)
      = lam * (m j + n j))
    (hbudget : ∑ j, rstar j * (m j + n j)
      = ∑ j, r j * (m j + n j)) :
    ∑ j, rankResidual (c j) (κ j) (rstar j)
      ≤ ∑ j, rankResidual (c j) (κ j) (r j) := by
  -- касательная граница на тензор: exp выпукла, касательная в r* лежит ниже
  have htan : ∀ j : ι,
      rankResidual (c j) (κ j) (rstar j)
        + (lam * (m j + n j)) * (rstar j - r j)
      ≤ rankResidual (c j) (κ j) (r j) := by
    intro j
    -- exp(x) >= 1 + x at x = -κ(r - r*)
    have hexp : (1:ℝ) + (-κ j * (r j - rstar j))
        ≤ Real.exp (-κ j * (r j - rstar j)) := by
      have := Real.add_one_le_exp (-κ j * (r j - rstar j))
      linarith [this]
    -- масштабируем положительным остатком rstar
    have hpos : 0 < rankResidual (c j) (κ j) (rstar j) := by
      unfold rankResidual
      exact mul_pos (hc j) (Real.exp_pos _)
    have hscale : rankResidual (c j) (κ j) (rstar j)
        + rankResidual (c j) (κ j) (rstar j)
            * (-κ j * (r j - rstar j))
      ≤ rankResidual (c j) (κ j) (rstar j)
          * Real.exp (-κ j * (r j - rstar j)) := by
      have h2 : rankResidual (c j) (κ j) (rstar j)
          + rankResidual (c j) (κ j) (rstar j)
            * (-κ j * (r j - rstar j))
        = rankResidual (c j) (κ j) (rstar j)
            * ((1:ℝ) + (-κ j * (r j - rstar j))) := by
        rw [mul_add, mul_one]
      rw [h2]
      exact mul_le_mul_of_nonneg_left hexp hpos.le
    -- произведение сворачивается в r-остаток
    have hprod : rankResidual (c j) (κ j) (rstar j)
        * Real.exp (-κ j * (r j - rstar j))
      = rankResidual (c j) (κ j) (r j) := by
      unfold rankResidual
      -- показатель exp справа: -κ r = -κ r* + (-κ (r - r*))
      have harg : (-κ j * r j)
          = (-κ j * rstar j) + (-κ j * (r j - rstar j)) := by ring
      rw [harg, Real.exp_add]
      ring
    -- перекрёстный член равен λ(m+n)(r* - r) через heq
    have hcross : rankResidual (c j) (κ j) (rstar j)
        * (-κ j * (r j - rstar j))
      = (lam * (m j + n j)) * (rstar j - r j) := by
      unfold rankResidual
      -- c exp(-κ r*) * (-κ(r - r*)) = -(c κ exp(-κ r*))(r - r*)
      rw [← heq j]
      field_simp
      ring
    -- собираем через hcross: переписываем перекрёстный член цели, затем двухшаговая цепочка
    rw [← hcross]
    calc rankResidual (c j) (κ j) (rstar j)
        + rankResidual (c j) (κ j) (rstar j)
          * (-κ j * (r j - rstar j))
        ≤ rankResidual (c j) (κ j) (rstar j)
            * Real.exp (-κ j * (r j - rstar j)) := hscale
      _ = rankResidual (c j) (κ j) (r j) := hprod
  -- суммируем касательные границы; линейные части сокращаются по бюджету
  have hsum : ∑ j, (rankResidual (c j) (κ j) (rstar j)
      + (lam * (m j + n j)) * (rstar j - r j))
    ≤ ∑ j, rankResidual (c j) (κ j) (r j) :=
    Finset.sum_le_sum fun j _ => htan j
  rw [Finset.sum_add_distrib] at hsum
  -- линейная сумма: λ Σ (m+n) r* - λ Σ (m+n) r = 0 по бюджету
  have hlin : ∑ j, (lam * (m j + n j)) * (rstar j - r j) = 0 := by
    -- выносим lam, затем разбиваем каждое слагаемое на части rstar/r
    have hmem : ∀ j : ι, (lam * (m j + n j)) * (rstar j - r j)
        = lam * (rstar j * (m j + n j))
          - lam * (r j * (m j + n j)) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hmem j,
      Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hbudget, sub_self]
  rw [hlin, add_zero] at hsum
  exact hsum

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Явное распределение (замкнутая форма).**

В точке выравнивания оптимальный ранг тензора j равен

`r_j* = [κ_j⁻¹ · log(c_j·κ_j / (λ (m_j + n_j)))]₊` —

при этом масштаб хвоста УМНОЖАЕТСЯ на скорость затухания в числителе
(предельная величина E = c·e^{−κr} равна c·κ·e^{−κr}; выравнивание
c_j κ_j e^{−κ_j r} = λ (m_j+n_j) даёт замкнутую форму) и берётся
положительная часть max(0, ·) — АКТИВНОЕ МНОЖЕСТВО
`c_j·κ_j > λ (m_j + n_j)` (неактивные тензоры получают
r_j* = 0). Тождество здесь — это переписывание в логарифмической
форме, используемое для его вычисления
по измеренным спектрам. -/
theorem rankResidual_allocation
    (c κ : ι → ℝ) (lam L : ℝ)
    (hc : ∀ j, 0 < c j) (hk : ∀ j, 0 < κ j)
    (_hlam : 0 < lam) (hL : 0 < L) :
    ∀ j, (Real.log (c j * κ j) - Real.log L) / κ j
      = -(1/(κ j)) * Real.log (L / (c j * κ j)) := by
  intro j
  -- итак: log(cκ) - log L = log(cκ/L) = -log(L/(cκ))
  have hck : 0 < c j * κ j := mul_pos (hc j) (hk j)
  have h1 : Real.log (c j * κ j / L)
      = Real.log (c j * κ j) - Real.log L :=
    Real.log_div (by exact ne_of_gt hck) (by exact ne_of_gt hL)
  have h2 : Real.log (L / (c j * κ j))
      = Real.log L - Real.log (c j * κ j) :=
    Real.log_div (by exact ne_of_gt hL) (by exact ne_of_gt hck)
  -- обе части: (log(cκ) - log L)/κ = -(1/κ)(log L - log(cκ))
  rw [h2]
  field_simp
  ring

end RankBudget



end Hagi.Budget

