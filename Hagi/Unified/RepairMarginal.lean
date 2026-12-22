/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Unified.RepairShare
import Hagi.Unified.RepairShareOpt

/-!
# RepairMarginal — профиль `share` выравнивает предельную отдачу байта ремонта

Модель `RepairShare`: остаток домена `resid c Δ x = Δ·(1 − c·√x)`. Предельная отдача байта
(минус производная остатка) равна `m(Δ, x) = c·Δ / (2·√x)`. На профиле водонапорения
`x_i = share c Δ_i r = ((1 − r/Δ_i)/c)²` (активные, `r < Δ_i`) все предельные отдачи равны
**одному и тому же** `λ = c² / (2·(1 − r/Δ_i)·… )` — точнее `m_i = c²Δ_i / (2(1 − r/Δ_i))`… нет:
`√x_i = (1 − r/Δ_i)/c` ⇒ `m_i = cΔ_i / (2·(1 − r/Δ_i)/c) = c²Δ_i² / (2(Δ_i − r))`. Это **не**
константа по `i` — значит water-filling минимax по остатку не выравнивает предельные
отдачи; закон предельной ценности (MarginalValueKKT) здесь неприменим напрямую: цель
`max_i resid_i` не сепарабельна. Ниже — точная формула предельной отдачи на профиле `share` и критерий
её совпадения по двум доменам (для калибровки `c` по измеренной nat/byte).
-/

namespace Hagi.Unified.RepairMarginal

open Hagi.Unified.RepairShare

/-- Предельная отдача байта в модели `resid` при доле `x > 0`. -/
noncomputable def margYield (c Δ x : ℝ) : ℝ := c * Δ / (2 * Real.sqrt x)

theorem margYield_share (c Δ r : ℝ) (hc : 0 < c) (hΔ : 0 < Δ) (hr : r < Δ) :
    margYield c Δ (share c Δ r) = c ^ 2 * Δ ^ 2 / (2 * (Δ - r)) := by
  have hsub : 0 < 1 - r / Δ := sub_pos.mpr ((div_lt_one hΔ).mpr hr)
  unfold margYield share
  rw [max_eq_right hsub.le]
  have hsqrt : Real.sqrt ((1 - r / Δ) ^ 2 / c ^ 2) = (1 - r / Δ) / c := by
    rw [← div_pow, Real.sqrt_sq (div_nonneg hsub.le hc.le)]
  rw [hsqrt]
  have h1 : (1 - r / Δ) / c = (Δ - r) / (c * Δ) := by
    field_simp
  rw [h1]
  field_simp

/-- Условие равенства предельных отдач двух активных доменов: `(Δ₁ − Δ₂)·(Δ₁Δ₂ − r(Δ₁+Δ₂)) = 0`.
При разных `Δ` равенство возможно (например `Δ₁ = 1`, `Δ₂ = 10`, `r = 10/11`), поэтому
water-filling **не** является KKT-точкой по предельной отдаче — его цель minimax по остатку,
а не сумма отдач. Формула нужна коду для калибровки `c` по измеренной отдаче nat/byte. -/
theorem margYield_share_eq_iff (c Δ₁ Δ₂ r : ℝ) (hc : 0 < c) (h₁ : 0 < Δ₁) (h₂ : 0 < Δ₂)
    (hr₁ : r < Δ₁) (hr₂ : r < Δ₂) :
    margYield c Δ₁ (share c Δ₁ r) = margYield c Δ₂ (share c Δ₂ r)
      ↔ (Δ₁ - Δ₂) * (Δ₁ * Δ₂ - r * (Δ₁ + Δ₂)) = 0 := by
  rw [margYield_share c Δ₁ r hc h₁ hr₁, margYield_share c Δ₂ r hc h₂ hr₂]
  constructor
  · intro heq
    have hz1 : (2:ℝ) * (Δ₁ - r) ≠ 0 := by positivity
    have hz2 : (2:ℝ) * (Δ₂ - r) ≠ 0 := by positivity
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have heq' : c ^ 2 * Δ₁ ^ 2 * (2 * (Δ₂ - r)) = c ^ 2 * Δ₂ ^ 2 * (2 * (Δ₁ - r)) :=
      (div_eq_div_iff hz1 hz2).mp heq
    ring_nf at heq'
    have hk : (2:ℝ) * c ^ 2 * Δ₁ ^ 2 * (Δ₂ - r) = (2:ℝ) * c ^ 2 * Δ₂ ^ 2 * (Δ₁ - r) := by
      nlinarith [heq']
    have hk2 : Δ₁ ^ 2 * (Δ₂ - r) = Δ₂ ^ 2 * (Δ₁ - r) :=
      (mul_left_cancel₀ (by positivity : (2:ℝ) * c ^ 2 ≠ 0) (by nlinarith [hk]))
    nlinarith [hk2]
  · intro h
    have hkey : Δ₁ ^ 2 * (Δ₂ - r) = Δ₂ ^ 2 * (Δ₁ - r) := by nlinarith [h]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have hz1 : (2:ℝ) * (Δ₁ - r) ≠ 0 := by positivity
    have hz2 : (2:ℝ) * (Δ₂ - r) ≠ 0 := by positivity
    apply (div_eq_div_iff hz1 hz2).2
    nlinarith [hkey]

/-- **Обращение `margYield_share`**: по измеренной предельной отдаче `m` и профилю
`(Δ, r)` восстанавливается `c`. Формула калибровки `c` в коде ремонта (TO-CODE 52). -/
theorem c_hat_of_marginal_yield (c Δ r m : ℝ) (hc : 0 < c) (hΔ : 0 < Δ) (hr : r < Δ)
    (hm : m = c ^ 2 * Δ ^ 2 / (2 * (Δ - r))) :
    Real.sqrt (2 * m * (Δ - r)) / Δ = c := by
  rw [hm]
  have hpos : 0 < 2 * (Δ - r) := by linarith
  have h1 : 2 * (c ^ 2 * Δ ^ 2 / (2 * (Δ - r))) * (Δ - r) = c ^ 2 * Δ ^ 2 := by
    field_simp
  rw [h1, show c ^ 2 * Δ ^ 2 = (c * Δ) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hc.le hΔ.le)]
  exact mul_div_cancel_right₀ _ (ne_of_gt hΔ)
end Hagi.Unified.RepairMarginal
