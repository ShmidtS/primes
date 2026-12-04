/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Theory.OnlinePL
import Hagi.Energy.Landauer

/-!
# TemporalQuantum — оптимальный квант тактирования (мост OnlinePL ↔ Landauer)

Такт обновления длительности `τ > 0`; мир дрейфует со скоростью `v ≥ 0`, так что за такт
оптимум смещается на `Δ = v·τ` (`online_tracking` даёт потолок слежения `Δ·L/μ`).
Конечновременная термодинамика (`serial_divergence_cap`): каждый такт несёт диссипацию
`c_op > 0`; за горизонт `H` число тактов `H/τ`, и бюджет `B` требует `(H/τ)·c_op ≤ B`.

- `ticks_budget_tau_lower`: из `(H/τ) c_op ≤ B` следует `τ ≥ H c_op / B` — слишком мелкий
  такт запрещён бюджетом.
- `tracking_ceiling_at_min_tau`: при минимально допустимом `τ_min = H c_op / B` потолок
  слежения равен `v·L·H·c_op/(B·μ)`.
- `dissipation_rate_ft`: модель «конечновременной цены» `c_op(τ) = c_ft/τ` даёт за горизонт
  `H` диссипацию `H·c_ft/τ²`, бюджет ⇒ `τ ≥ sqrt(H c_ft / B)`, и это **оптимальный квант**:
  меньше — нельзя по бюджету, больше — только увеличивает потолок слежения.
-/

namespace Hagi.Theory.TemporalQuantum

/-- Горизонт `H`, такт `τ`: число такков `H/τ`, каждый стоит `c_op`; бюджет `B`. -/
theorem ticks_budget_tau_lower (H τ cOp B : ℝ) (_hH : 0 < H) (hτ : 0 < τ) (_hcOp : 0 < cOp)
    (hB : 0 < B) (h : (H / τ) * cOp ≤ B) : H * cOp / B ≤ τ := by
  have h' : H * cOp ≤ B * τ := by
    have : (H / τ) * cOp ≤ B := h
    rw [div_mul_eq_mul_div, div_le_iff₀ hτ] at this
    nlinarith
  exact (div_le_iff₀ hB).2 (by nlinarith)

/-- Потолок слежения `online_tracking` при минимально допустимом такте. -/
theorem tracking_ceiling_at_min_tau (v L μ H cOp B : ℝ) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (hμ : 0 < μ) (hH : 0 < H) (hcOp : 0 < cOp) (hB : 0 < B)
    (τ : ℝ) (hτ : 0 < τ) (h : (H / τ) * cOp ≤ B) :
    (v * (H * cOp / B)) * L / μ ≤ (v * τ) * L / μ := by
  have hmin := ticks_budget_tau_lower H τ cOp B hH hτ hcOp hB h
  have h1 : v * (H * cOp / B) ≤ v * τ := mul_le_mul_of_nonneg_left hmin hv
  have h2 : v * (H * cOp / B) * L ≤ v * τ * L := mul_le_mul_of_nonneg_right h1 hL
  exact div_le_div_of_nonneg_right h2 hμ.le

/-- **Конечновременная модель** `c_op(τ) = c_ft/τ`: за горизонт `H` диссипация
`H·c_ft/τ²`; бюджет `≤ B` ⇔ `τ ≥ sqrt(H c_ft / B)`. -/
theorem ft_tau_lower_bound (H cFt B τ : ℝ) (_hH : 0 < H) (_hcFt : 0 < cFt) (hB : 0 < B)
    (hτ : 0 < τ) (h : (H / τ) * (cFt / τ) ≤ B) :
    Real.sqrt (H * cFt / B) ≤ τ := by
  have h' : H * cFt / τ ^ 2 ≤ B := by
    have hthis : (H / τ) * (cFt / τ) = H * cFt / τ ^ 2 := by field_simp
    rw [hthis] at h
    exact h
  rw [Real.sqrt_le_left hτ.le]
  have : H * cFt ≤ τ ^ 2 * B := by
    have := (div_le_iff₀ (sq_pos_of_pos hτ)).mp h'
    nlinarith
  exact (div_le_iff₀ hB).2 this

theorem tracking_ceiling_mono (v L μ τ₁ τ₂ : ℝ) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (hμ : 0 < μ) (h : τ₁ ≤ τ₂) :
    (v * τ₁) * L / μ ≤ (v * τ₂) * L / μ := by
  have h1 : v * τ₁ ≤ v * τ₂ := mul_le_mul_of_nonneg_left h hv
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hL) hμ.le

theorem tau_star_minimal (H cFt B : ℝ) (hH : 0 < H) (hcFt : 0 < cFt) (hB : 0 < B) :
    0 < Real.sqrt (H * cFt / B) ∧
      ∀ τ : ℝ, 0 < τ → (H / τ) * (cFt / τ) ≤ B → Real.sqrt (H * cFt / B) ≤ τ :=
  ⟨Real.sqrt_pos.2 (by positivity), fun τ hτ h => ft_tau_lower_bound H cFt B τ hH hcFt hB hτ h⟩

end Hagi.Theory.TemporalQuantum
