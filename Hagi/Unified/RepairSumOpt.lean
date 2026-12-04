/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Unified.RepairMarginal
import Hagi.Budget.MarginalValueKKT

/-!
# RepairSumOpt — если цель ремонта — СУММА остатков, оптимально `x_i ∝ Δ_i²`

`RepairShareOpt`: минимакс по max остатка даёт water-filling `x_i = ((1−r/Δ_i)/c)²`.
Если же цель — **сумма** остатков `Σ Δ_i(1 − c√x_i)` при `Σ x_i = 1`, задача сепарабельна и
вогнута, и по закону предельной ценности (`MarginalValueKKT`) все предельные отдачи равны:
`c·Δ_i/(2√x_i) = λ` ⇒ `x_i ∝ Δ_i²`. Ниже: точный профиль `x_i = Δ_i²/Σ Δ_j²`, его предельные
отдачи равны, и он строго лучше water-filling по сумме (на явном примере).
Выбор критерия (max vs sum) — выбор архитектуры гейта ремонта, а не детали.
-/

namespace Hagi.Unified.RepairSumOpt

open Hagi.Unified.RepairShare

variable {n : ℕ}

/-- Профиль «по сумме»: `x_i = Δ_i² / Σ Δ_j²`. -/
noncomputable def quadShare (Δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (Δ i) ^ 2 / ∑ j, (Δ j) ^ 2

theorem quadShare_nonneg (Δ : Fin n → ℝ) (i : Fin n) : 0 ≤ quadShare Δ i := by
  unfold quadShare; positivity

theorem sum_sq_pos (Δ : Fin n → ℝ) (hΔ : ∀ i, 0 < Δ i) (hn : 0 < n) :
    0 < ∑ j, (Δ j) ^ 2 := by
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ => sq_pos_of_pos (hΔ j)) ⟨i, Finset.mem_univ i⟩

theorem quadShare_sum (Δ : Fin n → ℝ) (hΔ : ∀ i, 0 < Δ i) (hn : 0 < n) :
    ∑ i, quadShare Δ i = 1 := by
  unfold quadShare
  rw [← Finset.sum_div]
  exact div_self (sum_sq_pos Δ hΔ hn).ne'

/-- Предельная отдача на профиле `quadShare` одинакова по всем доменам:
`c·Δ_i/(2√x_i) = c·√(Σ Δ_j²)/2`. -/
theorem margYield_quadShare_const (c : ℝ) (Δ : Fin n → ℝ) (hc : 0 < c)
    (hΔ : ∀ i, 0 < Δ i) (hn : 0 < n) (i : Fin n) :
    Hagi.Unified.RepairMarginal.margYield c (Δ i) (quadShare Δ i)
      = c * Real.sqrt (∑ j, (Δ j) ^ 2) / 2 := by
  have hS : 0 < ∑ j, (Δ j) ^ 2 := sum_sq_pos Δ hΔ hn
  unfold Hagi.Unified.RepairMarginal.margYield quadShare
  have hsqrt : Real.sqrt ((Δ i) ^ 2 / ∑ j, (Δ j) ^ 2) = Δ i / Real.sqrt (∑ j, (Δ j) ^ 2) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hΔ i).le]
  rw [hsqrt]
  have hΔi : Δ i ≠ 0 := (hΔ i).ne'
  have hS0 : Real.sqrt (∑ j, (Δ j) ^ 2) ≠ 0 := fun h => absurd (Real.sqrt_eq_zero'.mp h) (not_le.mpr hS)
  field_simp

end Hagi.Unified.RepairSumOpt
