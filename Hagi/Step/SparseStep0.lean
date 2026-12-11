/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Math.Foundations.Ortho
set_option linter.style.header false

/-!
# Сохранение разреженного шага 0

`sparse_step0`: если энергия хвоста отброшенных роутером
коэффициентов меньше `tol²`, разреженное слияние приближает
плотное слияние в пределах `tol` при любом числе отброшенных ветвей
(оценка хвоста — `gating_tail_bound`).
-/

open Finset Real

namespace Hagi.Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Если `∑ i ∈ sᶜ, c i ^ 2 < tol ^ 2`, то разреженное слияние
отличается от плотного слияния менее чем на `tol`:
`‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖ < tol`. -/
theorem sparse_step0 {v : ι → E} (hv : Orthonormal ℝ v)
    (c : ι → ℝ) (s : Finset ι) (tol : ℝ) (htol : 0 ≤ tol)
    (htail : ∑ i ∈ sᶜ, c i ^ 2 < tol ^ 2) :
    ‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖ < tol := by
  have hgt := Hagi.Foundations.gating_tail_bound hv c s
  have hsq : ‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖ < tol := by
    by_contra hcon
    push Not at hcon
    have hnn : 0 ≤ ‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖ := norm_nonneg _
    have hms : tol * tol ≤ ‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖
        * ‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖ :=
      mul_self_le_mul_self htol hcon
    have hn2 : tol ^ 2 ≤ ‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖ ^ 2 := by
      rw [sq, sq]
      exact hms
    rw [hgt] at hn2
    exact absurd hn2 (not_le.mpr htail)
  exact hsq

end Hagi.Step

