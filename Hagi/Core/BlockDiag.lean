/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false


/-!
# Блочно-диагональное слияние экспертов (эквивалентность шага 0)

Объединённый линейный слой `N` экспертов — это `Matrix.blockDiagonal' W`,
действующий на составленные в стопку состояния `stackStates x`.

* `blockDiagonal'_mulVec_apply` — поблочное действие
    `blockDiagonal' M` на составленный вектор (mulVec-парный результат к
    `Matrix.blockDiagonal'_mul` из Mathlib).
* `step0_equivalence` — в блоке `k` объединённый слой возвращает
    ровно выход эксперта `k` `(W k *ᵥ x k)`: на шаге 0 объединённая
    модель вычисляет ровно `N` независимых экспертов.
-/

namespace Hagi.Core

open Matrix

variable {o : Type*} [Fintype o] [DecidableEq o]

/-- В блоке `k` `blockDiagonal' M *ᵥ v` равно `M k`, применённой
к k-му срезу `v`; вне-диагональные блоки ничего не добавляют. -/
theorem blockDiagonal'_mulVec_apply {m' n' : o → Type*} [∀ i, Fintype (n' i)]
    {α : Type*} [CommSemiring α]
    (M : ∀ i, Matrix (m' i) (n' i) α) (v : (Σ i, n' i) → α) (k : o) (i : m' k) :
    (blockDiagonal' M *ᵥ v) ⟨k, i⟩ = (M k *ᵥ (fun j => v ⟨k, j⟩)) i := by
  simp only [Matrix.mulVec_apply_eq_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Matrix.blockDiagonal'_apply]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j' hj'
    exact Finset.sum_eq_zero fun _ _ => by rw [dite_eq_right hj'.symm, zero_mul]

/-- Составить состояния экспертов `x : ∀ i, m' i → ℝ` в один вектор на
разъединённом объединении `Σ i, m' i` (широкая раскладка состояний объединённой модели). -/
def stackStates {m' : o → Type*} (x : ∀ i, m' i → ℝ) : (Σ i, m' i) → ℝ :=
  fun p => x p.1 p.2

/-- В блоке `k` объединённый линейный слой `blockDiagonal' W`,
применённый к составленным состояниям экспертов, возвращает ровно выход
эксперта `k` `(W k *ᵥ x k) i`. -/
theorem step0_equivalence {m' n' : o → Type*} [∀ i, Fintype (n' i)]
    (W : ∀ i, Matrix (m' i) (n' i) ℝ)
    (x : ∀ i, n' i → ℝ) (k : o) (i : m' k) :
    (blockDiagonal' W *ᵥ stackStates x) ⟨k, i⟩ = (W k *ᵥ x k) i :=
  blockDiagonal'_mulVec_apply W (stackStates x) k i

end Hagi.Core

