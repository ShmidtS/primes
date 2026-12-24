/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Hagi.External.Flywheel.SVD
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Усечённый SVD для матриц ранга 1

Для rank(A) ≤ 1: truncatedSVD(A,1) = A. Следует из σₖ = 0 при k ≥ 1.
Общая теория — `eckart_young_frobenius` (FrobeniusNorm.lean) и
`eckart_young_lower_bound` (EckartYoungLower.lean); этот файл хранит
тождество для ранга один как случай, когда хвост исчезает.
-/

open Matrix
open scoped ComplexOrder

open Hagi.External.Flywheel.Matrix.SVD

namespace Hagi.External.Flywheel

variable {n : Type*} [Fintype n] [DecidableEq n]


/-- Если rank(A) ≤ 1, то сингулярные значения с индексами ≥ 1 равны нулю. -/
theorem singularValues₀_eq_zero_of_rank_le_one (A : Matrix n n ℂ) (h : A.rank ≤ 1)
    (k : Fin (Fintype.card n)) (hk : 1 ≤ k.val) :
    singularValues₀ A k = 0 := by
  -- rank A = rank (Aᴴ * A)
  have h_rank_eq : (Aᴴ * A).rank = A.rank := rank_conjTranspose_mul_self A
  let hpsd := posSemidef_conjTranspose_mul_self A
  let hermAHA := hpsd.isHermitian
  have h_rank_card : (Aᴴ * A).rank = Fintype.card { i : n // hermAHA.eigenvalues i ≠ 0 } :=
    hermAHA.rank_eq_card_non_zero_eigs
  -- число ненулевых собственных значений одно и то же для отсортированных
  have h_card_eq : Fintype.card { i : n // hermAHA.eigenvalues i ≠ 0 } =
                   Fintype.card { k : Fin (Fintype.card n) // hermAHA.eigenvalues₀ k ≠ 0 } := by
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) : Fin (Fintype.card n) ≃ n)
    apply Fintype.card_congr
    exact {
      toFun := fun ⟨i, hi⟩ => ⟨e.symm i, by
        simp only [ne_eq, IsHermitian.eigenvalues, IsHermitian.eigenvalues₀] at hi ⊢
        convert hi using 2⟩
      invFun := fun ⟨j, hj⟩ => ⟨e j, by
        simp only [ne_eq, IsHermitian.eigenvalues, IsHermitian.eigenvalues₀] at hj ⊢
        convert hj using 2
        simp only [e, Equiv.symm_apply_apply]⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (e.apply_symm_apply i)
      right_inv := fun ⟨j, hj⟩ => Subtype.ext (e.symm_apply_apply j)
    }
  -- преобразуем h, чтобы использовать eigenvalues₀
  have h' : Fintype.card { k : Fin (Fintype.card n) // hermAHA.eigenvalues₀ k ≠ 0 } ≤ 1 := by
    calc Fintype.card { k : Fin (Fintype.card n) // hermAHA.eigenvalues₀ k ≠ 0 }
        = Fintype.card { i : n // hermAHA.eigenvalues i ≠ 0 } := h_card_eq.symm
      _ = (Aᴴ * A).rank := h_rank_card.symm
      _ = A.rank := h_rank_eq
      _ ≤ 1 := h
  -- eigenvalues₀ антитонно и неотрицательно
  have h_antitone : Antitone hermAHA.eigenvalues₀ := hermAHA.eigenvalues₀_antitone
  have h_nonneg : ∀ j, 0 ≤ hermAHA.eigenvalues₀ j := PosSemidef_eigenvalues₀_nonneg hpsd
  -- используем вспомогательную лемму для eigenvalues
  have h_eig_zero : hermAHA.eigenvalues₀ k = 0 :=
    antitone_nonneg_zeros_after_rank hermAHA.eigenvalues₀ h_antitone h_nonneg h' k hk
  -- сингулярное значение — квадратный корень из собственного
  unfold singularValues₀
  rw [h_eig_zero, Real.sqrt_zero]

/-- Если rank(A) ≤ 1, то усечённый SVD при k=1 восстанавливает исходную матрицу. -/
theorem truncatedSVD_rank1_identity (A : Matrix n n ℂ) (h : A.rank ≤ 1) :
    truncatedSVD A 1 = A := by
  -- используем SVD-разложение: A = U * Σ * Vᴴ
  have h_svd := AV_eq_constructedU_mul_sigma A
  have h_V_unitary : (rightUnitary A : Matrix n n ℂ) * star (rightUnitary A : Matrix n n ℂ) = 1 :=
    mem_unitaryGroup_iff.mp (rightUnitary A).2
  -- Show truncatedSVD A 1 = U * Σ_truncated * Vᴴ = U * Σ * Vᴴ = A
  -- показав, что усечённые сингулярные значения = сингулярным значениям при ранге ≤ 1
  unfold truncatedSVD
  -- показываем равенство диагональных матриц
  have h_diag_eq : diagonal (Complex.ofReal ∘ truncatedSingularValues A 1) =
                   diagonal (Complex.ofReal ∘ singularValues A) := by
    ext i j
    simp only [diagonal_apply, Function.comp_apply]
    split_ifs with h_eq
    · subst h_eq
      simp only [truncatedSingularValues, singularValues_eq_singularValues₀]
      split_ifs with h_lt
      · -- idx < 1, значит idx = 0, тривиально равно
        rfl
      · -- idx ≥ 1, сингулярное значение всё равно равно 0 из-за ранга ≤ 1
        simp only [Complex.ofReal_inj]
        symm
        apply singularValues₀_eq_zero_of_rank_le_one A h
        exact not_lt.mp h_lt
    · rfl
  rw [h_diag_eq]
  -- Now show U * Σ * Vᴴ = A
  calc (constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ singularValues A) * star (rightUnitary A : Matrix n n ℂ)
      = ((constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ singularValues A)) * star (rightUnitary A : Matrix n n ℂ) := by rw [mul_assoc]
    _ = (A * (rightUnitary A : Matrix n n ℂ)) * star (rightUnitary A : Matrix n n ℂ) := by rw [← h_svd]
    _ = A * ((rightUnitary A : Matrix n n ℂ) * star (rightUnitary A : Matrix n n ℂ)) := by rw [mul_assoc]
    _ = A * 1 := by rw [h_V_unitary]
    _ = A := by rw [mul_one]

end Hagi.External.Flywheel
