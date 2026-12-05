import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# KronReduction — редукция Крона (Schur-дополнение) сохраняет PSD (Shuman et al. 2013, II-F)

При огрублении графа (HNetD / MSA2) редукция Крона `S = A − B D⁻¹ C` — единственное
огрубление, сохраняющее лапласиан и эффективное сопротивление. Ниже: если блочная матрица
`[A B; C D]` PSD (как квадратичная форма) и `D` обратима, то Schur-дополнение PSD:
`min_y [x;y]ᵀ M [x;y] = xᵀ S x ≥ 0` (завершение квадрата, `y* = −D⁻¹ C x`).
-/

namespace Hagi.Model.KronReduction
open scoped Matrix
open Matrix Finset
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Обобщённая квадратичная форма `vᵀ M v` для блочной матрицы. -/
theorem fromBlocks_quad (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (x : m ⊕ n → ℝ) :
    x ⬝ᵥ (Matrix.fromBlocks A B C D *ᵥ x)
      = (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl) + B *ᵥ (x ∘ Sum.inr))
        + (x ∘ Sum.inr) ⬝ᵥ (C *ᵥ (x ∘ Sum.inl) + D *ᵥ (x ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **Редукция Крона**: если блочный лапласиан `[A B; C D]` PSD и `D` обратима, то
Schur-дополнение `S = A − B D⁻¹ C` PSD — огрубление графа сохраняет форму Дирихле. -/
theorem schur_psd (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    [Invertible D]
    (hM : ∀ x : m ⊕ n → ℝ, 0 ≤ x ⬝ᵥ (Matrix.fromBlocks A B C D *ᵥ x))
    (x₁ : m → ℝ) : 0 ≤ x₁ ⬝ᵥ ((A - B * ⅟D * C) *ᵥ x₁) := by
  set x₂ : n → ℝ := -(⅟D *ᵥ (C *ᵥ x₁)) with hx₂
  have hDinv : D * ⅟D = 1 := mul_invOf_self D
  have hzero : C *ᵥ x₁ + D *ᵥ x₂ = 0 := by
    have hD : (D * ⅟D) *ᵥ (C *ᵥ x₁) = C *ᵥ x₁ := by
      rw [hDinv, Matrix.one_mulVec]
    have hD' := (Matrix.mulVec_mulVec (C *ᵥ x₁) D ⅟D).trans hD
    rw [hx₂, Matrix.mulVec_neg, hD', add_neg_cancel]
  have h := hM (Sum.elim x₁ x₂)
  rw [fromBlocks_quad] at h
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hzero, dotProduct_zero, add_zero] at h
  have hB : B *ᵥ x₂ = -((B * ⅟D * C) *ᵥ x₁) := by
    rw [hx₂, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hq : x₁ ⬝ᵥ (A *ᵥ x₁ + B *ᵥ x₂) = x₁ ⬝ᵥ (A *ᵥ x₁) - x₁ ⬝ᵥ ((B * ⅟D * C) *ᵥ x₁) := by
    rw [dotProduct_add, hB, dotProduct_neg]
    ring
  have hA : x₁ ⬝ᵥ ((A - B * ⅟D * C) *ᵥ x₁) = x₁ ⬝ᵥ (A *ᵥ x₁) - x₁ ⬝ᵥ ((B * ⅟D * C) *ᵥ x₁) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith

end Hagi.Model.KronReduction
