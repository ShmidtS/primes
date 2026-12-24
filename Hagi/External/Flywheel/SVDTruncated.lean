import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Hagi.External.Flywheel.SVDDiagonal

/-!
# SVDTruncated

Раздел усечённого SVD: усечение разложения до ранга `k`. Выделен из `SVD`.
-/

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace Hagi.External.Flywheel

namespace Matrix.SVD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Усечённый SVD

Для теоремы Эккарта–Юнга и низкоранговых приближений определяем SVD, усечённый до ранга k:
он сохраняет только k наибольших сингулярных значений. -/

section TruncatedSVD

/-- Усечённые сингулярные значения: сохраняем первые k (наибольших), остальные обнуляем.
    Используется индексация отсортированных `singularValues₀`. -/
noncomputable def truncatedSingularValues (A : Matrix n n ℂ) (k : ℕ) : n → ℝ :=
  fun i =>
    let idx := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
    if idx.val < k then singularValues₀ A idx else 0

/-- Усечённые сингулярные значения неотрицательны. -/
theorem truncatedSingularValues_nonneg (A : Matrix n n ℂ) (k : ℕ) (i : n) :
    0 ≤ truncatedSingularValues A k i := by
  unfold truncatedSingularValues
  simp only
  split_ifs with h
  · exact singularValues₀_nonneg A _
  · rfl

/-- Усечённые сингулярные значения совпадают с обычными для индексов < k. -/
theorem truncatedSingularValues_eq_of_lt (A : Matrix n n ℂ) (k : ℕ) (i : n)
    (h : ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i : Fin (Fintype.card n)).val < k) :
    truncatedSingularValues A k i = singularValues₀ A ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) := by
  unfold truncatedSingularValues
  simp only [h, ↓reduceIte]

/-- Усечённые сингулярные значения равны нулю для индексов ≥ k. -/
theorem truncatedSingularValues_eq_zero_of_ge (A : Matrix n n ℂ) (k : ℕ) (i : n)
    (h : k ≤ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i : Fin (Fintype.card n)).val) :
    truncatedSingularValues A k i = 0 := by
  unfold truncatedSingularValues
  simp only [not_lt.mpr h, ↓reduceIte]

/-- Число ненулевых усечённых сингулярных значений не превосходит k.
    Используется, что усечённые значения ненулевые только для индексов < k,
    а таких индексов не более k. -/
theorem card_truncatedSingularValues_nonzero_le (A : Matrix n n ℂ) (k : ℕ) :
    Fintype.card { i : n // truncatedSingularValues A k i ≠ 0 } ≤ k := by
  -- ненулевые элементы возможны только при idx.val < k
  have h_subset : ∀ i : n, truncatedSingularValues A k i ≠ 0 →
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i : Fin (Fintype.card n)).val < k := by
    intro i hi
    by_contra h_not_lt
    push Not at h_not_lt
    have := truncatedSingularValues_eq_zero_of_ge A k i h_not_lt
    exact hi this
  -- множество { i : n | truncated ≠ 0 } инъективно отображается в Fin k
  -- через i ↦ (equiv.symm i).val, когда это значение < k
  let e := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card n) ≃ n).symm
  have h_inj : Function.Injective (fun (x : { i : n // truncatedSingularValues A k i ≠ 0 }) =>
      (⟨(e x.val).val, h_subset x.val x.prop⟩ : Fin k)) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ h_eq
    simp only [Fin.mk.injEq] at h_eq
    have h_fin_eq : e x = e y := Fin.ext h_eq
    exact Subtype.ext (e.injective h_fin_eq)
  calc Fintype.card { i : n // truncatedSingularValues A k i ≠ 0 }
      ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective _ h_inj
    _ = k := Fintype.card_fin k

/-- Усечённый SVD ранга k: Aₖ = U * Σₖ * Vᴴ, где Σₖ сохраняет только k наибольших значений.
    Это наилучшее приближение ранга k и по норме Фробениуса, и по спектральной (Эккарт–Юнг). -/
noncomputable def truncatedSVD (A : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  (constructedU A : Matrix n n ℂ) *
    diagonal (Complex.ofReal ∘ truncatedSingularValues A k) *
    star (rightUnitary A : Matrix n n ℂ)

/-- Усечённый SVD при k = 0 — нулевая матрица. -/
theorem truncatedSVD_zero (A : Matrix n n ℂ) : truncatedSVD A 0 = 0 := by
  unfold truncatedSVD truncatedSingularValues
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have h_diag : diagonal (Complex.ofReal ∘ fun _ : n => (0 : ℝ)) = (0 : Matrix n n ℂ) := by
    ext i j
    simp only [diagonal_apply, Function.comp_apply, Complex.ofReal_zero]
    split_ifs <;> rfl
  rw [h_diag, mul_zero, zero_mul]

/-- Усечённый SVD при k ≥ card n совпадает с исходным SVD (а значит, равен A). -/
theorem truncatedSVD_full (A : Matrix n n ℂ) (k : ℕ) (hk : Fintype.card n ≤ k) :
    truncatedSVD A k = A := by
  unfold truncatedSVD truncatedSingularValues
  -- все индексы удовлетворяют idx.val < k, так как idx.val < card n ≤ k
  have h_all : ∀ i : n, ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i : Fin (Fintype.card n)).val < k := by
    intro i
    calc ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i).val
        < Fintype.card n := Fin.isLt _
      _ ≤ k := hk
  -- упрощаем диагональ, чтобы использовать singularValues
  have h_diag_eq : diagonal (Complex.ofReal ∘ fun i =>
      if ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i : Fin (Fintype.card n)).val < k
      then singularValues₀ A ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
      else 0) =
      diagonal (Complex.ofReal ∘ singularValues A) := by
    ext i j
    simp only [diagonal_apply, Function.comp_apply]
    split_ifs with h_eq h_lt
    · -- case h_eq : i = j, h_lt : idx < k
      subst h_eq
      rw [singularValues_eq_singularValues₀]
    · -- случай h_eq : i = j, h_lt : ¬(idx < k) - невозможен
      subst h_eq
      exact absurd (h_all i) h_lt
    · rfl  -- случай ¬(i = j) - обе стороны равны 0
  rw [h_diag_eq]
  -- это в точности SVD-разложение
  have h_svd := AV_eq_constructedU_mul_sigma A
  have h_V_unitary : (rightUnitary A : Matrix n n ℂ) * star (rightUnitary A : Matrix n n ℂ) = 1 :=
    mem_unitaryGroup_iff.mp (rightUnitary A).2
  calc (constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ singularValues A) * star (rightUnitary A : Matrix n n ℂ)
      = ((constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ singularValues A)) * star (rightUnitary A : Matrix n n ℂ) := by rw [mul_assoc]
    _ = (A * (rightUnitary A : Matrix n n ℂ)) * star (rightUnitary A : Matrix n n ℂ) := by rw [← h_svd]
    _ = A * ((rightUnitary A : Matrix n n ℂ) * star (rightUnitary A : Matrix n n ℂ)) := by rw [mul_assoc]
    _ = A * 1 := by rw [h_V_unitary]
    _ = A := by rw [mul_one]

/-- Ранг усечённого SVD не превосходит k.
    Используется, что rank(diagonal w) = #{i | w i ≠ 0} и унитарные преобразования сохраняют ранг. -/
theorem truncatedSVD_rank_le (A : Matrix n n ℂ) (k : ℕ) :
    (truncatedSVD A k).rank ≤ k := by
  unfold truncatedSVD
  -- Let D = diagonal(truncatedSingularValues)
  let D := diagonal (Complex.ofReal ∘ truncatedSingularValues A k)
  let U := (constructedU A : Matrix n n ℂ)
  let V := (rightUnitary A : Matrix n n ℂ)
  -- truncatedSVD A k = U * D * Vᴴ
  -- rank(U * D * Vᴴ) = rank(D), так как U, Vᴴ унитарны (обратимы)
  have hU_isUnit : IsUnit U.det := UnitaryGroup.det_isUnit (constructedU A)
  have hVstar_isUnit : IsUnit (star V).det := by
    have hV_isUnit : IsUnit V.det := UnitaryGroup.det_isUnit (rightUnitary A)
    rw [star_eq_conjTranspose, det_conjTranspose]
    exact hV_isUnit.star
  -- rank(U * D * Vᴴ) = rank(D * Vᴴ) = rank(D)
  have h1 : (U * D * star V).rank = (D * star V).rank := by
    rw [mul_assoc]
    exact rank_mul_eq_right_of_isUnit_det U (D * star V) hU_isUnit
  have h2 : (D * star V).rank = D.rank := rank_mul_eq_left_of_isUnit_det (star V) D hVstar_isUnit
  -- rank(D) = #{i | D i i ≠ 0} = #{i | truncatedSingularValues A k i ≠ 0} ≤ k
  have h3 : D.rank = Fintype.card { i : n // (Complex.ofReal ∘ truncatedSingularValues A k) i ≠ 0 } := by
    exact rank_diagonal _
  have h4 : Fintype.card { i : n // (Complex.ofReal ∘ truncatedSingularValues A k) i ≠ 0 } =
            Fintype.card { i : n // truncatedSingularValues A k i ≠ 0 } := by
    have h_equiv : { i : n // (Complex.ofReal ∘ truncatedSingularValues A k) i ≠ 0 } ≃
                   { i : n // truncatedSingularValues A k i ≠ 0 } := by
      apply Equiv.subtypeEquivProp
      ext i
      simp only [Function.comp_apply, ne_eq, Complex.ofReal_eq_zero]
    exact Fintype.card_eq.mpr ⟨h_equiv⟩
  rw [h1, h2, h3, h4]
  exact card_truncatedSingularValues_nonzero_le A k

/-- Хвост SVD: сингулярные значения после k-го. -/
noncomputable def truncatedSingularValues_tail (A : Matrix n n ℂ) (k : ℕ) : n → ℝ :=
  fun i =>
    let idx := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
    if k ≤ idx.val then singularValues₀ A idx else 0

/-- Усечённые и хвостовые сингулярные значения в сумме дают исходные. -/
theorem truncatedSingularValues_add_tail (A : Matrix n n ℂ) (k : ℕ) (i : n) :
    truncatedSingularValues A k i + truncatedSingularValues_tail A k i = singularValues A i := by
  unfold truncatedSingularValues truncatedSingularValues_tail
  simp only [singularValues_eq_singularValues₀]
  split_ifs with h1 h2
  · -- h1 : idx < k, h2 : k ≤ idx - невозможно
    omega
  · -- h1 : idx < k, h2 : ¬(k ≤ idx)
    ring
  · -- h1 : ¬(idx < k), h2 : k ≤ idx
    ring
  · -- h1 : ¬(idx < k), h2 : ¬(k ≤ idx) - невозможно
    omega

/-- Хвост усечённого SVD. -/
noncomputable def truncatedSVD_tail (A : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  (constructedU A : Matrix n n ℂ) *
    diagonal (Complex.ofReal ∘ truncatedSingularValues_tail A k) *
    star (rightUnitary A : Matrix n n ℂ)

/-- Исходная матрица равна усечённому SVD плюс хвост: A = Aₖ + A_tail. -/
theorem truncatedSVD_add_tail (A : Matrix n n ℂ) (k : ℕ) :
    A = truncatedSVD A k + truncatedSVD_tail A k := by
  unfold truncatedSVD truncatedSVD_tail
  -- diag(trunc) + diag(tail) = diag(trunc + tail) = diag(singularValues)
  have h_diag : diagonal (Complex.ofReal ∘ truncatedSingularValues A k) +
                diagonal (Complex.ofReal ∘ truncatedSingularValues_tail A k) =
                diagonal (Complex.ofReal ∘ singularValues A) := by
    ext i j
    simp only [Matrix.add_apply, diagonal_apply, Function.comp_apply]
    split_ifs with h
    · subst h
      rw [← Complex.ofReal_add, truncatedSingularValues_add_tail]
    · ring
  -- U * D₁ * Vᴴ + U * D₂ * Vᴴ = U * (D₁ + D₂) * Vᴴ
  have h_factor : (constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ truncatedSingularValues A k) *
                  star (rightUnitary A : Matrix n n ℂ) +
                  (constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ truncatedSingularValues_tail A k) *
                  star (rightUnitary A : Matrix n n ℂ) =
                  (constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ singularValues A) *
                  star (rightUnitary A : Matrix n n ℂ) := by
    -- Use (A * B) * C + (A * D) * C = (A * (B + D)) * C
    rw [← add_mul, ← mul_add, h_diag]
  rw [h_factor]
  -- теперь имеем A = U * diag(singularValues) * Vᴴ по SVD
  have h_svd := AV_eq_constructedU_mul_sigma A
  have h_V_unitary : (rightUnitary A : Matrix n n ℂ) * star (rightUnitary A : Matrix n n ℂ) = 1 :=
    mem_unitaryGroup_iff.mp (rightUnitary A).2
  symm
  calc (constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ singularValues A) * star (rightUnitary A : Matrix n n ℂ)
      = ((constructedU A : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ singularValues A)) * star (rightUnitary A : Matrix n n ℂ) := by rw [mul_assoc]
    _ = (A * (rightUnitary A : Matrix n n ℂ)) * star (rightUnitary A : Matrix n n ℂ) := by rw [← h_svd]
    _ = A * ((rightUnitary A : Matrix n n ℂ) * star (rightUnitary A : Matrix n n ℂ)) := by rw [mul_assoc]
    _ = A * 1 := by rw [h_V_unitary]
    _ = A := by rw [mul_one]

end TruncatedSVD

end Matrix.SVD
end Hagi.External.Flywheel
