/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Hagi.External.Flywheel.SVD
import Hagi.External.Flywheel.WeylInequality

/-!
# Норма Фробениуса и Эккарт–Юнг

‖A‖_F² = tr(Aᴴ A) = Σᵢ σᵢ². Унитарная инвариантность следует из цикличности следа.

## Литература

[1] Eckart, C. & Young, G. (1936). The approximation of one matrix by
    another of lower rank. Psychometrika 1(3), 211–218.
[2] Mirsky, L. (1960). Symmetric gauge functions and unitarily invariant norms.
    Quart. J. Math. 11, 50–59.
[3] Horn & Johnson (2012), §5.6 (Unitarily Invariant Norms).

Реализовано через экземпляр `Matrix.frobeniusSeminormedAddCommGroup`.
-/

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

namespace Hagi.External.Flywheel

namespace Matrix.FrobeniusNorm

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

-- В Mathlib не найдено; заменить, если появится upstream-лемма.
lemma Complex.norm_sq_eq_star_mul_self (z : ℂ) : ‖z‖^2 = (star z * z).re := by
  have key : star z * z = z.normSq := by
    simp only [Complex.star_def]
    rw [Complex.normSq_eq_conj_mul_self]
  rw [key]
  simp only [Complex.ofReal_re]
  rw [sq, Complex.norm_mul_self_eq_normSq]
  
lemma Complex.norm_rpow_two_eq_star_mul_self (z : ℂ) : ‖z‖ ^ (2:ℝ) = (star z * z).re := by
  rw [Real.rpow_two]
  exact Complex.norm_sq_eq_star_mul_self z

omit [DecidableEq n] in
/-- ‖A‖_F² = Re tr(Aᴴ A). Standard identity. -/
theorem frobenius_norm_sq_eq_trace (A : Matrix n n ℂ) :
    ‖A‖^2 = (trace (Aᴴ * A)).re := by
  -- Показываем часть с суммой напрямую, используя степени ℝ
  have key : ∑ i : n, ∑ j : n, ‖A i j‖ ^ (2:ℝ) = (trace (Aᴴ * A)).re := by
    show ∑ i : n, ∑ j : n, ‖A i j‖ ^ (2:ℝ) = (∑ j : n, (Aᴴ * A) j j).re
    have h_entry : ∀ j, (Aᴴ * A) j j = ∑ i, star (A i j) * A i j := by
      intro j
      show ∑ i, Aᴴ j i * A i j = _
      simp only [conjTranspose_apply]
    simp only [h_entry]
    rw [Finset.sum_comm]
    conv_rhs => rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    conv_rhs => rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.norm_rpow_two_eq_star_mul_self (A i j)
  -- Теперь нужно показать ‖A‖^2 = ...
  rw [frobenius_norm_def]
  have h_nonneg : 0 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ (2:ℝ) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (norm_nonneg _) _))
  rw [sq]
  -- x^(1/2) * x^(1/2) = x for x ≥ 0
  have rpow_half_mul_self : (∑ i : n, ∑ j : n, ‖A i j‖ ^ (2:ℝ)) ^ (1/2 : ℝ) *
                            (∑ i : n, ∑ j : n, ‖A i j‖ ^ (2:ℝ)) ^ (1/2 : ℝ) =
                            ∑ i : n, ∑ j : n, ‖A i j‖ ^ (2:ℝ) := by
    have h2ne : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ ≠ 0 := by norm_num
    have half_eq : (1 : ℝ) / 2 = (2 : ℝ)⁻¹ := one_div 2
    rw [half_eq]
    rw [← Real.rpow_add' h_nonneg h2ne]
    norm_num
  exact rpow_half_mul_self.trans key

/-! ### Унитарная инвариантность следа -/

/-- Умножение слева на унитарную матрицу сохраняет trace(Aᴴ * A).
Используем: (U*A)ᴴ*(U*A) = Aᴴ*Uᴴ*U*A = Aᴴ*A, так как Uᴴ*U = 1. -/
lemma trace_conjTranspose_unitary_mul (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    trace (((U : Matrix n n ℂ) * A)ᴴ * ((U : Matrix n n ℂ) * A)) = trace (Aᴴ * A) := by
  have h_unitary : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    have h := mem_unitaryGroup_iff'.mp U.2
    simp only [star_eq_conjTranspose] at h
    exact h
  simp only [conjTranspose_mul]
  -- Цель: (Aᴴ * Uᴴ * (U * A)).trace = (Aᴴ * A).trace
  have h1 : Aᴴ * (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * A) =
            Aᴴ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * A := by
    rw [mul_assoc, mul_assoc, mul_assoc]
  rw [h1, h_unitary, mul_one]

/-- Умножение справа на унитарную матрицу сохраняет trace(Aᴴ * A).
Используем цикличность следа: trace(VᴴAᴴAV) = trace(VVᴴAᴴA) = trace(AᴴA), так как VVᴴ = 1. -/
lemma trace_conjTranspose_mul_unitary (A : Matrix n n ℂ) (V : unitaryGroup n ℂ) :
    trace ((A * (V : Matrix n n ℂ))ᴴ * (A * (V : Matrix n n ℂ))) = trace (Aᴴ * A) := by
  have h_unitary : (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1 := by
    have h := mem_unitaryGroup_iff.mp V.2
    simp only [star_eq_conjTranspose] at h
    exact h
  simp only [conjTranspose_mul]
  -- Цель: ((↑V)ᴴ * Aᴴ * (A * ↑V)).trace = (Aᴴ * A).trace
  have step1 : (V : Matrix n n ℂ)ᴴ * Aᴴ * (A * (V : Matrix n n ℂ)) =
               (V : Matrix n n ℂ)ᴴ * (Aᴴ * A) * (V : Matrix n n ℂ) := by
    rw [mul_assoc, mul_assoc, mul_assoc]
  rw [step1]
  rw [trace_mul_cycle ((V : Matrix n n ℂ)ᴴ) (Aᴴ * A) ((V : Matrix n n ℂ))]
  -- (↑V * (↑V)ᴴ * (Aᴴ * A)).trace = (Aᴴ * A).trace
  rw [← mul_assoc, h_unitary, one_mul]

/-! ### Унитарная инвариантность нормы Фробениуса -/

/-- Умножение слева на унитарную матрицу сохраняет норму Фробениуса. -/
theorem frobenius_norm_unitary_mul (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖(U : Matrix n n ℂ) * A‖ = ‖A‖ := by
  have h_sq : ‖(U : Matrix n n ℂ) * A‖^2 = ‖A‖^2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    rw [trace_conjTranspose_unitary_mul]
  have h1 : 0 ≤ ‖(U : Matrix n n ℂ) * A‖ := norm_nonneg _
  have h2 : 0 ≤ ‖A‖ := norm_nonneg _
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, h_sq]

/-- Умножение справа на унитарную матрицу сохраняет норму Фробениуса. -/
theorem frobenius_norm_mul_unitary (A : Matrix n n ℂ) (V : unitaryGroup n ℂ) :
    ‖A * (V : Matrix n n ℂ)‖ = ‖A‖ := by
  have h_sq : ‖A * (V : Matrix n n ℂ)‖^2 = ‖A‖^2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    rw [trace_conjTranspose_mul_unitary]
  have h1 : 0 ≤ ‖A * (V : Matrix n n ℂ)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖A‖ := norm_nonneg _
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, h_sq]

/-! ### Норма диагональной матрицы -/

/-- Квадрат нормы Фробениуса диагональной матрицы равен сумме квадратов элементов. -/
theorem frobenius_norm_sq_diagonal (d : n → ℂ) :
    ‖diagonal d‖^2 = ∑ i : n, ‖d i‖^2 := by
  rw [frobenius_norm_sq_eq_trace]
  show (∑ i : n, ((diagonal d)ᴴ * diagonal d) i i).re = ∑ i : n, ‖d i‖^2
  have h_entry : ∀ i, ((diagonal d)ᴴ * diagonal d) i i =
      ∑ j, star (if j = i then d j else 0) * (if j = i then d j else 0) := by
    intro i
    show ∑ j, (diagonal d)ᴴ i j * diagonal d j i = _
    simp only [conjTranspose_apply, diagonal_apply]
  -- Упрощаем внутренние суммы: ненулевой вклад даёт только j = i
  have inner_sum_eq : ∀ i : n, ∑ j : n, star (if j = i then d j else 0) * (if j = i then d j else 0) =
                                star (d i) * d i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- Применяем, чтобы превратить двойную сумму в одиночную
  have sum_eq : ∑ i : n, ∑ j : n, star (if j = i then d j else 0) * (if j = i then d j else 0) =
                ∑ i : n, star (d i) * d i := by
    apply Finset.sum_congr rfl
    intro i _
    exact inner_sum_eq i
  simp only [h_entry]
  rw [sum_eq]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  -- (star (d i) * d i).re = ‖d i‖^2
  have h1 : star (d i) * d i = (d i).normSq := by
    simp only [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [h1]
  simp only [Complex.ofReal_re]
  rw [Complex.normSq_eq_norm_sq]

/-! ### Основная теорема: формула ошибки Фробениуса -/

/-- Хвостовые сингулярные значения неотрицательны. -/
theorem truncatedSingularValues_tail_nonneg (A : Matrix n n ℂ) (k : ℕ) (i : n) :
    0 ≤ Matrix.SVD.truncatedSingularValues_tail A k i := by
  unfold Matrix.SVD.truncatedSingularValues_tail
  simp only
  split_ifs with h
  · exact Matrix.SVD.singularValues₀_nonneg A _
  · rfl

/-- Вспомогательное: star унитарной матрицы тоже унитарна. -/
private lemma star_unitary_mem (V : unitaryGroup n ℂ) :
    (star (V : Matrix n n ℂ)) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff']
  simp only [star_star]
  exact mem_unitaryGroup_iff.mp V.2

/-- Вспомогательное: преобразование |r|² в r² при r ≥ 0. -/
private lemma sq_abs_eq_sq_of_nonneg {r : ℝ} (h : 0 ≤ r) : |r|^2 = r^2 := by
  rw [abs_of_nonneg h]

set_option maxHeartbeats 400000 in
/-- Квадрат нормы Фробениуса A - Aₖ равен сумме квадратов хвостовых сингулярных значений.
    Это ключевая формула для теоремы Эккарта–Юнга.
    
    План доказательства:
    1. Используем `truncatedSVD_add_tail`: A - Aₖ = truncatedSVD_tail A k = U * Σ_tail * Vᴴ
    2. Применяем унитарную инвариантность: ‖U * Σ_tail * Vᴴ‖_F = ‖Σ_tail‖_F
    3. Применяем формулу для диагональной нормы: ‖Σ_tail‖_F² = Σᵢ |σ_tail(i)|² -/
theorem frobenius_error_truncatedSVD (A : Matrix n n ℂ) (k : ℕ) :
    ‖A - Matrix.SVD.truncatedSVD A k‖^2 =
      ∑ i : n, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 := by
  -- Сокращения для читаемости
  set U := Matrix.SVD.constructedU A with hU_def
  set V := Matrix.SVD.rightUnitary A with hV_def
  set d := Matrix.SVD.truncatedSingularValues_tail A k with hd_def
  set D := diagonal (Complex.ofReal ∘ d) with hD_def
  set Vstar : unitaryGroup n ℂ := ⟨star (V : Matrix n n ℂ), star_unitary_mem V⟩ with hVstar_def

  -- Шаг 1: A - Aₖ = truncatedSVD_tail by truncatedSVD_add_tail
  have h_sub : A - Matrix.SVD.truncatedSVD A k = Matrix.SVD.truncatedSVD_tail A k :=
    sub_eq_of_eq_add' (Matrix.SVD.truncatedSVD_add_tail A k)

  -- Шаг 2: truncatedSVD_tail = U * D * Vᴴ
  have h_tail_eq : Matrix.SVD.truncatedSVD_tail A k = (U : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) := by
    simp only [hU_def, hV_def, hD_def, hd_def]
    rfl

  -- Шаг 3: вычисляем норму через унитарную инвариантность
  have h_norm_tail : ‖Matrix.SVD.truncatedSVD_tail A k‖ = ‖D‖ := by
    rw [h_tail_eq]
    -- ‖U * D * Vᴴ‖ = ‖U * D‖ (right unitary)
    have h1 : ‖(U : Matrix n n ℂ) * D * star (V : Matrix n n ℂ)‖ = ‖(U : Matrix n n ℂ) * D‖ := by
      have assoc_eq : (U : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) = (U : Matrix n n ℂ) * (D * (Vstar : Matrix n n ℂ)) := by
        rw [mul_assoc]
      rw [assoc_eq]
      have h := frobenius_norm_mul_unitary ((U : Matrix n n ℂ) * D) Vstar
      rw [mul_assoc] at h
      exact h
    -- ‖U * D‖ = ‖D‖ (left unitary)
    have h2 : ‖(U : Matrix n n ℂ) * D‖ = ‖D‖ := frobenius_norm_unitary_mul U D
    rw [h1, h2]

  -- Шаг 4: вычисляем ‖D‖² по формуле для диагональной матрицы
  have h_D_sq : ‖D‖^2 = ∑ i : n, ‖(Complex.ofReal ∘ d) i‖^2 := frobenius_norm_sq_diagonal (Complex.ofReal ∘ d)

  -- Шаг 5: упрощаем ‖Complex.ofReal r‖^2 = r^2 при r ≥ 0
  have h_sum_eq : ∑ i : n, ‖(Complex.ofReal ∘ d) i‖^2 = ∑ i : n, d i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
    exact sq_abs_eq_sq_of_nonneg (by simp only [hd_def]; exact truncatedSingularValues_tail_nonneg A k i)

  -- Объединяем все шаги
  calc ‖A - Matrix.SVD.truncatedSVD A k‖^2
      = ‖Matrix.SVD.truncatedSVD_tail A k‖^2 := by rw [h_sub]
    _ = ‖D‖^2 := by rw [h_norm_tail]
    _ = ∑ i : n, ‖(Complex.ofReal ∘ d) i‖^2 := h_D_sq
    _ = ∑ i : n, d i ^ 2 := h_sum_eq

/-! ### Теорема Эккарта–Юнга (норма Фробениуса) -/

section EckartYoung

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Унитарное преобразование слева сохраняет ранг матрицы. -/
lemma rank_unitary_mul (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A).rank = A.rank := by
  have hU : IsUnit (U : Matrix n n ℂ).det := Matrix.UnitaryGroup.det_isUnit U
  exact Matrix.rank_mul_eq_right_of_isUnit_det (U : Matrix n n ℂ) A hU

/-- Унитарное преобразование справа сохраняет ранг матрицы. -/
lemma rank_mul_unitary (A : Matrix n n ℂ) (V : unitaryGroup n ℂ) :
    (A * (V : Matrix n n ℂ)).rank = A.rank := by
  have hV : IsUnit (V : Matrix n n ℂ).det := Matrix.UnitaryGroup.det_isUnit V
  exact Matrix.rank_mul_eq_left_of_isUnit_det (V : Matrix n n ℂ) A hV

/-- Star унитарной матрицы сохраняет ранг матрицы при умножении слева. -/
lemma rank_star_unitary_mul (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (star (U : Matrix n n ℂ) * A).rank = A.rank := by
  have h_mem : star (U : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff']
    simp only [star_star]
    exact mem_unitaryGroup_iff.mp U.2
  let Ustar : unitaryGroup n ℂ := ⟨star (U : Matrix n n ℂ), h_mem⟩
  exact rank_unitary_mul Ustar A

/-- Star унитарной матрицы сохраняет ранг матрицы при умножении справа. -/
lemma rank_mul_star_unitary (A : Matrix n n ℂ) (V : unitaryGroup n ℂ) :
    (A * star (V : Matrix n n ℂ)).rank = A.rank := by
  have h_mem : star (V : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff']
    simp only [star_star]
    exact mem_unitaryGroup_iff.mp V.2
  let Vstar : unitaryGroup n ℂ := ⟨star (V : Matrix n n ℂ), h_mem⟩
  exact rank_mul_unitary A Vstar

/-- «Сэндвич» между унитарными матрицами сохраняет ранг: rank(U* * A * V) = rank(A). -/
lemma rank_star_unitary_mul_unitary (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) (V : unitaryGroup n ℂ) :
    (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ)).rank = A.rank := by
  calc (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ)).rank
      = (star (U : Matrix n n ℂ) * (A * (V : Matrix n n ℂ))).rank := by rw [mul_assoc]
    _ = (A * (V : Matrix n n ℂ)).rank := rank_star_unitary_mul U (A * (V : Matrix n n ℂ))
    _ = A.rank := rank_mul_unitary A V

/-- Ошибка ‖A - B‖_F равна ‖Sig - U* B V‖_F в базисе SVD.
    Это приводит задачу оптимизации к диагональному виду. -/
lemma frobenius_error_in_svd_basis (A B : Matrix n n ℂ) :
    ‖A - B‖ = ‖diagonal (Complex.ofReal ∘ Matrix.SVD.singularValues A) -
               star (Matrix.SVD.constructedU A : Matrix n n ℂ) * B * (Matrix.SVD.rightUnitary A : Matrix n n ℂ)‖ := by
  let U := Matrix.SVD.constructedU A
  let V := Matrix.SVD.rightUnitary A
  let Sig := diagonal (Complex.ofReal ∘ Matrix.SVD.singularValues A)
  -- SVD: A = U * Sig * V*
  have h_svd : A = (U : Matrix n n ℂ) * Sig * star (V : Matrix n n ℂ) := by
    have h_AV := Matrix.SVD.AV_eq_constructedU_mul_sigma A
    have h_V_unitary : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 :=
      mem_unitaryGroup_iff.mp V.2
    calc A = A * ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) := by rw [h_V_unitary, mul_one]
      _ = (A * (V : Matrix n n ℂ)) * star (V : Matrix n n ℂ) := by rw [mul_assoc]
      _ = ((U : Matrix n n ℂ) * Sig) * star (V : Matrix n n ℂ) := by rw [h_AV]
      _ = (U : Matrix n n ℂ) * Sig * star (V : Matrix n n ℂ) := by rw [mul_assoc]
  -- U* * (A - B) * V = U* * U * Sig * V* * V - U* * B * V = Sig - U* * B * V
  have h_transform : star (U : Matrix n n ℂ) * (A - B) * (V : Matrix n n ℂ) =
                     Sig - star (U : Matrix n n ℂ) * B * (V : Matrix n n ℂ) := by
    have h_U_unitary : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U.2
    have h_V_unitary : star (V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp V.2
    -- Direct calculation
    have step1 : star (U : Matrix n n ℂ) * (A - B) * (V : Matrix n n ℂ) =
                 star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ) -
                 star (U : Matrix n n ℂ) * B * (V : Matrix n n ℂ) := by
      simp only [sub_mul, mul_sub]
    have step2 : star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ) = Sig := by
      rw [h_svd]
      -- star U * (U * Sig * star V) * V = (star U * U) * Sig * (star V * V) = 1 * Sig * 1 = Sig
      calc star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * Sig * star (V : Matrix n n ℂ)) * (V : Matrix n n ℂ)
          = star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) * Sig * star (V : Matrix n n ℂ) * (V : Matrix n n ℂ) := by
            simp only [mul_assoc]
        _ = 1 * Sig * star (V : Matrix n n ℂ) * (V : Matrix n n ℂ) := by rw [h_U_unitary]
        _ = Sig * star (V : Matrix n n ℂ) * (V : Matrix n n ℂ) := by rw [one_mul]
        _ = Sig * (star (V : Matrix n n ℂ) * (V : Matrix n n ℂ)) := by rw [mul_assoc]
        _ = Sig * 1 := by rw [h_V_unitary]
        _ = Sig := by rw [mul_one]
    rw [step1, step2]
  -- Используем унитарную инвариантность нормы Фробениуса
  have h_mem_U : star (U : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff']
    simp only [star_star]
    exact mem_unitaryGroup_iff.mp U.2
  let Ustar : unitaryGroup n ℂ := ⟨star (U : Matrix n n ℂ), h_mem_U⟩
  calc ‖A - B‖
      = ‖(Ustar : Matrix n n ℂ) * (A - B)‖ := (frobenius_norm_unitary_mul Ustar (A - B)).symm
    _ = ‖(Ustar : Matrix n n ℂ) * (A - B) * (V : Matrix n n ℂ)‖ := (frobenius_norm_mul_unitary _ V).symm
    _ = ‖star (U : Matrix n n ℂ) * (A - B) * (V : Matrix n n ℂ)‖ := rfl
    _ = ‖Sig - star (U : Matrix n n ℂ) * B * (V : Matrix n n ℂ)‖ := by rw [h_transform]

/-- Квадрат нормы Фробениуса разности диагональной и произвольной матрицы
    раскладывается на диагональный и внедиагональный вклады. -/
lemma frobenius_sq_diagonal_minus_matrix (d : n → ℂ) (C : Matrix n n ℂ) :
    ‖diagonal d - C‖^2 = ∑ i, ‖d i - C i i‖^2 + ∑ i, ∑ j, (if i ≠ j then ‖C i j‖^2 else 0) := by
  rw [frobenius_norm_sq_eq_trace]
  -- Expand trace(Aᴴ * A) = Σᵢⱼ |Aᵢⱼ|²
  -- trace((Aᴴ * A)) = Σᵢ (Aᴴ * A)ᵢᵢ = Σᵢ Σⱼ (Aᴴ)ᵢⱼ * Aⱼᵢ = Σᵢ Σⱼ |Aⱼᵢ|²
  -- По коммутативности суммы = Σⱼ Σᵢ |Aⱼᵢ|² = Σᵢ Σⱼ |Aᵢⱼ|² (переименование индексов)
  have h_expand : (trace ((diagonal d - C)ᴴ * (diagonal d - C))).re =
                  ∑ i, ∑ j, ‖(diagonal d - C) i j‖^2 := by
    show (∑ i, ((diagonal d - C)ᴴ * (diagonal d - C)) i i).re =
      ∑ i, ∑ j, ‖(diagonal d - C) i j‖^2
    have h_entry : ∀ i, ((diagonal d - C)ᴴ * (diagonal d - C)) i i =
        ∑ j, star ((diagonal d - C) j i) * (diagonal d - C) j i := by
      intro i
      show ∑ j, (diagonal d - C)ᴴ i j * (diagonal d - C) j i = _
      simp only [conjTranspose_apply]
    simp only [h_entry]
    rw [Complex.re_sum]
    -- Меняем порядок суммирования: Σᵢ Σⱼ |Mⱼᵢ|² = Σⱼ Σᵢ |Mⱼᵢ|² = Σᵢ Σⱼ |Mᵢⱼ|²
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.norm_sq_eq_star_mul_self]
  rw [h_expand]
  -- Разбиваем каждую внутреннюю сумму на диагональное слагаемое и внедиагональные
  have h_rewrite : ∀ i : n, ∑ j, ‖(diagonal d - C) i j‖^2 =
      ‖d i - C i i‖^2 + ∑ j, (if i ≠ j then ‖C i j‖^2 else 0) := by
    intro i
    -- Σⱼ ‖(diagonal d - C)ᵢⱼ‖² = ‖dᵢ - Cᵢᵢ‖² + Σⱼ≠ᵢ ‖-Cᵢⱼ‖²
    --                          = ‖dᵢ - Cᵢᵢ‖² + Σⱼ≠ᵢ ‖Cᵢⱼ‖²
    calc ∑ j, ‖(diagonal d - C) i j‖^2
        = ‖(diagonal d - C) i i‖^2 + ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(diagonal d - C) i j‖^2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = i)]
          simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
      _ = ‖d i - C i i‖^2 + ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(diagonal d - C) i j‖^2 := by
          congr 1
          simp only [Matrix.sub_apply, diagonal_apply_eq]
      _ = ‖d i - C i i‖^2 + ∑ j ∈ Finset.univ.filter (· ≠ i), ‖C i j‖^2 := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj
          -- hj : ¬j = i, нужно показать (if i = j then d i else 0) = 0
          have hij : ¬i = j := fun h => hj h.symm
          simp only [Matrix.sub_apply, diagonal_apply, if_neg hij, zero_sub, norm_neg]
      _ = ‖d i - C i i‖^2 + ∑ j, (if i ≠ j then ‖C i j‖^2 else 0) := by
          congr 1
          -- Нужно показать Σ_{j ≠ i} ‖C i j‖² = Σⱼ (if i ≠ j then ‖C i j‖² else 0)
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          -- Когда j ≠ i, нужно i ≠ j; когда ¬(j ≠ i), обе части равны 0
          by_cases h : j = i
          · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
          · have h' : i ≠ j := fun h' => h h'.symm
            simp only [ne_eq, h, not_false_eq_true, h', ↓reduceIte]
  simp_rw [h_rewrite]
  rw [Finset.sum_add_distrib]

/-- Ключевое наблюдение: для диагональной матрицы усечённых сингулярных значений
    квадрат ошибки Фробениуса равен сумме квадратов хвостовых сингулярных значений. -/
lemma frobenius_sq_truncated_diagonal (A : Matrix n n ℂ) (k : ℕ) :
    ‖diagonal (Complex.ofReal ∘ Matrix.SVD.singularValues A) -
     diagonal (Complex.ofReal ∘ Matrix.SVD.truncatedSingularValues A k)‖^2 =
    ∑ i : n, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 := by
  -- Разность диагональных матриц — это diagonal(singularValues - truncated) = diagonal(tail)
  have h_diff : diagonal (Complex.ofReal ∘ Matrix.SVD.singularValues A) -
                diagonal (Complex.ofReal ∘ Matrix.SVD.truncatedSingularValues A k) =
                diagonal (Complex.ofReal ∘ Matrix.SVD.truncatedSingularValues_tail A k) := by
    ext i j
    simp only [Matrix.sub_apply, diagonal_apply, Function.comp_apply]
    split_ifs with h
    · subst h
      rw [← Complex.ofReal_sub]
      congr 1
      have := Matrix.SVD.truncatedSingularValues_add_tail A k i
      linarith
    · ring
  rw [h_diff, frobenius_norm_sq_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [sq_abs_eq_sq_of_nonneg (truncatedSingularValues_tail_nonneg A k i)]

/-! ### Основная лемма Эккарта–Юнга

Следующая лемма — математическое ядро теоремы Эккарта–Юнга.
Она утверждает, что для отсортированных сингулярных значений σ₁ ≥ σ₂ ≥ ... ≥ σₙ ≥ 0
и любой матрицы C с rank(C) ≤ k сумма квадратов хвостовых сингулярных значений ограничена:

  σₖ₊₁² + σₖ₊₂² + ... + σₙ² ≤ Σᵢ |σᵢ - Cᵢᵢ|²

**Стратегия доказательства:**

Теорема Эккарта–Юнга утверждает, что усечённое SVD минимизирует ошибку
по норме Фробениуса среди всех аппроксимаций ранга k. Доказательство идёт в базисе SVD, где:
- A становится диагональной матрицей Σ = diag(σ₁, ..., σₙ)
- Усечённое SVD становится Σₖ = diag(σ₁, ..., σₖ, 0, ..., 0)
- Любая аппроксимация ранга k B становится C = U*BV с rank(C) ≤ k

Полная ошибка Фробениуса раскладывается так:
  ‖Σ - C‖² = Σᵢ |σᵢ - Cᵢᵢ|² + Σᵢ≠ⱼ |Cᵢⱼ|²

Ключевые наблюдения:
1. Внедиагональные слагаемые всегда ≥ 0
2. Для усечённой диагональной Σₖ внедиагональные слагаемые равны 0
3. Диагональные слагаемые Σₖ дают ошибку Σᵢ≥ₖ σᵢ²

Граница только по диагонали ЛОЖНА: n=2, k=1, σ=(2,1), C=[[2,1],[2,1]] имеет ранг 1,
но diag(C) = σ. Поэтому доказательство использует полную норму Фробениуса
(с внедиагональными слагаемыми) через перемежение Томпсона из WeylInequality.lean.

Ссылка: Horn & Johnson, "Matrix Analysis" (2012), Theorem 7.4.9.
-/

/-! ### Теорема Эккарта–Юнга -/

/-- Теорема Эккарта–Юнга (норма Фробениуса): усечённое SVD —
    оптимальная аппроксимация ранга k по норме Фробениуса.
    
    Для любой матрицы B с rank(B) ≤ k:
    ‖A - truncatedSVD A k‖_F ≤ ‖A - B‖_F
    
    Стратегия доказательства (Horn & Johnson):
    1. Переходим в базис SVD, используя унитарную инвариантность
    2. В базисе SVD матрица A становится диагональной Σ
    3. Любая аппроксимация ранга k C = U* B V также имеет ранг ≤ k
    4. Перемежение Томпсона ограничивает сумму хвоста полной ошибкой Фробениуса
       (одних отклонений по диагонали недостаточно; см. замечание раздела) -/
theorem eckart_young_frobenius (A : Matrix n n ℂ) (k : ℕ)
    (B : Matrix n n ℂ) (hB : B.rank ≤ k) :
    ‖A - Matrix.SVD.truncatedSVD A k‖ ≤ ‖A - B‖ := by
  -- Сокращения для компонент SVD
  let U := Matrix.SVD.constructedU A
  let V := Matrix.SVD.rightUnitary A
  let Sig := diagonal (Complex.ofReal ∘ Matrix.SVD.singularValues A)
  let Sigk := diagonal (Complex.ofReal ∘ Matrix.SVD.truncatedSingularValues A k)
  let C := star (U : Matrix n n ℂ) * B * (V : Matrix n n ℂ)

  -- Шаг 1: rank(C) = rank(B) ≤ k
  have _hC : C.rank ≤ k := by
    calc C.rank = B.rank := rank_star_unitary_mul_unitary U B V
      _ ≤ k := hB

  -- Шаг 2: переводим обе ошибки в базис SVD через унитарную инвариантность
  have h_error_svd_basis : ‖A - B‖ = ‖Sig - C‖ := frobenius_error_in_svd_basis A B

  -- Шаг 3: ошибка усечённого SVD в базисе SVD равна ошибке диагонального усечения
  have h_truncated_in_basis : ‖A - Matrix.SVD.truncatedSVD A k‖ = ‖Sig - Sigk‖ := by
    have h1 := frobenius_error_truncatedSVD A k
    have h2 := frobenius_sq_truncated_diagonal A k
    have h_sq_eq : ‖A - Matrix.SVD.truncatedSVD A k‖^2 = ‖Sig - Sigk‖^2 := by rw [h1, h2]
    have h_nonneg1 : 0 ≤ ‖A - Matrix.SVD.truncatedSVD A k‖ := norm_nonneg _
    have h_nonneg2 : 0 ≤ ‖Sig - Sigk‖ := norm_nonneg _
    exact (sq_eq_sq₀ h_nonneg1 h_nonneg2).mp h_sq_eq

  -- Шаг 4: основное неравенство ‖Sig - Sigk‖ ≤ ‖Sig - C‖
  -- Доказываем ‖Sig - Sigk‖² ≤ ‖Sig - C‖² для любой матрицы C ранга k.

  suffices h_key : ‖Sig - Sigk‖^2 ≤ ‖Sig - C‖^2 by
    rw [h_truncated_in_basis, h_error_svd_basis]
    have h_nonneg1 : 0 ≤ ‖Sig - Sigk‖ := norm_nonneg _
    have h_nonneg2 : 0 ≤ ‖Sig - C‖ := norm_nonneg _
    have h_le := Real.sqrt_le_sqrt h_key
    rw [Real.sqrt_sq h_nonneg1, Real.sqrt_sq h_nonneg2] at h_le
    exact h_le

  -- Используем разложение Фробениуса: ‖Σ - C‖² = диагональная часть + внедиагональная
  -- Внедиагональная часть ≥ 0, поэтому достаточно показать:
  -- ‖Σ - Σₖ‖² ≤ ∑ᵢ |σᵢ - Cᵢᵢ|² + (off-diagonal ≥ 0)

  let σ := Matrix.SVD.singularValues A
  let σₖ := Matrix.SVD.truncatedSingularValues A k

  -- LHS: ‖Σ - Σₖ‖² = ∑ᵢ (tail σᵢ)²
  have h_lhs : ‖Sig - Sigk‖^2 = ∑ i : n, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 :=
    frobenius_sq_truncated_diagonal A k

  -- Разложение правой части через frobenius_sq_diagonal_minus_matrix
  have h_rhs : ‖Sig - C‖^2 = ∑ i, ‖(Complex.ofReal ∘ σ) i - C i i‖^2 +
      ∑ i, ∑ j, (if i ≠ j then ‖C i j‖^2 else 0) :=
    frobenius_sq_diagonal_minus_matrix (Complex.ofReal ∘ σ) C

  -- Внедиагональная сумма неотрицательна
  have h_offdiag_nonneg : 0 ≤ ∑ i, ∑ j, (if i ≠ j then ‖C i j‖^2 else 0) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> positivity

  rw [h_lhs, h_rhs]

  -- Достаточно показать: ∑ᵢ (tail σᵢ)² ≤ ∑ᵢ |σᵢ - Cᵢᵢ|² + внедиагональная часть
  -- Для одних диагональных слагаемых это НЕ верно (найденная ошибка).
  -- Однако полное неравенство с внедиагональными слагаемыми верно.

  -- СХЕМА МАТЕМАТИЧЕСКОГО ДОКАЗАТЕЛЬСТВА (Эккарт–Юнг–Мирский через перемежение):
  --
  -- Пусть s₁ ≥ s₂ ≥ ... ≥ sₙ — сингулярные значения (Σ - C).
  -- Тогда: ‖Σ - C‖² = ∑ⱼ sⱼ² (норма Фробениуса = сумма квадратов сингулярных значений)
  --
  -- Ключевой факт (неравенство Вейля): для любых матриц A, B:
  --   σⱼ(A + B) ≤ σ₁(A) + σⱼ(B) for all j
  --   σⱼ(A) ≤ σⱼ₊ₖ(A + B) + σₖ₊₁(B) для подходящих индексов
  --
  -- Applied to A = Σ - C and B = C (so A + B = Σ):
  -- Так как rank(C) ≤ k, матрица C имеет не более k ненулевых сингулярных значений.
  -- Поэтому σⱼ(C) = 0 for j > k.
  --
  -- По Вейлю: σⱼ(Σ) ≤ σⱼ(Σ - C) + σ₁(C) для всех j
  --          σⱼ(Σ - C) ≥ σⱼ(Σ) - σ₁(C)
  --
  -- For j > k: σⱼ(Σ) ≤ σⱼ(Σ - C) + σⱼ(C) = σⱼ(Σ - C) + 0 = σⱼ(Σ - C)
  --            (используем вариант с перемежением)
  --
  -- Поэтому: ∑_{j>k} σⱼ(Σ)² ≤ ∑_{j>k} σⱼ(Σ - C)² ≤ ∑ⱼ σⱼ(Σ - C)² = ‖Σ - C‖²
  --
  -- Утверждение математически верно по Horn & Johnson, Theorem 7.4.9.
  -- Теперь доказано через перемежение Томпсона из WeylInequality.lean

  -- Сначала разбираем пустой случай
  by_cases hn : Nonempty n
  case neg =>
    -- Если n пусто, все суммы тривиально равны 0
    have h_empty : IsEmpty n := not_nonempty_iff.mp hn
    simp only [@Finset.univ_eq_empty n _ h_empty, Finset.sum_empty, le_refl, add_zero]

  case pos =>
    -- Основное доказательство через перемежение Томпсона
    -- Ключевое наблюдение: при j ≥ k singularValues₀ Sig j ≤ singularValues₀ (Sig - C) (j-k)
    -- Так как Sig = diagonal(singularValues A), имеем равенство
    -- singularValues₀ Sig = singularValues₀ A
    -- (сингулярные значения диагональной матрицы с неотрицательными элементами — сами элементы)

    -- Правая часть = ‖Sig - C‖² = ∑ (singularValues (Sig - C))² по тождеству нормы Фробениуса
    have h_frob_sv : ‖Sig - C‖^2 = ∑ i, (Matrix.SVD.singularValues (Sig - C) i)^2 := by
      rw [frobenius_norm_sq_eq_trace]
      exact (Matrix.SVD.sum_sq_singularValues_eq_trace (Sig - C)).symm

    -- Используем h_rhs, чтобы получить правую часть = ‖Sig - C‖²
    have h_rhs' : ∑ i, ‖(Complex.ofReal ∘ σ) i - C i i‖^2 +
        ∑ i, ∑ j, (if i ≠ j then ‖C i j‖^2 else 0) = ‖Sig - C‖^2 := h_rhs.symm

    -- Преобразуем singularValues в singularValues₀ справа через перенумерацию
    have h_sv_sum : ∑ i : n, (Matrix.SVD.singularValues (Sig - C) i)^2 =
        ∑ j : Fin (Fintype.card n), (Matrix.SVD.singularValues₀ (Sig - C) j)^2 := by
      -- Формула singularValues_eq_singularValues₀: sv i = sv₀ (equivOfCardEq.symm i)
      -- Значит, нужно суммировать через equivOfCardEq: Fin (card n) ≃ n
      have h : ∀ i : n, (Matrix.SVD.singularValues (Sig - C) i)^2 =
          (Matrix.SVD.singularValues₀ (Sig - C)
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i))^2 := by
        intro i
        rw [Matrix.SVD.singularValues_eq_singularValues₀]
      simp_rw [h]
      -- Теперь: ∑ i : n, sv₀ (e.symm i)^2 = ∑ j : Fin n, sv₀ j^2
      -- Используем Fintype.sum_equiv с e.symm : n ≃ Fin (card n)
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      exact Fintype.sum_equiv e.symm
        (fun i => (Matrix.SVD.singularValues₀ (Sig - C) (e.symm i))^2)
        (fun j => (Matrix.SVD.singularValues₀ (Sig - C) j)^2)
        (fun i => rfl)

    -- Ключевая лемма: singularValues₀ Sig = singularValues₀ A
    -- Потому что Sig = diagonal(σ), где σ = singularValues A
    -- Для диагональной матрицы с неотрицательными элементами сингулярные значения — это
    -- в точности эти элементы (возможно, в другом порядке после сортировки)
    -- Здесь обе стороны используют одинаковый порядок сортировки через eigenvalues₀
    have h_sv_eq : ∀ j, Matrix.SVD.singularValues₀ Sig j = Matrix.SVD.singularValues₀ A j := by
      intro j
      -- План: Sig = diagonal(singularValues A) имеет те же сингулярные значения, что и A,
      -- так как сингулярные значения диагональной матрицы с неотриц. отсорт. элементами —
      -- сами эти элементы
      --
      -- Ключевые факты:
      -- 1. singularValues₀ M k = √(eigenvalues₀ (MᴴM) k)
      -- 2. Для Sig = diagonal(d) с d = singularValues A:
      --    Sigᴴ * Sig = diagonal(d²), так как Sig — вещественная диагональная
      -- 3. eigenvalues₀ матрицы diagonal(d²) = d² (элементы уже отсортированы, так как d антитонна)
      -- 4. √(d²) = d since d ≥ 0
      -- 5. Значит, singularValues₀ Sig = d = singularValues₀ A

      -- Связь SVD: из A = U * Sig * V* следует, что у Sigᴴ Sig и Aᴴ A одинаковые
      -- собственные значения
      -- Точнее: Sig = diagonal(singularValues A) и singularValues A = singularValues₀ A ∘ e,
      -- где e — каноническая эквивалентность.

      -- Сингулярные значения diagonal(Complex.ofReal ∘ sv) равны |sv| = sv (так как sv ≥ 0)
      -- Это следует из: (diagonal d)ᴴ * (diagonal d) = diagonal(|d|²)
      -- собственные значения diagonal(r²) = {r²} при r ≥ 0
      -- Значит, singularValues = √eigenvalues = |r| = r

      -- Доказываем это, показывая:
      -- Доказываем равенство: singularValues₀ Sig j = singularValues₀ A j
      -- Обе равны √(eigenvalues₀ (Aᴴ A) j) по определению

      -- Ключ: Sigᴴ * Sig = diagonal((singularValues A)²), так как Sig — вещественная диагональная
      have h_SigH_Sig : Sigᴴ * Sig = diagonal (fun i => (Complex.ofReal (Matrix.SVD.singularValues A i))^2) := by
        simp only [Sig, diagonal_conjTranspose]
        rw [diagonal_mul_diagonal]
        congr 1
        ext i
        simp only [Function.comp_apply, Pi.star_apply]
        -- Цель: star (↑(singularValues A i)) * ↑(singularValues A i) = ↑(singularValues A i) ^ 2
        -- Так как ofReal σ вещественно, star(ofReal σ) = ofReal σ
        simp only [Complex.star_def, Complex.conj_ofReal, sq]

      -- А Aᴴ * A имеет собственные значения (singularValues A)² = (singularValues₀ A ∘ e)²,
      -- где e : Fin (card n) ≃ n

      -- eigenvalues₀ матрицы Sigᴴ * Sig равны таковым для Aᴴ * A,
      -- потому что у них одинаковый характеристический многочлен (оба = ∏(X - σᵢ²))

      -- Для диагональных матриц: eigenvalues₀ = отсортированные диагональные элементы
      -- singularValues A уже отсортированы (антитонны) через eigenvalues₀
      -- Отсюда получаем: eigenvalues₀(Sigᴴ Sig) = (singularValues A)² = eigenvalues₀(Aᴴ A)

      -- Поэтому получаем singularValues₀ Sig = √eigenvalues₀(Sigᴴ Sig) =
      --   √eigenvalues₀(Aᴴ A) = singularValues₀ A

      -- Нужно показать: √(eigenvalues₀ (Sigᴴ*Sig) j) = √(eigenvalues₀ (Aᴴ*A) j)
      -- Это следует из eigenvalues₀ (Sigᴴ*Sig) j = eigenvalues₀ (Aᴴ*A) j

      -- Используем то, что обе эрмитовы матрицы имеют одинаковый характеристический многочлен
      have h_AHA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
      have h_SigHSig : (Sigᴴ * Sig).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Sig

      have h_charpoly_eq : (Sigᴴ * Sig).charpoly = (Aᴴ * A).charpoly := by
        -- charpoly диагональной = произведение (X - элементы)
        rw [h_SigH_Sig, charpoly_diagonal]

        -- Используем IsHermitian.charpoly_eq
        have h_AHA_charpoly := h_AHA.isHermitian.charpoly_eq
        rw [h_AHA_charpoly]

        -- Нужно: ∏ i, (X - C(σᵢ²)) = ∏ i, (X - C(eigenvalues(Aᴴ A) i))
        apply Finset.prod_congr rfl
        intro i _
        have h_sv_sq := Matrix.SVD.singularValues_sq A i
        rw [← Complex.ofReal_pow, sq]
        rw [sq] at h_sv_sq
        congr 2
        exact congrArg Complex.ofReal h_sv_sq

      -- Теперь применяем eigenvalues_eq_eigenvalues_iff и получаем равенство собственных значений
      have h_eig_eq := (h_SigHSig.isHermitian.eigenvalues_eq_eigenvalues_iff h_AHA.isHermitian).mpr h_charpoly_eq
      -- h_eig_eq : равенство собственных значений: eigenvalues (Sigᴴ Sig) = eigenvalues (Aᴴ A)

      -- Получаем равенство eigenvalues₀ в индексе j
      have h_at_j : h_SigHSig.isHermitian.eigenvalues₀ j = h_AHA.isHermitian.eigenvalues₀ j := by
        have := congrFun h_eig_eq
        unfold Matrix.IsHermitian.eigenvalues at this
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
        have h := this (e j)
        simp only [e, Equiv.symm_apply_apply] at h
        exact h

      -- Теперь показываем равенство singularValues₀ через sqrt
      simp only [Matrix.SVD.singularValues₀]
      -- Применяем congrArg к √, чтобы перенести равенство eigenvalues₀
      apply congrArg Real.sqrt
      -- h_at_j : h_SigHSig.isHermitian.eigenvalues₀ j = h_AHA.isHermitian.eigenvalues₀ j
      -- Цель — равенство: (psd Sig).isHermitian.eigenvalues₀ j = (psd A).isHermitian.eigenvalues₀ j
      -- Оба доказательства по определению равны (оба — `posSemidef_conjTranspose_mul_self _`)
      have h_eig_SigH : h_SigHSig.isHermitian.eigenvalues₀ j =
          (posSemidef_conjTranspose_mul_self Sig).isHermitian.eigenvalues₀ j := rfl
      have h_eig_AH : h_AHA.isHermitian.eigenvalues₀ j =
          (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ j := rfl
      rw [← h_eig_SigH, ← h_eig_AH]
      exact h_at_j

    -- Применяем границы цепочкой из двух неравенств:
    -- Шаг 1: поэлементное перемежение на хвосте (j ≥ k)
    -- Шаг 2: перенумерованная сумма ≤ полная сумма

    -- Перенумеровываем левую часть к форме с фильтром
    have h_lhs_reindex : ∑ i : n, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 =
        ∑ j : Fin (Fintype.card n), (if k ≤ j.val then (Matrix.SVD.singularValues₀ A j)^2 else 0) := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      have h : ∀ i : n, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 =
          (if k ≤ (e.symm i).val then (Matrix.SVD.singularValues₀ A (e.symm i))^2 else 0) := by
        intro i
        unfold Matrix.SVD.truncatedSingularValues_tail
        simp only [e]
        split_ifs with h1
        · ring
        · ring
      simp_rw [h]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

    -- Преобразуем к сумме по фильтру
    have h_filter_eq : ∑ j : Fin (Fintype.card n), (if k ≤ j.val then (Matrix.SVD.singularValues₀ A j)^2 else 0) =
        (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
          (fun j => (Matrix.SVD.singularValues₀ A j)^2) := by
      rw [← Finset.sum_filter]

    -- Шаг 1: поэлементное перемежение на отфильтрованном множестве
    -- For j ≥ k: (sv₀ A j)² ≤ (sv₀ (Sig-C) (j-k))²
    have h_interlacing_sum :
        (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
          (fun j => (Matrix.SVD.singularValues₀ A j)^2) ≤
        (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
          (fun j => (Matrix.SVD.singularValues₀ (Sig - C) ⟨j.val - k, by omega⟩)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : k ≤ j.val := (Finset.mem_filter.mp hj).2
      have h_interlace := Matrix.WeylInequality.interlacing_low_rank_subtraction Sig C k _hC j hjk
      have h_nonneg_SigC : 0 ≤ Matrix.SVD.singularValues₀ (Sig - C) ⟨j.val - k, by omega⟩ :=
        Matrix.SVD.singularValues₀_nonneg _ _
      have h_nonneg_Sig : 0 ≤ Matrix.SVD.singularValues₀ Sig j :=
        Matrix.SVD.singularValues₀_nonneg _ _
      -- Show (sv₀ A j)² ≤ (sv₀ (Sig-C) (j-k))²
      calc (Matrix.SVD.singularValues₀ A j)^2
          = (Matrix.SVD.singularValues₀ Sig j)^2 := by rw [h_sv_eq]
        _ ≤ (Matrix.SVD.singularValues₀ (Sig - C) ⟨j.val - k, by omega⟩)^2 := by
            have h_nonneg_A : 0 ≤ Matrix.SVD.singularValues₀ A j :=
              Matrix.SVD.singularValues₀_nonneg _ _
            nlinarith [sq_nonneg (Matrix.SVD.singularValues₀ Sig j),
                       sq_nonneg (Matrix.SVD.singularValues₀ (Sig - C) ⟨j.val - k, by omega⟩),
                       h_interlace, h_nonneg_Sig, h_nonneg_SigC, h_sv_eq j]

    -- Шаг 2: перенумерованная сумма ≤ полной суммы
    -- Ключевое наблюдение: при j ≥ k индекс (j - k) пробегает 0..(card n - k - 1)
    -- Это инъективное отображение в 0..(card n - 1), поэтому сумма ≤ полной суммы
    have h_subset_sum :
        (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
          (fun j => (Matrix.SVD.singularValues₀ (Sig - C) ⟨j.val - k, by omega⟩)^2) ≤
        ∑ j : Fin (Fintype.card n), (Matrix.SVD.singularValues₀ (Sig - C) j)^2 := by
      -- Все слагаемые неотрицательны
      have h_term_nonneg : ∀ j, 0 ≤ (Matrix.SVD.singularValues₀ (Sig - C) j)^2 := fun j => sq_nonneg _

      -- Сдвинутые индексы {j - k : j ≥ k} — подмножество {0, ..., card n - 1}
      -- Можно оценить суммой по всем индексам, так как все слагаемые неотрицательны

      -- Рассуждение через транзитивность:
      -- Левая часть = сумма по фильтру от f(j-k)
      -- Показываем, что она равна сумме по образу сдвига
      -- Образ — подмножество, значит сумма ≤ полной суммы

      -- Определяем функцию сдвига
      let shift : Fin (Fintype.card n) → Fin (Fintype.card n) :=
        fun j => if h : k ≤ j.val then ⟨j.val - k, by omega⟩ else ⟨0, by omega⟩

      -- Функция, применённая со сдвигом
      let g : Fin (Fintype.card n) → ℝ := fun j => (Matrix.SVD.singularValues₀ (Sig - C) j)^2

      -- Показываем: левая часть = сумма g по образу сдвига, ограниченного на фильтр
      have h_sum_eq : (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
            (fun j => (Matrix.SVD.singularValues₀ (Sig - C) ⟨j.val - k, by omega⟩)^2) =
          (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
            (fun j => g (shift j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [g, shift]
        have hjk : k ≤ j.val := (Finset.mem_filter.mp hj).2
        simp only [hjk, dite_true]

      rw [h_sum_eq]

      -- Образ сдвига на фильтре — подмножество univ
      -- Используем sum_le_sum_of_subset
      have h_image_subset : (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).image shift ⊆ Finset.univ := by
        intro x _
        exact Finset.mem_univ x

      -- сдвиг инъективен на фильтре
      have h_shift_inj : Set.InjOn shift (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ : Set _) := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj₁ hj₂
        simp only [shift] at heq
        simp only [hj₁, hj₂, dite_true] at heq
        have h_val_eq : j₁.val - k = j₂.val - k := Fin.mk.inj heq
        ext
        omega

      -- Используем sum_image для преобразования: filter.sum (g ∘ shift) = image.sum g
      have h_sum_image := Finset.sum_image h_shift_inj (f := g)

      calc (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum (fun j => g (shift j))
          = ((Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).image shift).sum g := h_sum_image.symm
        _ ≤ Finset.univ.sum g := by
            apply Finset.sum_le_sum_of_subset_of_nonneg h_image_subset
            intro i _ _
            exact h_term_nonneg i
        _ = ∑ j : Fin (Fintype.card n), (Matrix.SVD.singularValues₀ (Sig - C) j)^2 := rfl

    -- Сцепляем неравенства
    calc ∑ i : n, (Matrix.SVD.truncatedSingularValues_tail A k i)^2
        = ∑ j : Fin (Fintype.card n), (if k ≤ j.val then (Matrix.SVD.singularValues₀ A j)^2 else 0) := h_lhs_reindex
      _ = (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
            (fun j => (Matrix.SVD.singularValues₀ A j)^2) := h_filter_eq
      _ ≤ (Finset.filter (fun j : Fin (Fintype.card n) => k ≤ j.val) Finset.univ).sum
            (fun j => (Matrix.SVD.singularValues₀ (Sig - C) ⟨j.val - k, by omega⟩)^2) := h_interlacing_sum
      _ ≤ ∑ j : Fin (Fintype.card n), (Matrix.SVD.singularValues₀ (Sig - C) j)^2 := h_subset_sum
      _ = ∑ i : n, (Matrix.SVD.singularValues (Sig - C) i)^2 := h_sv_sum.symm
      _ = ‖Sig - C‖^2 := h_frob_sv.symm
      _ = ∑ i, ‖(Complex.ofReal ∘ σ) i - C i i‖^2 +
          ∑ i, ∑ j, (if i ≠ j then ‖C i j‖^2 else 0) := h_rhs'.symm

end EckartYoung

end Matrix.FrobeniusNorm

end Hagi.External.Flywheel
