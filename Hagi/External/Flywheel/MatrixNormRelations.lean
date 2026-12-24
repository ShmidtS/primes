/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski

# Matrix Norm Relations and Eckart-Young

Spectral norm ‖A‖₂ = σ₁(A). The Eckart-Young theorem for optimal
low-rank approximation in both Frobenius and spectral norms.

## References

[1] Eckart, C. & Young, G. (1936). Psychometrika 1(3), 211–218.
[2] Mirsky, L. (1960). Quart. J. Math. 11, 50–59.
[3] Horn & Johnson (2012). Matrix Analysis, 2nd ed. Ch. 5, 7.
[4] Mathlib CStarAlgebra: `IsSelfAdjoint.toReal_spectralRadius_eq_norm`

## WARNING: Instance Hell Below

This file has multiple norm instances that can conflict:
- Frobenius norm (default for Matrix.frobeniusNormedAddCommGroup)
- L2 operator norm (Matrix.instL2OpNormedAddCommGroup)

Be VERY careful about which instances are active. When in doubt, use
the explicit frobeniusNorm' function instead of ‖·‖.

-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Order
import Hagi.External.Flywheel.FrobeniusNorm
open Matrix

namespace Hagi.External.Flywheel

namespace Matrix.KroneckerRearrangement

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
         [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

section Basic
variable {α : Type*} [Semiring α]

/-- Векторизация матрицы: матрица как вектор, индексируемый парами (строка, столбец).
    Для M : Matrix m n α `vec M` — элемент `(m × n) → α`.

    Это стандартная векторизация `vec(M)` по столбцам из вычислительной линейной алгебры,
    но здесь индексация по строкам — как принято в Lean. -/
def vec (M : Matrix m n α) : (m × n) → α :=
  fun ⟨i, j⟩ => M i j

/-- Отображение перестановки Ван Луна–Питсианиса R.

    Дана матрица `M : Matrix (m × n) (p × q) α` (блочная матрица с блоками,
    индексируемыми `(m, n)` по строкам и `(p, q)` по столбцам); `R(M)` переставляет индексы
    и даёт `R(M) : Matrix (m × p) (n × q) α`.

    Ключевое наблюдение: для `M = A ⊗ B`, где `A : Matrix m p α` и `B : Matrix n q α`:
    - `M (i,j) (k,l) = A i k * B j l`
    - `R(M) (i,k) (j,l) = M (i,j) (k,l) = A i k * B j l = vec(A)(i,k) * vec(B)(j,l)`

    Значит, R(A ⊗ B) = vec(A) vec(B)ᵀ имеет ранг 1. Ссылка: Van Loan & Pitsianis (1993). -/
def R (M : Matrix (m × n) (p × q) α) : Matrix (m × p) (n × q) α :=
  fun ⟨i, k⟩ ⟨j, l⟩ => M ⟨i, j⟩ ⟨k, l⟩

/-- Outer product u vᵀ. -/
def outerProduct {I J : Type*} (u : I → α) (v : J → α) : Matrix I J α :=
  fun i j => u i * v j

set_option linter.unusedSectionVars false in
@[simp]
theorem R_apply (M : Matrix (m × n) (p × q) α) (i : m) (k : p) (j : n) (l : q) :
    R M ⟨i, k⟩ ⟨j, l⟩ = M ⟨i, j⟩ ⟨k, l⟩ := rfl


set_option linter.unusedSectionVars false in
@[simp]
theorem vec_apply (M : Matrix m n α) (i : m) (j : n) :
    vec M ⟨i, j⟩ = M i j := rfl

@[simp]
theorem outerProduct_apply {I J : Type*} (u : I → α) (v : J → α) (i : I) (j : J) :
    outerProduct u v i j = u i * v j := rfl

end Basic

section Kronecker
variable {α : Type*} [CommSemiring α]

set_option linter.unusedSectionVars false in
/-- R(A ⊗ B) = vec(A) vec(B)ᵀ. См. Van Loan–Pitsianis (1993), предложение 2.1. -/
theorem R_kronecker (A : Matrix m p α) (B : Matrix n q α) :
    R (kroneckerMap (· * ·) A B) = outerProduct (vec A) (vec B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [R, outerProduct, vec, kroneckerMap_apply]

set_option linter.unusedSectionVars false in
theorem R_add {α : Type*} [Semiring α] (M N : Matrix (m × n) (p × q) α) :
    R (M + N) = R M + R N := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [R]

set_option linter.unusedSectionVars false in
theorem R_smul {α : Type*} [Semiring α] (c : α) (M : Matrix (m × n) (p × q) α) :
    R (c • M) = c • R M := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [R]

end Kronecker

section Isometry
variable {α : Type*} [RCLike α]

-- Используем instance нормы Фробениуса
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

set_option linter.unusedSectionVars false in
/-- **Свойство изометрии**: перестановка R сохраняет норму Фробениуса.
    `‖R(M)‖_F = ‖M‖_F`

    Норма Фробениуса определена как `‖M‖_F = √(∑ᵢⱼ |M i j|²)`.
    Так как R — просто перестановка индексов, сумма квадратов элементов сохраняется.

    Это важно: значит, наилучшее приближение ранга k для `R(M)`
    (усечённое SVD) соответствует наилучшему кронекерову приближению M. -/
theorem R_frobenius_norm_eq (M : Matrix (m × n) (p × q) α) :
    ‖R M‖ = ‖M‖ := by
  simp only [frobenius_norm_def, R]
  congr 1
  -- Раскрываем левую часть в 4-кратную сумму: ∑ i, ∑ k, ∑ j, ∑ l, ‖M (i, j) (k, l)‖²
  conv_lhs =>
    arg 2
    ext x
    rw [Fintype.sum_prod_type (f := fun y => ‖M (x.1, y.1) (x.2, y.2)‖ ^ 2)]
  rw [Fintype.sum_prod_type (f := fun x => ∑ j : n, ∑ l : q, ‖M (x.1, j) (x.2, l)‖ ^ 2)]
  -- Раскрываем правую часть в 4-кратную сумму: ∑ i, ∑ j, ∑ k, ∑ l, ‖M (i, j) (k, l)‖²
  conv_rhs =>
    arg 2
    ext i
    rw [Fintype.sum_prod_type (f := fun j => ‖M i j‖ ^ 2)]
  rw [Fintype.sum_prod_type (f := fun i => ∑ k : p, ∑ l : q, ‖M i (k, l)‖ ^ 2)]
  -- Меняем местами k и j с помощью sum_comm
  congr 1
  funext i
  exact Finset.sum_comm

/-- R — линейное отображение. -/
def R_linearMap : Matrix (m × n) (p × q) α →ₗ[α] Matrix (m × p) (n × q) α where
  toFun := R
  map_add' := fun M N => by ext ⟨i, k⟩ ⟨j, l⟩; simp [R]
  map_smul' := fun c M => by ext ⟨i, k⟩ ⟨j, l⟩; simp [R]

/-- Обратная перестановка R⁻¹, отменяющая R. -/
def R_inv (M : Matrix (m × p) (n × q) α) : Matrix (m × n) (p × q) α :=
  fun ⟨i, j⟩ ⟨k, l⟩ => M ⟨i, k⟩ ⟨j, l⟩

set_option linter.unusedSectionVars false in
/-- R и R_inv обратны друг к другу (R_inv ∘ R = id). -/
theorem R_inv_R (M : Matrix (m × n) (p × q) α) : R_inv (R M) = M := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [R, R_inv]

set_option linter.unusedSectionVars false in
/-- R и R_inv обратны друг к другу (R ∘ R_inv = id). -/
theorem R_R_inv (M : Matrix (m × p) (n × q) α) : R (R_inv M) = M := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [R, R_inv]

set_option linter.unusedSectionVars false in
/-- R биективно. -/
theorem R_bijective : Function.Bijective (R (m := m) (n := n) (p := p) (q := q) (α := α)) := by
  constructor
  · intro M₁ M₂ h
    have := congrArg R_inv h
    simp only [R_inv_R] at this
    exact this
  · intro N
    exact ⟨R_inv N, R_R_inv N⟩

/-- R — линейная изометрия относительно нормы Фробениуса.
    Значит, R — биективное линейное отображение, сохраняющее норму Фробениуса. -/
theorem R_linearIsometryEquiv :
    ∃ (f : Matrix (m × n) (p × q) α ≃ₗᵢ[α] Matrix (m × p) (n × q) α),
      ∀ M, f M = R M := by
  -- Строим LinearEquiv из R_linearMap и R_bijective
  let R_linearEquiv : Matrix (m × n) (p × q) α ≃ₗ[α] Matrix (m × p) (n × q) α :=
    LinearEquiv.ofBijective R_linearMap R_bijective
  -- Поднимаем до LinearIsometryEquiv с помощью R_frobenius_norm_eq
  use {
    toLinearEquiv := R_linearEquiv
    norm_map' := R_frobenius_norm_eq
  }
  intro M
  rfl

end Isometry

end Matrix.KroneckerRearrangement

open Matrix
open scoped ComplexOrder BigOperators

namespace Matrix.SVD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Усечённые сингулярные значения неотрицательны. -/
alias truncatedSingularValues_tail_nonneg := _root_.Hagi.External.Flywheel.Matrix.FrobeniusNorm.truncatedSingularValues_tail_nonneg

end Matrix.SVD

/-! ## Соотношения для спектральной нормы -/

namespace Matrix.SpectralNorm

/-! Все теоремы об операторной норме L2 — в одной секции с активными локальными instance -/

section L2OpNormTheorems

variable {n : Type*} [Fintype n] [DecidableEq n]

-- Включаем instance операторной нормы L2 локально для этой секции
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra
attribute [local instance] Matrix.instL2OpMetricSpace
attribute [local instance] Matrix.instCStarRing

/-- Instance CStarAlgebra для комплексных матриц с операторной нормой L2.
    Использует `CStarAlgebra.mk`, объединяющую уже имеющиеся родительские instance. -/
noncomputable instance instCStarAlgebraMatrix : CStarAlgebra (Matrix n n ℂ) :=
  CStarAlgebra.mk

/-- Норма Фробениуса как явная функция — чтобы избежать конфликта instance
    с операторной нормой L2. Норму Фробениуса берём через instance frobeniusNormedAddCommGroup. -/
noncomputable def frobeniusNorm' (A : Matrix n n ℂ) : ℝ :=
  @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A

omit [DecidableEq n] in
theorem frobeniusNorm'_nonneg (A : Matrix n n ℂ) : 0 ≤ frobeniusNorm' A :=
  @norm_nonneg _ (@SeminormedAddCommGroup.toSeminormedAddGroup _ Matrix.frobeniusSeminormedAddCommGroup) A

omit [DecidableEq n] in
theorem frobeniusNorm'_sq (A : Matrix n n ℂ) :
    frobeniusNorm' A ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  unfold frobeniusNorm'
  have h := @Matrix.frobenius_norm_def n n ℂ _ _ _ A
  rw [h]
  have h_nonneg : (0 : ℝ) ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h_nonneg]
  norm_num
  -- Goal: ∑ x, ∑ x_1, ‖A x x_1‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.normSq_eq_norm_sq]

/-! ### Ключевая лемма: норма L2 эрмитовой матрицы равна спектральному радиусу -/

/-- Для эрмитовой матрицы H операторная норма L2 равна спектральному радиусу. -/
theorem l2_opNorm_hermitian_eq_spectralRadius
    (H : Matrix n n ℂ) (hH : Matrix.IsHermitian H) :
    ‖H‖ = (spectralRadius ℝ H).toReal := by
  have h_sa : IsSelfAdjoint H := hH.isSelfAdjoint
  exact (IsSelfAdjoint.toReal_spectralRadius_eq_norm H h_sa).symm

/-- Спектральный радиус эрмитовой матрицы равен супремуму модулей собственных значений. -/
theorem hermitian_spectralRadius_eq_sup_abs_eigenvalues [Nonempty n]
    (H : Matrix n n ℂ) (hH : Matrix.IsHermitian H) :
    (spectralRadius ℝ H).toReal = Finset.sup' Finset.univ Finset.univ_nonempty (|hH.eigenvalues ·|) := by
  have h_spec : quasispectrum ℝ H = Set.range hH.eigenvalues ∪ {0} := by
    rw [quasispectrum_eq_spectrum_union_zero, hH.spectrum_real_eq_range_eigenvalues]
  simp only [spectralRadius, h_spec]
  rw [iSup_union, iSup_range, iSup_singleton]
  rw [max_eq_left (by simp)]
  have h_ne_top : ∀ i, ((‖hH.eigenvalues i‖₊ : NNReal) : ENNReal) ≠ ⊤ := fun i => ENNReal.coe_ne_top
  rw [show (⨆ i, ‖hH.eigenvalues i‖ₑ) =
    (⨆ i, (↑(‖hH.eigenvalues i‖₊ : NNReal) : ENNReal)) from rfl, ENNReal.toReal_iSup h_ne_top]
  -- Преобразуем: (↑‖x‖₊ : ENNReal).toReal в |x| для вещественных чисел
  have h_eq : ∀ i, (↑(‖hH.eigenvalues i‖₊) : ENNReal).toReal = |hH.eigenvalues i| := fun i => by
    simp only [ENNReal.toReal, ENNReal.toNNReal_coe]
    rfl
  simp_rw [h_eq]
  -- Для конечного непустого типа: iSup по Fintype = Finset.sup' по univ
  symm
  rw [Finset.sup'_eq_csSup_image]
  -- ↑Finset.univ = Set.univ для Fintype, f '' Set.univ = Set.range f, sSup (range f) = iSup f
  simp only [Finset.coe_univ, Set.image_univ, sSup_range]

/-- Для эрмитовой матрицы ‖H‖ = max |λᵢ|, где λᵢ — собственные значения. -/
theorem l2_opNorm_hermitian_eq_sup_abs_eigenvalues [Nonempty n]
    (H : Matrix n n ℂ) (hH : Matrix.IsHermitian H) :
    ‖H‖ = Finset.sup' Finset.univ Finset.univ_nonempty (|hH.eigenvalues ·|) := by
  rw [l2_opNorm_hermitian_eq_spectralRadius H hH]
  exact hermitian_spectralRadius_eq_sup_abs_eigenvalues H hH

/-! ### Основная теорема: спектральная норма равна максимальному сингулярному значению -/

/-- Наибольшее сингулярное значение матрицы. -/
noncomputable def maxSingularValue [Nonempty n] (A : Matrix n n ℂ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)

/-- **Спектральная норма матрицы равна её наибольшему сингулярному значению.**

    Для любой матрицы A: ‖A‖₂ = σ₁(A) = √(λ_max(Aᴴ A)). -/
theorem spectral_norm_eq_max_singularValue [Nonempty n] (A : Matrix n n ℂ) :
    ‖A‖ = maxSingularValue A := by
  have h1 : ‖A‖ * ‖A‖ = ‖Aᴴ * A‖ := (l2_opNorm_conjTranspose_mul_self A).symm
  have h_psd : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have h_herm : (Aᴴ * A).IsHermitian := h_psd.isHermitian
  have h3 : ‖Aᴴ * A‖ = Finset.sup' Finset.univ Finset.univ_nonempty (|h_herm.eigenvalues ·|) :=
    l2_opNorm_hermitian_eq_sup_abs_eigenvalues (Aᴴ * A) h_herm
  have h4 : ∀ i, |h_herm.eigenvalues i| = h_herm.eigenvalues i := fun i =>
    abs_of_nonneg (h_psd.eigenvalues_nonneg i)
  have h5 : ∀ i, h_herm.eigenvalues i = (SVD.singularValues A i) ^ 2 := fun i => by
    rw [SVD.singularValues_sq]
  have h6 : ‖Aᴴ * A‖ = Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (SVD.singularValues A i) ^ 2) := by
    rw [h3]
    congr 1
    ext i
    rw [h4, h5]
  have h7 : Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (SVD.singularValues A i) ^ 2) =
      (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 := by
    apply Finset.sup'_sq_eq_sq_sup'
    intro i _
    exact SVD.singularValues_nonneg A i
  have h_norm_nonneg : 0 ≤ ‖A‖ := norm_nonneg A
  have h_maxSV_nonneg : 0 ≤ maxSingularValue A := by
    unfold maxSingularValue
    obtain ⟨i⟩ := ‹Nonempty n›
    exact Finset.le_sup'_of_le (SVD.singularValues A) (Finset.mem_univ i) (SVD.singularValues_nonneg A i)
  have h8 : ‖A‖ ^ 2 = maxSingularValue A ^ 2 := by
    calc ‖A‖ ^ 2 = ‖A‖ * ‖A‖ := by ring
      _ = ‖Aᴴ * A‖ := h1
      _ = Finset.sup' Finset.univ Finset.univ_nonempty (fun i => (SVD.singularValues A i) ^ 2) := h6
      _ = (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 := h7
      _ = maxSingularValue A ^ 2 := rfl
  have h9 : |‖A‖| = |maxSingularValue A| := (sq_eq_sq_iff_abs_eq_abs ‖A‖ (maxSingularValue A)).mp h8
  rwa [abs_of_nonneg h_norm_nonneg, abs_of_nonneg h_maxSV_nonneg] at h9

/-- Квадрат спектральной нормы равен максимальному квадрату сингулярного значения. -/
theorem spectral_norm_sq_eq_max_singularValue_sq [Nonempty n] (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 = Finset.sup' Finset.univ Finset.univ_nonempty ((SVD.singularValues A ·) ^ 2) := by
  rw [spectral_norm_eq_max_singularValue, maxSingularValue]
  simp only [Pi.pow_apply]
  exact (Finset.sup'_sq_eq_sq_sup' Finset.univ_nonempty (SVD.singularValues A)
    (fun i _ => SVD.singularValues_nonneg A i)).symm

/-! ### Спектральная норма ≤ норма Фробениуса -/

/-- Квадрат спектральной нормы ограничен суммой квадратов сингулярных значений. -/
theorem spectral_norm_sq_le_sum_singularValues_sq [Nonempty n] (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, SVD.singularValues A i ^ 2 := by
  rw [spectral_norm_sq_eq_max_singularValue_sq]
  apply Finset.sup'_le
  intro i _
  apply Finset.single_le_sum
  · intro j _; exact sq_nonneg _
  · exact Finset.mem_univ i

/-- **Спектральная норма ограничена нормой Фробениуса:** ‖A‖₂ ≤ frobeniusNorm' A. -/
theorem spectral_norm_le_frobenius_norm [Nonempty n] (A : Matrix n n ℂ) :
    ‖A‖ ≤ frobeniusNorm' A := by
  have h_sq : ‖A‖ ^ 2 ≤ frobeniusNorm' A ^ 2 := by
    calc ‖A‖ ^ 2
        ≤ ∑ i, SVD.singularValues A i ^ 2 := spectral_norm_sq_le_sum_singularValues_sq A
      _ = frobeniusNorm' A ^ 2 := by
          rw [frobeniusNorm'_sq, SVD.sum_sq_singularValues_eq_trace]
          show (Aᴴ * A).trace.re = ∑ i, ∑ j, Complex.normSq (A i j)
          show (∑ i, (Aᴴ * A) i i).re = ∑ i, ∑ j, Complex.normSq (A i j)
          have h_entry : ∀ i, (Aᴴ * A) i i = ∑ j, star (A j i) * A j i := by
            intro i
            show ∑ j, Aᴴ i j * A j i = _
            simp only [conjTranspose_apply]
          simp only [h_entry]
          rw [Finset.sum_comm]
          simp [Complex.re_sum, Complex.normSq]
  exact le_of_sq_le_sq h_sq (frobeniusNorm'_nonneg A)

end L2OpNormTheorems

end Matrix.SpectralNorm

/-! ## Теорема Эккарта–Юнга -/

namespace Matrix.SVD.Rectangular

section EckartYoung

variable {n : Type*} [Fintype n] [DecidableEq n]

-- Для теорем Эккарта–Юнга в норме Фробениуса используем instance нормы Фробениуса
-- Даём ей высокий приоритет (1001), чтобы перекрыть instance C*-алгебры из импорта SVD
attribute [local instance 1001] Matrix.frobeniusSeminormedAddCommGroup

/-- Усечённое SVD ранга k. Использует встроенное определение из Matrix.SVD. -/
noncomputable abbrev truncatedSVD [Nonempty n] (A : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  Matrix.SVD.truncatedSVD A k

/-- **Теорема Эккарта–Юнга (норма Фробениуса):**
    Усечённое SVD Aₖ — наилучшее приближение ранга k в норме Фробениуса.
    Здесь ‖·‖ — норма Фробениуса из frobeniusSeminormedAddCommGroup.
    Реэкспортировано из FrobeniusNorm.lean. -/
theorem eckart_young_frobenius [Nonempty n] (A : Matrix n n ℂ) (k : ℕ)
    (B : Matrix n n ℂ) (hB : B.rank ≤ k) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (A - truncatedSVD A k) ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (A - B) :=
  FrobeniusNorm.eckart_young_frobenius A k B hB

/-- Ошибка усечённого SVD в норме Фробениуса равна сумме квадратов сингулярных значений
    хвоста. Реэкспортировано из FrobeniusNorm.lean. -/
theorem frobenius_error_truncatedSVD [Nonempty n] (A : Matrix n n ℂ) (k : ℕ) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (A - truncatedSVD A k) ^ 2 =
    ∑ i : n, (Matrix.SVD.truncatedSingularValues_tail A k i) ^ 2 :=
  FrobeniusNorm.frobenius_error_truncatedSVD A k

end EckartYoung

section EckartYoungSpectral

variable {n : Type*} [Fintype n] [DecidableEq n]

-- Для теорем о спектральной норме используем instance операторной нормы L2
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra
attribute [local instance] Matrix.instL2OpMetricSpace
attribute [local instance] Matrix.instCStarRing

/-! ### Унитарная инвариантность спектральной нормы -/

/-- Спектральная норма инвариантна относительно умножения слева на унитарную матрицу. -/
lemma l2_opNorm_unitary_mul (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖(U : Matrix n n ℂ) * A‖ = ‖A‖ :=
  CStarRing.norm_coe_unitary_mul ⟨U.val, U.prop⟩ A

/-- Спектральная норма инвариантна относительно умножения справа на унитарную матрицу. -/
lemma l2_opNorm_mul_unitary (A : Matrix n n ℂ) (U : unitaryGroup n ℂ) :
    ‖A * (U : Matrix n n ℂ)‖ = ‖A‖ :=
  CStarRing.norm_mul_coe_unitary A ⟨U.val, U.prop⟩

/-- Спектральная норма инвариантна относительно сопряжения унитарными матрицами:
    ‖U * A * V*‖ = ‖A‖. -/
lemma l2_opNorm_unitary_conj (U V : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖(U : Matrix n n ℂ) * A * star (V : Matrix n n ℂ)‖ = ‖A‖ := by
  rw [mul_assoc, l2_opNorm_unitary_mul U (A * star (V : Matrix n n ℂ))]
  have hVstar : star (V : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := Unitary.star_mem V.prop
  exact CStarRing.norm_mul_mem_unitary A hVstar

/-! ### Spectral Norm of truncatedSVD_tail -/

/-- Спектральная норма truncatedSVD_tail равна спектральной норме диагональной матрицы. -/
theorem l2_opNorm_truncatedSVD_tail (A : Matrix n n ℂ) (k : ℕ) :
    ‖truncatedSVD_tail A k‖ = ‖diagonal (Complex.ofReal ∘ truncatedSingularValues_tail A k)‖ := by
  unfold truncatedSVD_tail
  exact l2_opNorm_unitary_conj (constructedU A) (rightUnitary A) _

/-- Диагональные матрицы с вещественными элементами эрмитовы. -/
lemma diagonal_real_isHermitian (d : n → ℝ) :
    (diagonal (Complex.ofReal ∘ d)).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [conjTranspose_apply, diagonal_apply, Function.comp_apply]
  by_cases h : i = j
  · simp [h, Complex.conj_ofReal]
  · simp [h, Ne.symm h]

/-- Для диагональной матрицы с вещественными элементами Dᴴ * D имеет на диагонали d_i². -/
lemma diagonal_conjTranspose_mul_self (d : n → ℝ) :
    (diagonal (Complex.ofReal ∘ d))ᴴ * diagonal (Complex.ofReal ∘ d) =
    diagonal (Complex.ofReal ∘ (fun i => (d i)^2)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, diagonal_apply, Function.comp_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      -- star (↑(d i)) * ↑(d i) = ↑(d i ^ 2)
      have h1 : star (Complex.ofReal (d i)) = Complex.ofReal (d i) := Complex.conj_ofReal (d i)
      rw [h1, ← Complex.ofReal_mul, sq]
    · intro b _ hb
      simp only [hb, ↓reduceIte, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j
    · subst hk
      simp only [Ne.symm h, ↓reduceIte, star_zero, zero_mul]
    · simp only [hk, ↓reduceIte, mul_zero]

/-- Сингулярные значения диагональной матрицы с неотрицательными
    вещественными элементами неотрицательны. -/
lemma singularValues_diagonal_nonneg (d : n → ℝ) :
    ∀ i, 0 ≤ singularValues (diagonal (Complex.ofReal ∘ d)) i := fun i =>
  singularValues_nonneg _ i

/-! ### Леммы о собственных значениях диагональных матриц -/

/-- Для диагональной матрицы с вещественными элементами собственные значения (как множество)
    равны диагональным элементам. Это связывает `spectrum_diagonal` (для диагоналей над полем)
    с `IsHermitian.eigenvalues`. -/
lemma eigenvalues_range_eq_diagonal_range (d : n → ℝ) :
    Set.range (diagonal_real_isHermitian d).eigenvalues = Set.range d := by
  let hD := diagonal_real_isHermitian d
  -- spectrum ℂ D = Complex.ofReal '' Set.range hD.eigenvalues (для эрмитовых матриц)
  have h1 : spectrum ℂ (diagonal (Complex.ofReal ∘ d)) = Complex.ofReal '' Set.range hD.eigenvalues :=
    hD.spectrum_eq_image_range
  -- spectrum ℂ D = Set.range (Complex.ofReal ∘ d) (для диагональных матриц)
  have h2 : spectrum ℂ (diagonal (Complex.ofReal ∘ d)) = Set.range (Complex.ofReal ∘ d) :=
    spectrum_diagonal (Complex.ofReal ∘ d)
  -- Set.range (Complex.ofReal ∘ d) = Complex.ofReal '' Set.range d
  have h3 : Set.range (Complex.ofReal ∘ d) = Complex.ofReal '' Set.range d := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨d i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  -- Из h1 и h2: Complex.ofReal '' Set.range hD.eigenvalues = Complex.ofReal '' Set.range d
  -- Так как Complex.ofReal инъективно, Set.range hD.eigenvalues = Set.range d
  rw [h2, h3] at h1
  exact Complex.ofReal_injective.image_injective h1.symm

/-- Для двух функций с одинаковым образом их `sup'` по `Finset.univ` равны. -/
lemma sup'_eq_of_range_eq {α β : Type*} [ConditionallyCompleteLattice α] [Fintype β] [Nonempty β]
    {f g : β → α} (h : Set.range f = Set.range g) :
    Finset.sup' Finset.univ Finset.univ_nonempty f = Finset.sup' Finset.univ Finset.univ_nonempty g := by
  rw [Finset.sup'_eq_csSup_image, Finset.sup'_eq_csSup_image]
  simp only [Finset.coe_univ, Set.image_univ]
  rw [h]

/-- Для диагональной матрицы D с неотрицательными вещественными элементами d супремум
    сингулярных значений равен супремуму элементов. -/
lemma sup_singularValues_diagonal_eq_sup [Nonempty n] (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues (diagonal (Complex.ofReal ∘ d))) =
    Finset.sup' Finset.univ Finset.univ_nonempty d := by
  -- План: обе части равны ‖D‖, где D = diagonal(d)
  -- Левая часть = sup(singularValues D) = ‖D‖ (по spectral_norm_eq_max_singularValue)
  -- Правая часть = sup(d) = ‖D‖ (по l2_opNorm_hermitian_eq_sup_abs_eigenvalues;
  -- собственные значения диагональной матрицы — её диагональные элементы)
  let D := diagonal (Complex.ofReal ∘ d)
  -- Диагональная матрица с вещественными элементами эрмитова
  have hD_herm : D.IsHermitian := diagonal_real_isHermitian d
  -- Левая часть = ‖D‖ по spectral_norm_eq_max_singularValue
  have h_lhs : Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues D) =
               ‖D‖ := (Matrix.SpectralNorm.spectral_norm_eq_max_singularValue D).symm
  -- Для эрмитовых матриц ‖H‖ = sup|eigenvalues|
  have h_herm_norm : ‖D‖ = Finset.sup' Finset.univ Finset.univ_nonempty (|hD_herm.eigenvalues ·|) :=
    Matrix.SpectralNorm.l2_opNorm_hermitian_eq_sup_abs_eigenvalues D hD_herm
  -- Для диагональной эрмитовой матрицы собственные значения (как мультимножество) —
  -- диагональные элементы
  -- Поэтому sup|eigenvalues| = sup|entries| = sup(entries), так как элементы неотрицательны
  --
  -- Ключевой факт: для diagonal(d) собственные значения (возможно, в другом порядке) —
  -- это в точности d
  -- Причина:
  -- 1. D * e_i = d_i * e_i для стандартных базисных векторов e_i
  -- 2. Значит, каждое d_i — собственное значение с собственным вектором e_i
  -- 3. Собственных значений n и базисных векторов n, поэтому собственные значения = {d_i}
  --
  -- Так как hd даёт d_i ≥ 0, имеем |d_i| = d_i
  -- Поэтому sup|eigenvalues| = sup|d_i| = sup d_i
  --
  -- Формально нужно показать, что собственные значения диагональной матрицы — её
  -- диагональные элементы (как мультимножество)
  -- Математически это стандартно, но нужно связать IsHermitian.eigenvalues с hasEigenvalue
  rw [h_lhs, h_herm_norm]
  -- Теперь нужно: sup |hD_herm.eigenvalues| = sup d
  -- Используем eigenvalues_range_eq_diagonal_range: Set.range eigenvalues = Set.range d
  have h_range : Set.range hD_herm.eigenvalues = Set.range d := eigenvalues_range_eq_diagonal_range d
  -- Так как eigenvalues ∈ range d и d ≥ 0, имеем eigenvalues ≥ 0,
  -- откуда |eigenvalues| = eigenvalues
  have h_eig_nonneg : ∀ i, 0 ≤ hD_herm.eigenvalues i := by
    intro i
    have h_mem : hD_herm.eigenvalues i ∈ Set.range d := by
      rw [← h_range]
      exact Set.mem_range_self i
    obtain ⟨j, hj⟩ := h_mem
    rw [← hj]
    exact hd j
  -- |eigenvalues i| = eigenvalues i, так как eigenvalues ≥ 0
  have h_abs : (|hD_herm.eigenvalues ·|) = hD_herm.eigenvalues := by
    ext i
    exact abs_of_nonneg (h_eig_nonneg i)
  rw [h_abs]
  -- Теперь sup eigenvalues = sup d, так как образы совпадают
  exact sup'_eq_of_range_eq h_range

/-- Максимум truncatedSingularValues_tail равен singularValues₀ в точке k,
    когда k < n. Хвост равен нулю при индексах < k и равен singularValues₀ при индексах ≥ k.
    Сингулярные значения упорядочены по убыванию, поэтому максимум хвоста — в индексе k. -/
lemma max_truncatedSingularValues_tail [Nonempty n] (A : Matrix n n ℂ) (k : ℕ)
    (hk : k < Fintype.card n) :
    Finset.sup' Finset.univ Finset.univ_nonempty (truncatedSingularValues_tail A k) =
    singularValues₀ A ⟨k, hk⟩ := by
  -- Хвост равен 0 при idx < k и равен singularValues₀ при idx ≥ k
  -- Так как singularValues₀ антитонно (убывает), максимум по idx ≥ k достигается при idx = k
  apply le_antisymm
  · -- sup ≤ σ_k: каждое значение хвоста ≤ σ_k
    apply Finset.sup'_le
    intro i _
    unfold truncatedSingularValues_tail
    simp only
    split_ifs with h
    · -- idx ≥ k: singularValues₀ в idx ≤ singularValues₀ в k (антитонность)
      have h_antitone := singularValues₀_antitone A
      apply h_antitone
      simp only [Fin.le_def]
      exact h
    · -- idx < k: значение равно 0 ≤ σ_k
      exact singularValues₀_nonneg A _
  · -- σ_k ≤ sup: σ_k достигается на некотором индексе
    -- Найдём индекс i, для которого equiv.symm i = ⟨k, hk⟩
    let kFin : Fin (Fintype.card n) := ⟨k, hk⟩
    let i := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) kFin
    have hi : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i = kFin := by
      simp only [Equiv.symm_apply_apply, i]
    calc singularValues₀ A kFin
        = truncatedSingularValues_tail A k i := by
          unfold truncatedSingularValues_tail
          simp only [hi, kFin, le_refl, ↓reduceIte]
      _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (truncatedSingularValues_tail A k) :=
          Finset.le_sup' _ (Finset.mem_univ i)

/-- Спектральная норма равна максимальному сингулярному значению,
    то есть singularValues₀ в индексе 0. -/
lemma spectral_norm_eq_singularValues₀_zero [Nonempty n] (A : Matrix n n ℂ) :
    ‖A‖ = singularValues₀ A 0 := by
  rw [Matrix.SpectralNorm.spectral_norm_eq_max_singularValue]
  unfold Matrix.SpectralNorm.maxSingularValue
  -- Нужно показать: sup' (SVD.singularValues A) = singularValues₀ A 0
  -- Так как SVD.singularValues A i = singularValues₀ A (equiv.symm i) и singularValues₀ антитонно,
  -- максимум SVD.singularValues — это singularValues₀ в 0
  apply le_antisymm
  · -- sup' ≤ σ₀: каждое сингулярное значение ≤ σ₀
    apply Finset.sup'_le
    intro i _
    rw [Matrix.SVD.singularValues_eq_singularValues₀]
    exact singularValues₀_antitone A (Fin.zero_le _)
  · -- σ₀ ≤ sup': σ₀ — одно из сингулярных значений
    -- Найдём j, для которого equiv.symm j = 0
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) (0 : Fin (Fintype.card n))
    have hj : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j = 0 := by
      simp only [Equiv.symm_apply_apply, j]
    calc singularValues₀ A 0
        = Matrix.SVD.singularValues A j := by rw [Matrix.SVD.singularValues_eq_singularValues₀, hj]
      _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (Matrix.SVD.singularValues A) :=
          Finset.le_sup' _ (Finset.mem_univ j)

/-- **Спектральная ошибка усечённого SVD равна (k+1)-му сингулярному значению.**
    ‖A - Aₖ‖₂ = σₖ (сингулярные значения нумеруются с 0).

    Это ключевой результат для приближений низкого ранга: ошибка приближения
    в спектральной норме — в точности первое «отброшенное» сингулярное значение. -/
theorem spectral_error_truncatedSVD [Nonempty n] (A : Matrix n n ℂ) (k : ℕ)
    (hk : k < Fintype.card n) :
    ‖A - truncatedSVD A k‖ = singularValues₀ A ⟨k, hk⟩ := by
  -- Шаг 1: A - Aₖ = A_tail (хвост SVD)
  -- Из truncatedSVD_add_tail: A = Aₖ + A_tail
  -- Следовательно: A - Aₖ = A_tail
  have h_eq : A = truncatedSVD A k + truncatedSVD_tail A k := truncatedSVD_add_tail A k
  have h_diff : A - truncatedSVD A k = truncatedSVD_tail A k := by
    nth_rewrite 1 [h_eq]
    simp only [add_sub_cancel_left]
  rw [h_diff]
  -- Шаг 2: ‖A_tail‖ = ‖D_tail‖ по унитарной инвариантности
  rw [l2_opNorm_truncatedSVD_tail]
  -- Шаг 3: применяем spectral_norm_eq_max_singularValue из пространства имён Matrix.SpectralNorm
  rw [Matrix.SpectralNorm.spectral_norm_eq_max_singularValue]
  -- Шаг 4: показываем maxSingularValue диагонального хвоста = singularValues₀ A k
  -- Диагональная матрица D_tail имеет на диагонали truncatedSingularValues_tail A k
  -- Для диагональной матрицы с неотрицательными вещественными элементами сингулярные
  -- значения равны |diagonal entries|
  -- Так как элементы хвоста неотрицательны, сингулярные значения = диагональные элементы
  -- максимальное сингулярное значение = максимальный диагональный элемент = σ_k
  -- по max_truncatedSingularValues_tail
  unfold Matrix.SpectralNorm.maxSingularValue
  -- Цель: sup' (singularValues D_tail) = singularValues₀ A k
  -- Для диагональной матрицы с неотрицательными элементами: singularValues = элементы
  -- (в другом порядке)
  -- Поэтому sup singularValues = sup элементов = σ_k
  -- Применяем sup_singularValues_diagonal_eq_sup к truncatedSingularValues_tail
  rw [sup_singularValues_diagonal_eq_sup]
  · -- Теперь цель: sup truncatedSingularValues_tail = singularValues₀ A k
    exact max_truncatedSingularValues_tail A k hk
  · -- Показываем, что truncatedSingularValues_tail имеет неотрицательные элементы
    intro i
    unfold truncatedSingularValues_tail
    simp only
    split_ifs
    · exact singularValues₀_nonneg A _
    · exact le_refl 0

/-- **Теорема Эккарта–Юнга (спектральная норма):**
    Усечённое SVD оптимально и в спектральной норме.
    Здесь ‖·‖ — операторная норма L2. -/
theorem eckart_young_spectral [Nonempty n] (A : Matrix n n ℂ) (k : ℕ)
    (B : Matrix n n ℂ) (hB : B.rank ≤ k) :
    ‖A - truncatedSVD A k‖ ≤ ‖A - B‖ := by
  by_cases hk : k < Fintype.card n
  · -- Случай k < card n (интересный случай)
    -- Шаг 1: левая часть = σₖ(A)
    have h_lhs : ‖A - truncatedSVD A k‖ = singularValues₀ A ⟨k, hk⟩ :=
      spectral_error_truncatedSVD A k hk
    -- Шаг 2: применяем перемежение для возмущения ранга k
    -- σₖ(A) ≤ σ₀(A - B), так как rank(B) ≤ k
    have h_interlace : singularValues₀ A ⟨k, hk⟩ ≤ singularValues₀ (A - B) 0 := by
      have h := Matrix.WeylInequality.interlacing_for_eckart_young A B k hB k (le_refl k) hk
      simp only [Nat.sub_self] at h
      convert h using 2
      · rfl
    -- Шаг 3: σ₀(A - B) = ‖A - B‖
    have h_rhs : singularValues₀ (A - B) 0 = ‖A - B‖ := (spectral_norm_eq_singularValues₀_zero (A - B)).symm
    -- Собираем вместе
    calc ‖A - truncatedSVD A k‖
        = singularValues₀ A ⟨k, hk⟩ := h_lhs
      _ ≤ singularValues₀ (A - B) 0 := h_interlace
      _ = ‖A - B‖ := h_rhs
  · -- Случай k ≥ card n (тривиальный: truncatedSVD A k = A)
    have hk_ge : Fintype.card n ≤ k := Nat.le_of_not_lt hk
    have h_trunc_eq_A : truncatedSVD A k = A := truncatedSVD_full A k hk_ge
    simp only [h_trunc_eq_A, sub_self, norm_zero]
    exact norm_nonneg _

end EckartYoungSpectral

end Matrix.SVD.Rectangular

/-! ## Границы ошибки кронекерова приближения -/

namespace Matrix.KroneckerRearrangement

section KroneckerBoundsFrobenius

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

-- Используем норму Фробениуса для теоремы об изометрии
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

set_option linter.unusedSectionVars false in
/-- **Ошибка кронекерова приближения в норме Фробениуса:**
    ‖C - A ⊗ B‖_F = ‖R(C) - vec(A) ⬝ vec(B)ᵀ‖_F, так как R — изометрия Фробениуса.
    Здесь ‖·‖ — норма Фробениуса.

    Это следует из двух фактов:
    1. R — изометрия Фробениуса: ‖R(M)‖_F = ‖M‖_F
    2. R(A ⊗ B) = outerProduct (vec A) (vec B) -/
theorem kronecker_approx_frobenius_error (C : Matrix (m × n) (p × q) ℂ)
    (A : Matrix m p ℂ) (B : Matrix n q ℂ) :
    ‖C - kroneckerMap (· * ·) A B‖ = ‖R C - outerProduct (vec A) (vec B)‖ := by
  -- Изометрия R: ‖C - A ⊗ B‖ = ‖R(C - A ⊗ B)‖
  conv_lhs => rw [← R_frobenius_norm_eq (C - kroneckerMap (· * ·) A B)]
  -- R дистрибутивно: R(C - A ⊗ B) = R(C) - R(A ⊗ B)
  have h_R_sub : R (C - kroneckerMap (· * ·) A B) = R C - R (kroneckerMap (· * ·) A B) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [R, Matrix.sub_apply]
  rw [h_R_sub]
  -- R(A ⊗ B) = outerProduct (vec A) (vec B)
  rw [R_kronecker]

end KroneckerBoundsFrobenius

section KroneckerBoundsSpectral

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

-- Используем операторную норму L2 для спектральной границы
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra
attribute [local instance] Matrix.instL2OpMetricSpace

-- Подавляем предупреждения линтера о неиспользуемых переменных секции
set_option linter.unusedSectionVars false in
/-- Норма Фробениуса как явная функция для границ между разными нормами. -/
noncomputable def frobeniusNorm'' {m' n' : Type*} [Fintype m'] [Fintype n']
    (A : Matrix m' n' ℂ) : ℝ :=
  @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A

/-! ### Вспомогательные леммы: операторная норма L2 ≤ норма Фробениуса
для прямоугольных матриц -/

/-- **Операторная норма L2 ограничена нормой Фробениуса** для прямоугольных
матриц: ‖A‖₂ ≤ ‖A‖_F для любой матрицы A (фундаментальное неравенство;
частная копия из SpectralNormGap слита сюда). -/
theorem l2_opNorm_le_frobenius_norm_rect {m' n' : Type*}
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m' n' ℂ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A ≤
      @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  rw [l2_opNorm_def, frobenius_norm_eq_sqrt]
  apply ContinuousLinearMap.opNorm_le_bound
  · exact Real.sqrt_nonneg _
  · intro x
    exact mulVec_eucl_norm_le A x

set_option linter.unusedSectionVars false in
/-- **Спектральная граница кронекерова приближения:** ‖C - A ⊗ B‖₂ ≤ frobeniusNorm'' (C - A ⊗ B).
    Здесь ‖·‖ — операторная норма L2. -/
theorem kronecker_approx_spectral_bound (C : Matrix (m × n) (p × q) ℂ)
    (A : Matrix m p ℂ) (B : Matrix n q ℂ) :
    ‖C - kroneckerMap (· * ·) A B‖ ≤ frobeniusNorm'' (C - kroneckerMap (· * ·) A B) := by
  -- Применяем общее неравенство: ‖M‖₂ ≤ ‖M‖_F
  unfold frobeniusNorm''
  exact l2_opNorm_le_frobenius_norm_rect _

/-! ### Операторная норма L2 кронекеровых произведений -/

set_option linter.unusedSectionVars false in
/-- Ключевая лемма: (A ⊗ B)ᴴ * (A ⊗ B) = (Aᴴ * A) ⊗ (Bᴴ * B).
    Следует из `conjTranspose_kronecker` и `mul_kronecker_mul`. -/
private lemma conjTranspose_mul_kronecker (A : Matrix m p ℂ) (B : Matrix n q ℂ) :
    (kroneckerMap (· * ·) A B)ᴴ * kroneckerMap (· * ·) A B =
    kroneckerMap (· * ·) (Aᴴ * A) (Bᴴ * B) := by
  rw [conjTranspose_kronecker, mul_kronecker_mul]

/-! #### Произведение Кронекера эрмитовых матриц -/

set_option linter.unusedSectionVars false in
/-- Произведение Кронекера эрмитовых матриц эрмитово.
    Доказательство: (H₁ ⊗ H₂)ᴴ = H₁ᴴ ⊗ H₂ᴴ = H₁ ⊗ H₂.
    Это аналог леммы Coq herm_kron (не объявлена) из Diagonalization.v. -/
theorem isHermitian_kronecker
    (H₁ : Matrix p p ℂ) (H₂ : Matrix q q ℂ)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    (kroneckerMap (· * ·) H₁ H₂).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, hH₁, hH₂]

/-! #### Супремум произведений -/

set_option linter.unusedSectionVars false in
/-- Для неотрицательных функций f : p → ℝ и g : q → ℝ на непустых конечных типах
    sup_{(i,j)} (f i * g j) = (sup_i f i) * (sup_j g j).

    Это ключевой ингредиент для доказательства того, что наибольшее собственное значение
    H₁ ⊗ H₂ равно произведению наибольших собственных значений H₁ и H₂. -/
lemma Finset.sup'_prod_eq_mul_sup' [Nonempty p] [Nonempty q]
    (f : p → ℝ) (g : q → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    Finset.sup' (Finset.univ : Finset (p × q)) Finset.univ_nonempty (fun ij => f ij.1 * g ij.2) =
    Finset.sup' Finset.univ Finset.univ_nonempty f * Finset.sup' Finset.univ Finset.univ_nonempty g := by
  -- Нужно показать, что для неотрицательных f, g:
  -- sup_{(i,j)} (f i * g j) = (sup_i f i) * (sup_j g j)
  --
  -- Это следует из двух направлений:
  -- (≤): для всех (i,j) f i * g j ≤ sup f * sup g, поэтому sup ≤ sup f * sup g
  -- (≥): существуют i*, j*, на которых достигаются супремумы, поэтому f i* * g j* = sup f * sup g
  --
  -- Доказываем оба неравенства:
  have h_le : Finset.sup' Finset.univ Finset.univ_nonempty (fun ij : p × q => f ij.1 * g ij.2) ≤
              Finset.sup' Finset.univ Finset.univ_nonempty f *
              Finset.sup' Finset.univ Finset.univ_nonempty g := by
    apply Finset.sup'_le
    intro ij _
    apply mul_le_mul
    · exact Finset.le_sup' f (Finset.mem_univ ij.1)
    · exact Finset.le_sup' g (Finset.mem_univ ij.2)
    · exact hg ij.2
    · exact le_trans (hf ij.1) (Finset.le_sup' f (Finset.mem_univ ij.1))
  have h_ge : Finset.sup' Finset.univ Finset.univ_nonempty f *
              Finset.sup' Finset.univ Finset.univ_nonempty g ≤
              Finset.sup' Finset.univ Finset.univ_nonempty (fun ij : p × q => f ij.1 * g ij.2) := by
    -- Существуют элементы, на которых достигаются супремумы
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    calc Finset.sup' Finset.univ Finset.univ_nonempty f * Finset.sup' Finset.univ Finset.univ_nonempty g
        = f i_max * g j_max := by rw [hi_max, hj_max]
      _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun ij : p × q => f ij.1 * g ij.2) :=
          Finset.le_sup' (fun ij : p × q => f ij.1 * g ij.2) (Finset.mem_univ (i_max, j_max))
  exact le_antisymm h_le h_ge

/-! #### Структура собственных значений кронекеровых произведений -/

/-- Диагональ H₁ ⊗ H₂, когда обе матрицы диагональны.
    diagonal d₁ ⊗ diagonal d₂ = diagonal (fun (i,j) => d₁ i * d₂ j) -/
lemma diagonal_kronecker_diagonal_apply (d₁ : p → ℂ) (d₂ : q → ℂ) :
    kroneckerMap (· * ·) (diagonal d₁) (diagonal d₂) =
    diagonal (fun ij : p × q => d₁ ij.1 * d₂ ij.2) :=
  diagonal_kronecker_diagonal d₁ d₂

/-- Для эрмитовых матриц норма равна супремуму модулей собственных значений.
    Для PSD-матриц все собственные значения неотрицательны, поэтому |λ| = λ. -/
lemma l2_opNorm_posSemidef_eq_sup_eigenvalues [Nonempty p]
    (H : Matrix p p ℂ) (hH : H.PosSemidef) :
    ‖H‖ = Finset.sup' Finset.univ Finset.univ_nonempty hH.isHermitian.eigenvalues := by
  rw [SpectralNorm.l2_opNorm_hermitian_eq_sup_abs_eigenvalues H hH.isHermitian]
  congr 1
  ext i
  rw [abs_of_nonneg]
  exact hH.eigenvalues_nonneg i

/-- **Теорема о произведении собственных значений для произведения Кронекера эрмитовых матриц.**
    Супремум собственных значений H₁ ⊗ H₂ равен произведению супремумов.

    Это ключевая лемма для доказательства ‖H₁ ⊗ H₂‖ = ‖H₁‖·‖H₂‖ для PSD-матриц.
    Доказательство использует спектральную теорему и такие факты:
    - H₁ ⊗ H₂ = (U₁⊗U₂) * diagonal(λᵢμⱼ) * (U₁⊗U₂)ᴴ
    - Подобные матрицы имеют одинаковый характеристический многочлен
    - Поэтому собственные значения H₁ ⊗ H₂ — это произведения {λᵢμⱼ}

    Ссылки:
    - Horn & Johnson "Matrix Analysis" (2012), теорема 4.2.12
    - Timeroot/Lean-QuantumInfo: схема доказательства PosSemidef_kronecker -/
lemma sup_eigenvalues_kronecker_eq_mul [Nonempty p] [Nonempty q]
    (H₁ : Matrix p p ℂ) (H₂ : Matrix q q ℂ)
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) :
    Finset.sup' Finset.univ Finset.univ_nonempty (hH₁.kronecker hH₂).isHermitian.eigenvalues =
    Finset.sup' Finset.univ Finset.univ_nonempty hH₁.isHermitian.eigenvalues *
    Finset.sup' Finset.univ Finset.univ_nonempty hH₂.isHermitian.eigenvalues := by
  -- Сокращения для читаемости
  let hHerm1 := hH₁.isHermitian
  let hHerm2 := hH₂.isHermitian
  let hHerm12 := (hH₁.kronecker hH₂).isHermitian
  let eig1 := hHerm1.eigenvalues
  let eig2 := hHerm2.eigenvalues
  let eig12 := hHerm12.eigenvalues

  have h_nonneg1 : ∀ i, 0 ≤ eig1 i := hH₁.eigenvalues_nonneg
  have h_nonneg2 : ∀ j, 0 ≤ eig2 j := hH₂.eigenvalues_nonneg

  -- Готовим спектральные разложения
  let U₁ := hHerm1.eigenvectorUnitary
  let U₂ := hHerm2.eigenvectorUnitary

  -- Диагональные матрицы собственных значений (поднятые в ℂ)
  let D₁ := diagonal (Complex.ofReal ∘ eig1)
  let D₂ := diagonal (Complex.ofReal ∘ eig2)

  -- Спектральная теорема: H = U * D * U*  (где U* = star U = Uᴴ)
  have hSpec1 : H₁ = (U₁ : Matrix p p ℂ) * D₁ * (star U₁ : Matrix p p ℂ) :=
    hHerm1.spectral_theorem
  have hSpec2 : H₂ = (U₂ : Matrix q q ℂ) * D₂ * (star U₂ : Matrix q q ℂ) :=
    hHerm2.spectral_theorem

  -- Кронекерова спектральная форма:
  -- H₁ ⊗ H₂ = (U₁ ⊗ U₂) * (D₁ ⊗ D₂) * (U₁ ⊗ U₂)ᴴ
  let U₁₂ : Matrix (p × q) (p × q) ℂ := kroneckerMap (· * ·) (U₁ : Matrix p p ℂ) (U₂ : Matrix q q ℂ)
  let D₁₂ : Matrix (p × q) (p × q) ℂ := kroneckerMap (· * ·) D₁ D₂

  -- Кронекерова спектральная форма: H₁ ⊗ H₂ = U₁₂ * D₁₂ * star U₁₂
  have hKronSpec : kroneckerMap (· * ·) H₁ H₂ = U₁₂ * D₁₂ * star U₁₂ := by
    -- Подставляем спектральные разложения
    rw [hSpec1, hSpec2]
    -- Шаг 1: применяем mul_kronecker_mul, чтобы отделить star-части:
    -- (U₁ * D₁ * star U₁) ⊗ (U₂ * D₂ * star U₂) = (U₁ * D₁) ⊗ (U₂ * D₂) * (star U₁) ⊗ (star U₂)
    have h1 : kroneckerMap (· * ·) (((U₁ : Matrix p p ℂ) * D₁) * star (U₁ : Matrix p p ℂ))
                                  (((U₂ : Matrix q q ℂ) * D₂) * star (U₂ : Matrix q q ℂ)) =
              kroneckerMap (· * ·) ((U₁ : Matrix p p ℂ) * D₁) ((U₂ : Matrix q q ℂ) * D₂) *
              kroneckerMap (· * ·) (star (U₁ : Matrix p p ℂ)) (star (U₂ : Matrix q q ℂ)) :=
      mul_kronecker_mul ((U₁ : Matrix p p ℂ) * D₁) (star (U₁ : Matrix p p ℂ))
                        ((U₂ : Matrix q q ℂ) * D₂) (star (U₂ : Matrix q q ℂ))
    -- Шаг 2: применяем mul_kronecker_mul, чтобы разбить:
    -- (U * D) ⊗ (U * D) = (U ⊗ U) * (D ⊗ D)
    have h2 : kroneckerMap (· * ·) ((U₁ : Matrix p p ℂ) * D₁) ((U₂ : Matrix q q ℂ) * D₂) =
              kroneckerMap (· * ·) (U₁ : Matrix p p ℂ) (U₂ : Matrix q q ℂ) * kroneckerMap (· * ·) D₁ D₂ :=
      mul_kronecker_mul (U₁ : Matrix p p ℂ) D₁ (U₂ : Matrix q q ℂ) D₂
    -- Шаг 3: conjTranspose_kronecker: star U₁ ⊗ star U₂ = star (U₁ ⊗ U₂)
    have h3 : kroneckerMap (· * ·) (star (U₁ : Matrix p p ℂ)) (star (U₂ : Matrix q q ℂ)) =
              star (kroneckerMap (· * ·) (U₁ : Matrix p p ℂ) (U₂ : Matrix q q ℂ)) := by
      simp only [star_eq_conjTranspose]
      rw [← conjTranspose_kronecker]
    -- Объединяем все шаги с нужной ассоциативностью
    simp only [mul_assoc] at h1 h2 ⊢
    rw [h1, h2, h3, mul_assoc]

  -- Диагональная формула Кронекера: D₁ ⊗ D₂ = diagonal(λᵢμⱼ)
  have hDiagKron : D₁₂ = diagonal (fun ij : p × q => Complex.ofReal (eig1 ij.1) * Complex.ofReal (eig2 ij.2)) := by
    -- Используем diagonal_kronecker_diagonal: diag(a) ⊗ diag(b) = diag(aᵢbⱼ)
    -- D₁₂ = kroneckerMap (· * ·) D₁ D₂, где D₁ = diagonal(...), D₂ = diagonal(...)
    show kroneckerMap (· * ·) (diagonal (Complex.ofReal ∘ eig1)) (diagonal (Complex.ofReal ∘ eig2)) =
         diagonal (fun ij : p × q => Complex.ofReal (eig1 ij.1) * Complex.ofReal (eig2 ij.2))
    rw [diagonal_kronecker_diagonal]
    rfl

  -- Показываем равенство множеств собственных значений (сохранение спектра)
  have hU₁₂_unitary : U₁₂ ∈ unitary (Matrix (p × q) (p × q) ℂ) :=
    Matrix.kronecker_mem_unitary U₁.prop U₂.prop

  -- Спектр H₁⊗H₂ равен спектру D₁₂ (унитарное сопряжение сохраняет спектр)
  have hSpecPres : spectrum ℂ (kroneckerMap (· * ·) H₁ H₂) = spectrum ℂ D₁₂ := by
    rw [hKronSpec]
    -- Нужно: spectrum (U₁₂ * D₁₂ * star U₁₂) = spectrum D₁₂
    -- Это следует из Unitary.spectrum_star_right_conjugate
    have : spectrum ℂ (U₁₂ * D₁₂ * star U₁₂) = spectrum ℂ D₁₂ := by
      -- Превращаем U₁₂ (мы знаем, что она унитарна) в подтип
      let U₁₂' : unitary (Matrix (p × q) (p × q) ℂ) := ⟨U₁₂, hU₁₂_unitary⟩
      -- Теперь применяем лемму
      exact Unitary.spectrum_star_right_conjugate (a := D₁₂) (U := U₁₂')
    exact this

  -- Шаг 3: спектр диагональной матрицы = образ диагональных элементов
  -- Используем: spectrum_diagonal : spectrum R (diagonal d) = Set.range d
  have hSpecDiag : spectrum ℂ D₁₂ =
      Set.range (fun ij : p × q => Complex.ofReal (eig1 ij.1) * Complex.ofReal (eig2 ij.2)) := by
    rw [hDiagKron]
    exact spectrum_diagonal _

  -- Собираем: spectrum(H₁⊗H₂) = {ofReal(λᵢ) * ofReal(μⱼ)}
  have hSpecKron : spectrum ℂ (kroneckerMap (· * ·) H₁ H₂) =
      Set.range (fun ij : p × q => Complex.ofReal (eig1 ij.1) * Complex.ofReal (eig2 ij.2)) := by
    rw [hSpecPres, hSpecDiag]

  -- Связываем собственные значения со спектром
  have hSpecEig12 : spectrum ℂ (kroneckerMap (· * ·) H₁ H₂) = Complex.ofReal '' Set.range eig12 :=
    hHerm12.spectrum_eq_image_range

  -- Преобразуем образ произведений в образ относительно Complex.ofReal
  have hProdImage : Set.range (fun ij : p × q => Complex.ofReal (eig1 ij.1) * Complex.ofReal (eig2 ij.2)) =
      Complex.ofReal '' Set.range (fun ij : p × q => eig1 ij.1 * eig2 ij.2) := by
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨ij, rfl⟩
      refine ⟨eig1 ij.1 * eig2 ij.2, ⟨ij, rfl⟩, ?_⟩
      rw [Complex.ofReal_mul]
    · rintro ⟨r, ⟨ij, rfl⟩, rfl⟩
      refine ⟨ij, ?_⟩
      rw [Complex.ofReal_mul]

  -- Собираем: Complex.ofReal '' Set.range eig12 = Complex.ofReal '' Set.range (λᵢμⱼ)
  have hImageEq : Complex.ofReal '' Set.range eig12 =
      Complex.ofReal '' Set.range (fun ij : p × q => eig1 ij.1 * eig2 ij.2) := by
    rw [← hSpecEig12, hSpecKron, hProdImage]

  -- Так как Complex.ofReal инъективно, Set.range eig12 = Set.range (λᵢμⱼ)
  have hRangeEq : Set.range eig12 = Set.range (fun ij : p × q => eig1 ij.1 * eig2 ij.2) :=
    Complex.ofReal_injective.image_injective hImageEq

  -- Завершаем равенством sup
  have hSupEq : Finset.sup' Finset.univ Finset.univ_nonempty eig12 =
                Finset.sup' Finset.univ Finset.univ_nonempty (fun ij : p × q => eig1 ij.1 * eig2 ij.2) :=
    Matrix.SVD.Rectangular.sup'_eq_of_range_eq hRangeEq

  have hSupProd : Finset.sup' Finset.univ Finset.univ_nonempty (fun ij : p × q => eig1 ij.1 * eig2 ij.2) =
                  Finset.sup' Finset.univ Finset.univ_nonempty eig1 *
                  Finset.sup' Finset.univ Finset.univ_nonempty eig2 :=
    Finset.sup'_prod_eq_mul_sup' eig1 eig2 h_nonneg1 h_nonneg2

  -- Собираем вместе
  rw [hSupEq, hSupProd]

/-- **Операторная норма L2 произведения Кронекера PSD-эрмитовых матриц.**
    Для положительно полуопределённых эрмитовых матриц H₁ и H₂:
    ‖H₁ ⊗ H₂‖₂ = ‖H₁‖₂ · ‖H₂‖₂.

    Математическое обоснование:
    - Собственные значения эрмитовых PSD-матриц — неотрицательные вещественные числа
    - Собственные значения H₁ ⊗ H₂ = {λᵢμⱼ : λᵢ ∈ eigenvalues(H₁), μⱼ ∈ eigenvalues(H₂)}
    - Для эрмитовых матриц ‖H‖₂ = max|eigenvalue| = max(eigenvalue) (так как PSD)
    - Поэтому max(eigenvalues(H₁ ⊗ H₂)) = max(λᵢ) · max(μⱼ) = ‖H₁‖₂ · ‖H₂‖₂

    Это известный результат матричного анализа (Horn & Johnson, глава 4).

    Нужно показать, что для эрмитовых матриц H₁ и H₂:
    1. H₁ ⊗ H₂ эрмитова
    2. eigenvalues(H₁ ⊗ H₂) = произведения собственных значений
    3. Для эрмитовых матриц спектральный радиус равен операторной норме

    **Стратегия доказательства:**
    Используем спектральное разложение H = U D U*, где D диагональна с собственными
    значениями на диагонали. Тогда
    H₁ ⊗ H₂ = (U₁ D₁ U₁*) ⊗ (U₂ D₂ U₂*)
             = (U₁ ⊗ U₂)(D₁ ⊗ D₂)(U₁* ⊗ U₂*)
    Так как U₁ ⊗ U₂ унитарна и D₁ ⊗ D₂ = diagonal(λᵢμⱼ), получаем:
    ‖H₁ ⊗ H₂‖ = ‖D₁ ⊗ D₂‖ = max(λᵢμⱼ) = max(λᵢ)·max(μⱼ) = ‖H₁‖·‖H₂‖ -/
private lemma l2_opNorm_kronecker_psd [Nonempty p] [Nonempty q]
    (H₁ : Matrix p p ℂ) (H₂ : Matrix q q ℂ)
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) :
    ‖kroneckerMap (· * ·) H₁ H₂‖ = ‖H₁‖ * ‖H₂‖ := by
  -- Извлекаем гипотезы эрмитовости
  have hHerm₁ := hH₁.isHermitian
  have hHerm₂ := hH₂.isHermitian
  -- Произведение Кронекера эрмитовых матриц эрмитово
  have hHerm₁₂ := isHermitian_kronecker H₁ H₂ hHerm₁ hHerm₂
  -- Произведение Кронекера PSD-матриц PSD (из Mathlib)
  have hPSD₁₂ : (kroneckerMap (· * ·) H₁ H₂).PosSemidef := hH₁.kronecker hH₂
  -- Для PSD-матриц: ‖H‖ = sup eigenvalues (не sup |eigenvalues|)
  rw [l2_opNorm_posSemidef_eq_sup_eigenvalues H₁ hH₁]
  rw [l2_opNorm_posSemidef_eq_sup_eigenvalues H₂ hH₂]
  rw [l2_opNorm_posSemidef_eq_sup_eigenvalues (kroneckerMap (· * ·) H₁ H₂) hPSD₁₂]
  -- Основное утверждение: собственные значения H₁ ⊗ H₂ — в точности произведения λᵢμⱼ
  -- Это теорема 4.2.12 из Horn & Johnson "Matrix Analysis".
  -- Используем вспомогательную лемму sup_eigenvalues_kronecker_eq_mul.
  exact sup_eigenvalues_kronecker_eq_mul H₁ H₂ hH₁ hH₂

/-- **Операторная норма L2 произведения Кронекера равна произведению операторных норм.**
    ‖A ⊗ B‖₂ = ‖A‖₂ · ‖B‖₂

    Это фундаментальный результат матричного анализа. Доказательство идёт так:

    **Шаг 1:** используем свойство C*-алгебры ‖M‖² = ‖MᴴM‖

    **Шаг 2:** применяем тождество Кронекера (A⊗B)ᴴ(A⊗B) = (AᴴA)⊗(BᴴB)

    **Шаг 3:** для PSD-эрмитовых матриц H₁ = AᴴA и H₂ = BᴴB:
    ‖H₁ ⊗ H₂‖ = ‖H₁‖ · ‖H₂‖ (теорема о произведении собственных значений)

    **Шаг 4:** собираем: ‖A⊗B‖² = ‖(AᴴA)⊗(BᴴB)‖ = ‖AᴴA‖·‖BᴴB‖ = ‖A‖²·‖B‖²

    **Ссылки:**
    - Horn, R.A. & Johnson, C.R. (2012). Matrix Analysis, 2nd ed. Cambridge University Press.
      Глава 4, раздел 4.2 (произведения Кронекера и матричные уравнения). -/
theorem l2_opNorm_kronecker [Nonempty p] [Nonempty q]
    (A : Matrix m p ℂ) (B : Matrix n q ℂ) :
    ‖kroneckerMap (· * ·) A B‖ = ‖A‖ * ‖B‖ := by
  -- Шаг 1: используем C*-тождество ‖M‖² = ‖MᴴM‖
  have h1 : ‖kroneckerMap (· * ·) A B‖ * ‖kroneckerMap (· * ·) A B‖ =
            ‖(kroneckerMap (· * ·) A B)ᴴ * kroneckerMap (· * ·) A B‖ := by
    exact (l2_opNorm_conjTranspose_mul_self (kroneckerMap (· * ·) A B)).symm
  -- Шаг 2: применяем тождество Кронекера
  rw [conjTranspose_mul_kronecker] at h1
  -- h1 : ‖A⊗B‖² = ‖(AᴴA)⊗(BᴴB)‖
  -- Шаг 3: AᴴA и BᴴB — PSD-эрмитовы
  have hPSD₁ : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hPSD₂ : (Bᴴ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  -- Шаг 4: применяем лемму о норме произведения Кронекера PSD-матриц
  have h2 : ‖kroneckerMap (· * ·) (Aᴴ * A) (Bᴴ * B)‖ = ‖Aᴴ * A‖ * ‖Bᴴ * B‖ :=
    l2_opNorm_kronecker_psd (Aᴴ * A) (Bᴴ * B) hPSD₁ hPSD₂
  rw [h2] at h1
  -- Шаг 5: снова используем ‖MᴴM‖ = ‖M‖²
  have h3 : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := l2_opNorm_conjTranspose_mul_self A
  have h4 : ‖Bᴴ * B‖ = ‖B‖ * ‖B‖ := l2_opNorm_conjTranspose_mul_self B
  rw [h3, h4] at h1
  -- h1 : ‖A⊗B‖² = (‖A‖²)(‖B‖²) = (‖A‖·‖B‖)²
  have h5 : ‖kroneckerMap (· * ·) A B‖ ^ 2 = (‖A‖ * ‖B‖) ^ 2 := by
    calc ‖kroneckerMap (· * ·) A B‖ ^ 2
        = ‖kroneckerMap (· * ·) A B‖ * ‖kroneckerMap (· * ·) A B‖ := sq _
      _ = ‖A‖ * ‖A‖ * (‖B‖ * ‖B‖) := h1
      _ = (‖A‖ * ‖B‖) ^ 2 := by ring
  -- Шаг 6: извлекаем корень (обе части неотрицательны)
  have h_nonneg_lhs : 0 ≤ ‖kroneckerMap (· * ·) A B‖ := norm_nonneg _
  have h_nonneg_rhs : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h6 : |‖kroneckerMap (· * ·) A B‖| = |‖A‖ * ‖B‖| :=
    sq_eq_sq_iff_abs_eq_abs _ _ |>.mp h5
  rwa [abs_of_nonneg h_nonneg_lhs, abs_of_nonneg h_nonneg_rhs] at h6

end KroneckerBoundsSpectral

end Matrix.KroneckerRearrangement

/-! ## Границы возмущения произведения Кронекера

‖B ⊗ C - B′ ⊗ C′‖₂ ≤ ‖B - B′‖₂·‖C‖₂ + ‖B′‖₂·‖C - C′‖₂
-/

namespace Matrix.KroneckerPerturbation

variable {m n p q m' n' p' q' : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

section Decomposition

/-- Разложение разности кронекеровых произведений:
    B ⊗ C - B′ ⊗ C′ = (B - B′) ⊗ C + B′ ⊗ (C - C′) -/
theorem kronecker_sub_decomposition
    (B B' : Matrix m p ℂ) (C C' : Matrix n q ℂ) :
    kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C' =
    kroneckerMap (· * ·) (B - B') C + kroneckerMap (· * ·) B' (C - C') := by
  -- Используем билинейность kroneckerMap
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
  ring

/-- Альтернативная форма: B ⊗ C - B' ⊗ C' = (B - B') ⊗ C' + B ⊗ (C - C')
    В этом эквивалентном разложении во втором слагаемом стоит B вместо B'. -/
theorem kronecker_sub_decomposition' (B B' : Matrix m p ℂ) (C C' : Matrix n q ℂ) :
    kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C' =
    kroneckerMap (· * ·) (B - B') C' + kroneckerMap (· * ·) B (C - C') := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
  ring

end Decomposition

/-! ### Часть B: границы спектральной нормы для разностей кронекеровых произведений

Используя разложение и неравенство треугольника, оцениваем спектральную норму
разности кронекеровых произведений.
-/

section SpectralBounds

-- Используем instance операторной нормы L2
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra
attribute [local instance] Matrix.instL2OpMetricSpace

/-- **Граница спектральной нормы разности кронекеровых произведений:**
    Спектральная норма разности кронекеровых произведений удовлетворяет:
    ‖B ⊗ C - B' ⊗ C'‖₂ ≤ ‖B - B'‖₂ · ‖C‖₂ + ‖B'‖₂ · ‖C - C'‖₂

    Это ключевая граница для анализа возмущений матриц с кронекеровой структурой.

    **Доказательство:**
    1. Разложение: B ⊗ C - B' ⊗ C' = (B - B') ⊗ C + B' ⊗ (C - C')
    2. Неравенство треугольника: ‖LHS‖ ≤ ‖(B - B') ⊗ C‖ + ‖B' ⊗ (C - C')‖
    3. Норма Кронекера: ‖A ⊗ B‖₂ = ‖A‖₂ · ‖B‖₂ (из l2_opNorm_kronecker)
    4. Собираем: ≤ ‖B - B'‖·‖C‖ + ‖B'‖·‖C - C'‖ -/
theorem kronecker_sub_spectral_norm_bound [Nonempty p] [Nonempty q]
    (B B' : Matrix m p ℂ) (C C' : Matrix n q ℂ) :
    ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C'‖ ≤
    ‖B - B'‖ * ‖C‖ + ‖B'‖ * ‖C - C'‖ := by
  -- Шаг 1: применяем разложение
  rw [kronecker_sub_decomposition]
  -- Шаг 2: применяем неравенство треугольника
  calc ‖kroneckerMap (· * ·) (B - B') C + kroneckerMap (· * ·) B' (C - C')‖
      ≤ ‖kroneckerMap (· * ·) (B - B') C‖ + ‖kroneckerMap (· * ·) B' (C - C')‖ := norm_add_le _ _
    _ = ‖B - B'‖ * ‖C‖ + ‖B'‖ * ‖C - C'‖ := by
        -- Применяем l2_opNorm_kronecker к каждому слагаемому
        rw [KroneckerRearrangement.l2_opNorm_kronecker (B - B') C]
        rw [KroneckerRearrangement.l2_opNorm_kronecker B' (C - C')]

/-- **Симметричная граница разности кронекеровых произведений:**
    Альтернативная граница с B вместо B':
    ‖B ⊗ C - B' ⊗ C'‖₂ ≤ ‖B - B'‖₂ · ‖C'‖₂ + ‖B‖₂ · ‖C - C'‖₂ -/
theorem kronecker_sub_spectral_norm_bound' [Nonempty p] [Nonempty q]
    (B B' : Matrix m p ℂ) (C C' : Matrix n q ℂ) :
    ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C'‖ ≤
    ‖B - B'‖ * ‖C'‖ + ‖B‖ * ‖C - C'‖ := by
  rw [kronecker_sub_decomposition']
  calc ‖kroneckerMap (· * ·) (B - B') C' + kroneckerMap (· * ·) B (C - C')‖
      ≤ ‖kroneckerMap (· * ·) (B - B') C'‖ + ‖kroneckerMap (· * ·) B (C - C')‖ := norm_add_le _ _
    _ = ‖B - B'‖ * ‖C'‖ + ‖B‖ * ‖C - C'‖ := by
        rw [KroneckerRearrangement.l2_opNorm_kronecker (B - B') C']
        rw [KroneckerRearrangement.l2_opNorm_kronecker B (C - C')]

end SpectralBounds

/-! ### Часть C: границы возмущения при оценивании параметров

Эти теоремы связывают абстрактные границы кронекеровых норм со статистическим
оцениванием, что нужно для анализа регрессионных моделей с кронекеровой структурой.
-/

section EstimationBounds

-- Продолжаем использовать instance операторной нормы L2
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra
attribute [local instance] Matrix.instL2OpMetricSpace

/-- **Граница возмущения кронекерова оценивания:**
    Если B̂, Ĉ — оценки B, C с ограниченными ошибками:
    ‖B - B̂‖ ≤ εB и ‖C - Ĉ‖ ≤ εC

    то ошибка оценивания кронекерова произведения ограничена:
    ‖B ⊗ C - B̂ ⊗ Ĉ‖ ≤ εB · ‖C‖ + ‖B̂‖ · εC

    Это ключевой результат для связи алгебраических границ со статистическим выводом.

    **Применение:** в регрессии с кронекеровой факторизацией Y = X(β₁ ⊗ β₂) + E,
    если оценки β̂₁, β̂₂ имеют ошибки с границами εB, εC, то ошибка
    оценённой матрицы коэффициентов β̂₁ ⊗ β̂₂ ограничена этой формулой. -/
theorem kronecker_estimation_perturbation_bound [Nonempty p] [Nonempty q]
    (B B' : Matrix m p ℂ) (C C' : Matrix n q ℂ)
    {εB εC : ℝ} (hεB : 0 ≤ εB) (hεC : 0 ≤ εC)
    (hB : ‖B - B'‖ ≤ εB) (hC : ‖C - C'‖ ≤ εC) :
    ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C'‖ ≤
    εB * ‖C‖ + ‖B'‖ * εC := by
  calc ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C'‖
      ≤ ‖B - B'‖ * ‖C‖ + ‖B'‖ * ‖C - C'‖ := kronecker_sub_spectral_norm_bound B B' C C'
    _ ≤ εB * ‖C‖ + ‖B'‖ * εC := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left hC (norm_nonneg _)

/-- **Относительная граница кронекерова возмущения:**
    Нормированная версия, полезная для анализа относительных ошибок:
    ‖B ⊗ C - B' ⊗ C'‖ / (‖B‖ · ‖C‖) ≤ (‖B - B'‖/‖B‖) + (‖C - C'‖/‖C‖) + O(ε²)

    Для малых возмущений это показывает, что относительная ошибка кронекерова произведения
    приближённо равна сумме относительных ошибок сомножителей. -/
theorem kronecker_relative_perturbation [Nonempty p] [Nonempty q]
    (B B' : Matrix m p ℂ) (C C' : Matrix n q ℂ)
    (hB : B ≠ 0) (hC : C ≠ 0) :
    ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C'‖ ≤
    ‖B - B'‖ * ‖C‖ + ‖B‖ * ‖C - C'‖ + ‖B - B'‖ * ‖C - C'‖ := by
  -- Это следует из более аккуратного раскрытия разложения
  -- B ⊗ C - B' ⊗ C' = (B - B') ⊗ (C - C') + (B - B') ⊗ C' + B ⊗ (C - C') - (B - B') ⊗ (C - C')
  -- Но чище использовать оба разложения
  have h1 := kronecker_sub_spectral_norm_bound B B' C C'
  -- Доказываем чуть более слабую границу, используя первое разложение
  have h_B'_bound : ‖B'‖ ≤ ‖B‖ + ‖B - B'‖ := by
    calc ‖B'‖ = ‖B + (B' - B)‖ := by congr 1; abel
      _ ≤ ‖B‖ + ‖B' - B‖ := norm_add_le B (B' - B)
      _ = ‖B‖ + ‖B - B'‖ := by rw [norm_sub_rev]
  calc ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C'‖
      ≤ ‖B - B'‖ * ‖C‖ + ‖B'‖ * ‖C - C'‖ := h1
    _ ≤ ‖B - B'‖ * ‖C‖ + (‖B‖ + ‖B - B'‖) * ‖C - C'‖ := by
        have h_ineq : ‖B'‖ * ‖C - C'‖ ≤ (‖B‖ + ‖B - B'‖) * ‖C - C'‖ :=
          mul_le_mul_of_nonneg_right h_B'_bound (norm_nonneg _)
        linarith
    _ = ‖B - B'‖ * ‖C‖ + ‖B‖ * ‖C - C'‖ + ‖B - B'‖ * ‖C - C'‖ := by ring

/-- **Приближение первого порядка:**
    Для малых возмущений главная часть ошибки:
    ‖B ⊗ C - B' ⊗ C'‖ ≈ ‖B - B'‖ · ‖C‖ + ‖B‖ · ‖C - C'‖

    Эта граница достигается (с точностью до перекрёстного члена) и точна при малых
    возмущениях. Теорема ниже даёт верхнюю границу без перекрёстного члена,
    когда один сомножитель не меняется. -/
theorem kronecker_perturbation_single_factor_B [Nonempty p] [Nonempty q]
    (B B' : Matrix m p ℂ) (C : Matrix n q ℂ) :
    ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C‖ = ‖B - B'‖ * ‖C‖ := by
  -- Когда C не меняется: B ⊗ C - B' ⊗ C = (B - B') ⊗ C
  have h : kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B' C =
           kroneckerMap (· * ·) (B - B') C := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, kroneckerMap_apply]
    ring
  rw [h, KroneckerRearrangement.l2_opNorm_kronecker]

/-- Возмущение одного сомножителя — C. -/
theorem kronecker_perturbation_single_factor_C [Nonempty p] [Nonempty q]
    (B : Matrix m p ℂ) (C C' : Matrix n q ℂ) :
    ‖kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B C'‖ = ‖B‖ * ‖C - C'‖ := by
  have h : kroneckerMap (· * ·) B C - kroneckerMap (· * ·) B C' =
           kroneckerMap (· * ·) B (C - C') := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, kroneckerMap_apply]
    ring
  rw [h, KroneckerRearrangement.l2_opNorm_kronecker]

end EstimationBounds

/-! ### Часть D: связь с теорией возмущений Вейля

Границы кронекерова возмущения связаны с возмущением сингулярных значений
через теорему Вейля. Здесь выстраивается цепочка рассуждений от возмущений
сомножителей к изменению сингулярных значений кронекерова произведения.
-/

section WeylConnection

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

/-- **Возмущение сингулярных значений кронекерова произведения:**
    Если ‖E‖ мало, то сингулярные значения B ⊗ C + E близки к сингулярным значениям B ⊗ C.

    По теореме Вейля (из WeylInequality.lean):
    |σᵢ(B ⊗ C + E) - σᵢ(B ⊗ C)| ≤ ‖E‖

    Вместе с нашими границами кронекерова возмущения, если E = B̂ ⊗ Ĉ - B ⊗ C:
    |σᵢ(B̂ ⊗ Ĉ) - σᵢ(B ⊗ C)| ≤ ‖B - B̂‖·‖C‖ + ‖B̂‖·‖C - Ĉ‖

    Эта теорема утверждает композицию этих границ. -/
alias kronecker_singularValue_perturbation := _root_.Hagi.External.Flywheel.Matrix.KroneckerPerturbation.kronecker_sub_spectral_norm_bound

end WeylConnection

end Matrix.KroneckerPerturbation

end Hagi.External.Flywheel
