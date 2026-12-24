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
import Hagi.External.Flywheel.SVDRectangularOrdering

/-!
# SVDRectangularNorms

Разделы о нормах Фробениуса и спектральной для прямоугольных матриц: `‖A‖ ² = ∑ σᵢ²` и `‖A‖ = sup σᵢ`.
-/

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace Hagi.External.Flywheel

/-! ## Связь нормы Фробениуса с сингулярными значениями для прямоугольных матриц -/

section FrobeniusNormRectangular

open Matrix.SVD.Rectangular

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- **Квадрат нормы Фробениуса равен сумме квадратов сингулярных значений**
    для прямоугольных матриц.
    Связывается с тождеством следа через trace(Aᴴ*A) = ‖A‖_F². -/
theorem Matrix.SVD.Rectangular.frobeniusNorm_sq_eq_sum_singularValues_sq_rect (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ k, (singularValues A k) ^ 2 := by
  rw [sum_sq_singularValues_rect_eq_trace]
  -- ‖A‖_F² = trace(Aᴴ*A).re
  rw [frobenius_norm_def]
  have h_nonneg : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
  -- (x^(1/2))^2 = x for x ≥ 0
  have h_sq_sqrt : ((∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)) ^ (1/2 : ℝ)) ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_nonneg]
    norm_num
  rw [h_sq_sqrt]
  -- Goal: ∑ i, ∑ j, ‖A i j‖ ^ 2 = trace(Aᴴ*A).re
  have h_entry : ∀ j, (Aᴴ * A) j j = ∑ i, star (A i j) * A i j := by
    intro j
    show ∑ i, Aᴴ j i * A i j = _
    simp only [conjTranspose_apply]
  show ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) = (∑ j, (Aᴴ * A) j j).re
  rw [Finset.sum_comm]
  simp only [h_entry]
  -- RHS is (∑ x, ∑ x_1, star (A x_1 x) * A x_1 x).re
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  -- Goal: ‖A i j‖ ^ 2 = (star (A i j) * A i j).re
  rw [Complex.star_def]
  -- Goal: ‖A i j‖ ^ 2 = (conj (A i j) * A i j).re
  rw [Complex.conj_mul']
  -- Goal: ‖A i j‖ ^ 2 = (↑‖A i j‖ ^ 2).re
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  -- нужно перевести степень ℝ в степень ℕ: x ^ (2:ℝ) = x ^ (2:ℕ)
  norm_cast

/-- **Норма Фробениуса равна корню из суммы квадратов сингулярных значений** (прямоугольные). -/
theorem Matrix.SVD.Rectangular.frobeniusNorm_eq_sqrt_sum_singularValues_sq_rect (A : Matrix m n ℂ) :
    ‖A‖ = Real.sqrt (∑ k, (singularValues A k) ^ 2) := by
  have h_sq := frobeniusNorm_sq_eq_sum_singularValues_sq_rect A
  have h_nonneg : 0 ≤ ‖A‖ := norm_nonneg _
  rw [← h_sq, Real.sqrt_sq h_nonneg]

end FrobeniusNormRectangular

/-! ## Спектральная норма прямоугольных матриц

Этот раздел устанавливает, что для прямоугольных матриц `A : Matrix m n ℂ`:
- `‖A‖² = ‖Aᴴ*A‖ = λ_max(Aᴴ*A)` (квадрат спектральной нормы равен максимальному собственному значению матрицы Грама)
- `‖A‖ = max{σₖ}`, где σₖ — сингулярные значения

Это связывает операторную L2-норму с сингулярными значениями, обобщая квадратный случай
из `MatrixNormRelations.lean` на прямоугольные матрицы.

**Ключевое наблюдение:** фундаментальное тождество `‖A‖² = ‖Aᴴ*A‖` выполняется для
прямоугольных A (из `Matrix.l2_opNorm_conjTranspose_mul_self` в Mathlib). Так как Aᴴ*A —
квадратная эрмитова положительно полуопределённая n×n матрица, её спектральная норма равна
её максимальному собственному значению, которое равно максимальному квадрату сингулярного значения A.
-/

section SpectralNormRectangular

open Matrix.SVD.Rectangular

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

-- локально включаем инстансы операторной L2-нормы для этого раздела (нужно для CStarAlgebra)
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedAlgebra
attribute [local instance] Matrix.instL2OpMetricSpace
attribute [local instance] Matrix.instCStarRing

/-- Инстанс CStarAlgebra для комплексных матриц с операторной L2-нормой. -/
private noncomputable def instCStarAlgebraMatrixLocal : CStarAlgebra (Matrix n n ℂ) :=
  CStarAlgebra.mk

/-- Обозначение операторной L2-нормы прямоугольных матриц. -/
local notation "‖" A "‖₂" => @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A

/-! ### Вспомогательные леммы для спектральной нормы -/

-- `l2_opNorm_hermitian_eq_*` и `hermitian_spectralRadius_eq_sup_abs_eigenvalues` ниже выглядят как
-- дубликаты публичных лемм из `MatrixNormRelations.lean`. Они намеренно не слиты:
-- те утверждения упоминают `‖H‖`, что здесь есть ЛОКАЛЬНЫЙ инстанс L2 (section
-- `attribute [local instance]`), а `MatrixNormRelations` импортирует этот файл, поэтому
-- публичные версии недостижимы без цикла импортов.

/-- Для эрмитовой матрицы H операторная L2-норма равна спектральному радиусу. -/
private theorem l2_opNorm_hermitian_eq_spectralRadius
    (H : Matrix n n ℂ) (hH : Matrix.IsHermitian H) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm H = (spectralRadius ℝ H).toReal := by
  -- используем инстанс CStarAlgebra для матриц с L2-нормой
  have h_sa : IsSelfAdjoint H := hH.isSelfAdjoint
  -- матрицы с L2-нормой образуют C*-алгебру, поэтому можно применить формулу спектрального радиуса
  have := @IsSelfAdjoint.toReal_spectralRadius_eq_norm (Matrix n n ℂ)
    instCStarAlgebraMatrixLocal H h_sa
  exact this.symm

/-- Спектральный радиус эрмитовой матрицы равен супремуму модулей собственных значений. -/
private theorem hermitian_spectralRadius_eq_sup_abs_eigenvalues [Nonempty n]
    (H : Matrix n n ℂ) (hH : Matrix.IsHermitian H) :
    (spectralRadius ℝ H).toReal = Finset.sup' Finset.univ Finset.univ_nonempty (|hH.eigenvalues ·|) := by
  have h_spec : quasispectrum ℝ H = Set.range hH.eigenvalues ∪ {0} := by
    rw [quasispectrum_eq_spectrum_union_zero, hH.spectrum_real_eq_range_eigenvalues]
  simp only [spectralRadius, h_spec]
  rw [iSup_union, iSup_range, iSup_singleton]
  rw [max_eq_left (by simp)]
  have h_ne_top : ∀ i, ((‖hH.eigenvalues i‖₊ : NNReal) : ENNReal) ≠ ⊤ := fun i => ENNReal.coe_ne_top
  rw [show (⨆ i, ‖hH.eigenvalues i‖ₑ) = (⨆ i, (↑(‖hH.eigenvalues i‖₊ : NNReal) : ENNReal)) from rfl,
    ENNReal.toReal_iSup h_ne_top]
  have h_eq : ∀ i, (↑(‖hH.eigenvalues i‖₊) : ENNReal).toReal = |hH.eigenvalues i| := fun i => by
    simp only [ENNReal.toReal, ENNReal.toNNReal_coe]
    rfl
  simp_rw [h_eq]
  symm
  rw [Finset.sup'_eq_csSup_image]
  simp only [Finset.coe_univ, Set.image_univ, sSup_range]

/-- Для эрмитовой матрицы ‖H‖ = max |λᵢ|, где λᵢ — собственные значения. -/
private theorem l2_opNorm_hermitian_eq_sup_abs_eigenvalues [Nonempty n]
    (H : Matrix n n ℂ) (hH : Matrix.IsHermitian H) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm H =
      Finset.sup' Finset.univ Finset.univ_nonempty (|hH.eigenvalues ·|) := by
  rw [l2_opNorm_hermitian_eq_spectralRadius H hH]
  exact hermitian_spectralRadius_eq_sup_abs_eigenvalues H hH

/-- Для неотрицательных значений sup(f²) = (sup f)². Чистый факт о `Finset` — единственное место,
где он живёт; `MatrixNormRelations.lean` его переиспользует. -/
lemma Finset.sup'_sq_eq_sq_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    s.sup' hs (fun i => (f i) ^ 2) = (s.sup' hs f) ^ 2 := by
  obtain ⟨j, hjs, hj⟩ := s.exists_mem_eq_sup' hs f
  rw [hj]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    have : f i ≤ f j := by
      calc f i ≤ s.sup' hs f := Finset.le_sup' f hi
        _ = f j := hj
    exact sq_le_sq' (by linarith [hf i hi]) this
  · exact Finset.le_sup' (fun i => (f i) ^ 2) hjs

/-! ### Main Theorems -/

/-- Наибольшее сингулярное значение прямоугольной матрицы. -/
noncomputable def Matrix.SVD.Rectangular.maxSingularValue
    (h : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n ℂ) : ℝ :=
  Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (singularValues A)

/-- **Квадрат спектральной нормы равен максимальному собственному значению Aᴴ*A** (прямоугольные).

Это ключевой промежуточный результат, связывающий операторную норму с собственными значениями. -/
theorem Matrix.SVD.Rectangular.spectral_norm_sq_eq_max_eigenvalue_rect
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (h : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n ℂ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A ^ 2 = Finset.sup' Finset.univ
      (Finset.univ_nonempty_iff.mpr (⟨⟨0, Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)⟩⟩ : Nonempty (Fin (Fintype.card n))))
      (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ := by
  -- шаг 1: ‖A‖² = ‖Aᴴ*A‖ (фундаментальное тождество C*-алгебры)
  have h1 : @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A ^ 2 =
      @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (Aᴴ * A) := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self A
    linarith [sq_nonneg ‖A‖₂]
  rw [h1]
  -- шаг 2: Aᴴ*A эрмитова и положительно полуопределена
  let h_psd := posSemidef_conjTranspose_mul_self A
  let h_herm := h_psd.isHermitian
  -- шаг 3: для эрмитовых PSD-матриц ‖H‖ = max собств. = max |собств.| = max собств. (≥ 0)
  have h_nonempty_n : Nonempty n := by
    have : 0 < Fintype.card n := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
    exact Fintype.card_pos_iff.mp this
  -- ‖Aᴴ*A‖ = sup |eigenvalues|
  have h2 : @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (Aᴴ * A) =
      Finset.sup' Finset.univ Finset.univ_nonempty (|h_herm.eigenvalues ·|) :=
    l2_opNorm_hermitian_eq_sup_abs_eigenvalues (Aᴴ * A) h_herm
  -- для PSD собственные значения ≥ 0, поэтому |λ| = λ
  have h3 : ∀ i, |h_herm.eigenvalues i| = h_herm.eigenvalues i := fun i =>
    abs_of_nonneg (h_psd.eigenvalues_nonneg i)
  rw [h2]
  -- преобразование: sup по неотсортированным eigenvalues = sup по отсортированным eigenvalues₀
  -- For PSD, |λ| = λ
  conv_lhs => rw [show (fun x => |h_herm.eigenvalues x|) = (fun x => h_herm.eigenvalues x) from
    funext h3]
  -- eigenvalues и eigenvalues₀ имеют один образ (одно — отсортированная переиндексация другого)
  -- eigenvalues₀ k = eigenvalues ((Fintype.equivOfCardEq _) k) по определению Mathlib
  -- значит, их супремумы равны. Доказываем, показывая, что каждый не больше другого.
  let equiv := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card n) ≃ n)
  apply le_antisymm
  · -- sup eigenvalues ≤ sup eigenvalues₀
    apply Finset.sup'_le
    intro i _
    -- eigenvalues i = eigenvalues₀ (equiv.symm i)
    have h_eq : h_herm.eigenvalues i = h_herm.eigenvalues₀ (equiv.symm i) := by
      simp only [Matrix.IsHermitian.eigenvalues, equiv]
    rw [h_eq]
    exact Finset.le_sup' h_herm.eigenvalues₀ (Finset.mem_univ _)
  · -- sup eigenvalues₀ ≤ sup eigenvalues
    apply Finset.sup'_le
    intro j _
    -- eigenvalues₀ j = eigenvalues (equiv j)
    have h_eq : h_herm.eigenvalues₀ j = h_herm.eigenvalues (equiv j) := by
      simp only [Matrix.IsHermitian.eigenvalues, equiv, Equiv.symm_apply_apply]
    rw [h_eq]
    exact Finset.le_sup' h_herm.eigenvalues (Finset.mem_univ _)

/-- **Квадрат спектральной нормы равен максимальному квадрату сингулярного
    значения** (прямоугольные).

Здесь осуществляется переход от собственных значений к сингулярным через σₖ² = λₖ. -/
theorem Matrix.SVD.Rectangular.spectral_norm_sq_eq_max_singularValue_sq_rect
    (h : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n ℂ) :
    ‖A‖₂ ^ 2 = Finset.sup' Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun k => (singularValues A k) ^ 2) := by
  -- сначала получаем версию для собственных значений
  have h_eig := spectral_norm_sq_eq_max_eigenvalue_rect h A
  rw [h_eig]
  -- теперь нужно: sup_{j : Fin #n} eigenvalues₀ j = sup_{k : Fin min} (singularValues A k)²
  let h_psd := posSemidef_conjTranspose_mul_self A
  let h_herm := h_psd.isHermitian
  -- ключ: собственные значения после min равны 0, и singularValues k² = eigenvalues₀ (castLE k)
  -- значит, sup по всем eigenvalues₀ равен sup по squares of singular values
  apply le_antisymm
  · -- sup eigenvalues₀ ≤ sup singularValues²
    apply Finset.sup'_le
    intro j _
    by_cases hj : j.val < min (Fintype.card m) (Fintype.card n)
    · -- j < min: eigenvalues₀ j = singularValues ⟨j.val, hj⟩²
      have h_eq : h_herm.eigenvalues₀ j = (singularValues A ⟨j.val, hj⟩) ^ 2 := by
        rw [singularValues_sq_rect]
        congr 1
      rw [h_eq]
      exact Finset.le_sup' (fun k => (singularValues A k) ^ 2) (Finset.mem_univ _)
    · -- j ≥ min: eigenvalues₀ j = 0
      have hj' : j.val ≥ min (Fintype.card m) (Fintype.card n) := Nat.not_lt.mp hj
      have h_zero := eigenvalues₀_zero_beyond_min A j hj'
      rw [h_zero]
      apply Finset.le_sup'_of_le (fun k => (singularValues A k) ^ 2) (Finset.mem_univ ⟨0, h⟩)
      exact sq_nonneg _
  · -- sup singularValues² ≤ sup eigenvalues₀
    apply Finset.sup'_le
    intro k _
    have h_eq : (singularValues A k) ^ 2 = h_herm.eigenvalues₀ (Fin.castLE (Nat.min_le_right _ _) k) := by
      rw [singularValues_sq_rect]
    rw [h_eq]
    apply Finset.le_sup'
    exact Finset.mem_univ _

/-- **Спектральная норма прямоугольной матрицы равна её наибольшему сингулярному значению.**

Для любой матрицы A: ‖A‖₂ = σ₁(A) = √(λ_max(Aᴴ A)).

Это главный результат раздела, обобщающий spectral_norm_eq_max_singularValue
для квадратных матриц на прямоугольные. -/
theorem Matrix.SVD.Rectangular.spectral_norm_eq_max_singularValue_rect
    (h : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n ℂ) :
    ‖A‖₂ = maxSingularValue h A := by
  unfold maxSingularValue
  -- доказательство непустоты для Finset.sup'
  have h_ne : (Finset.univ : Finset (Fin (min (Fintype.card m) (Fintype.card n)))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩
  have h_norm_nonneg : 0 ≤ ‖A‖₂ := @norm_nonneg (Matrix m n ℂ) _ A
  have h_maxSV_nonneg : 0 ≤ Finset.sup' Finset.univ h_ne (singularValues A) := by
    apply Finset.le_sup'_of_le (singularValues A) (Finset.mem_univ ⟨0, h⟩)
    exact singularValues_nonneg A ⟨0, h⟩
  -- We have ‖A‖² = (max σₖ)² from spectral_norm_sq_eq_max_singularValue_sq_rect
  have h_sq_eq : ‖A‖₂ ^ 2 = (Finset.sup' Finset.univ h_ne (singularValues A)) ^ 2 := by
    rw [spectral_norm_sq_eq_max_singularValue_sq_rect h A]
    -- цель: sup' (fun k => (σₖ)²) = (sup' σₖ)²
    -- применяем sup'_sq_eq_sq_sup', что даёт: sup' (fun i => (f i)²) = (sup' f)²
    rw [Finset.sup'_sq_eq_sq_sup' h_ne (singularValues A) (fun i _ => singularValues_nonneg A i)]
  -- из x² = y² и x,y ≥ 0 заключаем x = y
  have h_abs_eq : |‖A‖₂| = |Finset.sup' Finset.univ h_ne (singularValues A)| :=
    (sq_eq_sq_iff_abs_eq_abs ‖A‖₂ _).mp h_sq_eq
  rwa [abs_of_nonneg h_norm_nonneg, abs_of_nonneg h_maxSV_nonneg] at h_abs_eq

/-- Квадрат спектральной нормы ограничен суммой квадратов сингулярных значений (прямоугольные). -/
theorem Matrix.SVD.Rectangular.spectral_norm_sq_le_sum_singularValues_sq_rect
    (h : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n ℂ) :
    ‖A‖₂ ^ 2 ≤ ∑ k, (singularValues A k) ^ 2 := by
  rw [spectral_norm_sq_eq_max_singularValue_sq_rect h A]
  apply Finset.sup'_le
  intro k _
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)

/-- **Спектральная норма ограничена нормой Фробениуса** для прямоугольных матриц: ‖A‖₂ ≤ ‖A‖_F.

Это обобщает spectral_norm_le_frobenius_norm для квадратных матриц на прямоугольные. -/
theorem Matrix.SVD.Rectangular.spectral_norm_le_frobenius_norm_rect
    (h : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n ℂ) :
    ‖A‖₂ ≤ Real.sqrt (∑ k, (singularValues A k) ^ 2) := by
  have h_sq : ‖A‖₂ ^ 2 ≤ ∑ k, (singularValues A k) ^ 2 :=
    spectral_norm_sq_le_sum_singularValues_sq_rect h A
  have h_sum_nonneg : 0 ≤ ∑ k, (singularValues A k) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have h_norm_nonneg : 0 ≤ ‖A‖₂ := @norm_nonneg (Matrix m n ℂ) _ A
  calc ‖A‖₂ = Real.sqrt (‖A‖₂ ^ 2) := (Real.sqrt_sq h_norm_nonneg).symm
    _ ≤ Real.sqrt (∑ k, (singularValues A k) ^ 2) := Real.sqrt_le_sqrt h_sq

end SpectralNormRectangular
end Hagi.External.Flywheel
