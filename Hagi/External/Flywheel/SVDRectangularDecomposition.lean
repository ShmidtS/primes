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
import Hagi.External.Flywheel.SVDRectangularNorms

/-!
# SVDRectangularDecomposition

Основная конструкция для прямоугольного случая: унитарные `U`, `V`,
прямоугольная диагональная `S` с `A * V = U * S` и `A = U * S * Vᴴ`.
-/

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace Hagi.External.Flywheel

namespace Matrix.SVD.Rectangular

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ### Основная конструкция -/

set_option linter.unusedSectionVars false in
/-- Левый сингулярный вектор как элемент EuclideanSpace ℂ m (прямоугольный случай).
    Для j : n с σⱼ ≠ 0 это нормированный столбец j матрицы A*V. -/
noncomputable def leftSingularVectorEuclidean_rectangular (A : Matrix m n ℂ) (j : n)
    (hj : singularValueFromEigenvalue A j ≠ 0) : EuclideanSpace ℂ m :=
  (WithLp.equiv 2 (m → ℂ)).symm (leftSingularVectorNonzero_rectangular A j hj)

/-- Множество индексов столбцов с ненулевыми сингулярными значениями (прямоугольный случай).
    Это индексы j : n, для которых σⱼ ≠ 0. -/
def nonzeroSingularIndices_rectangular (A : Matrix m n ℂ) : Set n :=
  {j | singularValueFromEigenvalue A j ≠ 0}

/-- Расширенная функция для всех индексов столбцов: левый сингулярный вектор при σⱼ ≠ 0, иначе 0.
    Отображает n → EuclideanSpace ℂ m (столбцы в m-мерные векторы). -/
noncomputable def leftSingularVectorExtended_rectangular (A : Matrix m n ℂ) :
    n → EuclideanSpace ℂ m :=
  fun j => if h : singularValueFromEigenvalue A j ≠ 0
           then leftSingularVectorEuclidean_rectangular A j h
           else 0

/-- Левые сингулярные векторы (ограниченные на ненулевые σⱼ) образуют ортонормированное множество.
    Это ключевая лемма, позволяющая продолжить до ОНБ. -/
theorem leftSingularVectorExtended_orthonormal_on_nonzero_rectangular (A : Matrix m n ℂ) :
    Orthonormal ℂ ((nonzeroSingularIndices_rectangular A).domRestrict
                   (leftSingularVectorExtended_rectangular A)) := by
  rw [orthonormal_iff_ite]
  intro ⟨j, hj⟩ ⟨j', hj'⟩
  unfold nonzeroSingularIndices_rectangular at hj hj'
  have hj_dif : (if h : singularValueFromEigenvalue A j ≠ 0
                then leftSingularVectorEuclidean_rectangular A j h else 0)
               = leftSingularVectorEuclidean_rectangular A j hj := dite_eq_left hj
  have hj'_dif : (if h : singularValueFromEigenvalue A j' ≠ 0
                 then leftSingularVectorEuclidean_rectangular A j' h else 0)
                = leftSingularVectorEuclidean_rectangular A j' hj' := dite_eq_left hj'
  unfold leftSingularVectorExtended_rectangular
  rw [Set.domRestrict_apply, Set.domRestrict_apply]
  rw [hj_dif, hj'_dif]
  simp only [leftSingularVectorEuclidean_rectangular]
  rw [inner_euclidean_eq_sum]
  by_cases h : j = j'
  · subst h
    simp only [↓reduceIte]
    exact leftSingularVectorNonzero_rectangular_inner_self A j hj
  · have hjj' : (⟨j, hj⟩ : {j : n | singularValueFromEigenvalue A j ≠ 0}) ≠ ⟨j', hj'⟩ := by
      intro heq; apply h; exact Subtype.ext_iff.mp heq
    split
    · next heq => exact absurd (Subtype.ext_iff.mp heq) h
    · exact leftSingularVectorNonzero_rectangular_orthogonal A j j' hj hj' h

/-! #### Продолжение до ортонормированного базиса -/

/-- Для k : m находим соответствующий j : n на диагонали. -/
noncomputable def correspondingN (k : m) : Option n :=
  if h : (eigenvaluesBijection m k).val < Fintype.card n then
    some ((eigenvaluesBijection n).symm ⟨(eigenvaluesBijection m k).val, h⟩)
  else
    none

set_option linter.unusedSectionVars false in
/-- Когда correspondingN возвращает Some j, индексы совпадают на диагонали. -/
lemma correspondingN_spec (k : m) (j : n) (hj : correspondingN k = some j) :
    (eigenvaluesBijection m k).val = (eigenvaluesBijection n j).val := by
  unfold correspondingN at hj
  split_ifs at hj with h
  · simp only [Option.some.injEq] at hj
    subst hj; simp only [Equiv.apply_symm_apply]

/-- Соответствие инъективно: разным k соответствуют разные j. -/
lemma correspondingN_injective (k k' : m) (j : n)
    (hk : correspondingN k = some j) (hk' : correspondingN k' = some j) : k = k' := by
  have h1 := correspondingN_spec k j hk
  have h2 := correspondingN_spec k' j hk'
  have h3 : (eigenvaluesBijection m k).val = (eigenvaluesBijection m k').val := by
    rw [h1, h2]
  have h4 : eigenvaluesBijection m k = eigenvaluesBijection m k' := Fin.ext h3
  exact (eigenvaluesBijection m).injective h4

/-- Левые сингулярные векторы, индексированные m: для k : m берём uⱼ,
если k соответствует j с σⱼ ≠ 0, иначе 0. -/
noncomputable def leftSingularVectorByM (A : Matrix m n ℂ) (k : m) : EuclideanSpace ℂ m :=
  match correspondingN k with
  | some j => if h : singularValueFromEigenvalue A j ≠ 0
              then leftSingularVectorEuclidean_rectangular A j h
              else 0
  | none => 0

/-- Множество индексов из m, соответствующих ненулевым сингулярным значениям. -/
def nonzeroSingularIndicesM (A : Matrix m n ℂ) : Set m :=
  {k | ∃ j, correspondingN k = some j ∧ singularValueFromEigenvalue A j ≠ 0}

set_option linter.unusedSectionVars false in
/-- Вспомогательная лемма: при k ∈ nonzeroSingularIndicesM
leftSingularVectorByM равен соответствующему левому сингулярному вектору. -/
lemma leftSingularVectorByM_eq (A : Matrix m n ℂ) (k : m) (j : n)
    (hcorr : correspondingN k = some j) (hj : singularValueFromEigenvalue A j ≠ 0) :
    leftSingularVectorByM A k = leftSingularVectorEuclidean_rectangular A j hj := by
  unfold leftSingularVectorByM
  simp only [hcorr, dite_eq_left hj]

/-- Левые сингулярные векторы, индексированные m, ортонормированы на множестве ненулевых. -/
theorem leftSingularVectorByM_orthonormal_on_nonzero (A : Matrix m n ℂ) :
    Orthonormal ℂ ((nonzeroSingularIndicesM A).domRestrict (leftSingularVectorByM A)) := by
  rw [orthonormal_iff_ite]
  intro ⟨k, hk⟩ ⟨k', hk'⟩
  unfold nonzeroSingularIndicesM at hk hk'
  obtain ⟨j, hcorr, hj⟩ := hk
  obtain ⟨j', hcorr', hj'⟩ := hk'
  rw [Set.domRestrict_apply, Set.domRestrict_apply]
  rw [leftSingularVectorByM_eq A k j hcorr hj, leftSingularVectorByM_eq A k' j' hcorr' hj']
  unfold leftSingularVectorEuclidean_rectangular
  rw [inner_euclidean_eq_sum]
  by_cases h : k = k'
  · -- Один и тот же индекс k = k', значит j = j' по инъективности
    subst h
    have hj_eq : j = j' := by
      have h_eq : some j = some j' := hcorr.symm.trans hcorr'
      exact Option.some_injective _ h_eq
    subst hj_eq
    simp only [↓reduceIte]
    exact leftSingularVectorNonzero_rectangular_inner_self A j hj
  · -- Разные k ≠ k', нужно показать j ≠ j' или что скалярное произведение равно 0
    have hjj' : j ≠ j' := by
      intro heq
      subst heq
      exact h (correspondingN_injective k k' j hcorr hcorr')
    split
    · next heq => exact absurd (Subtype.ext_iff.mp heq) h
    · exact leftSingularVectorNonzero_rectangular_orthogonal A j j' hj hj' hjj'

/-- Продолжаем левые сингулярные векторы, индексированные m, до полного ортонормированного базиса.
    Используем `exists_orthonormalBasis_extension_of_card_eq`, чтобы получить ОНБ,
    индексированный m,
    совпадающий с левыми сингулярными векторами на диагональных ненулевых позициях. -/
noncomputable def extendedONB_rectangular_v2 (A : Matrix m n ℂ) :
    OrthonormalBasis m ℂ (EuclideanSpace ℂ m) :=
  (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := leftSingularVectorByM A) (s := nonzeroSingularIndicesM A)
    (E := EuclideanSpace ℂ m)
    finrank_euclideanSpace
    (leftSingularVectorByM_orthonormal_on_nonzero A)).choose

/-- Продолженный ОНБ совпадает с левыми сингулярными векторами
на ненулевых диагональных позициях. -/
theorem extendedONB_rectangular_v2_spec (A : Matrix m n ℂ) (k : m) (hk : k ∈ nonzeroSingularIndicesM A) :
    (extendedONB_rectangular_v2 A) k = leftSingularVectorByM A k :=
  (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := leftSingularVectorByM A) (s := nonzeroSingularIndicesM A)
    (E := EuclideanSpace ℂ m)
    finrank_euclideanSpace
    (leftSingularVectorByM_orthonormal_on_nonzero A)).choose_spec k hk

/-! ##### Альтернативное продолжение до ортонормированного базиса -/

/-- Продолжаем ортонормированные левые сингулярные векторы
    до полного ортонормированного базиса EuclideanSpace ℂ m.

    Частичное множество индексировано подмножеством n (столбцы с σⱼ ≠ 0),
    а полный базис индексирован m. -/
noncomputable def extendedONB_rectangular (A : Matrix m n ℂ) :
    OrthonormalBasis m ℂ (EuclideanSpace ℂ m) := by
  let s := nonzeroSingularIndices_rectangular A
  let v := leftSingularVectorExtended_rectangular A
  have h_on := leftSingularVectorExtended_orthonormal_on_nonzero_rectangular A
  -- Образ ограничения функции образует ортонормированное множество
  let restricted_v := s.domRestrict v
  have h_inj : Function.Injective restricted_v := h_on.linearIndependent.injective
  -- Переходим к ортонормированности на образе (как множестве)
  have h_img_on : Orthonormal ℂ ((↑) : Set.range restricted_v → EuclideanSpace ℂ m) :=
    (orthonormal_subtype_range h_inj).mpr h_on
  -- Получаем продолжение — извлекаем свидетели через Classical.choose
  let ext_proof := h_img_on.exists_orthonormalBasis_extension
  let u : Finset (EuclideanSpace ℂ m) := ext_proof.choose
  let b : OrthonormalBasis u ℂ (EuclideanSpace ℂ m) := ext_proof.choose_spec.choose
  -- Переиндексируем на m через равенство мощностей
  -- Fintype.card u = u.card по Fintype.card_coe
  -- u.card = finrank по Module.finrank_eq_card_finset_basis
  -- finrank = Fintype.card m по finrank_euclideanSpace
  have h_card : Fintype.card u = Fintype.card m := by
    rw [Fintype.card_coe, (Module.finrank_eq_card_finset_basis b.toBasis).symm,
        finrank_euclideanSpace]
  exact b.reindex (Fintype.equivOfCardEq h_card)

/-! #### Unitary Matrix Construction

Превращаем ортонормированный базис в унитарную матрицу из unitaryGroup m ℂ.
-/

/-- Построенная унитарная матрица U для прямоугольного SVD.
    Столбцы — продолженный ортонормированный базис, выровненный по диагонали. -/
noncomputable def constructedU_rectangular (A : Matrix m n ℂ) : unitaryGroup m ℂ :=
  ⟨onbToMatrix (extendedONB_rectangular_v2 A),
   onbToMatrix_mem_unitaryGroup _⟩

/-- Столбец k матрицы constructedU_rectangular равен левому сингулярному вектору uⱼ,
    когда k соответствует j (через диагональное соответствие) и σⱼ ≠ 0. -/
theorem constructedU_rectangular_column_spec (A : Matrix m n ℂ) (k : m) (j : n)
    (hcorr : correspondingN k = some j) (hj : singularValueFromEigenvalue A j ≠ 0) :
    (fun i => (constructedU_rectangular A : Matrix m m ℂ) i k) =
    leftSingularVectorNonzero_rectangular A j hj := by
  ext i
  simp only [constructedU_rectangular, onbToMatrix]
  have hk_mem : k ∈ nonzeroSingularIndicesM A := ⟨j, hcorr, hj⟩
  have h_spec := extendedONB_rectangular_v2_spec A k hk_mem
  rw [h_spec, leftSingularVectorByM_eq A k j hcorr hj]
  simp only [leftSingularVectorEuclidean_rectangular]
  rfl

/-! #### Diagonal Correspondence Helpers

Для уравнения прямоугольного SVD A*V = U*S нужно отслеживать, какой индекс строки k : m
соответствует какому индексу столбца j : n на «диагонали» прямоугольной матрицы S.
-/

/-- Для j : n находим соответствующий k : m на диагонали S (если он есть).
    Возвращает Some k, когда (eigenvaluesBijection n j).val < #m,
    то есть когда j в «диагональном диапазоне».
    Использует eigenvaluesBijection для согласованности с индексацией
    собственных значений и векторов. -/
noncomputable def diagonalK (j : n) : Option m :=
  if h : (eigenvaluesBijection n j).val < Fintype.card m then
    some ((eigenvaluesBijection m).symm ⟨(eigenvaluesBijection n j).val, h⟩)
  else
    none

set_option linter.unusedSectionVars false in
/-- Когда diagonalK возвращает Some k, индексы совпадают на диагонали. -/
lemma diagonalK_spec (j : n) (k : m) (hk : diagonalK j = some k) :
    (eigenvaluesBijection m k).val = (eigenvaluesBijection n j).val := by
  unfold diagonalK at hk
  split_ifs at hk with h
  · simp only [Option.some.injEq] at hk
    subst hk; simp only [Equiv.apply_symm_apply]

set_option linter.unusedSectionVars false in
/-- Когда #n ≤ #m, у каждого j есть соответствующий k на диагонали. -/
lemma diagonalK_isSome_of_card_le (hn : Fintype.card n ≤ Fintype.card m) (j : n) :
    (diagonalK (m := m) (n := n) j).isSome = true := by
  unfold diagonalK
  have h : (eigenvaluesBijection n j).val < Fintype.card m := by
    calc (eigenvaluesBijection n j).val < Fintype.card n := (eigenvaluesBijection n j).isLt
      _ ≤ Fintype.card m := hn
  simp only [h, ↓reduceDIte, Option.isSome_some]

set_option linter.unusedSectionVars false in
/-- Сингулярный диагональный элемент S(k,j) ненулевой только на диагональной позиции для j. -/
lemma singularDiagonal_eq_zero_of_ne_diagonalK (A : Matrix m n ℂ) (j : n) (k : m)
    (hk : diagonalK j ≠ some k) : singularDiagonal A k j = 0 := by
  unfold singularDiagonal
  -- После раскрытия имеем: if h : ... then ... else 0
  -- S k j ≠ 0 требует (eigenvaluesBijection m k).val = (eigenvaluesBijection n j).val
  -- и ... < min(#m, #n)
  -- Если k — не диагональное соответствие для j, первое условие не выполняется
  by_cases h_in_range : (eigenvaluesBijection n j).val < Fintype.card m
  · -- j в диагональном диапазоне, значит diagonalK j = some k₀ для некоторого k₀
    have h_some : diagonalK (m := m) (n := n) j = some ((eigenvaluesBijection m).symm ⟨(eigenvaluesBijection n j).val, h_in_range⟩) := by
      unfold diagonalK; simp only [h_in_range, ↓reduceDIte]
    -- Так как hk говорит k ≠ этот k₀,
    -- имеем (eigenvaluesBijection m k).val ≠ (eigenvaluesBijection n j).val
    have h_ne : (eigenvaluesBijection m k).val ≠ (eigenvaluesBijection n j).val := by
      intro heq
      apply hk
      unfold diagonalK
      simp only [h_in_range, ↓reduceDIte, Option.some.injEq]
      have h_fin_eq : eigenvaluesBijection m k = ⟨(eigenvaluesBijection n j).val, h_in_range⟩ := by
        ext; exact heq
      have h_apply : (eigenvaluesBijection m).symm (eigenvaluesBijection m k) = k := (eigenvaluesBijection m).symm_apply_apply k
      rw [h_fin_eq] at h_apply
      exact h_apply
    -- Теперь условие dif_pos не выполняется: нужно показать ¬(fi.val = fj.val ∧ fi.val < min)
    have h_cond_false : ¬((eigenvaluesBijection m k).val = (eigenvaluesBijection n j).val ∧
        (eigenvaluesBijection m k).val < min (Fintype.card m) (Fintype.card n)) := by
      intro ⟨h_eq, _⟩
      exact h_ne h_eq
    simp only [dite_eq_right h_cond_false]
  · -- j вне диагонального диапазона, значит S k j = 0 для всех k
    have h_none : diagonalK (m := m) (n := n) j = none := by
      unfold diagonalK; simp only [h_in_range, ↓reduceDIte]
    -- (eigenvaluesBijection n j).val ≥ #m, поэтому
    -- (eigenvaluesBijection m k).val < #m ≤ (eigenvaluesBijection n j).val
    have h_cond_false : ¬((eigenvaluesBijection m k).val = (eigenvaluesBijection n j).val ∧
        (eigenvaluesBijection m k).val < min (Fintype.card m) (Fintype.card n)) := by
      intro ⟨h_eq, _⟩
      have h_lt_m : (eigenvaluesBijection m k).val < Fintype.card m := (eigenvaluesBijection m k).isLt
      rw [h_eq] at h_lt_m
      exact h_in_range h_lt_m
    simp only [dite_eq_right h_cond_false]

/-- Когда diagonalK j = some k, сингулярное диагональное значение в (k,j)
равно сингулярному значению. -/
lemma singularDiagonal_at_diagonalK (A : Matrix m n ℂ) (j : n) (k : m)
    (hk : diagonalK j = some k)
    (h_in_min : (eigenvaluesBijection n j).val < min (Fintype.card m) (Fintype.card n)) :
    singularDiagonal A k j = Complex.ofReal (singularValues A ⟨(eigenvaluesBijection n j).val, h_in_min⟩) := by
  unfold singularDiagonal
  have h_eq := diagonalK_spec j k hk
  have h_cond : (eigenvaluesBijection m k).val = (eigenvaluesBijection n j).val ∧
                (eigenvaluesBijection m k).val < min (Fintype.card m) (Fintype.card n) := by
    constructor
    · exact h_eq
    · rw [h_eq]; exact h_in_min
  simp only [dite_eq_left h_cond]
  -- У двух значений Fin одинаковые натуральные значения по h_eq
  have h_fin_eq : (⟨(eigenvaluesBijection m k).val, h_cond.2⟩ : Fin (min (Fintype.card m) (Fintype.card n))) =
                  ⟨(eigenvaluesBijection n j).val, h_in_min⟩ := by
    ext
    exact h_eq
  rw [h_fin_eq]

/-! #### Core Equation: A*V = U*S

A*V равно U*S столбец за столбцом.

Для столбца j (с j : n):
- Если σⱼ ≠ 0: (A*V)[:,j] = σⱼ · uⱼ по построению левых сингулярных векторов
- Если σⱼ = 0: (A*V)[:,j] = 0 и (U*S)[:,j] = 0 (так как S имеет нуль на этой диагональной позиции)

Замечание: S имеет размер m×n, поэтому нужно разобрать случай, когда j соответствует
диагональной позиции (j < min(m,n)), и случай внедиагонального нуля.
-/

/-- Столбец j матрицы A*V нулевой, когда соответствующее собственное значение
(а значит и сингулярное) равно нулю. -/
lemma AV_column_zero_of_eigenvalue_zero_rectangular (A : Matrix m n ℂ) (j : n)
    (hj : singularValueFromEigenvalue A j = 0) :
    ∀ i, (A * (rightUnitary A : Matrix n n ℂ)) i j = 0 := by
  intro i
  -- Сумма ∑ k, star(AV k j) * (AV k j) = eigenvalue j = 0 при hj
  have h_sum := AV_column_norm_sq_rectangular A j
  simp only at h_sum
  -- singularValueFromEigenvalue A j = 0 означает eigenvalues j = 0
  -- (это корень из собственного значения)
  unfold singularValueFromEigenvalue at hj
  have h_eig_zero : (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues j = 0 := by
    have h_nonneg := (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg j
    exact Real.sqrt_eq_zero h_nonneg |>.mp hj
  rw [h_eig_zero, Complex.ofReal_zero] at h_sum
  -- Каждое слагаемое star(z) * z = |z|² ≥ 0
  let AV := (A * (rightUnitary A : Matrix n n ℂ))
  have h_eq_normSq : ∀ k, star (AV k j) * AV k j = Complex.normSq (AV k j) := by
    intro k
    have h1 : star (AV k j) = (starRingEnd ℂ) (AV k j) := rfl
    rw [h1]
    have h2 : (starRingEnd ℂ) (AV k j) * AV k j = AV k j * (starRingEnd ℂ) (AV k j) := mul_comm _ _
    rw [h2, mul_comm]
    exact Complex.normSq_eq_conj_mul_self.symm
  have h_sum_normSq_complex : ∑ k, (Complex.normSq (AV k j) : ℂ) = 0 := by
    conv_lhs => rw [← Finset.sum_congr rfl (fun k _ => h_eq_normSq k)]
    exact h_sum
  have h_sum_normSq : ∑ k, Complex.normSq (AV k j) = 0 := by
    have h_real : (∑ k, Complex.normSq (AV k j) : ℂ) = (∑ k, Complex.normSq (AV k j) : ℝ) := by
      rw [Complex.ofReal_sum]
    rw [h_real] at h_sum_normSq_complex
    exact Complex.ofReal_injective h_sum_normSq_complex
  have h_each_zero := @Finset.sum_eq_zero_iff_of_nonneg m ℝ _ _ (fun k => Complex.normSq (AV k j))
    Finset.univ _ (fun k _ => Complex.normSq_nonneg _)
  rw [h_each_zero] at h_sum_normSq
  have hi := h_sum_normSq i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

/-- **Основное уравнение прямоугольного SVD**: A * V = U * S

    Это центральное тождество, благодаря которому работает SVD:
    - A имеет размер m × n
    - V = rightUnitary A — унитарная n × n
    - U = constructedU_rectangular A — унитарная m × m
    - S = singularDiagonal A имеет размер m × n, сингулярные значения на «диагонали»

    Доказательство идёт поэлементно:
    - Находим единственную диагональную позицию k (если она есть), где S k j ≠ 0
    - При σⱼ ≠ 0: используем constructedU_rectangular_column_spec, связывая U[:,k] с uⱼ
    - При σⱼ = 0 или вне диагонали: обе части равны нулю -/
theorem AV_eq_US_rectangular (A : Matrix m n ℂ) :
    A * (rightUnitary A : Matrix n n ℂ) =
    (constructedU_rectangular A : Matrix m m ℂ) * singularDiagonal A := by
  ext i j
  show ∑ x, A i x * (rightUnitary A : Matrix n n ℂ) x j
    = ∑ x, (constructedU_rectangular A : Matrix m m ℂ) i x * singularDiagonal A x j
  -- Правая часть: ∑ k, U i k * S k j
  -- S k j ненулевой только при k = diagonalK j (диагональная позиция для j)

  -- Разбор случаев: j в «диагональном диапазоне» (есть соответствующий k)?
  by_cases h_in_range : (eigenvaluesBijection n j).val < Fintype.card m
  · -- у j есть соответствующий k на диагонали
    let k₀ := (eigenvaluesBijection m).symm ⟨(eigenvaluesBijection n j).val, h_in_range⟩
    have h_diagonalK : diagonalK j = some k₀ := by
      unfold diagonalK; simp only [h_in_range, ↓reduceDIte]; rfl

    -- Сумма схлопывается до одного слагаемого k₀
    have h_sum_eq : ∑ k, (constructedU_rectangular A : Matrix m m ℂ) i k * singularDiagonal A k j =
                   (constructedU_rectangular A : Matrix m m ℂ) i k₀ * singularDiagonal A k₀ j := by
      apply Finset.sum_eq_single k₀
      · intro k _ hk_ne
        have h_zero := singularDiagonal_eq_zero_of_ne_diagonalK A j k
          (by rw [h_diagonalK]; intro h; exact hk_ne (Option.some_injective _ h.symm))
        simp only [h_zero, mul_zero]
      · intro h_not_mem
        exact absurd (Finset.mem_univ k₀) h_not_mem
    rw [h_sum_eq]

    -- Разбор случаев: σⱼ ≠ 0 или нет
    by_cases hj : singularValueFromEigenvalue A j ≠ 0
    · -- Случай 1a: σⱼ ≠ 0 — используем спецификацию столбца
      -- Сначала устанавливаем correspondingN k₀ = some j
      have h_corr : correspondingN k₀ = some j := by
        unfold correspondingN
        have h_lt : (eigenvaluesBijection m k₀).val < Fintype.card n := by
          simp only [k₀]; simp only [Equiv.apply_symm_apply]
          exact (eigenvaluesBijection n j).isLt
        simp only [dite_eq_left h_lt, Option.some.injEq]
        have h_eq : (eigenvaluesBijection m k₀).val = (eigenvaluesBijection n j).val := by
          simp only [k₀]; simp only [Equiv.apply_symm_apply]
        have h_fin_eq : (⟨(eigenvaluesBijection m k₀).val, h_lt⟩ : Fin (Fintype.card n)) =
                       eigenvaluesBijection n j := by ext; exact h_eq
        rw [h_fin_eq]; simp only [Equiv.symm_apply_apply]

      -- Получаем спецификацию столбца: U[:,k₀] = uⱼ
      have h_col := constructedU_rectangular_column_spec A k₀ j h_corr hj
      have h_U_eq : (constructedU_rectangular A : Matrix m m ℂ) i k₀ =
                   leftSingularVectorNonzero_rectangular A j hj i := congrFun h_col i

      -- Сингулярное диагональное значение в (k₀, j)
      have h_in_min : (eigenvaluesBijection n j).val < min (Fintype.card m) (Fintype.card n) := by
        apply Nat.lt_min.mpr ⟨h_in_range, (eigenvaluesBijection n j).isLt⟩
      have h_S_val := singularDiagonal_at_diagonalK A j k₀ h_diagonalK h_in_min
      rw [h_S_val, h_U_eq]

      -- uⱼ i * σ_from_singularValues = (A*V) i j
      -- где uⱼ i = (1/σⱼ) * (A*V) i j (по определению)
      simp only [leftSingularVectorNonzero_rectangular]

      -- Нужно: singularValues A ⟨idx, _⟩ = singularValueFromEigenvalue A j
      -- Обе части используют собственные значения Aᴴ*A
      have h_sv_eq : singularValues A ⟨(eigenvaluesBijection n j).val, h_in_min⟩ =
                    singularValueFromEigenvalue A j :=
        singularValues_eq_singularValueFromEigenvalue A j h_in_min
      rw [h_sv_eq]

      have hj' : (Complex.ofReal (singularValueFromEigenvalue A j) : ℂ) ≠ 0 := by
        simp only [ne_eq, Complex.ofReal_eq_zero]; exact hj
      field_simp
      ring_nf
      rfl  -- Цель: ∑ x, A i x * ↑(rightUnitary A) x j = (A * ↑(rightUnitary A)) i j

    · -- Случай 1b: σⱼ = 0 — обе части равны нулю
      push Not at hj
      -- Левая часть: (A*V) i j = 0 при σⱼ = 0
      have h_AV_zero := AV_column_zero_of_eigenvalue_zero_rectangular A j hj

      -- Правая часть: U i k₀ * S k₀ j, нужно показать S k₀ j = 0 при σⱼ = 0
      have h_S_zero : singularDiagonal A k₀ j = 0 := by
        unfold singularDiagonal
        simp only
        split_ifs with h_diag
        · -- На диагональной позиции значение равно singularValues A ⟨idx, _⟩
          have h_eq := h_diag.1
          have h_lt := h_diag.2
          -- Переводим h_lt из (eigenvaluesBijection m k₀).val < min ...
          -- в (eigenvaluesBijection n j).val < min ...
          have h_in_min_j : (eigenvaluesBijection n j).val < min (Fintype.card m) (Fintype.card n) := by
            rw [← h_eq]; exact h_lt
          have h_sv_eq : singularValues A ⟨(eigenvaluesBijection n j).val, h_in_min_j⟩ =
                        singularValueFromEigenvalue A j :=
            singularValues_eq_singularValueFromEigenvalue A j h_in_min_j
          -- Индексы Fin h_lt и h_in_min_j имеют одинаковый .val (через h_eq)
          have h_idx_eq : (⟨(eigenvaluesBijection m k₀).val, h_lt⟩ : Fin (min (Fintype.card m) (Fintype.card n))) =
                         ⟨(eigenvaluesBijection n j).val, h_in_min_j⟩ := by
            ext; exact h_eq
          rw [h_idx_eq, h_sv_eq, hj, Complex.ofReal_zero]
        · rfl
      -- Цель: (A*V) i j = U i k₀ * S k₀ j
      -- Левая часть = 0 по h_AV_zero, правая = 0 по h_S_zero
      rw [h_S_zero, mul_zero]
      -- Теперь цель: (A*V) i j = 0
      exact h_AV_zero i

  · -- Случай 2: j вне диагонального диапазона — все S k j = 0, нужно (A*V) i j = 0
    have h_all_zero : ∀ k, singularDiagonal A k j = 0 := by
      intro k
      unfold singularDiagonal
      simp only
      split_ifs with h_diag
      · have h_lt_m : (eigenvaluesBijection m k).val < Fintype.card m := (eigenvaluesBijection m k).isLt
        have h_ge_m : (eigenvaluesBijection n j).val ≥ Fintype.card m := le_of_not_gt h_in_range
        omega
      · rfl
    simp only [h_all_zero, mul_zero, Finset.sum_const_zero]

    -- Нужно: (A*V) i j = 0, когда j вне диагонального диапазона
    -- Для этого нужно: singularValueFromEigenvalue A j = 0 для таких j
    -- Это следует из соображений ранга: rank(AᴴA) ≤ min(m,n) = m
    -- Для j с индексом ≥ m собственное значение равно 0
    have h_sigma_zero : singularValueFromEigenvalue A j = 0 := by
      -- Когда idx(j) ≥ m и m < n, j-е собственное значение AᴴA равно 0,
      -- так как у AᴴA не более m ненулевых собственных значений
      unfold singularValueFromEigenvalue
      -- eigenvalues j = eigenvalues₀ (equivOfCardEq.symm j) по определению из Mathlib
      -- eigenvaluesBijection = equivFin = equivOfCardEq.symm по нашей связующей лемме
      have h_eq : (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues j =
                  (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀
                    (eigenvaluesBijection n j) := by
        rfl
      rw [h_eq]
      -- Используем eigenvalues₀_zero_beyond_rank, так как (eigenvaluesBijection n j).val ≥ card m
      have h_ge_m : (eigenvaluesBijection n j).val ≥ Fintype.card m := le_of_not_gt h_in_range
      have h_card_lt : Fintype.card m < Fintype.card n := by
        -- Так как j существует и его индекс ≥ card m, должно быть card m < card n
        exact Nat.lt_of_le_of_lt h_ge_m (eigenvaluesBijection n j).isLt
      have h_eig_zero := eigenvalues₀_zero_beyond_rank A (eigenvaluesBijection n j) h_ge_m h_card_lt
      rw [h_eig_zero]
      exact Real.sqrt_zero
    exact AV_column_zero_of_eigenvalue_zero_rectangular A j h_sigma_zero i

/-! #### Основная теорема разложения -/

/-- **Разложение SVD для прямоугольных матриц (форма существования)**:
    Любую комплексную матрицу A размера m × n можно разложить как A = U * S * Vᴴ,
    где:
    - U ∈ unitaryGroup m ℂ (унитарная m × m матрица левых сингулярных векторов)
    - V ∈ unitaryGroup n ℂ (унитарная n × n матрица правых сингулярных векторов)
    - S : Matrix m n ℂ (прямоугольная «диагональная» с неотрицательными сингулярными значениями)

    Это естественное обобщение SVD на неквадратные матрицы. -/
theorem svd_decomposition_rectangular (A : Matrix m n ℂ) :
    ∃ (U : unitaryGroup m ℂ) (V : unitaryGroup n ℂ) (S : Matrix m n ℂ),
      A = (U : Matrix m m ℂ) * S * star (V : Matrix n n ℂ) := by
  use constructedU_rectangular A, rightUnitary A, singularDiagonal A
  -- Основное уравнение: A = U * S * Vᴴ
  have h_AV := AV_eq_US_rectangular A
  have h_V_unitary := mem_unitaryGroup_iff.mp (rightUnitary A).2
  calc A = A * (1 : Matrix n n ℂ) := by rw [Matrix.mul_one]
    _ = A * ((rightUnitary A : Matrix n n ℂ) * star (rightUnitary A : Matrix n n ℂ)) := by rw [h_V_unitary]
    _ = (A * (rightUnitary A : Matrix n n ℂ)) * star (rightUnitary A : Matrix n n ℂ) := by rw [Matrix.mul_assoc]
    _ = ((constructedU_rectangular A : Matrix m m ℂ) * singularDiagonal A) *
        star (rightUnitary A : Matrix n n ℂ) := by rw [h_AV]
    _ = (constructedU_rectangular A : Matrix m m ℂ) * singularDiagonal A *
        star (rightUnitary A : Matrix n n ℂ) := by rw [Matrix.mul_assoc]

end Matrix.SVD.Rectangular
end Hagi.External.Flywheel
