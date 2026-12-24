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
import Hagi.External.Flywheel.SVDEigenvalues

/-!
# SVDDiagonal

Собственные значения диагональных матриц, свойства произведения и суммы сингулярных значений,
а также `det A = ∏ σᵢ`.
-/

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace Hagi.External.Flywheel

namespace Matrix.SVD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Собственные значения диагональных матриц -/

/-- Для диагональной матрицы с вещественными элементами, отсортированными по убыванию,
собственные значения равны элементам.

Ключевое наблюдение: `eigenvalues` определяется через сортировку корней charpoly,
а для диагональной матрицы `diagonal(d)` корни — это в точности `{d_i | i}`.
Если `d` уже отсортирована по убыванию (через `eigenvalues₀_antitone`), то
сортировка — тождественное преобразование, поэтому `eigenvalues = d` поточечно.

Формальное доказательство использует:
1. `charpoly_diagonal`: charpoly(diagonal(d)) = ∏(X - d_i)
2. `sort_roots_charpoly_eq_eigenvalues₀`: отсортированные корни = eigenvalues₀
3. `Antitone.ofFn_sorted`: антитонная функция даёт отсортированный список
4. `List.eq_of_perm_of_sorted`: два отсортированных списка с одинаковыми элементами равны -/
private lemma eigenvalues_diagonal_of_sorted (f : Fin (Fintype.card n) → ℝ) (h_antitone : Antitone f) :
    let equiv := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card n) ≃ n)
    let D := diagonal (Complex.ofReal ∘ f ∘ equiv.symm)
    ∀ (hD : D.IsHermitian), hD.eigenvalues₀ = f := by
  intro equiv D hD
  -- План: используем то, что eigenvalues₀ = отсортированные корни charpoly, а для диагональных
  -- матриц с антитонными элементами сортировка — тождественная.
  --
  -- Ключевая цепочка равенств:
  -- 1. По лемме charpoly_diagonal: D.charpoly = ∏ i, (X - C (ofReal (f (equiv.symm i))))
  -- 2. D.charpoly.roots = мультимножество {ofReal (f (equiv.symm i)) | i}
  -- 3. После применения re и сортировки по ≥: List.ofFn f
  -- 4. Но отсортированные корни = List.ofFn eigenvalues₀  [sort_roots_charpoly_eq_eigenvalues₀]
  -- 5. По List.ofFn_inj: eigenvalues₀ = f
  -- 5. By List.ofFn_inj: eigenvalues₀ = f

  -- Используем sort_roots_charpoly_eq_eigenvalues₀ из Mathlib
  have h_sort_eq := hD.sort_roots_charpoly_eq_eigenvalues₀
  -- charpoly диагональной матрицы — произведение (X - элементы)
  have h_charpoly := charpoly_diagonal (Complex.ofReal ∘ f ∘ equiv.symm)
  -- Вычисляем корни charpoly диагональной матрицы
  have h_roots : D.charpoly.roots = Finset.univ.val.map (fun i => Complex.ofReal (f (equiv.symm i))) := by
    rw [h_charpoly, Polynomial.roots_prod]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Function.comp_apply]
    rw [Finset.prod_ne_zero_iff]
    exact fun i _ => Polynomial.X_sub_C_ne_zero _
  -- Применение re к корням даёт значения из образа f ∘ equiv.symm
  have h_roots_re : D.charpoly.roots.map Complex.re = (Finset.univ : Finset n).val.map (f ∘ equiv.symm) := by
    rw [h_roots]
    simp only [Multiset.map_map, Function.comp_apply, Complex.ofReal_re]
  -- Переходим к индексации через Fin, используя эквивалентность
  have h_multiset_eq : (Finset.univ : Finset n).val.map (f ∘ equiv.symm) = (Finset.univ : Finset (Fin (Fintype.card n))).val.map f := by
    rw [← Multiset.map_map]
    congr 1
    ext x
    simp
  -- Портация на v4.34: List.Sorted / Antitone.ofFn_sorted удалены
  have h_f_sorted : List.Pairwise (fun a b => decide (a ≥ b) = true) (List.ofFn f) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    rw [List.get_ofFn, List.get_ofFn]
    have h1 : f (Fin.cast (by simp [List.length_ofFn]) i)
        ≥ f (Fin.cast (by simp [List.length_ofFn]) j) :=
      h_antitone (by simpa [List.length_ofFn] using hij.le)
    exact decide_eq_true h1
  -- Сортировка уже отсортированного списка — сам список
  have h_sort_id : (D.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn f := by
    rw [h_roots_re, h_multiset_eq]
    -- Известное тождество: Finset.univ.val.map f = List.ofFn f как Multiset
    have h_eq : ((Finset.univ : Finset (Fin (Fintype.card n))).val.map f : Multiset ℝ) = ↑(List.ofFn f) := by
      simp only [Fin.univ_val_map]
    rw [h_eq, Multiset.coe_sort]
    -- Сортировка отсортированного списка возвращает его же
    have h_pw : List.Pairwise (fun a b => decide (a ≥ b) = true) (List.ofFn f) := h_f_sorted
    exact (List.ofFn f).mergeSort_of_pairwise h_pw
  -- Объединяем с sort_roots_charpoly_eq_eigenvalues₀
  have h_eq_lists : List.ofFn hD.eigenvalues₀ = List.ofFn f := by
    simp only [RCLike.re_eq_complex_re] at h_sort_eq
    rw [← h_sort_eq, h_sort_id]
  -- Извлекаем равенство функций из равенства списков
  exact List.ofFn_injective h_eq_lists

set_option maxHeartbeats 400000 in
lemma eigenvalues_sq {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    (hA.isHermitian.pow 2).eigenvalues i = (hA.isHermitian.eigenvalues i) ^ 2 := by
    /-
  Доказательство для PSD-матриц через спектральную теорему:
  1. A = U * diag(λ) * U*, где U = eigenvectorUnitary, λ = eigenvalues
  2. A² = U * diag(λ²) * U*
  3. По charpoly_unitary_conj: charpoly(A²) = charpoly(diag(λ²))
  4. charpoly(diag(λ²)) = ∏ i, (X - C(λᵢ²))
  5. Для PSD: λᵢ ≥ 0, отсортированы по убыванию, поэтому λᵢ² тоже отсортированы по убыванию
  6. По eigenvalues_eq_of_charpoly_eq: собственные значения совпадают поточечно
  -/
  -- Берём унитарную матрицу собственных векторов из спектральной теоремы
  let U := hA.isHermitian.eigenvectorUnitary
  let eig := hA.isHermitian.eigenvalues

  -- Шаг 1: выражаем A через спектральную теорему
  -- Шаг 2: A² = U * D² * U*
  -- (U * D * U*) * (U * D * U*) = U * D * (U* * U) * D * U* = U * D * D * U* = U * D² * U*
  have h_spectral : A = (U : Matrix n n ℂ) *
      diagonal (Complex.ofReal ∘ eig) * star (U : Matrix n n ℂ) := by
    have := hA.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    exact this

  -- Шаг 2: A² = U * D² * U*
  have h_sq : A ^ 2 = (U : Matrix n n ℂ) *
      diagonal (fun j => (Complex.ofReal (eig j)) ^ 2) * star (U : Matrix n n ℂ) := by
    rw [pow_two, h_spectral]
    -- (U * D * U*) * (U * D * U*) = U * D * (U* * U) * D * U* = U * D * D * U* = U * D² * U*
    have hUU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U.2
    calc (U : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ eig) * star (U : Matrix n n ℂ) *
        ((U : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ eig) * star (U : Matrix n n ℂ))
        = (U : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ eig) *
          (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
          diagonal (Complex.ofReal ∘ eig) * star (U : Matrix n n ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * diagonal (Complex.ofReal ∘ eig) * 1 *
          diagonal (Complex.ofReal ∘ eig) * star (U : Matrix n n ℂ) := by rw [hUU]
      _ = (U : Matrix n n ℂ) * (diagonal (Complex.ofReal ∘ eig) *
          diagonal (Complex.ofReal ∘ eig)) * star (U : Matrix n n ℂ) := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * diagonal (fun j => (Complex.ofReal (eig j)) ^ 2) *
          star (U : Matrix n n ℂ) := by
        congr 1; congr 1
        rw [diagonal_mul_diagonal]
        congr 1
        ext j
        simp only [Function.comp_apply, sq]

  -- Шаг 3: charpoly(A²) = charpoly(D²) по инвариантности к унитарному сопряжению
  have h_charpoly_eq : (A ^ 2).charpoly =
      (diagonal (fun j => (Complex.ofReal (eig j)) ^ 2)).charpoly := by
    rw [h_sq]
    exact charpoly_unitary_conj _ U

  -- Шаг 4: charpoly диагональной = произведение (X - элементы)
  have h_charpoly_diag : (diagonal (fun j => (Complex.ofReal (eig j)) ^ 2)).charpoly =
      ∏ j, (Polynomial.X - Polynomial.C ((Complex.ofReal (eig j)) ^ 2)) := by
    exact charpoly_diagonal _

  -- Шаг 5: сводим к вещественной диагональной матрице для собственных значений
  -- Собственные значения D² (как эрмитовой матрицы) — это eig²
  -- Нужно показать (A²).eigenvalues i = eigᵢ² через равенство charpoly

  -- Для PSD-матриц собственные значения неотрицательны и отсортированы по убыванию
  have h_nonneg : ∀ j, 0 ≤ eig j := fun j => PosSemidef.eigenvalues_nonneg hA j

  -- Диагональная матрица с элементами eig² эрмитова
  let D_sq := diagonal (fun j => (Complex.ofReal (eig j)) ^ 2)
  have h_D_herm : D_sq.IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    ext j
    show star ((↑(hA.isHermitian.eigenvalues j) : ℂ) ^ 2) = (↑(hA.isHermitian.eigenvalues j)) ^ 2
    rw [star_pow]
    congr 1
    try exact Complex.conj_ofReal _

  -- По eigenvalues_eq_eigenvalues_iff: при одинаковом charpoly собственные значения совпадают
  have h_eigenvalues_eq : (hA.isHermitian.pow 2).eigenvalues = h_D_herm.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff]
    exact h_charpoly_eq

  -- Теперь нужно: h_D_herm.eigenvalues i = (eig i)²
  -- Используем eigenvalues_diagonal_of_sorted: для диагональной матрицы с отсортированными
  -- элементами eigenvalues₀ = элементы
  have h_D_eigenvalues : h_D_herm.eigenvalues i = (eig i) ^ 2 := by
    -- eig₀ = eigenvalues₀ антитонна
    let eig₀ := hA.isHermitian.eigenvalues₀
    have h_eig₀_antitone := hA.isHermitian.eigenvalues₀_antitone

    -- eig₀² тоже антитонна (так как eig₀ ≥ 0 из PSD)
    have h_eig₀_nonneg : ∀ j, 0 ≤ eig₀ j := by
      intro j
      have := hA.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
      simp only [IsHermitian.eigenvalues] at this
      simp at this
      exact this
    have h_eig₀_sq_antitone : Antitone (fun j => (eig₀ j) ^ 2) := by
      intro x y hxy
      rw [sq_le_sq, abs_of_nonneg (h_eig₀_nonneg y), abs_of_nonneg (h_eig₀_nonneg x)]
      exact h_eig₀_antitone hxy

    -- Диагональная матрица D_sq = diagonal(ofReal ∘ eig²) совпадает с
    -- diagonal(ofReal ∘ eig₀² ∘ equiv.symm)
    -- здесь eig i = eig₀ (equiv.symm i), отсюда следует равенство
    -- (eig i)² = (eig₀ (equiv.symm i))²
    -- По eigenvalues_diagonal_of_sorted: eigenvalues₀ матрицы D_sq = eig₀²

    -- По eigenvalues_diagonal_of_sorted: eigenvalues₀ матрицы D_sq = eig₀²
    -- Итого получаем: eigenvalues i = eigenvalues₀ (equiv.symm i) =
    -- (eig₀ (equiv.symm i))² = (eig i)²

    -- Ключевой шаг: D_sq подходит под структуру, ожидаемую eigenvalues_diagonal_of_sorted
    -- D_sq = diagonal (fun j => (ofReal (eig j))²)
    --      = diagonal (fun j => ofReal ((eig j)²))  -- так как (ofReal x)² = ofReal (x²)
    --      = diagonal (ofReal ∘ (fun j => (eig j)²))
    --      = diagonal (ofReal ∘ (fun j => (eig₀ (equiv.symm j))²))
    --      = diagonal (ofReal ∘ (fun j => (eig₀)² (equiv.symm j)))
    --      = diagonal (ofReal ∘ (eig₀)² ∘ equiv.symm)

    -- Это соответствует eigenvalues_diagonal_of_sorted с f = (eig₀)²
    -- Значит, h_D_herm.eigenvalues₀ = (eig₀)²
    -- Значит, h_D_herm.eigenvalues₀ = (eig₀)²
    -- Отсюда получаем равенство h_D_herm.eigenvalues i = h_D_herm.eigenvalues₀ (equiv.symm i) =
    -- (eig₀ (equiv.symm i))² = (eig i)²

    have h_D_eq : D_sq = diagonal (Complex.ofReal ∘ (fun j => (eig₀ j)^2) ∘
        (Fintype.equivOfCardEq (Fintype.card_fin _)).symm) := by
      simp only [D_sq, eig, eig₀]
      congr 1
      ext j
      simp only [Function.comp_apply, IsHermitian.eigenvalues]
      norm_cast

    have h_eigval₀ := eigenvalues_diagonal_of_sorted (fun j => (eig₀ j)^2) h_eig₀_sq_antitone
    specialize h_eigval₀ (h_D_eq ▸ h_D_herm)
    -- h_eigval₀ : (h_D_eq ▸ h_D_herm).eigenvalues₀ = fun j => (eig₀ j)²

    simp only [IsHermitian.eigenvalues]
    -- Цель — доказать равенство: eigenvalues₀ (equiv.symm i) = (eig₀ (equiv.symm i))²
    -- Используем h_eigval₀ после обработки зависимой переписывающей записи

    -- Ключевое наблюдение: h_D_eq по сути равенство по определению после разворачивания let
    -- eigenvalues₀ зависит только от матрицы, а матрицы равны по определению
    have key : h_D_herm.eigenvalues₀ = fun j => (eig₀ j)^2 := by
      convert h_eigval₀ using 2
    rw [key]
    -- Цель — доказать равенство: (fun j => eig₀ j ^ 2) (equiv.symm i) = eig i ^ 2
    -- Так как по условию eig i = eig₀ (equiv.symm i), это то же самое, что
    -- eig₀ (equiv.symm i) ^ 2 = eig₀ (equiv.symm i) ^ 2
    simp only [eig, eig₀, IsHermitian.eigenvalues]

  rw [h_eigenvalues_eq, h_D_eigenvalues]

/-- Для положительно полуопределённой матрицы сингулярные значения равны собственным. -/
theorem singularValues_posSemidef (A : Matrix n n ℂ) (hA : A.PosSemidef) (i : n) :
    singularValues A i = hA.isHermitian.eigenvalues i := by
  dsimp [singularValues]
  have h_sq : conjTranspose A * A = A^2 := by
    rw [hA.isHermitian.eq, pow_two]
  have h_charpoly : (conjTranspose A * A).charpoly = (A^2).charpoly := by
    rw [h_sq]
  have h_eq : (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i = (hA.isHermitian.pow 2).eigenvalues i := by
    apply congr_fun
    exact (IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr h_charpoly
  rw [h_eq]
  rw [eigenvalues_sq hA]
  rw [Real.sqrt_sq]
  exact PosSemidef.eigenvalues_nonneg hA i

/-- Собственные значения √(Aᴴ*A) — это сингулярные значения A.
    Следует из спектральной теоремы: если Aᴴ*A имеет собственные значения λᵢ ≥ 0,
    то √(Aᴴ*A) имеет собственные значения √λᵢ, а это в точности сингулярные значения.
    
    **Стратегия доказательства:**
    1. Пусть B = √(Aᴴ*A), она PosSemidef
    2. B² = Aᴴ*A (по CFC.sq_sqrt)
    3. eigenvalues(B²) = eigenvalues(Aᴴ*A) (одна матрица — одни собственные значения)
    4. Для PSD B: eigenvalues(B²) i = (eigenvalues(B) i)² (по eigenvalues_sq)
    5. Значит: (eigenvalues(B) i)² = eigenvalues(Aᴴ*A) i
    6. Извлекаем корень: eigenvalues(B) i = √(eigenvalues(Aᴴ*A) i) = singularValues A i
       (используем eigenvalues(B) i ≥ 0 для PSD B) -/
theorem sqrtConjTransposeMulSelf_eigenvalues (A : Matrix n n ℂ) (i : n) :
    (sqrtConjTransposeMulSelf_isHermitian A).eigenvalues i = singularValues A i := by
  -- Пусть B = sqrt(Aᴴ*A), а hB — доказательство того, что B PosSemidef
  -- B² = Aᴴ*A
  let B := sqrtConjTransposeMulSelf A
  let hB := sqrtConjTransposeMulSelf_isPosSemidef A
  -- B² = Aᴴ*A
  have h_sq : B ^ 2 = Aᴴ * A := sqrtConjTransposeMulSelf_sq A
  -- eigenvalues(B²) = eigenvalues(Aᴴ*A), так как это одна и та же матрица
  have h_eig_sq : (hB.isHermitian.pow 2).eigenvalues =
                  (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff]
    rw [h_sq]
  -- Для PSD B: eigenvalues(B²) i = (eigenvalues(B) i)²
  -- eigenvalues(Aᴴ*A) i = (eigenvalues(B) i)²
  have h_sq_eig : (hB.isHermitian.pow 2).eigenvalues i = (hB.isHermitian.eigenvalues i) ^ 2 :=
    eigenvalues_sq hB i
  -- eigenvalues(Aᴴ*A) i = (eigenvalues(B) i)²
  have h_eq : (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i =
              (hB.isHermitian.eigenvalues i) ^ 2 := by
    rw [← h_eig_sq, h_sq_eig]
  -- singularValues A i = sqrt((eigenvalues(B) i)²) = eigenvalues(B) i
  -- (так как B PSD, её собственные значения неотрицательны)
  unfold singularValues
  rw [h_eq]
  rw [Real.sqrt_sq]
  exact PosSemidef.eigenvalues_nonneg hB i

/-! ### Свойства произведения и суммы -/

/-- Произведение квадратных корней равно корню из произведения для неотрицательных функций. -/
private lemma prod_sqrt_eq_sqrt_prod {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, Real.sqrt (f i) = Real.sqrt (∏ i, f i) := by
  have h_prod_nonneg : 0 ≤ ∏ i, f i := Finset.prod_nonneg fun i _ => hf i
  have h_prod_sqrt_nonneg : 0 ≤ ∏ i, Real.sqrt (f i) :=
    Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  symm
  rw [Real.sqrt_eq_iff_eq_sq h_prod_nonneg h_prod_sqrt_nonneg]
  rw [← Finset.prod_pow]
  congr 1
  ext i
  rw [Real.sq_sqrt (hf i)]

/-- Определитель Aᴴ * A равен квадрату нормы det A. -/
private lemma det_conjTranspose_mul_self (A : Matrix n n ℂ) :
    (Aᴴ * A).det = Complex.normSq A.det := by
  rw [det_mul, det_conjTranspose]
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- Произведение сингулярных значений равно модулю определителя. -/
theorem prod_singularValues_eq_abs_det (A : Matrix n n ℂ) :
    ∏ i, singularValues A i = Real.sqrt (Complex.normSq (A.det)) := by
  unfold singularValues
  rw [prod_sqrt_eq_sqrt_prod _ (fun i =>
    PosSemidef.eigenvalues_nonneg (posSemidef_conjTranspose_mul_self A) i)]
  congr 1
  -- Цель: ∏ eigenvalues (Aᴴ*A) = Complex.normSq (det A) на уровне ℝ
  have h1 := (posSemidef_conjTranspose_mul_self A).isHermitian.det_eq_prod_eigenvalues
  have h2 : (Aᴴ * A).det = Complex.normSq A.det := det_conjTranspose_mul_self A
  -- h1 : det(Aᴴ*A) = ∏ i, ↑(eigenvalues i) как комплексные числа
  -- h2 : det(Aᴴ*A) = normSq(det A) как комплексные числа
  have h3 : ∏ i, ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i : ℂ) =
            (Complex.normSq A.det : ℂ) := by
    calc ∏ i, ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i : ℂ)
        = (Aᴴ * A).det := h1.symm
      _ = Complex.normSq A.det := h2
  -- Переходим от комплексного произведения к вещественному через Complex.ofReal_prod
  have h4 : (↑(∏ i, (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i) : ℂ) =
            ∏ i, ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i : ℂ) :=
    Complex.ofReal_prod _ _
  have h5 : (↑(∏ i, (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i) : ℂ) =
            (Complex.normSq A.det : ℂ) := h4.trans h3
  exact Complex.ofReal_injective h5

/-- Сумма квадратов сингулярных значений равна квадрату нормы Фробениуса
    (то есть trace(Aᴴ * A)) -/
theorem sum_sq_singularValues_eq_trace (A : Matrix n n ℂ) :
    ∑ i, (singularValues A i) ^ 2 = Complex.re (Matrix.trace (conjTranspose A * A)) := by
  -- Квадраты сингулярных значений = собственные значения Aᴴ * A
  simp_rw [singularValues_sq]
  -- trace(Aᴴ * A) = сумма собственных значений (спектральная теорема)
  have h := (posSemidef_conjTranspose_mul_self A).isHermitian.trace_eq_sum_eigenvalues
  -- Правая часть упрощается до Re(∑ (λᵢ : ℂ)) = ∑ Re(λᵢ) = ∑ λᵢ (так как λᵢ вещественны)
  rw [h, Complex.re_sum]
  rfl


end Matrix.SVD
end Hagi.External.Flywheel
