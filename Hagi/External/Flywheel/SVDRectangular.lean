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
import Hagi.External.Flywheel.SVDReal

/-!
# SVDRectangular

Прямоугольное SVD: сингулярные значения матриц `m × n`, общие ненулевые собственные значения,
нормы столбцов и левые сингулярные векторы.
-/

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace Hagi.External.Flywheel

/-! ## Прямоугольное SVD

Расширение SVD на матрицы m × n (не обязательно квадратные).

### Математическая основа

Для матрицы A размера m × n:
- **Aᴴ*A** — положительно полуопределённая матрица n × n
- **A*Aᴴ** — положительно полуопределённая матрица m × m
- Ненулевые собственные значения Aᴴ*A и A*Aᴴ совпадают (по `Matrix.charpoly_mul_comm'`)
- Сингулярные значения σᵢ = √λᵢ, где λᵢ — собственные значения меньшей матрицы Грама

### Постановка цели

Для любой комплексной матрицы A размера m × n существуют:
- U ∈ unitaryGroup m ℂ (унитарная m × m)
- V ∈ unitaryGroup n ℂ (унитарная n × n)
- S : Matrix m n ℂ (прямоугольная «диагональная» с сингулярными значениями)

Такие, что: **A = U * S * Vᴴ**

### Литература
- Horn & Johnson, *Matrix Analysis*, Chapter 7
-/

namespace Matrix.SVD.Rectangular

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ### Связь индексов собственных значений -/

/-- Мощность ненулевых собственных значений равна мощности ненулевых eigenvalues₀ через биекцию. -/
lemma card_nonzero_eigenvalues₀_eq_card_nonzero_eigenvalues
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Fintype.card {i : Fin (Fintype.card n) // hA.eigenvalues₀ i ≠ 0} =
    Fintype.card {j : n // hA.eigenvalues j ≠ 0} := by
  -- eigenvalues j = eigenvalues₀ (equiv.symm j), поэтому используем equiv для подтипа
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have h_eq : ∀ j : n, hA.eigenvalues j = hA.eigenvalues₀ (e j) := fun j => rfl
  -- Строим эквивалентность между подтипами
  let f : {i : Fin (Fintype.card n) // hA.eigenvalues₀ i ≠ 0} →
          {j : n // hA.eigenvalues j ≠ 0} :=
    fun ⟨i, hi⟩ => ⟨e.symm i, by
      simp only [ne_eq, h_eq, e, Equiv.symm_symm, Equiv.symm_apply_apply]
      exact hi⟩
  let g : {j : n // hA.eigenvalues j ≠ 0} →
          {i : Fin (Fintype.card n) // hA.eigenvalues₀ i ≠ 0} :=
    fun ⟨j, hj⟩ => ⟨e j, by rwa [h_eq] at hj⟩
  have hfg : ∀ x, f (g x) = x := fun ⟨j, _⟩ => by simp [f, g]
  have hgf : ∀ x, g (f x) = x := fun ⟨i, _⟩ => by simp [f, g]
  -- Используем эквивалентность, чтобы показать равенство мощностей
  exact Fintype.card_eq.mpr ⟨{
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
  }⟩

set_option linter.unusedSectionVars false in
/-- eigenvalues₀ матрицы Aᴴ*A на индексах за пределами rank(A) равны нулю.

Для матрицы A : m × n rank(Aᴴ*A) = rank(A) ≤ min(m,n).
Так как eigenvalues₀ антитонна (отсортирована по убыванию), собственные значения
на индексах ≥ rank равны 0.
Когда i.val ≥ card m и card m < card n, eigenvalues₀ i = 0. -/
lemma eigenvalues₀_zero_beyond_rank (A : Matrix m n ℂ) (i : Fin (Fintype.card n))
    (h_idx : i.val ≥ Fintype.card m)
    (_h_card : Fintype.card m < Fintype.card n) :
    (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ i = 0 := by
  let hAHA := posSemidef_conjTranspose_mul_self A
  let hermAHA := hAHA.isHermitian

  -- Шаг 1: eigenvalues₀ неотрицательна
  have h_nonneg : ∀ j, 0 ≤ hermAHA.eigenvalues₀ j := PosSemidef_eigenvalues₀_nonneg hAHA

  -- Шаг 2: eigenvalues₀ антитонна
  have h_anti : Antitone hermAHA.eigenvalues₀ := hermAHA.eigenvalues₀_antitone

  -- Шаг 3: граница ранга: rank(Aᴴ*A) = rank(A) ≤ card m
  have h_rank_eq : (Aᴴ * A).rank = A.rank := rank_conjTranspose_mul_self A
  have h_rank_le : A.rank ≤ Fintype.card m := rank_le_card_height A

  -- Шаг 4: переносим ранг на мощность ненулевых eigenvalues₀
  have h_rank_eigs : Fintype.card {j : n // hermAHA.eigenvalues j ≠ 0} = (Aᴴ * A).rank :=
    (hermAHA.rank_eq_card_non_zero_eigs).symm

  have h_card_eigs₀ : Fintype.card {j : Fin (Fintype.card n) // hermAHA.eigenvalues₀ j ≠ 0} ≤ Fintype.card m := by
    calc Fintype.card {j : Fin (Fintype.card n) // hermAHA.eigenvalues₀ j ≠ 0}
      = Fintype.card {j : n // hermAHA.eigenvalues j ≠ 0} :=
          card_nonzero_eigenvalues₀_eq_card_nonzero_eigenvalues hermAHA
      _ = (Aᴴ * A).rank := h_rank_eigs
      _ = A.rank := h_rank_eq
      _ ≤ Fintype.card m := h_rank_le

  -- Шаг 5: применяем antitone_nonneg_zeros_after_rank
  exact antitone_nonneg_zeros_after_rank hermAHA.eigenvalues₀ h_anti h_nonneg h_card_eigs₀ i h_idx

/-! ### Сингулярные значения прямоугольных матриц -/

/-- Сингулярные значения прямоугольных матриц m × n, индексированные `Fin (min (#m) (#n))`.

Это квадратные корни из собственных значений Aᴴ*A (грамовой матрицы n×n);
берутся первые `min(m,n)` собственных значений (в порядке убывания по `eigenvalues₀`).

**Проектное решение**: всегда используем Aᴴ*A, а не переключаемся между Aᴴ*A и A*Aᴴ.
Это согласуется с `rightUnitary` (которая использует собственные векторы Aᴴ*A) и
избегает рассогласования биекций между `equivFin` и `equivOfCardEq` при доказательстве
уравнения SVD A*V = U*S.

Математическое обоснование: для A ∈ ℂ^{m×n}:
- Aᴴ*A имеет n собственных значений, из которых не более r = rank(A) ≤ min(m,n) ненулевых
- A*Aᴴ имеет те же ненулевые собственные значения (по spectrum.nonzero_mul_comm)
- Первые min(m,n) собственных значений любой из матриц дают одинаковые значения -/
noncomputable def singularValues (A : Matrix m n ℂ) :
    Fin (min (Fintype.card m) (Fintype.card n)) → ℝ := fun k =>
  -- Всегда используем Aᴴ*A (n×n), в согласии с rightUnitary
  let hermAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  let j : Fin (Fintype.card n) := Fin.castLE (Nat.min_le_right _ _) k
  Real.sqrt (hermAHA.eigenvalues₀ j)

set_option linter.unusedSectionVars false in
/-- Сингулярные значения неотрицательны. -/
theorem singularValues_nonneg (A : Matrix m n ℂ) (k : Fin (min (Fintype.card m) (Fintype.card n))) :
    0 ≤ singularValues A k := by
  unfold singularValues
  exact Real.sqrt_nonneg _

/-! ### Матрицы правых и левых сингулярных векторов -/


/-- Правые сингулярные векторы V: унитарная матрица собственных векторов Aᴴ*A (n×n).

Столбцы V образуют ортонормированный базис из собственных векторов Aᴴ*A,
упорядоченный по убыванию собственного значения (а значит, и сингулярного значения).
Это унитарная матрица n×n. -/
noncomputable def rightUnitary (A : Matrix m n ℂ) : unitaryGroup n ℂ :=
  (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvectorUnitary

/-- Левые сингулярные векторы U: унитарная матрица собственных векторов A*Aᴴ (m×m).

Столбцы U образуют ортонормированный базис из собственных векторов A*Aᴴ,
упорядоченный по убыванию собственного значения (а значит, и сингулярного значения).
Это унитарная матрица m×m. -/
noncomputable def leftUnitary (A : Matrix m n ℂ) : unitaryGroup m ℂ :=
  (posSemidef_self_mul_conjTranspose A).isHermitian.eigenvectorUnitary

/-- Биекция, используемая eigenvalues для отображения Fintype в `Fin (card α)`.
    Она эквивалентна `Fintype.equivFin` и согласована с тем, как в Mathlib
    `eigenvalues` определяется через `eigenvalues₀`.
    Определяем её прямо как `equivFin` для удобства доказательств. -/
noncomputable def eigenvaluesBijection (α : Type*) [Fintype α] : α ≃ Fin (Fintype.card α) :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))).symm

/-! ### Прямоугольная «диагональная» матрица -/

/-- Прямоугольная «диагональная» матрица S : Matrix m n ℂ с сингулярными значениями.

Для прямоугольной матрицы m×n матрица S имеет структуру:
- `S(i, j) = σₖ`, если i и j соответствуют одному диагональному индексу k < min(m,n)
- `S(i, j) = 0` иначе

Здесь `eigenvaluesBijection` задаёт канонические порядки абстрактных
индексных типов m и n, согласованные с индексацией собственных значений в Mathlib.
Это гарантирует, что сингулярное значение на диагональной позиции (i, j) соответствует
нужному столбцу собственных векторов в унитарных матрицах. -/
noncomputable def singularDiagonal (A : Matrix m n ℂ) : Matrix m n ℂ := fun i j =>
  let fi : Fin (Fintype.card m) := eigenvaluesBijection m i
  let fj : Fin (Fintype.card n) := eigenvaluesBijection n j
  if h : fi.val = fj.val ∧ fi.val < min (Fintype.card m) (Fintype.card n) then
    Complex.ofReal (singularValues A ⟨fi.val, h.2⟩)
  else
    0

/-! ### Ключевые леммы для прямоугольного SVD

Эти леммы связывают определения с основной конструкцией SVD.
Главная трудность — связать собственные значения AᴴA (n×n) и AAᴴ (m×m) при m ≠ n,
а также адаптировать доказательства норм столбцов квадратного случая к прямоугольным типам индексов.
-/

/-! #### Вспомогательные функции вложения индексов

Эти функции корректно отображают индексы из `Fin (min #m #n)` в абстрактные типы m и n.
Они компонуют `Fin.castLE` с `Fintype.equivFin` для канонических биекций. -/

/-- Вкладывает индекс из `Fin (min #m #n)` в тип `m`.
    Использует каноническую биекцию `Fintype.equivFin m` и `Fin.castLE`. -/
noncomputable def embedMinToM (k : Fin (min (Fintype.card m) (Fintype.card n))) : m :=
  (Fintype.equivFin m).symm (Fin.castLE (Nat.min_le_left _ _) k)

/-- Вкладывает индекс из `Fin (min #m #n)` в тип `n`.
    Использует каноническую биекцию `Fintype.equivFin n` и `Fin.castLE`. -/
noncomputable def embedMinToN (k : Fin (min (Fintype.card m) (Fintype.card n))) : n :=
  (eigenvaluesBijection n).symm (Fin.castLE (Nat.min_le_right _ _) k)

set_option linter.unusedSectionVars false in
/-- Вложение `embedMinToM` инъективно. -/
theorem embedMinToM_injective : Function.Injective (embedMinToM (m := m) (n := n)) := by
  intro k₁ k₂ h
  simp only [embedMinToM] at h
  have h1 : (Fintype.equivFin m).symm (Fin.castLE (Nat.min_le_left _ _) k₁) =
            (Fintype.equivFin m).symm (Fin.castLE (Nat.min_le_left _ _) k₂) := h
  have h2 := (Fintype.equivFin m).symm.injective h1
  exact Fin.castLE_injective _ h2

set_option linter.unusedSectionVars false in
/-- Вложение `embedMinToN` инъективно. -/
theorem embedMinToN_injective : Function.Injective (embedMinToN (m := m) (n := n)) := by
  intro k₁ k₂ h
  simp only [embedMinToN] at h
  have h2 := (eigenvaluesBijection n).symm.injective h
  exact Fin.castLE_injective _ h2

/-! #### Леммы-мосты для приведения типов -/


omit [DecidableEq m] [DecidableEq n] in
/-- Биекция собственных значений в композиции с embedMinToN возвращает castLE.
    Это фундаментальный мост: `eigenvaluesBijection n' (embedMinToN k) = castLE k`.
    
    Математическое замечание: и `eigenvaluesBijection` (через equivOfCardEq.symm), и
    `embedMinToN` (через equivFin.symm) — невычислимые биекции, выбранные через Trunc.out.
    Лемма утверждает, что их композиция даёт ожидаемый результат castLE. -/
theorem eigenvaluesBijection_embedMinToN (k : Fin (min (Fintype.card m) (Fintype.card n))) :
    eigenvaluesBijection n (embedMinToN k) = Fin.castLE (Nat.min_le_right _ _) k := by
  unfold embedMinToN eigenvaluesBijection
  -- eigenvaluesBijection = equivFin, embedMinToN uses equivFin.symm
  -- Значит: equivFin ((equivFin).symm (castLE k)) = castLE k по apply/symm сокращению
  simp only [Equiv.apply_symm_apply]

omit [DecidableEq m] [DecidableEq n] in
/-- Обратное направление: по индексу Fin в диапазоне можно найти соответствующий
    элемент n', который отображается обратно в него. -/
theorem embedMinToN_eigenvaluesBijection_inverse
    (i : Fin (Fintype.card n)) (hi : i.val < min (Fintype.card m) (Fintype.card n)) :
    embedMinToN (m := m) ⟨i.val, hi⟩ = (eigenvaluesBijection n).symm i := by
  unfold embedMinToN eigenvaluesBijection
  -- Цель: (equivFin n).symm (castLE ⟨i.val, hi⟩) = (equivFin n).symm i
  -- castLE ⟨i.val, hi⟩ = i (одинаковое val), поэтому congr закрывает цель
  congr 1

omit [DecidableEq m] in
/-- Собственное значение в embedMinToN(k) равно собственному значению в castLE(k).
    Это ключевой мост от доказательств о сингулярных значениях к доказательствам о собственных. -/
theorem eigenvalues_at_embedMinToN_eq_eigenvalues₀_castLE
    (A : Matrix m n ℂ) (k : Fin (min (Fintype.card m) (Fintype.card n))) :
    let hermAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
    hermAHA.eigenvalues (embedMinToN k) = hermAHA.eigenvalues₀ (Fin.castLE (Nat.min_le_right _ _) k) := by
  intro hermAHA
  -- eigenvalues j = eigenvalues₀ ((equivOfCardEq ...).symm j) по определению Mathlib
  -- Значит, нужно: (equivOfCardEq ...).symm (embedMinToN k) = castLE k
  simp only [Matrix.IsHermitian.eigenvalues]
  congr 1
  -- eigenvaluesBijection = equivFin = (equivOfCardEq ...).symm by equivFin_eq_equivOfCardEq_symm
  have h := eigenvaluesBijection_embedMinToN (m := m) k
  unfold eigenvaluesBijection at h
  -- h : equivFin n (embedMinToN k) = castLE k
  -- Нужно: (equivOfCardEq ...).symm (embedMinToN k) = castLE k
  exact h

/-- Для j : n' с eigenvaluesBijection(j).val < min можно перевести j в индекс Fin min. -/
noncomputable def finMinOfAbstract (j : n)
    (hj : (eigenvaluesBijection n j).val < min (Fintype.card m) (Fintype.card n)) :
    Fin (min (Fintype.card m) (Fintype.card n)) :=
  ⟨(eigenvaluesBijection n j).val, hj⟩

omit [DecidableEq m] [DecidableEq n] in
/-- Преобразование finMinOfAbstract обратно к embedMinToN при подходящем применении. -/
theorem embedMinToN_finMinOfAbstract (j : n)
    (hj : (eigenvaluesBijection n j).val < min (Fintype.card m) (Fintype.card n)) :
    embedMinToN (m := m) (finMinOfAbstract j hj) = j := by
  unfold finMinOfAbstract embedMinToN eigenvaluesBijection
  -- Цель — доказать: (equivOfCardEq ..) (castLE ⟨(equivOfCardEq ..).symm j, hj⟩) = j
  -- Ключ: castLE сохраняет значение, а equivOfCardEq (equivOfCardEq.symm j) = j
  simp only [Equiv.symm_symm, Fin.val_mk]
  have hfin : Fin.castLE (Nat.min_le_right _ _)
      ⟨((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j).val, hj⟩
      = (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j := Fin.ext rfl
  rw [hfin]
  exact Equiv.apply_symm_apply _ _

set_option linter.unusedSectionVars false in
/-- eigenvaluesBijection_val_eq_finMinOfAbstract -/
theorem eigenvaluesBijection_finMinOfAbstract (j : n)
    (hj : (eigenvaluesBijection n j).val < min (Fintype.card m) (Fintype.card n)) :
    (eigenvaluesBijection n j).val = (finMinOfAbstract (m := m) j hj).val := rfl

omit [DecidableEq m] in
/-- Ключевой мост для доказательств: singularValues в k равен корню
из собственного значения в embedMinToN k. -/
theorem singularValues_eq_sqrt_eigenvalues_at_embedMinToN
    (A : Matrix m n ℂ) (k : Fin (min (Fintype.card m) (Fintype.card n))) :
    singularValues A k =
    Real.sqrt ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues (embedMinToN k)) := by
  simp only [singularValues]
  -- Цель — доказать равенство:
  -- sqrt(hermAHA.eigenvalues₀ (castLE k)) = sqrt(hermAHA.eigenvalues (embedMinToN k))
  -- Нужно показать, что аргументы sqrt равны
  rw [eigenvalues_at_embedMinToN_eq_eigenvalues₀_castLE]

/-! #### Общие ненулевые собственные значения -/

/-- Характеристические многочлены AᴴA и AAᴴ связаны степенями X.
    X^n · charpoly(A * B) = X^m · charpoly(B * A)
    то есть X^n · charpoly(A * Aᴴ) = X^m · charpoly(Aᴴ * A)
    После перестановки: X^m · charpoly(AᴴA) = X^n · charpoly(AAᴴ) -/
theorem charpoly_conjTranspose_mul_self_mul_comm (A : Matrix m n ℂ) :
    Polynomial.X ^ Fintype.card m * (Aᴴ * A).charpoly =
    Polynomial.X ^ Fintype.card n * (A * Aᴴ).charpoly := by
  -- Применяем charpoly_mul_comm' с первой матрицей = A, второй = Aᴴ
  have h := Matrix.charpoly_mul_comm' A Aᴴ
  -- h : X^n * (A * Aᴴ).charpoly = X^m * (Aᴴ * A).charpoly
  exact h.symm

/-- Вспомогательное: X^k * p ≠ 0, когда p ≠ 0 над ℂ[X]. -/
private lemma X_pow_mul_ne_zero {k : ℕ} {p : ℂ[X]} (hp : p ≠ 0) : Polynomial.X ^ k * p ≠ 0 :=
  mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hp

/-- Вспомогательное: для μ ≠ 0 μ ∈ roots(X^k * p) ↔ μ ∈ roots(p).
    Множитель X^k добавляет лишь нули в качестве корней. -/
private lemma mem_roots_X_pow_mul_iff_of_ne_zero {k : ℕ} {p : ℂ[X]} {μ : ℂ}
    (hp : p ≠ 0) (hμ : μ ≠ 0) : μ ∈ (Polynomial.X ^ k * p).roots ↔ μ ∈ p.roots := by
  have hne : Polynomial.X ^ k * p ≠ 0 := X_pow_mul_ne_zero hp
  rw [Polynomial.roots_mul hne, Multiset.mem_add, Polynomial.roots_X_pow]
  constructor
  · intro h
    rcases h with h_left | h_right
    · rw [Multiset.mem_nsmul] at h_left
      simp only [Multiset.mem_singleton] at h_left
      exact absurd h_left.2 hμ
    · exact h_right
  · intro h
    right
    exact h

/-- Ненулевые собственные значения AᴴA и AAᴴ совпадают.

Это следствие связи характеристических многочленов:
X^m · charpoly(AᴴA) = X^n · charpoly(AAᴴ)

Для любого ненулевого μ быть собственным значением означает быть корнем charpoly.
Так как X^k добавляет лишь нули в качестве корней, ненулевые корни обеих частей совпадают. -/
theorem eigenvalues_shared_rectangular_aux (A : Matrix m n ℂ) (μ : ℝ) (hμ : μ ≠ 0) :
    (∃ i : n, (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i = μ) ↔
    (∃ j : m, (posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues j = μ) := by
  let hAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  let hAAH := (posSemidef_self_mul_conjTranspose A).isHermitian
  -- Равенство характеристических многочленов: X^n * (AAᴴ).charpoly = X^m * (AᴴA).charpoly
  have h_charpoly := charpoly_mul_comm' A Aᴴ
  -- Корни charpoly = собственные значения, отображённые в ℂ
  have h_roots_AHA := hAHA.roots_charpoly_eq_eigenvalues
  have h_roots_AAH := hAAH.roots_charpoly_eq_eigenvalues
  -- Преобразуем существование собственного значения в принадлежность корню charpoly
  have h_mem_iff_AHA : (∃ i : n, hAHA.eigenvalues i = μ) ↔ (↑μ : ℂ) ∈ (Aᴴ * A).charpoly.roots := by
    rw [h_roots_AHA, Multiset.mem_map]
    constructor
    · intro ⟨i, hi⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [Function.comp_apply]
      exact congrArg _ hi
    · intro ⟨i, _, hi⟩
      exact ⟨i, Complex.ofReal_injective hi⟩
  have h_mem_iff_AAH : (∃ j : m, hAAH.eigenvalues j = μ) ↔ (↑μ : ℂ) ∈ (A * Aᴴ).charpoly.roots := by
    rw [h_roots_AAH, Multiset.mem_map]
    constructor
    · intro ⟨j, hj⟩
      refine ⟨j, Finset.mem_univ j, ?_⟩
      simp only [Function.comp_apply]
      exact congrArg _ hj
    · intro ⟨j, _, hj⟩
      exact ⟨j, Complex.ofReal_injective hj⟩
  rw [h_mem_iff_AHA, h_mem_iff_AAH]
  -- Теперь из равенства многочленов выводим эквивалентность принадлежности ненулевому корню
  have hp_AHA : (Aᴴ * A).charpoly ≠ 0 := Matrix.charpoly_monic _ |>.ne_zero
  have hp_AAH : (A * Aᴴ).charpoly ≠ 0 := Matrix.charpoly_monic _ |>.ne_zero
  have hμ' : (↑μ : ℂ) ≠ 0 := by simp [hμ]
  -- μ ∈ (AᴴA).charpoly.roots ↔ μ ∈ (X^m * AᴴA.charpoly).roots  (μ ≠ 0, множитель X^m не влияет)
  --                          ↔ μ ∈ (X^n * AAᴴ.charpoly).roots  (by h_charpoly)
  --                          ↔ μ ∈ (AAᴴ).charpoly.roots        (так как μ ≠ 0)
  rw [← mem_roots_X_pow_mul_iff_of_ne_zero hp_AHA hμ',
      ← mem_roots_X_pow_mul_iff_of_ne_zero hp_AAH hμ',
      h_charpoly.symm]


/-! #### Нормы столбцов для прямоугольного A*V

Для прямоугольной матрицы m×n A с V = rightUnitary A (n×n) произведение A*V имеет размер m×n.
Ключевая лемма: квадрат нормы столбца j матрицы A*V равен j-му собственному значению AᴴA,
то есть (singularValues A k)², когда j соответствует индексу k.
-/

set_option linter.unusedSectionVars false in
/-- Ключевая вычислительная лемма: (A*V)ᴴ * (A*V) = diag(собственные значения AᴴA),
    где V — матрица собственных векторов AᴴA.
    
    Это прямоугольный аналог `conjTranspose_AV_mul_AV` из квадратного случая.
    Замечание: A*V имеет размер m×n, поэтому (A*V)ᴴ*(A*V) — n×n. -/
theorem conjTranspose_AV_mul_AV_rectangular (A : Matrix m n ℂ) :
    let V : Matrix n n ℂ := rightUnitary A
    let eig := (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues
    (A * V)ᴴ * (A * V) = diagonal (Complex.ofReal ∘ eig) := by
  intro V eig
  -- Доказательство повторяет структуру квадратного случая
  rw [conjTranspose_mul]
  -- Vᴴ * Aᴴ * (A * V) = Vᴴ * (Aᴴ * A) * V
  have h_assoc : Vᴴ * Aᴴ * (A * V) = Vᴴ * (Aᴴ * A) * V := by
    simp only [Matrix.mul_assoc]
  rw [h_assoc]
  -- Применяем спектральную теорему: Aᴴ * A = V * diag(eig) * Vᴴ
  have h_spectral : Aᴴ * A = V * diagonal (Complex.ofReal ∘ eig) * Vᴴ :=
    (posSemidef_conjTranspose_mul_self A).isHermitian.spectral_theorem
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp (rightUnitary A).2
  calc Vᴴ * (Aᴴ * A) * V
      = Vᴴ * (V * diagonal (Complex.ofReal ∘ eig) * Vᴴ) * V := by simp only [h_spectral]
    _ = Vᴴ * V * diagonal (Complex.ofReal ∘ eig) * Vᴴ * V := by simp only [Matrix.mul_assoc]
    _ = 1 * diagonal (Complex.ofReal ∘ eig) * Vᴴ * V := by rw [hVV]
    _ = diagonal (Complex.ofReal ∘ eig) * Vᴴ * V := by rw [one_mul]
    _ = diagonal (Complex.ofReal ∘ eig) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = diagonal (Complex.ofReal ∘ eig) * 1 := by rw [hVV]
    _ = diagonal (Complex.ofReal ∘ eig) := by rw [mul_one]

/-- Квадрат нормы столбца j матрицы A*V равен σⱼ² (собственному значению AᴴA).

Это прямоугольный аналог `AV_column_norm_sq` из квадратного случая. -/
lemma AV_column_norm_sq_rectangular (A : Matrix m n ℂ) (j : n) :
    let V : Matrix n n ℂ := rightUnitary A
    let AV := A * V
    ∑ i, star (AV i j) * AV i j =
      Complex.ofReal ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues j) := by
  intro V AV
  have h_diag := conjTranspose_AV_mul_AV_rectangular A
  simp only at h_diag
  -- (AVᴴ * AV)ⱼⱼ = ∑ᵢ star(AV i j) * (AV i j)
  have h_entry : (AVᴴ * AV) j j = ∑ i, star (AV i j) * AV i j := by
    show ∑ i, AVᴴ j i * AV i j = _
    simp only [conjTranspose_apply]
  rw [← h_entry, h_diag, diagonal_apply_eq, Function.comp_apply]

/-- Столбцы A*V ортогональны (прямоугольный случай).
    Для j ≠ j' скалярное произведение столбцов j и j' равно 0. -/
lemma AV_columns_orthogonal_rectangular (A : Matrix m n ℂ) (j j' : n) (hjj' : j ≠ j') :
    let V : Matrix n n ℂ := rightUnitary A
    let AV := A * V
    ∑ i, star (AV i j) * AV i j' = 0 := by
  intro V AV
  have h_diag := conjTranspose_AV_mul_AV_rectangular A
  simp only at h_diag
  have h_entry : (AVᴴ * AV) j j' = ∑ i, star (AV i j) * AV i j' := by
    show ∑ i, AVᴴ j i * AV i j' = _
    simp only [conjTranspose_apply]
  rw [← h_entry, h_diag, diagonal_apply, ite_eq_right hjj']

/-! #### Левые сингулярные векторы прямоугольных матриц

Для прямоугольной матрицы m×n A с сингулярным значением σⱼ ≠ 0 j-й левый сингулярный вектор:
  uⱼ = (1/σⱼ) · (столбец j матрицы A*V)

Это вектор размерности m (в отличие от квадратного случая, где получается n-мерный).
Векторы ортонормированы: ⟨uᵢ, uⱼ⟩ = δᵢⱼ для всех i, j с σᵢ, σⱼ ≠ 0.
-/

/-- Вспомогательное: преобразование собственного значения AᴴA в сингулярное значение.
    Для прямоугольных матриц используем `eigenvalues j` напрямую (с индексом по типу столбцов n),
    а не `eigenvalues₀`, чтобы избежать рассогласования биекций `equivFin` и `equivOfCardEq`.
    Лемма `eigenvalues_nonneg` применима к этому определению напрямую. -/
noncomputable def singularValueFromEigenvalue (A : Matrix m n ℂ) (j : n) : ℝ :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues j)

set_option linter.unusedSectionVars false in
/-- Связывает индексируемые через Fin `singularValues`
с индексируемым по n `singularValueFromEigenvalue`.

Так как и `singularValues`, и `singularValueFromEigenvalue` используют собственные значения Aᴴ*A,
а для индексации мы применяем `eigenvaluesBijection` (то же, что `equivOfCardEq.symm`),
равенство следует из определения `eigenvalues` в Mathlib. -/
lemma singularValues_eq_singularValueFromEigenvalue (A : Matrix m n ℂ) (j : n)
    (h_in_min : (eigenvaluesBijection n j).val < min (Fintype.card m) (Fintype.card n)) :
    singularValues A ⟨(eigenvaluesBijection n j).val, h_in_min⟩ = singularValueFromEigenvalue A j := by
  -- После изменения архитектуры: и singularValues, и singularValueFromEigenvalue используют Aᴴ*A
  -- Так как eigenvaluesBijection = equivFin, а eigenvalues использует биекцию equivOfCardEq.symm,
  -- нужно перейти через нашу лемму equivFin_eq_equivOfCardEq_symm
  simp only [singularValues, singularValueFromEigenvalue]
  congr 1


/-- j-й левый сингулярный вектор для прямоугольной A (когда σⱼ ≠ 0).
    Тип результата m → ℂ (вектор размерности m).
    
    Определение: uⱼ = (1/σⱼ) · (столбец j матрицы A*V) -/
noncomputable def leftSingularVectorNonzero_rectangular (A : Matrix m n ℂ) (j : n)
    (_ : singularValueFromEigenvalue A j ≠ 0) : m → ℂ :=
  let AV := A * (rightUnitary A : Matrix n n ℂ)
  fun i => (Complex.ofReal (singularValueFromEigenvalue A j))⁻¹ * AV i j

/-- Квадрат нормы левого сингулярного вектора равен 1 (прямоугольный случай).
    Используем: ‖uⱼ‖² = (1/σⱼ)² · ‖(A*V)[:,j]‖² = (1/σⱼ)² · σⱼ² = 1 -/
theorem leftSingularVectorNonzero_rectangular_inner_self (A : Matrix m n ℂ) (j : n)
    (hj : singularValueFromEigenvalue A j ≠ 0) :
    ∑ i, star (leftSingularVectorNonzero_rectangular A j hj i) *
             (leftSingularVectorNonzero_rectangular A j hj i) = 1 := by
  unfold leftSingularVectorNonzero_rectangular
  have h_norm := AV_column_norm_sq_rectangular A j
  simp only [star_mul', RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  -- Выносим (σ⁻¹)² из суммы
  have factor : ∀ i : m,
      ((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ))⁻¹ *
        (starRingEnd ℂ) ((A * (rightUnitary A : Matrix n n ℂ)) i j) *
        (((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ))⁻¹ *
         (A * (rightUnitary A : Matrix n n ℂ)) i j) =
      ((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ))⁻¹ *
       ((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ))⁻¹ *
        ((starRingEnd ℂ) ((A * (rightUnitary A : Matrix n n ℂ)) i j) *
         (A * (rightUnitary A : Matrix n n ℂ)) i j) := by
    intro i; ring
  conv_lhs => arg 2; ext i; rw [factor i]
  rw [← Finset.mul_sum]
  have h_star_eq : ∀ i : m, (starRingEnd ℂ) ((A * (rightUnitary A : Matrix n n ℂ)) i j) =
      star ((A * (rightUnitary A : Matrix n n ℂ)) i j) := fun _ => rfl
  simp_rw [h_star_eq]
  -- Сумма теперь ∑ᵢ star(AV i j) * (AV i j), а это равно собственному значению
  simp only at h_norm
  -- Нужно показать, что собственное значение равно σ²
  have h_eig_eq_sq : Complex.ofReal ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues j) =
      Complex.ofReal ((singularValueFromEigenvalue A j) ^ 2) := by
    unfold singularValueFromEigenvalue
    congr 1
    rw [Real.sq_sqrt]
    exact (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg j
  rw [h_norm, h_eig_eq_sq]
  -- Now: (σ⁻¹)² · σ² = 1
  have hj' : (Complex.ofReal (singularValueFromEigenvalue A j) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact hj
  have h_sq_eq : (Complex.ofReal ((singularValueFromEigenvalue A j) ^ 2) : ℂ) =
      ((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ)) *
       ((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ)) := by
    rw [sq, Complex.ofReal_mul]
  rw [h_sq_eq]
  field_simp

/-- Левые сингулярные векторы с разными индексами ортогональны (прямоугольный случай).
    Для j ≠ j' при σⱼ, σⱼ' ≠ 0 имеем ⟨uⱼ, uⱼ'⟩ = 0. -/
theorem leftSingularVectorNonzero_rectangular_orthogonal (A : Matrix m n ℂ) (j j' : n)
    (hj : singularValueFromEigenvalue A j ≠ 0) (hj' : singularValueFromEigenvalue A j' ≠ 0)
    (hjj' : j ≠ j') :
    ∑ i, star (leftSingularVectorNonzero_rectangular A j hj i) *
             (leftSingularVectorNonzero_rectangular A j' hj' i) = 0 := by
  unfold leftSingularVectorNonzero_rectangular
  have h_orth := AV_columns_orthogonal_rectangular A j j' hjj'
  simp only [star_mul', RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have factor : ∀ i : m,
      ((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ))⁻¹ *
        (starRingEnd ℂ) ((A * (rightUnitary A : Matrix n n ℂ)) i j) *
        (((Complex.ofReal (singularValueFromEigenvalue A j') : ℂ))⁻¹ *
         (A * (rightUnitary A : Matrix n n ℂ)) i j') =
      ((Complex.ofReal (singularValueFromEigenvalue A j) : ℂ))⁻¹ *
       ((Complex.ofReal (singularValueFromEigenvalue A j') : ℂ))⁻¹ *
        ((starRingEnd ℂ) ((A * (rightUnitary A : Matrix n n ℂ)) i j) *
         (A * (rightUnitary A : Matrix n n ℂ)) i j') := by
    intro i; ring
  conv_lhs => arg 2; ext i; rw [factor i]
  rw [← Finset.mul_sum]
  have h_star_eq : ∀ i : m, (starRingEnd ℂ) ((A * (rightUnitary A : Matrix n n ℂ)) i j) =
      star ((A * (rightUnitary A : Matrix n n ℂ)) i j) := fun _ => rfl
  simp_rw [h_star_eq, h_orth, mul_zero]


end Matrix.SVD.Rectangular
end Hagi.External.Flywheel
