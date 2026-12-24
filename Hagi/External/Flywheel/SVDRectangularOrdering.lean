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
import Hagi.External.Flywheel.SVDRectangular

/-!
# SVDRectangularOrdering

Упорядочение сингулярных значений прямоугольных матриц, инфраструктура прямоугольной
когерентности и связь Фробениус–сингулярные значения.
-/

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace Hagi.External.Flywheel

namespace Matrix.SVD.Rectangular

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! #### Упорядочение сингулярных значений

Сингулярные значения наследуют убывающий порядок из `IsHermitian.eigenvalues`.
Это важно для усечённого SVD и теоремы Эккарта–Юнга.

Замечание: `Matrix.IsHermitian.eigenvalues` по построению упорядочены по убыванию
(через `LinearMap.IsSymmetric.eigenvalues`, использующий отсортированный список).
Свойство антитонности следует из этого порядка.
-/

set_option linter.unusedSectionVars false in
/-- Сингулярные значения не возрастают (антитонны).
    Это следует из упорядочения собственных значений эрмитовых матриц.

    Собственные значения эрмитовой матрицы по построению упорядочены по убыванию
    (через `eigenvalues₀_antitone`), поэтому больший индекс даёт меньшее значение.
    Так как сингулярные значения — квадратные корни из собственных (неотрицательных),
    порядок сохраняется `Real.sqrt_le_sqrt`. -/
theorem singularValues_antitone (A : Matrix m n ℂ) :
    Antitone (singularValues A) := by
  intro k₁ k₂ hk
  unfold singularValues
  apply Real.sqrt_le_sqrt
  -- eigenvalues₀_antitone: k₁ ≤ k₂ → eigenvalues₀ k₂ ≤ eigenvalues₀ k₁
  -- castLE preserves ≤: k₁ ≤ k₂ → castLE k₁ ≤ castLE k₂
  have h_cast : Fin.castLE (Nat.min_le_right (Fintype.card m) (Fintype.card n)) k₁ ≤
                Fin.castLE (Nat.min_le_right (Fintype.card m) (Fintype.card n)) k₂ := by
    simp only [Fin.le_def, Fin.val_castLE]
    exact hk
  exact (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀_antitone h_cast

/-! ### Инфраструктура прямоугольной когерентности

Эти леммы связывают ранг с сингулярными значениями для прямоугольных матриц,
позволяя расширить фактор когерентности в CoherenceCharacterization.lean.

Для A : Matrix m n ℂ:
- rank(A) ≤ min(#m, #n)
- rank(A) = |{k : σₖ ≠ 0}|, где σₖ — сингулярные значения
-/

set_option linter.unusedSectionVars false in
/-- Ранг прямоугольной матрицы не превосходит минимума её размерностей.
    Следует из `rank_le_card_height` и `rank_le_card_width` в Mathlib. -/
theorem rank_le_min_card (A : Matrix m n ℂ) :
    A.rank ≤ min (Fintype.card m) (Fintype.card n) := by
  apply Nat.le_min.mpr
  constructor
  · exact rank_le_card_height A
  · exact rank_le_card_width A

set_option linter.unusedSectionVars false in
/-- Ненулевые сингулярные значения (для прямоугольных матриц) соответствуют ненулевым
    собственным значениям Aᴴ*A. Так как σₖ = √(λₖ), где λₖ ≥ 0, имеем σₖ ≠ 0 ↔ λₖ ≠ 0.

    Это прямоугольный аналог singularValues_ne_zero_iff_eigenvalues_ne_zero
    для квадратного случая из CoherenceCharacterization.lean. -/
theorem singularValues_ne_zero_iff_eigenvalues₀_ne_zero (A : Matrix m n ℂ)
    (k : Fin (min (Fintype.card m) (Fintype.card n))) :
    singularValues A k ≠ 0 ↔
    (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀
      (Fin.castLE (Nat.min_le_right _ _) k) ≠ 0 := by
  let hermAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  let j := Fin.castLE (Nat.min_le_right (Fintype.card m) (Fintype.card n)) k
  have h_eig_nonneg : 0 ≤ hermAHA.eigenvalues₀ j := by
    have h_psd := posSemidef_conjTranspose_mul_self A
    exact PosSemidef_eigenvalues₀_nonneg h_psd j
  constructor
  · intro h_sv_ne h_eig_eq
    -- If σₖ ≠ 0, then √(λₖ) ≠ 0, so λₖ ≠ 0
    unfold singularValues at h_sv_ne
    simp only [h_eig_eq, Real.sqrt_zero, ne_eq, not_true] at h_sv_ne
  · intro h_eig_ne
    -- If λₖ ≠ 0 and λₖ ≥ 0, then λₖ > 0, so √λₖ > 0 ≠ 0
    unfold singularValues
    have h_pos : 0 < hermAHA.eigenvalues₀ j := lt_of_le_of_ne h_eig_nonneg (ne_comm.mpr h_eig_ne)
    exact ne_of_gt (Real.sqrt_pos.mpr h_pos)

/-- Ранг прямоугольной матрицы равен числу ненулевых сингулярных значений.

    Для A : Matrix m n ℂ:
      rank(A) = rank(Aᴴ*A) = |{k : eigenvalues₀ k ≠ 0}| = |{k : singularValues A k ≠ 0}|

    Ключевое наблюдение: сингулярные значения индексируются Fin (min #m #n) и
    rank(A) ≤ min(#m, #n), поэтому все ненулевые значения помещаются в этот диапазон. -/
theorem rank_eq_card_nonzero_singularValues_rect (A : Matrix m n ℂ) :
    A.rank = Fintype.card {k : Fin (min (Fintype.card m) (Fintype.card n)) // singularValues A k ≠ 0} := by
  let hermAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  let h_psd := posSemidef_conjTranspose_mul_self A

  -- шаг 1: rank(A) = rank(Aᴴ*A)
  have h_rank_eq : A.rank = (Aᴴ * A).rank := (rank_conjTranspose_mul_self A).symm

  -- шаг 2: rank(Aᴴ*A) = |{j : n // eigenvalues j ≠ 0}| по эрмитовой характеристике
  have h_herm_rank : (Aᴴ * A).rank = Fintype.card {j : n // hermAHA.eigenvalues j ≠ 0} :=
    hermAHA.rank_eq_card_non_zero_eigs

  -- шаг 3: переходим к eigenvalues₀ (индексируются Fin (card n))
  have h_card_eig₀_eq_eig : Fintype.card {i : Fin (Fintype.card n) // hermAHA.eigenvalues₀ i ≠ 0} =
                            Fintype.card {j : n // hermAHA.eigenvalues j ≠ 0} :=
    card_nonzero_eigenvalues₀_eq_card_nonzero_eigenvalues hermAHA

  -- шаг 4: показываем, что ненулевые eigenvalues₀ встречаются только для индексов < min(#m, #n)
  -- так как rank(A) ≤ min(#m, #n), а eigenvalues₀ антитонно с неотрицательными значениями,
  -- индексы ≥ min(#m, #n) имеют собственное значение 0

  -- строим биекцию между {k : Fin (min ..) | σₖ ≠ 0} и {i : Fin (card n) | λᵢ ≠ 0}
  -- ключ в том, что при i.val ≥ min(#m, #n) имеем λᵢ = 0

  -- вспомогательное: eigenvalues₀ с индексом ≥ rank равны 0
  have h_rank_le : A.rank ≤ min (Fintype.card m) (Fintype.card n) := rank_le_min_card A

  -- ненулевые eigenvalues₀ — в точности те, что с индексами < rank(A) ≤ min(#m, #n)
  -- из-за антитонности и того, что rank = число ненулевых собственных значений

  -- строим биекцию через ограничение
  have h_card_eq : Fintype.card {k : Fin (min (Fintype.card m) (Fintype.card n)) // singularValues A k ≠ 0} =
                   Fintype.card {i : Fin (Fintype.card n) // hermAHA.eigenvalues₀ i ≠ 0} := by
    -- вперёд: k ↦ castLE k (так как singularValues использует eigenvalues₀ ∘ castLE)
    -- назад: i ↦ ⟨i.val, ...⟩ при i.val < min ...
    apply Fintype.card_eq.mpr
    let cast_to_n := fun (k : Fin (min (Fintype.card m) (Fintype.card n))) =>
                       Fin.castLE (Nat.min_le_right _ _) k
    refine ⟨{
      toFun := fun ⟨k, hk⟩ => ⟨cast_to_n k, (singularValues_ne_zero_iff_eigenvalues₀_ne_zero A k).mp hk⟩
      invFun := fun ⟨i, hi⟩ => by
        -- нужно показать i.val < min(#m, #n), когда eigenvalues₀ i ≠ 0
        -- это следует из: при индексах ≥ rank(A) eigenvalues₀ = 0 (по антитонности)
        -- and rank(A) ≤ min(#m, #n)
        by_cases h_lt : i.val < min (Fintype.card m) (Fintype.card n)
        · refine ⟨⟨i.val, h_lt⟩, ?_⟩
          have h_eq : Fin.castLE (Nat.min_le_right _ _) (⟨i.val, h_lt⟩ :
              Fin (min (Fintype.card m) (Fintype.card n))) = i := by ext; simp
          rw [singularValues_ne_zero_iff_eigenvalues₀_ne_zero]
          simp only [h_eq]
          exact hi
        · -- противоречие: если i.val ≥ min(#m, #n), то eigenvalues₀ i = 0
          exfalso
          push Not at h_lt
          -- так как card_nonzero_eigenvalues₀ ≤ rank(A) ≤ min(#m, #n) ≤ i.val,
          -- а eigenvalues₀ антитонно и ненулевые элементы только при индексах < card_nonzero,
          -- должно быть eigenvalues₀ i = 0
          -- Use antitone_nonneg_zeros_after_rank
          have h_card_le : Fintype.card {j : Fin (Fintype.card n) // hermAHA.eigenvalues₀ j ≠ 0} ≤
                           min (Fintype.card m) (Fintype.card n) := by
            calc Fintype.card {j : Fin (Fintype.card n) // hermAHA.eigenvalues₀ j ≠ 0}
              = Fintype.card {j : n // hermAHA.eigenvalues j ≠ 0} := h_card_eig₀_eq_eig
              _ = (Aᴴ * A).rank := h_herm_rank.symm
              _ = A.rank := h_rank_eq.symm
              _ ≤ min (Fintype.card m) (Fintype.card n) := h_rank_le
          have h_zero := antitone_nonneg_zeros_after_rank hermAHA.eigenvalues₀
            hermAHA.eigenvalues₀_antitone
            (fun j => PosSemidef_eigenvalues₀_nonneg h_psd j)
            h_card_le i h_lt
          exact hi h_zero
      left_inv := fun ⟨k, hk⟩ => by
        simp only [cast_to_n]
        -- invFun на cast_to_n k = ⟨k.val, ...⟩ должен вернуть k
        -- так как k : Fin (min #m #n), имеем k.val < min(#m, #n)
        have h_k_lt : k.val < min (Fintype.card m) (Fintype.card n) := k.isLt
        simp only [Fin.val_castLE, h_k_lt, ↓reduceDIte]
      right_inv := fun ⟨i, hi⟩ => by
        simp only [cast_to_n]
        -- нужно: обратное отображение возвращает i
        -- обратное выбирает ⟨i.val, h_lt⟩ и castLE возвращает i
        -- для этого нужно показать i.val < min(#m, #n)
        have h_lt : i.val < min (Fintype.card m) (Fintype.card n) := by
          by_contra h_not_lt
          push Not at h_not_lt
          have h_card_le : Fintype.card {j : Fin (Fintype.card n) // hermAHA.eigenvalues₀ j ≠ 0} ≤
                           min (Fintype.card m) (Fintype.card n) := by
            calc Fintype.card {j : Fin (Fintype.card n) // hermAHA.eigenvalues₀ j ≠ 0}
              = Fintype.card {j : n // hermAHA.eigenvalues j ≠ 0} := h_card_eig₀_eq_eig
              _ = (Aᴴ * A).rank := h_herm_rank.symm
              _ = A.rank := h_rank_eq.symm
              _ ≤ min (Fintype.card m) (Fintype.card n) := h_rank_le
          have h_zero := antitone_nonneg_zeros_after_rank hermAHA.eigenvalues₀
            hermAHA.eigenvalues₀_antitone
            (fun j => PosSemidef_eigenvalues₀_nonneg h_psd j)
            h_card_le i h_not_lt
          exact hi h_zero
        simp only [h_lt, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff, Fin.val_castLE]
    }⟩

  rw [h_rank_eq, h_herm_rank, ← h_card_eig₀_eq_eig, h_card_eq]

/-! ### Связь Фробениус–сингулярные значения для прямоугольных матриц

Этот раздел устанавливает, что для прямоугольных матриц A : Matrix m n ℂ
квадрат нормы Фробениуса равен сумме квадратов сингулярных значений:
  ‖A‖_F² = ∑ k, (singularValues A k)²

**Ключевое наблюдение:**
- trace(Aᴴ*A) = ∑ j:n, eigenvalues j (для эрмитовой n×n матрицы Aᴴ*A)
- singularValues A k = √(eigenvalues₀ (Fin.castLE k)) для k < min(#m, #n)
- собственные значения при индексах ≥ min(#m, #n) равны нулю (из ограничения на ранг)

Поэтому сумма по сингулярным значениям (индексируемым Fin (min #m #n)) охватывает
все ненулевые собственные значения и равна следу.
-/

omit [DecidableEq m] in
/-- Квадраты сингулярных значений равны соответствующим eigenvalues₀ для прямоугольных матриц.
    Это прямоугольный аналог `singularValues_sq`. -/
theorem singularValues_sq_rect (A : Matrix m n ℂ) (k : Fin (min (Fintype.card m) (Fintype.card n))) :
    (singularValues A k) ^ 2 =
    (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀
      (Fin.castLE (Nat.min_le_right _ _) k) := by
  unfold singularValues
  have h_nonneg := PosSemidef_eigenvalues₀_nonneg (posSemidef_conjTranspose_mul_self A)
    (Fin.castLE (Nat.min_le_right (Fintype.card m) (Fintype.card n)) k)
  rw [Real.sq_sqrt h_nonneg]

set_option linter.unusedSectionVars false in
/-- Собственные значения с индексами больше min(#m, #n) равны нулю.
    Следует из rank(A) ≤ min(#m, #n) и структуры собственных значений. -/
theorem eigenvalues₀_zero_beyond_min (A : Matrix m n ℂ) (j : Fin (Fintype.card n))
    (hj : j.val ≥ min (Fintype.card m) (Fintype.card n)) :
    (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ j = 0 := by
  let hermAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  let h_psd := posSemidef_conjTranspose_mul_self A
  -- rank(A) ≤ min(#m, #n) ≤ j.val
  have h_rank_le : A.rank ≤ min (Fintype.card m) (Fintype.card n) := rank_le_min_card A
  have h_card_nonzero : Fintype.card {i : Fin (Fintype.card n) // hermAHA.eigenvalues₀ i ≠ 0} ≤
                        min (Fintype.card m) (Fintype.card n) := by
    have h_eq := card_nonzero_eigenvalues₀_eq_card_nonzero_eigenvalues hermAHA
    have h_herm_rank := hermAHA.rank_eq_card_non_zero_eigs
    have h_rank_eq : A.rank = (Aᴴ * A).rank := (rank_conjTranspose_mul_self A).symm
    calc Fintype.card {i : Fin (Fintype.card n) // hermAHA.eigenvalues₀ i ≠ 0}
        = Fintype.card {i : n // hermAHA.eigenvalues i ≠ 0} := h_eq
      _ = (Aᴴ * A).rank := h_herm_rank.symm
      _ = A.rank := h_rank_eq.symm
      _ ≤ min (Fintype.card m) (Fintype.card n) := h_rank_le
  exact antitone_nonneg_zeros_after_rank hermAHA.eigenvalues₀
    hermAHA.eigenvalues₀_antitone
    (fun i => PosSemidef_eigenvalues₀_nonneg h_psd i)
    h_card_nonzero j hj

/-- **Сумма квадратов сингулярных значений равна следу** для прямоугольных матриц.
    Для A : Matrix m n ℂ: ∑ k, (singularValues A k)² = Re(trace(Aᴴ * A)).

    Это прямоугольный аналог `sum_sq_singularValues_eq_trace`. -/
theorem sum_sq_singularValues_rect_eq_trace (A : Matrix m n ℂ) :
    ∑ k, (singularValues A k) ^ 2 = Complex.re (Matrix.trace (Aᴴ * A)) := by
  let hermAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  -- trace(Aᴴ*A) = ∑ j:n, eigenvalues j (как комплексные числа)
  have h_trace := hermAHA.trace_eq_sum_eigenvalues
  rw [h_trace, Complex.re_sum]
  -- eigenvalues j = eigenvalues₀ (bijection j)
  -- замечание: eigenvalues вещественны, приводятся к ℂ, затем .re восстанавливает исходное ℝ
  have h_eig_eq : ∀ j : n, hermAHA.eigenvalues j =
      hermAHA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) := fun _ => rfl
  -- преобразуем правую часть: .re от (ℝ : ℂ) обратно в ℝ, затем eigenvalues в eigenvalues₀
  trans (∑ i : n, hermAHA.eigenvalues i)
  swap
  · apply Finset.sum_congr rfl
    intro j _
    exact (Complex.ofReal_re _).symm
  -- эквивалентность сумм через биекцию n ≃ Fin (card n)
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have h_sum_bij : ∑ j : n, hermAHA.eigenvalues j = ∑ i : Fin (Fintype.card n), hermAHA.eigenvalues₀ i := by
    simp_rw [h_eig_eq]
    exact Finset.sum_equiv e (fun _ => by simp [Finset.mem_univ]) (fun _ _ => rfl)
  rw [h_sum_bij]
  -- теперь сумма по Fin (card n), но вклад дают только индексы < min(#m, #n) (остальные 0)
  -- используем: квадраты сингулярных значений = eigenvalues₀ ∘ castLE
  conv_lhs =>
    arg 2; ext k
    rw [singularValues_sq_rect]
  -- разбиваем Fin (card n) на {i | i.val < min} и {i | i.val ≥ min}
  have h_sum_split : ∑ i : Fin (Fintype.card n), hermAHA.eigenvalues₀ i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) => i.val < min (Fintype.card m) (Fintype.card n)),
        hermAHA.eigenvalues₀ i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) => i.val ≥ min (Fintype.card m) (Fintype.card n)),
        hermAHA.eigenvalues₀ i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun i => i.val < min (Fintype.card m) (Fintype.card n))]
    congr 1
    -- показываем filter (not(< min)) = filter (≥ min)
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, ge_iff_le, le_iff_lt_or_eq]
  rw [h_sum_split]
  -- вторая сумма равна 0 (собственные значения после min равны 0)
  have h_tail_zero : ∑ i ∈ Finset.univ.filter
      (fun i : Fin (Fintype.card n) => i.val ≥ min (Fintype.card m) (Fintype.card n)),
        hermAHA.eigenvalues₀ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact eigenvalues₀_zero_beyond_min A i hi
  rw [h_tail_zero, add_zero]
  -- теперь показываем: ∑ k : Fin (min ..), eigenvalues₀ (castLE k) =
  --           ∑ i ∈ filter (< min), eigenvalues₀ i
  symm
  -- левая часть суммирует по i : Fin (card n) с i.val < min, правая — по k : Fin (min ...)
  -- устанавливаем биекцию: i ↦ ⟨i.val, hi⟩ и k ↦ ⟨k.val, k.isLt_min_right⟩
  refine Finset.sum_bij'
    (fun i hi => ⟨i.val, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi⟩)
    (fun k _ => ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right _ _)⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_univ]
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact k.isLt
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    ext; rfl
  · intro k _
    ext; rfl
  · intro i _
    congr 1

end Matrix.SVD.Rectangular
end Hagi.External.Flywheel
