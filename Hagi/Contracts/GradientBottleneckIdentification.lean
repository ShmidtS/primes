import Hagi.Contracts.GradientBottleneck
import Hagi.External.Flywheel.SVDRectangularOrdering


/-!
# Мост спектральной идентификации прямоугольных матриц

`GradientBottleneck` вложил прямоугольные носители в квадратный SVD
Flywheel с помощью строчного селектора `selP inj` и доказал нижнюю оценку
Эккарта–Юнга для ВЛОЖЕННОГО спектра, отложив его отождествление со
спектром прямоугольных `Matrix.SVD.Rectangular.singularValues`;
этот файл доказывает отождествление.


Ключевое наблюдение (`selP_conjTranspose_mul_selP`): для инъективного
`inj` селектор `selP inj` имеет ортонормальные столбцы, поэтому
вложенная матрица `selP inj * A` имеет ТОТ ЖЕ грамовский оператор, что `A`:

  `(selP inj * A)ᴴ * (selP inj * A) = Aᴴ * A`

Оба спектра — квадратные корни из `eigenvalues₀` одного и того же
эрмитова грамовского оператора, следовательно:

* `embedded_eigenvalues₀_eq` — собственные значения вложенного грамова оператора
  поточечно равны прямоугольным собственным значениям грамова оператора;
* `embedded_singularValues_eq_rect` — вложенные квадратные
  `Matrix.SVD.singularValues₀` совпадают с
  `Matrix.SVD.Rectangular.singularValues` на диапазоне индексов `min`;
* `tail_sum_sq_truncatedSingularValues_tail_eq` — сумма хвоста
  по вложенному спектру равна сумме по ИСТИННОМУ
  прямоугольному хвосту `rectangularTail`;
* `eckart_young_lower_bound_rect_true_tail` — прямоугольная нижняя оценка
  Эккарта–Юнга, переформулированная относительно самого прямоугольного
  спектра (отождествление);
* `gradient_bottleneck_bound_rect_true_tail` — конкретизация
  потребителя для `logitGradRectM`.

Следствие для головы ранга — это теорема:

* `singularValues_pos_of_lt_rank_rect` — `k.val < A.rank` влечёт строгую
  положительность `k`-го прямоугольного сингулярного значения
  (антитонный спектр + `rank_eq_card_nonzero_singularValues_rect`).

Замечание о Mathlib: `Mathlib.Analysis.InnerProductSpace.SingularValues`
предлагает API `LinearMap.singularValues` с аналогичными фактами,
но мост матрица ↔ `LinearMap` в этом репозитории не закреплён;
этот файл остаётся на носителе матриц/`eigenvalues₀`.
-/

open Matrix Finset
open Hagi.External.Flywheel
open scoped ComplexOrder

open Hagi.External.Flywheel.Matrix.FrobeniusNorm in
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

namespace Hagi.Contracts.GradientBottleneckIdentification

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

open Hagi.Contracts.GradientBottleneck (selP)

/-! ### Ортонормальность строчного селектора и мост через грамов оператор -/

set_option linter.unusedSectionVars false in
/-- Строчный селектор `selP inj` имеет ортонормальные столбцы, когда
`inj` инъективно: `(selP inj)ᴴ * selP inj = 1`. Это наблюдение,
на котором держится весь мост прямоугольных спектров. -/
theorem selP_conjTranspose_mul_selP (inj : m → n) (hinj : Function.Injective inj) :
    (selP inj)ᴴ * selP inj = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selP, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : inj i = inj i'
  · have hii : i = i' := hinj h
    subst hii
    simp [mul_ite]
  · have hne : i ≠ i' := fun hc => h (by rw [hc])
    have hz : ∀ j ∈ (Finset.univ : Finset n),
        star ((if inj i = j then (1:ℂ) else 0)) * (if inj i' = j then 1 else 0) = 0 := by
      intro j _
      by_cases h1 : inj i = j
      · have h2 : ¬ inj i' = j := fun hc => h (h1.trans hc.symm)
        simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
    simp [hne]

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- Мост через грамов оператор: вложенная квадратная матрица `selP inj * A` имеет
тот же грамов оператор, что прямоугольная `A`:
`(selP inj * A)ᴴ * (selP inj * A) = Aᴴ * A`. -/
theorem embedded_gram_eq (inj : m → n) (hinj : Function.Injective inj)
    (A : Matrix m n ℂ) :
    (selP inj * A)ᴴ * (selP inj * A) = Aᴴ * A := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (selP inj)ᴴ (selP inj) A,
    selP_conjTranspose_mul_selP inj hinj, Matrix.one_mul]

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- Собственные значения вложенного грамова оператора: `eigenvalues₀`
вложенного грамова оператора `(selP inj * A)ᴴ * (selP inj * A)` поточечно
совпадают с `eigenvalues₀` оператора `Aᴴ * A` (оба индексируют одну и ту же
эрмитову матрицу по `embedded_gram_eq`; `Matrix.IsHermitian` — это `Prop`, поэтому
два терма доказательства определением равны после переписывания). -/
theorem embedded_eigenvalues₀_eq (inj : m → n) (hinj : Function.Injective inj)
    (A : Matrix m n ℂ) (j : Fin (Fintype.card n)) :
    (posSemidef_conjTranspose_mul_self (selP inj * A)).isHermitian.eigenvalues₀ j =
      (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ j := by
  have hgram : (selP inj * A)ᴴ * (selP inj * A) = Aᴴ * A :=
    embedded_gram_eq inj hinj A
  -- путь конгруэнтности: равные матрицы имеют равные характеристические многочлены, а
  -- `sort_roots_charpoly_eq_eigenvalues₀` определяет отсортированный
  -- список собственных значений по характеристическому многочлену (закреплённый Mathlib)
  have hcp : ((selP inj * A)ᴴ * (selP inj * A)).charpoly = (Aᴴ * A).charpoly :=
    congrArg Matrix.charpoly hgram
  have hlist : List.ofFn
        ((posSemidef_conjTranspose_mul_self (selP inj * A)).isHermitian.eigenvalues₀)
      = List.ofFn ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀) := by
    rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀ _,
        ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀ _, hcp]
  exact congrFun (List.ofFn_inj.mp hlist) j

/-! ### Спектральная идентификация -/

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- **Вложенный спектр = прямоугольный спектр**: на диапазоне индексов `min`
квадратные `Matrix.SVD.singularValues₀` вложенной матрицы
`selP inj * A` совпадают с прямоугольными
`Matrix.SVD.Rectangular.singularValues` матрицы `A`. Это то отождествление,
которое `GradientBottleneck` откладывает. -/
theorem embedded_singularValues_eq_rect (inj : m → n) (hinj : Function.Injective inj)
    (A : Matrix m n ℂ) (k : Fin (min (Fintype.card m) (Fintype.card n))) :
    Matrix.SVD.singularValues₀ (selP inj * A)
        (Fin.castLE (Nat.min_le_right _ _) k) =
      Matrix.SVD.Rectangular.singularValues A k := by
  unfold Matrix.SVD.singularValues₀ Matrix.SVD.Rectangular.singularValues
  rw [embedded_eigenvalues₀_eq inj hinj A
    (Fin.castLE (Nat.min_le_right _ _) k)]

/-! ### Следствие для головы ранга -/

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- **Положительность головы ранга**: если `k.val < A.rank`, `k`-е
прямоугольное сингулярное значение матрицы `A` строго положительно.
Повышает следствие о голове ранга из формы посылки до теоремы: голова ранга
за `k` влечёт ненулевую голову спектра за `k` (спектр антитонен,
поэтому ноль на индексе `k` обнулил бы весь хвост, ограничивая
`rank = #{nonzero singular values}` числом `k.val`). -/
theorem singularValues_pos_of_lt_rank_rect (A : Matrix m n ℂ)
    (k : Fin (min (Fintype.card m) (Fintype.card n))) (hk : k.val < A.rank) :
    0 < Matrix.SVD.Rectangular.singularValues A k := by
  by_contra hcon
  push Not at hcon
  have hσ := Matrix.SVD.Rectangular.singularValues_antitone A
  -- нуль в k обращает весь хвост в нуль (антитон + неотрицательность)
  have htail : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      k ≤ i → Matrix.SVD.Rectangular.singularValues A i = 0 := by
    intro i hi
    exact le_antisymm
      (le_trans (hσ hi) hcon)
      (Matrix.SVD.Rectangular.singularValues_nonneg A i)
  -- значит, ненулевые сингулярные значения лежат ниже k: card ≤ k.val, что противоречит рангу
  classical
  have hsub : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      Matrix.SVD.Rectangular.singularValues A i ≠ 0 → i.val < k.val := by
    intro i hi
    by_contra hge
    push Not at hge
    exact hi (htail i hge)
  have hcard : Fintype.card {i : Fin (min (Fintype.card m) (Fintype.card n)) //
      Matrix.SVD.Rectangular.singularValues A i ≠ 0} ≤ k.val := by
    classical
    have hf : Function.Injective
        (fun (i : {i : Fin (min (Fintype.card m) (Fintype.card n)) //
            Matrix.SVD.Rectangular.singularValues A i ≠ 0}) =>
          (⟨i.val.val, hsub i.val i.property⟩ : Fin k.val)) := by
      intro a b hab
      have h1 : a.val.val = b.val.val :=
        congrArg (fun x : Fin k.val => x.val) hab
      exact Subtype.ext (Fin.ext h1)
    have hle := Fintype.card_le_of_injective _ hf
    rwa [Fintype.card_fin] at hle
  have hrank := Matrix.SVD.Rectangular.rank_eq_card_nonzero_singularValues_rect A
  omega

/-! ### Идентификация хвоста -/

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- ИСТИННЫЙ прямоугольный хвост: сингулярные значения прямоугольной
`A` на индексах `≥ k`, ноль ниже (индексация `Fin (min #m #n)`). -/
noncomputable def rectangularTail (A : Matrix m n ℂ) (k : ℕ) :
    Fin (min (Fintype.card m) (Fintype.card n)) → ℝ :=
  fun i => if k ≤ i.val then Matrix.SVD.Rectangular.singularValues A i else 0

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- **Идентификация суммы хвоста**: сумма хвоста — квадраты
`truncatedSingularValues_tail` ВЛОЖЕННОЙ матрицы `selP inj *
A` — равна сумме квадратов ИСТИННОГО прямоугольного хвоста
`rectangularTail`. Индексы от `min #m #n` и выше ничего не дают
(собственные значения вложенного грамова оператора там исчезают по
`Matrix.SVD.Rectangular.eigenvalues₀_zero_beyond_min` и мосту через
грамов оператор), а остальные индексы несут прямоугольный спектр по
`embedded_singularValues_eq_rect`. -/
theorem tail_sum_sq_truncatedSingularValues_tail_eq (inj : m → n)
    (hinj : Function.Injective inj) (A : Matrix m n ℂ) (k : ℕ) :
    ∑ j : n, (Hagi.External.Flywheel.Matrix.SVD.truncatedSingularValues_tail
        (selP inj * A) k j)^2 =
      ∑ i, (rectangularTail A k i)^2 := by
  classical
  -- Шаг 1: перенумеровываем вложенную сумму с `n` на `Fin (card n)`
  set e : n ≃ Fin (Fintype.card n) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have hstep1 : ∑ j : n, (Hagi.External.Flywheel.Matrix.SVD.truncatedSingularValues_tail
      (selP inj * A) k j)^2
      = ∑ j : Fin (Fintype.card n),
          (if k ≤ j.val then Matrix.SVD.singularValues₀ (selP inj * A) j else 0)^2 :=
    Finset.sum_equiv e (fun _ => by simp [Finset.mem_univ]) (fun _ _ => rfl)
  rw [hstep1]
  -- Шаг 2: разбиваем в точке min
  have h_split : ∑ j : Fin (Fintype.card n),
      (if k ≤ j.val then Matrix.SVD.singularValues₀ (selP inj * A) j else 0)^2
      = (∑ j ∈ Finset.univ.filter
            (fun j : Fin (Fintype.card n) => j.val < min (Fintype.card m) (Fintype.card n)),
          (if k ≤ j.val then Matrix.SVD.singularValues₀ (selP inj * A) j else 0)^2)
        + (∑ j ∈ Finset.univ.filter
            (fun j : Fin (Fintype.card n) => j.val ≥ min (Fintype.card m) (Fintype.card n)),
          (if k ≤ j.val then Matrix.SVD.singularValues₀ (selP inj * A) j else 0)^2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin (Fintype.card n) => j.val < min (Fintype.card m) (Fintype.card n))]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, ge_iff_le,
      le_iff_lt_or_eq]
  rw [h_split]
  -- Шаг 4: часть ≥ min равна нулю
  have h_tail_zero : (∑ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card n) => j.val ≥ min (Fintype.card m) (Fintype.card n)),
    (if k ≤ j.val then Matrix.SVD.singularValues₀ (selP inj * A) j else 0)^2) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h0 : Matrix.SVD.singularValues₀ (selP inj * A) j = 0 := by
      unfold Matrix.SVD.singularValues₀
      have h := Matrix.SVD.Rectangular.eigenvalues₀_zero_beyond_min A j hj
      rw [← embedded_eigenvalues₀_eq inj hinj A j] at h
      rw [h, Real.sqrt_zero]
    rw [h0]
    simp
  rw [h_tail_zero, add_zero]
  -- Шаг 5: биекция между filter (< min) и Fin (min)
  symm
  have hidcast : ∀ k' : Fin (min (Fintype.card m) (Fintype.card n)),
      Matrix.SVD.singularValues₀ (selP inj * A)
          (Fin.castLE (Nat.min_le_right _ _) k') =
        Matrix.SVD.Rectangular.singularValues A k' :=
    fun k' => embedded_singularValues_eq_rect inj hinj A k'
  refine Finset.sum_bij'
    (fun k' _ => Fin.castLE (Nat.min_le_right _ _) k')
    (fun j hj => ⟨j.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj⟩) ?_ ?_ ?_ ?_ ?_
  · intro k' _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact k'.isLt
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_univ _
  · intro k' _
    ext; simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    ext; simp
  · intro k' _
    unfold rectangularTail
    simp only [hidcast k']
    congr 1

/-! ### Эккарт–Юнг с истинным прямоугольным хвостом -/

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- **Прямоугольная нижняя оценка Эккарта–Юнга, форма истинного хвоста**: любая
прямоугольная `B` с `B.rank ≤ k` оставляет ошибку Фробениуса не меньше
квадрата хвоста ПРЯМОУГОЛЬНОГО спектра самой `A` — оценка
`eckart_young_lower_bound_rect`, у которой хвост отождествлён через
`tail_sum_sq_truncatedSingularValues_tail_eq`. -/
theorem eckart_young_lower_bound_rect_true_tail (inj : m → n)
    (hinj : Function.Injective inj) (A B : Matrix m n ℂ) (k : ℕ)
    (hB : B.rank ≤ k) :
    ∑ i, (rectangularTail A k i)^2 ≤ ‖A - B‖^2 := by
  rw [← tail_sum_sq_truncatedSingularValues_tail_eq inj hinj A k]
  exact Hagi.Contracts.GradientBottleneck.eckart_young_lower_bound_rect inj hinj A B k hB

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- **Прямоугольное узкое место градиента, форма истинного хвоста**:
`gradient_bottleneck_bound_rect`, у которого хвост отождествлён с хвостом
ИСТИННОГО прямоугольного спектра матрицы градиента логитов (без вложения).
Посылка `hΔ` без изменений (вывод для головы ранга `D` остаётся
отложенным); меняется только спектральное
отождествление хвоста. -/
theorem gradient_bottleneck_bound_rect_true_tail (ctxInj : m → n)
    (hinj : Function.Injective ctxInj) (z N : m → n → ℝ) (k : ℕ)
    (Δ : Matrix m n ℂ) (hΔ : Δ.rank ≤ k) :
    ∑ i, (rectangularTail
            (Matrix.of fun c v =>
              (Hagi.Contracts.LogitGrad.logitGrad z N c v : ℂ)) k i)^2
      ≤ ‖(Matrix.of fun c v =>
            (Hagi.Contracts.LogitGrad.logitGrad z N c v : ℂ)) - Δ‖^2 :=
  eckart_young_lower_bound_rect_true_tail ctxInj hinj _ _ k hΔ

/-- **Разряжение посылки `hΔ`** для низкорангового шага: обновление вида
`Δ = U·Vᴴ` (Muon/PolarExpress: левый и правый факторы ранга `r`) имеет `rank Δ ≤ r`
независимо от `m, n`. В `gradient_bottleneck_bound_rect_true_tail` посылка `hΔ`
выполняется с `k = r` для любого low-rank оптимизатора. -/
theorem lowRank_step_rank {r : ℕ} {m n : Type*} [Fintype n]
    (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ) :
    (U * Vᴴ).rank ≤ r := by
  have h1 : U.rank ≤ r := le_trans U.rank_le_card_width (Fintype.card_fin r).le
  exact le_trans (Matrix.rank_mul_le_left U Vᴴ) h1

end Hagi.Contracts.GradientBottleneckIdentification
