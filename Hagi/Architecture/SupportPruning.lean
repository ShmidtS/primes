/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
/-!
# SupportPruning: точный нуль против порогового обнуления линейного слоя

Числовой аудит чекпоинта показывает, что большая часть весов ствола равна нулю
**точно**, а ещё часть — ненулевые, но малые по модулю. Эти два класса весов
ведут себя по-разному при обнулении, и модуль фиксирует границу формально.

Определения:

* `linForm` — линейная форма слоя: `x ↦ Σ i, w i · x i`.
* `thresholdWeights` — пороговое обнуление: координата с `|w i| ≤ ε`
  заменяется нулём, остальные не трогаются.

Результаты:

* `linear_map_ne_of_weight_ne` — если два вектора весов различаются хотя бы в
  одной координате, их линейные формы различаются на некотором входе
  (свидетель — `Pi.single j 1`). Это значит: **линейный слой не имеет
  «функционально невидимых» ненулевых весов**.
* `linForm_injective` — следствие: отображение «веса ↦ линейная форма»
  инъективно; функциональная эквивалентность двух линейных слоёв означает
  покоординатное равенство весов.
* `linForm_eq_sum_support` — **линейная форма равна сумме только по точному
  носителю** `Finset.univ.filter (fun i => w i ≠ 0)`: веса, равные нулю точно,
  не входят в сумму вовсе, поэтому их обнуление не меняет операцию.
* `zero_row_output` — строка из нулевых весов даёт нулевой выход при любом входе.
* `zero_column_invisible` — нулевой вес не влияет на выход: изменение
  соответствующей входной координаты не меняет результат.
* `thresholdWeights_eq_self_iff_no_small` — **точная граница порогового
  обнуления**: `thresholdWeights ε w = w` тогда и только тогда, когда каждый
  ненулевой вес строго выше порога. Импликация «нет малых ненулевых весов →
  тождество» получается как `.mpr`.
* `threshold_not_function_preserving` — **пороговое обнуление не сохраняет
  операцию**, как только существует ненулевой вес с `|w j| ≤ ε`: находится
  вход, на котором исходная и порогово-обнулённая формы различаются.

Итог: веса, равные нулю **точно**, в сумму не входят (`linForm_eq_sum_support`),
а пороговое обнуление меняет операцию всякий раз, когда среди обнуляемых весов
есть хотя бы один ненулевой, и является тождеством ровно тогда, когда таких
весов нет (`thresholdWeights_eq_self_iff_no_small`).
-/

namespace Hagi.Architecture.SupportPruning

open scoped BigOperators

/-- Линейная форма слоя с весами `w`: `x ↦ Σ i, w i · x i`. -/
noncomputable def linForm {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, w i * x i

/-- Пороговое обнуление весов: координата с модулем не больше `ε` заменяется
нулём, остальные координаты не меняются. -/
noncomputable def thresholdWeights {ι : Type} (ε : ℝ) (w : ι → ℝ) : ι → ℝ :=
  fun i => if |w i| ≤ ε then 0 else w i

/-- Линейная форма на входе `Pi.single j c` (единица в координате `j`, нули
в остальных) равна `w j · c`. Базовый приём: ненулевой вес «видно» на
специально подобранном входе. -/
theorem linForm_single {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (j : ι) (c : ℝ) :
    linForm w (Pi.single j c) = w j * c := by
  unfold linForm
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **Различие весов видно на входе.** Если векторы весов `w` и `w'` различаются
в координате `j`, то существует вход `x`, на котором их линейные формы
различаются. Свидетель — вход с единицей в координате `j` и нулями в остальных.
Ненулевой вес линейного слоя не может быть функционально невидимым. -/
theorem linear_map_ne_of_weight_ne {ι : Type} [Fintype ι]
    (w w' : ι → ℝ) (j : ι) (hj : w j ≠ w' j) :
    ∃ x : ι → ℝ, linForm w x ≠ linForm w' x := by
  classical
  refine ⟨Pi.single j 1, ?_⟩
  rw [linForm_single, linForm_single, mul_one, mul_one]
  exact hj

/-- **Функциональная эквивалентность линейных слоёв означает равенство весов.**
Отображение «веса ↦ линейная форма» инъективно. -/
theorem linForm_injective {ι : Type} [Fintype ι] :
    Function.Injective (linForm (ι := ι)) := by
  classical
  intro w w' h
  funext j
  by_contra hj
  obtain ⟨x, hx⟩ := linear_map_ne_of_weight_ne w w' j hj
  exact hx (congrFun h x)

/-- **Линейная форма равна сумме только по точному носителю.** Веса, равные
нулю точно, не входят в сумму: `linForm w x` совпадает с суммой по
`Finset.univ.filter (fun i => w i ≠ 0)`. Поэтому обнуление координат, уже
равных нулю, сумму не меняет — это и есть содержание структурного прореживания
по точным нулям. -/
theorem linForm_eq_sum_support {ι : Type} [Fintype ι]
    (w : ι → ℝ) (x : ι → ℝ) :
    linForm w x = ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i * x i := by
  unfold linForm
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
  have hwi : w i = 0 := by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  rw [hwi, zero_mul]

/-- **Нулевая строка даёт нулевой выход.** Если все веса строки нулевые, её
линейный выход равен нулю при любом входе. -/
theorem zero_row_output {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, w i = 0) (x : ι → ℝ) :
    linForm w x = 0 := by
  unfold linForm
  exact Finset.sum_eq_zero (fun i _ => by rw [hw i, zero_mul])

/-- **Нулевой вес невидим.** Если вес при координате `j` нулевой, то изменение
входной координаты `j` на любое значение `t` не меняет выход линейной формы:
нулевой столбец не влияет на операцию. -/
theorem zero_column_invisible {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (j : ι) (hj : w j = 0) (x : ι → ℝ) (t : ℝ) :
    linForm w (Function.update x j t) = linForm w x := by
  unfold linForm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [Function.update_of_ne h]

/-- **Пороговое обнуление безопасно ровно тогда, когда нет малых ненулевых
весов.** Точная эквивалентность: `thresholdWeights ε w = w` ⇔ каждый ненулевой
вес строго выше порога `ε`. Вместе с `threshold_not_function_preserving` это
даёт точную границу: пороговое обнуление сохраняет операцию ⇔ обнулять нечего.
Импликация «нет малых ненулевых весов → тождество» — это `.mpr`. -/
theorem thresholdWeights_eq_self_iff_no_small {ι : Type}
    (ε : ℝ) (w : ι → ℝ) :
    thresholdWeights ε w = w ↔ ∀ i, w i ≠ 0 → ε < |w i| := by
  constructor
  · intro h i hw
    by_contra hle
    have h0 : thresholdWeights ε w i = 0 := by
      simp [thresholdWeights, hle]
    have hwi : w i = 0 := by
      have hi := congrFun h i
      rw [h0] at hi
      exact hi.symm
    exact hw hwi
  · intro h
    funext i
    by_cases hw : w i = 0
    · simp [thresholdWeights, hw]
    · have hε : ¬ |w i| ≤ ε := not_le.mpr (h i hw)
      simp [thresholdWeights, hε]

/-- **Пороговое обнуление не сохраняет операцию.** Если существует ненулевой вес
`w j` с модулем не больше порога `ε`, то порогово-обнулённый слой отличается от
исходного на некотором входе. Свидетель — вход с единицей в координате `j`. -/
theorem threshold_not_function_preserving {ι : Type} [Fintype ι]
    (ε : ℝ) (w : ι → ℝ) (j : ι) (hj : w j ≠ 0) (hsmall : |w j| ≤ ε) :
    ∃ x : ι → ℝ, linForm w x ≠ linForm (thresholdWeights ε w) x := by
  classical
  refine ⟨Pi.single j 1, ?_⟩
  rw [linForm_single, linForm_single, mul_one, mul_one]
  have h0 : thresholdWeights ε w j = 0 := by
    simp [thresholdWeights, hsmall]
  rw [h0]
  exact hj

end Hagi.Architecture.SupportPruning
