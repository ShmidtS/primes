import Mathlib.Tactic

/-!
# DeadUnitPrune: мёртвая единица удаляется точно

`SupportSafety` показал, что ноль координаты **не** даёт права удалить измерение из
вектора, если дальше стоит нормировка. Здесь — противоположная, законная сторона:
единица скрытого слоя, у которой все входные веса и сдвиг равны нулю, имеет
**постоянную** пред-активацию `0`, поэтому её выход `φ 0` не зависит от входа. Такая
единица не несёт информации о входе, и её вклад в следующий слой — константа.

Отсюда две формы точного удаления, обе без приближения:

* `nextOut_dead_unit` — общая: вклад мёртвой единицы выносится отдельным слагаемым
  `wOut i₀ · φ 0` и **поглощается сдвигом** следующего слоя. Функция по входу не меняется.
* `nextOut_dead_unit_zero` — частная, когда `φ 0 = 0` (SwiGLU/ReLU-семейство): вклад
  равен нулю, и единица удаляется **бесплатно**, без правки сдвига.

Это ровно тот случай, который даёт grow_width в HAGI_v2: новые строки
W_gate/W_up и новые столбцы W_down обнуляются, сдвиг W_bi тоже нулевой, поэтому
новая скрытая единица MLP имеет нулевой вход и нулевой сдвиг. Для неё законно
`nextOut_dead_unit_zero`: она удаляется точно. Обратное неверно: новые координаты
**остатка** (`h`) живут через `W_loc` и попадают под RMSNorm, поэтому к ним применяется
запрет из `SupportSafety`, а не это разрешение.
-/

namespace Hagi.Architecture.DeadUnitPrune

section Network

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Пред-активация единицы: `Σ j, w j · x j + b`. -/
noncomputable def preAct (w : n → ℝ) (b : ℝ) (x : n → ℝ) : ℝ := (∑ j, w j * x j) + b

/-- Выход единицы с функцией активации `φ`. -/
noncomputable def unitOut (φ : ℝ → ℝ) (w : n → ℝ) (b : ℝ) (x : n → ℝ) : ℝ :=
  φ (preAct w b x)

/-- Выход следующего слоя: взвешенная сумма выходов единиц плюс сдвиг `c`. -/
noncomputable def nextOut (φ : ℝ → ℝ) (W : n → n → ℝ) (b : n → ℝ) (wOut : n → ℝ) (c : ℝ)
    (x : n → ℝ) : ℝ := (∑ i, wOut i * unitOut φ (W i) (b i) x) + c

omit [DecidableEq n] in
/-- **Мёртвая единица не читает вход.** При нулевых входных весах и нулевом сдвиге
пред-активация равна нулю при любом входе, поэтому выход единицы постоянен и равен
`φ 0`. -/
theorem dead_unit_output_const (φ : ℝ → ℝ) (x : n → ℝ) :
    unitOut φ (fun _ => 0) 0 x = φ 0 := by
  unfold unitOut preAct
  simp

/-- **Общая форма точного удаления:** вклад мёртвой единицы `i₀` в выход следующего
слоя равен `wOut i₀ · φ 0` и не зависит от входа; остальные единицы дают прежнюю
сумму. Слагаемое-константа поглощается сдвигом `c`, поэтому функция по входу не
меняется — единицу можно удалить без приближения. -/
theorem nextOut_dead_unit (φ : ℝ → ℝ) (W : n → n → ℝ) (b : n → ℝ) (wOut : n → ℝ)
    (c : ℝ) (x : n → ℝ) (i₀ : n) (hW : W i₀ = fun _ => 0) (hb : b i₀ = 0) :
    nextOut φ W b wOut c x
      = (∑ i ∈ (Finset.univ : Finset n).erase i₀, wOut i * unitOut φ (W i) (b i) x)
        + wOut i₀ * φ 0 + c := by
  unfold nextOut
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), hW, hb, dead_unit_output_const]

/-- **Бесплатное удаление при `φ 0 = 0`.** Для активаций с `φ 0 = 0` (SwiGLU, ReLU,
`tanh`, GELU в нуле) вклад мёртвой единицы равен нулю: она удаляется без правки сдвига
и без изменения функции. Именно этот случай реализует grow_width, обнуляя новые
строки W_gate/W_up, новые столбцы W_down и сдвиг W_bi. -/
theorem nextOut_dead_unit_zero (φ : ℝ → ℝ) (hφ : φ 0 = 0) (W : n → n → ℝ) (b : n → ℝ)
    (wOut : n → ℝ) (c : ℝ) (x : n → ℝ) (i₀ : n)
    (hW : W i₀ = fun _ => 0) (hb : b i₀ = 0) :
    nextOut φ W b wOut c x
      = (∑ i ∈ (Finset.univ : Finset n).erase i₀, wOut i * unitOut φ (W i) (b i) x) + c := by
  rw [nextOut_dead_unit φ W b wOut c x i₀ hW hb, hφ]
  ring

end Network

end Hagi.Architecture.DeadUnitPrune
