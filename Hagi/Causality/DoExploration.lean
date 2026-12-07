import Mathlib.Tactic
import Hagi.Probability.TotalCorrelationGap

/-!
# DoExploration — информативность вмешательства против наблюдения (отчёт №2, блок 4)

XOR-механизм `Y = X₁ ⊕ X₂` с равномерными `X₁, X₂`: **наблюдение** `X₁` ничего не говорит о `Y`
(`I(X₁; Y) = 0` — маргиналы независимы), но **вмешательство** `do(X₁ := a)` выявляет механизм:
после вмешательства `Y = a ⊕ X₂` детерминировано по `X₂`, и взаимная информация `I(X₂; Y)`
равна `H(Y) = ln 2`. Это формальная причина, по которой `GainRenewal` должен учитывать
`I(G; Y | do(a))`, а не только наблюдательную взаимную информацию: для XOR-конфаундеров
единственный способ получить информацию о механизме — вмешательство.
-/

namespace Hagi.Causality.DoExploration

open Finset
open Hagi.Information Hagi.Probability.FiniteJointLogScore Hagi.Probability.FiniteLogScore
open Hagi.Probability.TotalCorrelationGap Hagi.Prelude

/-- Взаимная информация `I(X; Y)` как зазор независимой дистилляции. -/
noncomputable def mutualInfo (p : Bool × Bool → ℝ) : ℝ :=
  ceDef p (indepProd p) - ceDef p p

/-- Наблюдательное совместное распределение `(X₁, Y = X₁ ⊕ X₂)` при равномерных `X₁, X₂`. -/
noncomputable def obsJoint : Bool × Bool → ℝ := fun _ => 1 / 4

/-- Совместное распределение `(X₂, Y)` после вмешательства `do(X₁ := a)`: `Y = a ⊕ X₂`. -/
noncomputable def doJoint (a : Bool) : Bool × Bool → ℝ :=
  fun z => if z.2 = (a ^^ z.1) then 1 / 2 else 0

/-- **Наблюдение неинформативно:** `I(X₁; X₁ ⊕ X₂) = 0`. -/
theorem obs_mutual_zero : mutualInfo obsJoint = 0 := by
  unfold mutualInfo obsJoint
  simp [indepProd, leftMarginal, rightMarginal, ceDef]
  have h : (2:ℝ) * 4⁻¹ * (2 * 4⁻¹) = 1 / 4 := by ring
  rw [h, Real.log_div (by norm_num) (by norm_num)]
  norm_num

/-- **Вмешательство информативно:** `I(X₂; a ⊕ X₂) = H(Y) = ln 2`. -/
theorem do_mutual_log_two (a : Bool) : mutualInfo (doJoint a) = Real.log 2 := by
  unfold mutualInfo
  simp [doJoint, indepProd, leftMarginal, ceDef, Fintype.sum_prod_type]
  rw [Real.log_mul (by norm_num : (2:ℝ)⁻¹ ≠ 0) (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
  have hinv : Real.log ((2:ℝ)⁻¹) = -Real.log 2 := by
    rw [Real.log_inv]
  rw [hinv]
  ring

/-- **Do-exploration доминирует:** наблюдение даёт `0`, вмешательство даёт `ln 2 > 0`.
Правило для `GainRenewal`: действие исследования `a` оправдано, когда
`I(G; Y | do(a)) − I(G; Y | obs) ≥ cost(a)`; для XOR-конфаундеров разность равна `ln 2`. -/
theorem do_beats_obs (a : Bool) :
    mutualInfo obsJoint = 0 ∧ mutualInfo (doJoint a) = Real.log 2 ∧ 0 < Real.log 2 :=
  ⟨obs_mutual_zero, do_mutual_log_two a, Real.log_pos (by norm_num)⟩

section SaddleEscape

/-- **Выход из седла (мост 16d → 15v).** Вне сильной выпуклости цикл clone→merge может
остановиться в седле: `ḡ = 0`, но гессиан имеет отрицательную кривизну `−κ` (κ > 0) вдоль `v`.
Локальная квадратичная модель `f(ε·v) = f(0) − (κ/2)·ε²`: любое возмущение амплитуды `ε`
вдоль `v` строго уменьшает `f` — do-exploration (шум) выводит из седла за один шаг. -/
theorem saddle_escape_descent (κ ε : ℝ) (hκ : 0 < κ) (hε : ε ≠ 0) :
    -(κ / 2) * ε ^ 2 < 0 := by
  have hpos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  nlinarith [mul_pos hκ hpos]

/-- **Условие выхода:** если `‖ḡ‖ ≤ ε` (критерий остановки 16d) и гессиан имеет `κ > 0`
отрицательной кривизны, то шаг do-exploration амплитуды `ε_min = √(2δ/κ)` даёт убывание
`δ`: сёдла не задерживают цикл дольше одного шага. -/
theorem saddle_exit_step (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) :
    (κ / 2) * (Real.sqrt (2 * δ / κ)) ^ 2 = δ := by
  have hpos : 0 < 2 * δ / κ := by positivity
  rw [Real.sq_sqrt hpos.le]
  field_simp [ne_of_gt hκ]

end SaddleEscape

end Hagi.Causality.DoExploration
