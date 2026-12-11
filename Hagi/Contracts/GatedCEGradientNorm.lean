/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Contracts.GatedCETrajectory

set_option relaxedAutoImplicit false

/-!
# Идентификация нормы градиента для гейтированной траектории

Этот файл отождествляет абстрактный градиент гейтированной
перекрёстной энтропии с одной целью с транспонированной невязкой из
`GatedCEDescent` и переформулирует бюджет траектории, зависящий только от
признаков, из `GatedCEUniformAlignmentBudget` в форме нормы градиента.

Основные результаты:

* `gatedGrad` — это вектор градиента: `-gatedDirection`, то есть
  транспонированная невязка `gatedResidualTranspose` на евклидовом
  носителе параметров (`gatedGrad_ofLp`).
* `fderiv_gatedCE_apply` и `fderiv_gatedCE_apply_inner` выражают
  производную Фреше как действие соответственно вещественное скалярное
  произведение с `gatedGrad`.
* `norm_gatedGrad_sq`: `‖gatedGrad‖² = gatedAlignment` — согласованность
  из теории безопасного гейтированного шага ЕСТЬ квадрат нормы градиента,
  дефиниционально (без предположений, кроме `Fintype`).
* `gated_grad_sum_fourth_le_uniform`: любая конечная сумма ЧЕТВЁРТЫХ
  степеней норм градиента вдоль канонической исполняемой гейтированной
  траектории не превосходит `4 * gatedCurvatureUniformBound X * L₀`.

Замечание о честности: исполняемый безопасный шаг `η = A / (2C)` имеет точное
падение `A² / (4C)`, поэтому бюджет контролирует `∑ ‖∇L‖⁴`, а не `∑ ‖∇L‖²`;
для формы с квадратом нормы дополнительно потребовалась бы оценка, зависящая
только от признаков: `gatedCurvature ≤ κ(X) * gatedAlignment`, которая здесь
не доказана. Нигде не появляется эмпирическая (`h_emp`) посылка; единственные
гипотезы — это `[Fintype V]`, `[Nonempty V]` / `[DecidableEq V]` там, где
указано, фиксированная цель one-hot `t` и неограниченные вещественные числа.
-/

open Hagi.State Hagi.Model
open scoped InnerProductSpace
open Hagi.Model.GatedCEGradient Hagi.Model.GatedCEDescent
open Hagi.Model.GatedCEUniformCurvature
open Hagi.Contracts.CEStep Hagi.Contracts.GatedCEStep
open Hagi.Contracts.GatedCETrajectory Hagi.Contracts.GatedCEAlignmentBudget
open Hagi.Contracts.GatedCEUniformAlignmentBudget

namespace Hagi.Contracts.GatedCEGradientNorm

variable {V : Type} [Fintype V]
variable {d : ℕ}

/-- Вектор градиента гейтированной CE с одной целью: транспонированная невязка
на евклидовом носителе параметров. -/
noncomputable def gatedGrad (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) : EuclideanSpace ℝ (Fin d) :=
  -gatedDirection X θ t

theorem gatedGrad_ofLp (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) (j : Fin d) :
    (gatedGrad X θ t).ofLp j = gatedResidualTranspose X θ t j := by
  show -(gatedDirection X θ t).ofLp j = gatedResidualTranspose X θ t j
  rw [gatedDirection_ofLp]
  ring

theorem fderiv_gatedCE_apply [Nonempty V] [DecidableEq V]
    (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d)) (t : V) :
    fderiv ℝ (fun w => Hagi.ceOneHot t (gatedForward X w)) θ D =
      ∑ j, (gatedGrad X θ t).ofLp j * D.ofLp j := by
  have hopen :
    fderiv ℝ (fun w => Hagi.ceOneHot t (gatedForward X w)) θ D =
      ∑ v, (Hagi.Prelude.softDef (gatedForward X θ) v -
        if v = t then 1 else 0) * gatedAction X θ D v :=
      GatedCEGradient.fderiv_ceOneHot_gatedForward X θ D t
  rw [hopen]
  simp only [gatedAction, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _hj => ?_
  have hRT : gatedResidualTranspose X θ t j =
      ∑ v, (Hagi.Prelude.softDef (gatedForward X θ) v -
        if v = t then 1 else 0) *
        (X v j * (1 / (Real.cosh (θ.ofLp j)) ^ 2)) := by
    simp only [gatedResidualTranspose]
    apply Finset.sum_congr rfl
    intro x _hx
    have hdec : (‹DecidableEq V› x t) =
        Classical.propDecidable (x = t) := Subsingleton.elim _ _
    rw [hdec]
  have hpull : ∑ v, (Hagi.Prelude.softDef (gatedForward X θ) v -
      if v = t then 1 else 0) *
      (X v j * (1 / (Real.cosh (θ.ofLp j)) ^ 2 * D.ofLp j)) =
      (∑ v, (Hagi.Prelude.softDef (gatedForward X θ) v -
        if v = t then 1 else 0) *
        (X v j * (1 / (Real.cosh (θ.ofLp j)) ^ 2))) * D.ofLp j := by
    calc ∑ v, (Hagi.Prelude.softDef (gatedForward X θ) v -
          if v = t then 1 else 0) *
          (X v j * (1 / (Real.cosh (θ.ofLp j)) ^ 2 * D.ofLp j)) =
        ∑ v, ((Hagi.Prelude.softDef (gatedForward X θ) v -
          if v = t then 1 else 0) *
          (X v j * (1 / (Real.cosh (θ.ofLp j)) ^ 2))) * D.ofLp j :=
          Finset.sum_congr rfl fun v _hv => by ring
      _ = (∑ v, (Hagi.Prelude.softDef (gatedForward X θ) v -
          if v = t then 1 else 0) *
          (X v j * (1 / (Real.cosh (θ.ofLp j)) ^ 2))) * D.ofLp j :=
          (Finset.sum_mul _ _ _).symm
  rw [hpull, gatedGrad_ofLp, hRT]

theorem fderiv_gatedCE_apply_inner [Nonempty V] [DecidableEq V]
    (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d)) (t : V) :
    fderiv ℝ (fun w => Hagi.ceOneHot t (gatedForward X w)) θ D =
      ⟪gatedGrad X θ t, D⟫_ℝ := by
  rw [fderiv_gatedCE_apply X θ D t, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _hj => by
    rw [RCLike.inner_apply, conj_trivial]
    ring

theorem norm_gatedGrad_sq (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) :
    ‖gatedGrad X θ t‖ ^ 2 = gatedAlignment X θ t := by
  have hn : 0 ≤ ∑ i, ‖(gatedGrad X θ t).ofLp i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt hn]
  unfold gatedGrad gatedAlignment
  refine Finset.sum_congr rfl fun j _hj => ?_
  simp [Real.norm_eq_abs, sq_abs]

variable {n a r c k : ℕ}

/-- Сквозной бюджет градиента гейтированной траектории с константой,
зависящей только от признаков: любая конечная сумма ЧЕТВЁРТЫХ степеней
норм градиента вдоль канонической исполняемой траектории не превосходит
`4 * gatedCurvatureUniformBound X * gatedCEObjective X t S`.
`fixedGatedAlignment_sum_sq_le_uniform`, возведённое в квадрат. -/
theorem gated_grad_sum_fourth_le_uniform [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (T : ℕ) :
    ∑ s ∈ Finset.range T, ‖gatedGrad X
      (coreParameters (fixedGatedState X t S opCost opRisk write s)) t‖ ^ 4 ≤
      4 * gatedCurvatureUniformBound X * gatedCEObjective X t S := by
  have hterm : ∀ s : ℕ,
      ‖gatedGrad X
        (coreParameters (fixedGatedState X t S opCost opRisk write s)) t‖ ^ 4 =
      (fixedGatedAlignment X t S opCost opRisk write s) ^ 2 := by
    intro s
    unfold fixedGatedAlignment
    rw [← norm_gatedGrad_sq]
    ring
  rw [Finset.sum_congr rfl (fun s _hs => hterm s)]
  exact fixedGatedAlignment_sum_sq_le_uniform X t S opCost opRisk write T

end Hagi.Contracts.GatedCEGradientNorm
