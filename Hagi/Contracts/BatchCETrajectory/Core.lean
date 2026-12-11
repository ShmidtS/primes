import Hagi.Contracts.ObjectiveTrajectory
import Hagi.Model.CEHeldout
import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Math.Foundations.Telescope
import Hagi.Unified.ParetoExecution
import Hagi.State.TrainState
import Hagi.State.Transition
import Hagi.Contracts.CEStepCertificate
import Hagi.Contracts.BatchCEStepCore
import Hagi.Model.BatchCEDescent
import Hagi.Contracts.BatchCEBudgetIdentity
import Hagi.Contracts.BatchCEBudgetPareto

/-!
# Повторяющиеся переходы батчевого CE с общим направлением

Фиксированный конечный батч перевычисляется после каждого фактического `State.trainStep`.
Общий остаток и безопасный шаг поэтому всегда используют веса самого преемника,
а не переиспользуют устаревшие величины первого шага.  Непустого словаря
достаточно для неотрицательности CE и для мажоризатора на шаг.

Фактические разности loss телескопируются и доминируют над суммой сертифицированных
остатков мажоризатора.  Неотрицательность CE и антитоничность влекут сходимость
значений loss к их вещественному инфимуму.  Не утверждается, что этот инфимум равен нулю,
является глобальным оптимумом или влечёт сходимость параметров или остатков.

Входы батча и ledger даны и детерминированы.  Это не теорема об
IID, свежих данных, внешнем качестве или аппаратных вычислениях.
-/

namespace Hagi.Contracts.BatchCETrajectory
end Hagi.Contracts.BatchCETrajectory

/-!
# BatchCETrajectoryGuarded

Общие масштабированные защищённые траектории батчевого CE: средняя и посемпловая нерегрессия, счётчики прогресса, бюджеты и стабилизация.
-/

set_option relaxedAutoImplicit false


/-!
# Бюджетированные траектории Парето для батча с положительным порогом

Существующий масштабированный защищённый путь с двумя действиями специализирован до канонического
контроллера батча. Средняя и посемпловая нерегрессия следуют напрямую из
фактических преемников действия ноль/один и не требуют предположения о знаке
порога. Положительные пороги используются только для дискретных оценок прогресса и
стабилизации.
-/


namespace Hagi.Contracts.BatchCETrajectory

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BudgetedBatchCE
open Hagi.Unified.ParetoExecution Hagi.Unified.FixedBiasBinaryProgress
open Hagi.Unified.GuardedRobustTrajectory Hagi.Unified.GuardedRobustSelection
open Filter Topology

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Каждый масштабированный общий защищённый преемник либо остаётся, либо исполняет
входной переход с защитой из текущего состояния. Порог не обязан быть положительным. -/
theorem guardedBatchCEPath_succ_eq_or
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 (i + 1) =
      scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i ∨
    scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 (i + 1) =
      guardedBatchTrainStep X y inputFor
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 i) := by
  rw [scaledBiasBinaryPath_succ]
  obtain ⟨action, _ha, hstep⟩ :=
    Hagi.Unified.GuardedRobustSelection.guardedRobustNext_exists
    (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
    (scaledBiasBinaryValueEstimate (guardedBatchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y inputFor) δ) (δ / 2)
    (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y inputFor) δ M C h0 S0 i) M C (0 : Fin 2) h0
  have hcases : action.val = 0 ∨ action.val = 1 := by omega
  rcases hcases with hzero | hone
  · left
    have ha0 : action = 0 := Fin.ext hzero
    subst action
    rw [hstep, guardedBatchParetoProblem_step_zero]
  · right
    have ha1 : action = 1 := Fin.ext hone
    subst action
    rw [hstep, guardedBatchParetoProblem_step_one]

/-- Родовые охраняемые преемники не увеличивают фактическое среднее CE поданного батча. -/
theorem guardedBatchCEPath_succ_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    batchCEObjective X y
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 (i + 1)) ≤
      batchCEObjective X y
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 i) := by
  rcases guardedBatchCEPath_succ_eq_or X y inputFor δ M C h0 S0 i with
    hstay | hupdate
  · rw [hstay]
  · rw [hupdate]
    exact batchCEObjective_guardedBatchTrainStep_le X y inputFor _

/-- Фактическое среднее CE поданного батча антитонно вдоль каждого родового охраняемого пути. -/
theorem guardedBatchCEPath_antitone
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) :
    Antitone (fun i => batchCEObjective X y
      (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i)) :=
  antitone_nat_of_succ_le (guardedBatchCEPath_succ_le X y inputFor δ M C h0 S0)

/-- Фактический средний CE сходится к своему условному инфимуму, в том числе когда
батч пуст. Это нерегрессия, а не утверждение строгого спуска. -/
theorem guardedBatchCEPath_tendsto_ciInf
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) :
    Tendsto (fun i => batchCEObjective X y
      (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i)) atTop
      (𝓝 (⨅ i, batchCEObjective X y
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 i))) :=
  Hagi.Contracts.ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg _
    (guardedBatchCEPath_antitone X y inputFor δ M C h0 S0)
    (fun _ => batchCEObjective_nonneg X y _)

/-- Общий защищённый путь с пустым батчем сохраняет явную конвенцию среднего
равного сырому нулю. -/
theorem guardedBatchCEPath_empty
    (X : Fin 0 → Matrix V (Fin n) ℝ) (y : Fin 0 → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    batchCEObjective X y
      (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i) = 0 :=
  emptyBatchCEObjective_zero X y _

/-- Каждый реальный семпл данного батча отдельно не возрастает вдоль
общего защищённого пути; цель в этом семпле даёт локальную непустоту там,
где её требует существующий API CE. -/
theorem guardedBatchSampleCEPath_succ_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (b : Fin B) (i : ℕ) :
    batchSampleCE X y b
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 (i + 1)) ≤
      batchSampleCE X y b
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 i) := by
  rcases guardedBatchCEPath_succ_eq_or X y inputFor δ M C h0 S0 i with
    hstay | hupdate
  · rw [hstay]
  · rw [hupdate]
    exact batchSampleCE_guardedBatchTrainStep_le X y inputFor _ b

/-- Каждый реальный компонент поданного батча антитонен вдоль родового пути. -/
theorem guardedBatchSampleCEPath_antitone
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (b : Fin B) :
    Antitone (fun i => batchSampleCE X y b
      (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i)) :=
  antitone_nat_of_succ_le
    (guardedBatchSampleCEPath_succ_le X y inputFor δ M C h0 S0 b)

/-- Каждая компонента реального данного батча сходится к своему условному
инфимуму независимо от других компонент. -/
theorem guardedBatchSampleCEPath_tendsto_ciInf
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (b : Fin B) :
    Tendsto (fun i => batchSampleCE X y b
      (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i)) atTop
      (𝓝 (⨅ i, batchSampleCE X y b
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 i))) :=
  Hagi.Contracts.ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg _
    (guardedBatchSampleCEPath_antitone X y inputFor δ M C h0 S0 b)
    (fun _ => batchSampleCE_nonneg X y b _)

/-- Неотрицательное фактическое среднее CE даёт нулевую оценку значения родового контроллера. -/
theorem guardedBatchCEProblem_value_le_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) :
    (guardedBatchParetoProblem X y inputFor).value S ≤ 0 :=
  neg_nonpos.mpr (batchCEObjective_nonneg X y S)

/-- При положительном пороге положительные фактические выигрыши значения ограничены
начальным фактическим средним CE данного батча, делённым на этот порог. -/
theorem guardedBatchCEProgressCount_le_div
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryProgressCount (guardedBatchParetoProblem (n := n) (a := a)
        (r := r) (k := k) X y inputFor) δ M C h0 S0 T : ℝ) ≤
      batchCEObjective X y S0 / δ := by
  have hcount := scaledBiasBinaryProgressCount_le_div
    (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
    δ hδ M C h0 S0
    (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) 0
    (fun _ => guardedBatchCEProblem_value_le_zero X y inputFor _) T
  rw [scaledBiasBinaryPath_zero] at hcount
  simpa only [guardedBatchParetoProblem, zero_sub, neg_neg] using hcount

/-- Неотрицательный начальный бюджет остаётся неотрицательным вдоль общего защищённого
пути; положительный порог или положительная стоимость операции не требуются. -/
theorem guardedBatchCEPath_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (hbudget : 0 ≤ S0.res.budget) (T : ℕ) :
    0 ≤ (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a)
      (r := r) (k := k) X y inputFor) δ M C h0 S0 T).res.budget := by
  induction T with
  | zero => exact hbudget
  | succ T ih =>
      rcases guardedBatchCEPath_succ_eq_or X y inputFor δ M C h0 S0 T with
        hstay | hupdate
      · rw [hstay]
        exact ih
      · rw [hupdate]
        exact guardedBatchTrainStep_budget_nonneg X y inputFor _ ih

/-- Положительный фактический выигрыш влечёт и действие один, и активную общую защиту.
Только этот принятый переход полного состояния добавляет данную стоимость операции;
отклонённая защита или невыбранное обновление добавляет ноль. -/
theorem guardedBatchCEPath_flops_succ
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (opCost : ℝ)
    (hcost : ∀ S, (inputFor S).opCost = opCost) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 (i + 1)).res.flops =
      (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i).res.flops +
      if 0 < scaledBiasBinaryGain (guardedBatchParetoProblem (n := n) (a := a)
        (r := r) (k := k) X y inputFor) δ M C h0 S0 i then opCost else 0 := by
  classical
  by_cases hpos : 0 < scaledBiasBinaryGain
      (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
      δ M C h0 S0 i
  · have hsucc := scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
      (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
      δ hδ M C h0 S0
      (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) i hpos
    rw [guardedBatchParetoProblem_step_one] at hsucc
    have hactive : ((0 ≤ (inputFor (scaledBiasBinaryPath
          (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
            X y inputFor) δ M C h0 S0 i)).opCost) ∧
        (inputFor (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n)
          (a := a) (r := r) (k := k) X y inputFor) δ M C h0 S0 i)).opCost ≤
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 i).res.budget) ∧
        (∀ b, batchSampleCE X y b (trainStep (scaledBiasBinaryPath
          (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
            X y inputFor) δ M C h0 S0 i) (inputFor (scaledBiasBinaryPath
          (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
            X y inputFor) δ M C h0 S0 i))) ≤ batchSampleCE X y b
          (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a)
            (r := r) (k := k) X y inputFor) δ M C h0 S0 i)) := by
      by_contra hinactive
      have hzero : scaledBiasBinaryGain
          (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
          δ M C h0 S0 i = 0 := by
        rw [scaledBiasBinaryGain_eq_sub, hsucc,
          guardedBatchTrainStep_of_inactive X y inputFor _ hinactive, sub_self]
      linarith
    rw [hsucc, guardedBatchTrainStep_flops_of_active X y inputFor _ hactive,
      hcost, ite_eq_left hpos]
  · have hnoup : ¬ estimatedUpgrade
        (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
        (scaledBiasBinaryValueEstimate (guardedBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y inputFor) δ) (δ / 2)
        (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y inputFor) δ M C h0 S0 i) M C (0 : Fin 2) := by
      intro hup
      exact hpos (scaledBiasBinaryGain_pos_of_upgrade
        (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
        δ hδ M C h0 S0
        (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) i hup)
    rw [scaledBiasBinaryPath_succ,
      Hagi.Unified.GuardedRobustSelection.guardedRobustNext_of_no_upgrade
        (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
        (scaledBiasBinaryValueEstimate (guardedBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y inputFor) δ) (δ / 2) _ M C (0 : Fin 2) h0 hnoup]
    rw [guardedBatchParetoProblem_step_zero, ite_eq_right hpos, add_zero]

/-- Точный телескоп объявленного ledger, унаследованный напрямую от общей
теоремы пути с положительным выигрышем, а не перепроверенный здесь индукцией. -/
theorem guardedBatchCEPath_flops_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (opCost : ℝ)
    (hcost : ∀ S, (inputFor S).opCost = opCost) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 T).res.flops =
      S0.res.flops + opCost * (scaledBiasBinaryProgressCount
        (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
          X y inputFor) δ M C h0 S0 T : ℝ) := by
  apply scaledBiasBinaryTrainPath_flops_eq
    (guardedBatchParetoProblem X y inputFor) δ hδ M C h0 S0
    (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) opCost ?_ T
  intro i hpos
  have h := guardedBatchCEPath_flops_succ X y inputFor opCost hcost δ hδ M C h0 S0 i
  rw [scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
    (guardedBatchParetoProblem X y inputFor) δ hδ M C h0 S0
    (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) i hpos,
    ite_eq_left hpos] at h
  exact h

/-- При неотрицательной данной стоимости принятые обновления с положительным выигрышем имеют точную
объявленную стоимость, ограниченную `(opCost / δ) * initial actual mean CE`. -/
theorem guardedBatchCEPath_flops_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (opCost : ℝ)
    (hcost : ∀ S, (inputFor S).opCost = opCost) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) (T : ℕ) (hopCost : 0 ≤ opCost) :
    (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 T).res.flops ≤
      S0.res.flops + (opCost / δ) * batchCEObjective X y S0 := by
  have h_value : (guardedBatchParetoProblem X y inputFor).value S0 =
      -batchCEObjective X y S0 := rfl
  have hbound := scaledBiasBinaryTrainPath_flops_le_of_value_nonpos
    (guardedBatchParetoProblem X y inputFor) δ hδ M C h0 S0
    (fun S => guardedBatchParetoProblem_step_zero X y inputFor S)
    opCost hopCost (fun S => guardedBatchCEProblem_value_le_zero X y inputFor S)
    (by
      intro i hpos
      have h := guardedBatchCEPath_flops_succ X y inputFor opCost hcost δ hδ M C h0 S0 i
      rw [scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
        (guardedBatchParetoProblem X y inputFor) δ hδ M C h0 S0
        (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) i hpos,
        ite_eq_left hpos] at h
      exact h) T
  rw [h_value, neg_neg] at hbound
  exact hbound

/-- В конце концов каждый преемник с положительным порогом и общей защитой
стационарен. -/
theorem guardedBatchCEPath_eventually_succ_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 (i + 1) =
      scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i :=
  scaledBiasBinaryPath_eventually_succ_eq
    (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
    δ hδ M C h0 S0
    (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) 0
    (fun _ => guardedBatchCEProblem_value_le_zero X y inputFor _)

/-- Родовой охраняемый путь в конце концов равен одному из своих полных состояний. -/
theorem guardedBatchCEPath_eventually_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 i =
      scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 N :=
  scaledBiasBinaryPath_eventually_eq
    (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
    δ hδ M C h0 S0
    (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) 0
    (fun _ => guardedBatchCEProblem_value_le_zero X y inputFor _)

/-- При любой данной топологии полного состояния общая окончательная постоянность даёт
сходимость к окончательному состоянию без вывода об оптимальности или нулевом loss. -/
theorem guardedBatchCEPath_tendsto_eventual_state
    [TopologicalSpace (TrainState n a r c k)]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y inputFor) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, Tendsto (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a)
      (r := r) (k := k) X y inputFor) δ M C h0 S0) atTop
      (𝓝 (scaledBiasBinaryPath (guardedBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y inputFor) δ M C h0 S0 N)) :=
  scaledBiasBinaryPath_tendsto_eventual_value
    (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k) X y inputFor)
    δ hδ M C h0 S0
    (fun S => guardedBatchParetoProblem_step_zero X y inputFor S) 0
    (fun _ => guardedBatchCEProblem_value_le_zero X y inputFor _)


end Hagi.Contracts.BatchCETrajectory

/-!
# BatchCETrajectoryCanonical

Каноническое семейство защищённых траекторий батч-контроллера `batchCEPath*`: нерегрессия, ledger и окончательная постоянность.
-/

set_option relaxedAutoImplicit false


namespace Hagi.Contracts.BatchCETrajectory

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BudgetedBatchCE
open Hagi.Unified.ParetoExecution Hagi.Unified.FixedBiasBinaryProgress
open Hagi.Unified.GuardedRobustTrajectory Hagi.Unified.GuardedRobustSelection
open Filter Topology

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Каждый масштабированный преемник батча — либо текущее состояние, либо защищённое
каноническое обновление батча. Это не зависит от знака порога. -/
theorem batchCEPath_succ_eq_or
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1) =
      scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i ∨
    scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1) =
      budgetedParetoBatchTrainStep X y
        (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y opCost opRisk write) δ M C h0 S0 i)
        opCost opRisk write :=
  guardedBatchCEPath_succ_eq_or X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0 i

/-- Фактический средний CE не возрастает в масштабированном защищённом преемнике, в том числе
при пустых батчах и без всякой посылки положительного порога. -/
theorem batchCEPath_succ_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    batchCEObjective X y
        (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1)) ≤
      batchCEObjective X y
        (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y opCost opRisk write) δ M C h0 S0 i) :=
  guardedBatchCEPath_succ_le X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0 i

/-- Фактическое среднее CE батча антитонно вдоль охраняемого пути. -/
theorem batchCEPath_antitone
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    Antitone (fun i => batchCEObjective X y
      (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) :=
  guardedBatchCEPath_antitone X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0

/-- Фактическое среднее CE сходится к своему условному инфимуму при любом размере батча. -/
theorem batchCEPath_tendsto_ciInf
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    Tendsto (fun i => batchCEObjective X y
      (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) atTop
      (𝓝 (⨅ i, batchCEObjective X y
        (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y opCost opRisk write) δ M C h0 S0 i))) :=
  guardedBatchCEPath_tendsto_ciInf X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0

/-- Целевая функция пути пустого батча следует соглашению о сыром нуле во все моменты. -/
theorem batchCEPath_empty
    (X : Fin 0 → Matrix V (Fin n) ℝ) (y : Fin 0 → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    batchCEObjective X y
      (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i) = 0 :=
  guardedBatchCEPath_empty X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0 i

/-- CE каждой реальной выборки не возрастает на масштабированном охраняемом преемнике. -/
theorem batchSampleCEPath_succ_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (b : Fin B) (i : ℕ) :
    batchSampleCE X y b
        (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1)) ≤
      batchSampleCE X y b
        (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y opCost opRisk write) δ M C h0 S0 i) :=
  guardedBatchSampleCEPath_succ_le X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0 b i

/-- Каждый реальный компонент батча антитонен вдоль пути по отдельности. -/
theorem batchSampleCEPath_antitone
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (b : Fin B) :
    Antitone (fun i => batchSampleCE X y b
      (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) :=
  guardedBatchSampleCEPath_antitone X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0 b

/-- Каждый реальный компонент батча сходится к своему условному инфимуму. -/
theorem batchSampleCEPath_tendsto_ciInf
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (b : Fin B) :
    Tendsto (fun i => batchSampleCE X y b
      (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) atTop
      (𝓝 (⨅ i, batchSampleCE X y b
        (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
          (k := k) X y opCost opRisk write) δ M C h0 S0 i))) :=
  guardedBatchSampleCEPath_tendsto_ciInf X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0 b

/-- Неотрицательное среднее CE даёт контроллеру батча внутреннюю оценку значения. -/
theorem batchCEProblem_value_le_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (S : TrainState n a r c k) :
    (batchParetoProblem X y opCost opRisk write).value S ≤ 0 :=
  guardedBatchCEProblem_value_le_zero X y
    (fun S => batchTrainInput X y S opCost opRisk write) S

/-- При положительном пороге число положительных фактических выигрышей значения не
более начального фактического среднего CE батча, делённого на порог. -/
theorem batchCEProgressCount_le_div
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryProgressCount
      (batchParetoProblem (n := n) (a := a) (r := r) (k := k)
        X y opCost opRisk write) δ M C h0 S0 T : ℝ) ≤
      batchCEObjective X y S0 / δ :=
  guardedBatchCEProgressCount_le_div X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ hδ M C h0 S0 T

/-- Неотрицательный начальный объявленный бюджет остаётся неотрицательным вдоль всего
масштабированного пути; не нужна ни положительность порога, ни положительность стоимости. -/
theorem batchCEPath_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (hbudget : 0 ≤ S0.res.budget) (T : ℕ) :
    0 ≤ (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y opCost opRisk write) δ M C h0 S0 T).res.budget :=
  guardedBatchCEPath_budget_nonneg X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ M C h0 S0 hbudget T

/-- Положительный фактический выигрыш значения действительно исполняет полный защищённый канонический
переход батча, так что принятый шаг добавляет `opCost` к `res.flops`.
Другие шаги дают ноль. -/
theorem batchCEPath_flops_succ
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1)).res.flops =
      (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i).res.flops +
      if 0 < scaledBiasBinaryGain (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i then opCost else 0 :=
  guardedBatchCEPath_flops_succ X y
    (fun S => batchTrainInput X y S opCost opRisk write) opCost (fun _ => rfl)
    δ hδ M C h0 S0 i

/-- Точный телескоп объявленного ledger для принятых батчевых шагов с положительным выигрышем. -/
theorem batchCEPath_flops_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 T).res.flops =
      S0.res.flops + opCost * (scaledBiasBinaryProgressCount
        (batchParetoProblem (n := n) (a := a) (r := r) (k := k)
          X y opCost opRisk write) δ M C h0 S0 T : ℝ) :=
  guardedBatchCEPath_flops_eq X y
    (fun S => batchTrainInput X y S opCost opRisk write) opCost (fun _ => rfl)
    δ hδ M C h0 S0 T

/-- При неотрицательной данной стоимости принятые обновления батча с положительным выигрышем имеют
прирост объявленного `res.flops` не более `(opCost / δ) * initial mean CE`. -/
theorem batchCEPath_flops_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) (hcost : 0 ≤ opCost) :
    (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 T).res.flops ≤
      S0.res.flops + (opCost / δ) * batchCEObjective X y S0 :=
  guardedBatchCEPath_flops_le X y
    (fun S => batchTrainInput X y S opCost opRisk write) opCost (fun _ => rfl)
    δ hδ M C h0 S0 T hcost

/-- В конце концов каждый преемник батча с положительным порогом стационарен. -/
theorem batchCEPath_eventually_succ_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1) =
      scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i :=
  guardedBatchCEPath_eventually_succ_eq X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ hδ M C h0 S0

/-- Путь батча с положительным порогом в конце концов равен одному из своих состояний. -/
theorem batchCEPath_eventually_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i =
      scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 N :=
  guardedBatchCEPath_eventually_eq X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ hδ M C h0 S0

/-- При любой данной топологии полного состояния путь сходится к окончательному
состоянию. Оптимальность или отождествление с нулём целевой функции не утверждается. -/
theorem batchCEPath_tendsto_eventual_state
    [TopologicalSpace (TrainState n a r c k)]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, Tendsto (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a)
      (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0) atTop
      (𝓝 (scaledBiasBinaryPath (batchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 N)) :=
  guardedBatchCEPath_tendsto_eventual_state X y
    (fun S => batchTrainInput X y S opCost opRisk write) δ hδ M C h0 S0


end Hagi.Contracts.BatchCETrajectory

/-!
# BatchCETrajectoryMinNorm

Семейство защищённых траекторий минимальной нормы `minimumNormBatchCEPath*`.
-/

set_option relaxedAutoImplicit false


namespace Hagi.Contracts.BatchCETrajectory

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BudgetedBatchCE
open Hagi.Unified.ParetoExecution Hagi.Unified.FixedBiasBinaryProgress
open Hagi.Unified.GuardedRobustTrajectory Hagi.Unified.GuardedRobustSelection
open Filter Topology

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Каждый защищённый преемник минимальной нормы либо остаётся, либо исполняет защищённый
вход минимальной нормы из текущего состояния. -/
theorem minimumNormBatchCEPath_succ_eq_or
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1) =
      scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i ∨
    scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1) =
      batchMinimumNormTrainStep X y
        (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 i)
        opCost opRisk write :=
  guardedBatchCEPath_succ_eq_or X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0 i

/-- Фактическое среднее CE не возрастает на охраняемом преемнике минимальной нормы. -/
theorem minimumNormBatchCEPath_succ_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    batchCEObjective X y
        (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1)) ≤
      batchCEObjective X y
        (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 i) :=
  guardedBatchCEPath_succ_le X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0 i

/-- Фактическое среднее CE батча антитонно вдоль охраняемого пути минимальной нормы. -/
theorem minimumNormBatchCEPath_antitone
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    Antitone (fun i => batchCEObjective X y
      (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) :=
  guardedBatchCEPath_antitone X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0

/-- Фактический средний CE вдоль пути минимальной нормы сходится к своему условному
инфимуму. Одна лишь общая защита никогда не даёт строгого спуска. -/
theorem minimumNormBatchCEPath_tendsto_ciInf
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    Tendsto (fun i => batchCEObjective X y
      (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) atTop
      (𝓝 (⨅ i, batchCEObjective X y
        (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 i))) :=
  guardedBatchCEPath_tendsto_ciInf X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0

/-- Путь пустого батча минимальной нормы сохраняет соглашение о сыром нулевом среднем. -/
theorem minimumNormBatchCEPath_empty
    (X : Fin 0 → Matrix V (Fin n) ℝ) (y : Fin 0 → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    batchCEObjective X y
      (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i) = 0 :=
  guardedBatchCEPath_empty X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0 i

/-- CE каждого фактического семпла не возрастает в защищённом преемнике
минимальной нормы. -/
theorem minimumNormBatchSampleCEPath_succ_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (b : Fin B) (i : ℕ) :
    batchSampleCE X y b
        (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1)) ≤
      batchSampleCE X y b
        (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 i) :=
  guardedBatchSampleCEPath_succ_le X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0 b i

/-- Каждый реальный компонент батча антитонен вдоль пути минимальной нормы. -/
theorem minimumNormBatchSampleCEPath_antitone
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (b : Fin B) :
    Antitone (fun i => batchSampleCE X y b
      (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) :=
  guardedBatchSampleCEPath_antitone X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0 b

/-- CE каждого реального семпла вдоль пути минимальной нормы сходится к своему
условному инфимуму. -/
theorem minimumNormBatchSampleCEPath_tendsto_ciInf
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (b : Fin B) :
    Tendsto (fun i => batchSampleCE X y b
      (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i)) atTop
      (𝓝 (⨅ i, batchSampleCE X y b
        (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
          (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 i))) :=
  guardedBatchSampleCEPath_tendsto_ciInf X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ M C h0 S0 b

/-- Неотрицательное среднее CE ограничивает значение контроллера минимальной нормы нулём. -/
alias minimumNormBatchCEProblem_value_le_zero :=
  Hagi.Contracts.BudgetedBatchCE.minimumNormBatchParetoProblem_value_nonpos

/-- Число выигрышей на пути минимальной нормы ограничено начальным
фактическим средним CE данного батча, делённым на положительный порог. -/
theorem minimumNormBatchCEProgressCount_le_div
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryProgressCount
      (minimumNormBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
        X y opCost opRisk write) δ M C h0 S0 T : ℝ) ≤
      batchCEObjective X y S0 / δ :=
  guardedBatchCEProgressCount_le_div X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ hδ M C h0 S0 T

/-- Неотрицательный начальный бюджет остаётся неотрицательным вдоль пути минимальной
нормы без всякой посылки о знаке порога или стоимости операции. -/
theorem minimumNormBatchCEPath_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (hbudget : 0 ≤ S0.res.budget) (T : ℕ) :
    0 ≤ (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
      (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 T).res.budget :=
  guardedBatchCEPath_budget_nonneg X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write)
    δ M C h0 S0 hbudget T

/-- Положительный фактический выигрыш на пути минимальной нормы влечёт действие один и
активную защиту. Именно принятые шаги добавляют `opCost`; отклонённые или невыбранные
добавляют ноль. -/
theorem minimumNormBatchCEPath_flops_succ
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1)).res.flops =
      (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i).res.flops +
      if 0 < scaledBiasBinaryGain (minimumNormBatchParetoProblem (n := n) (a := a)
        (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 i then opCost else 0 :=
  guardedBatchCEPath_flops_succ X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write)
    opCost (fun _ => rfl) δ hδ M C h0 S0 i

/-- Точный телескоп объявленной стоимости для минимальной нормы по принятым шагам. -/
theorem minimumNormBatchCEPath_flops_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 T).res.flops =
      S0.res.flops + opCost * (scaledBiasBinaryProgressCount
        (minimumNormBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
          X y opCost opRisk write) δ M C h0 S0 T : ℝ) :=
  guardedBatchCEPath_flops_eq X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write)
    opCost (fun _ => rfl) δ hδ M C h0 S0 T

/-- Принятые обновления минимальной нормы имеют объявленную стоимость, ограниченную
`(opCost / δ) * initial actual mean CE` при неотрицательной данной стоимости. -/
theorem minimumNormBatchCEPath_flops_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) (hcost : 0 ≤ opCost) :
    (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 T).res.flops ≤
      S0.res.flops + (opCost / δ) * batchCEObjective X y S0 :=
  guardedBatchCEPath_flops_le X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write)
    opCost (fun _ => rfl) δ hδ M C h0 S0 T hcost

/-- В конце концов каждый преемник минимальной нормы с положительным порогом стационарен. -/
theorem minimumNormBatchCEPath_eventually_succ_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 (i + 1) =
      scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i :=
  guardedBatchCEPath_eventually_succ_eq X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ hδ M C h0 S0

/-- Путь минимальной нормы с положительным порогом в конце концов равен одному полному
собственному состоянию. -/
theorem minimumNormBatchCEPath_eventually_eq
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 i =
      scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
        (k := k) X y opCost opRisk write) δ M C h0 S0 N :=
  guardedBatchCEPath_eventually_eq X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ hδ M C h0 S0

/-- При данной топологии полного состояния путь минимальной нормы сходится к
окончательному собственному состоянию. Оптимальность, нулевой loss или выводы о параметрах не добавляются. -/
theorem minimumNormBatchCEPath_tendsto_eventual_state
    [TopologicalSpace (TrainState n a r c k)]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, Tendsto (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n)
      (a := a) (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0) atTop
      (𝓝 (scaledBiasBinaryPath (minimumNormBatchParetoProblem (n := n) (a := a)
        (r := r) (k := k) X y opCost opRisk write) δ M C h0 S0 N)) :=
  guardedBatchCEPath_tendsto_eventual_state X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) δ hδ M C h0 S0


end Hagi.Contracts.BatchCETrajectory
