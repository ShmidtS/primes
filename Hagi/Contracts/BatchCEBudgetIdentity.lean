import Hagi.Contracts.CEStepCertificate
import Hagi.Model.BatchCEDescent
import Hagi.Model.CEExpansion
import Hagi.Model.CEHeldout
import Hagi.Unified.ParetoExecution
import Hagi.Contracts.BatchCEStepCore
import Hagi.Model.SoftmaxHead
import Hagi.Model.BatchCEDescentFixtures
import Hagi.Model.BatchCEDescentHalfEta
import Hagi.Contracts.CEStepCertificate
import Hagi.Model.BatchCEDescent
import Hagi.Model.CEExpansion
import Hagi.Model.CEHeldout
import Hagi.Unified.ParetoExecution
import Hagi.Contracts.BatchCEStepCore
import Hagi.Model.SoftmaxHead
import Hagi.Model.BatchCEDescentFixtures
import Hagi.Model.BatchCEDescentHalfEta
import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Contracts.BatchCEBudgetHalf
import Hagi.Contracts.BatchCEBudgetPareto
import Hagi.Contracts.BatchCEBudgetExpanded

namespace Hagi.Contracts.BudgetedBatchCE

/-!
# BatchCEBudgetIdentity

Задачи выполнимости батчевого CE с бюджетом, стенд тождества и шаг минимальной нормы.
-/

set_option relaxedAutoImplicit false


open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Model.CEExpansion

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Те же два образца с одинаковыми признаками и метками образуют конкретный
непустой пробный тест принятия для guard-а Парето с бюджетом. -/
noncomputable def identityParetoBatchStep : TrainState 2 0 0 0 0 :=
  budgetedParetoBatchTrainStep mixedFeatures sameZeroLabels
    identityInitialState (1 / 2) (1 / 4) none

/-- Каждый начальный образец имеет CE `log 2` в конкретном батче с одинаковыми метками. -/
theorem batchSampleCE_sameZero_initial (b : Fin 2) :
    batchSampleCE mixedFeatures sameZeroLabels b identityInitialState =
      Real.log 2 := by
  have hzero : coreParameters identityInitialState = 0 := rfl
  simpa [batchSampleCE, mixedFeatures, sameZeroLabels, hzero] using
    (identity_CE_zero_parameters (0 : Fin 2))

/-- Поточечный guard принимает этот конкретный переход; он действительно вызывает
существующее каноническое обновление батча, а не просто назначает бюджеты. -/
theorem identityParetoBatchStep_eq_batchTrainStep :
    identityParetoBatchStep = batchTrainStep mixedFeatures sameZeroLabels
      identityInitialState (1 / 2) (1 / 4) none := by
  have hmean := sameZero_batchLoss_after_lt_log_two
  have hzero : coreParameters identityInitialState = 0 := rfl
  unfold batchLoss Hagi.Probability.FiniteFamilyConfidence.empiricalMean at hmean
  rw [Fin.sum_univ_two] at hmean
  simp only [mixedFeatures, sameZeroLabels] at hmean
  unfold identityParetoBatchStep
  apply budgetedParetoBatchTrainStep_of_active
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    change (1 / 2 : ℝ) ≤ 2
    norm_num
  · intro b
    rw [batchSampleCE_sameZero_initial]
    change Hagi.ceOneHot (sameZeroLabels b)
      (ceLogits (mixedFeatures b)
        (coreParameters (batchTrainStep mixedFeatures sameZeroLabels
          identityInitialState (1 / 2) (1 / 4) none))) ≤ Real.log 2
    rw [coreParameters_batchTrainStep, hzero]
    fin_cases b <;>
      dsimp [mixedFeatures, sameZeroLabels] at * <;>
      linarith only [hmean]

/-- Два родовых последователя управления: тождество и охраняемый переход
для входа обучения, вычисленного из текущего состояния. -/
noncomputable def guardedBatchParetoStepFun
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (action : Fin 2) (S : TrainState n a r c k) : TrainState n a r c k :=
  if action = 1 then guardedBatchTrainStep X y inputFor S else S

/-- Оба общих действия контроллера не увеличивают фактический средний CE
заданного батча: для обновления — доказанный guard, для тождества — равенство. -/
theorem batchCEObjective_guardedBatchParetoStepFun_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (action : Fin 2) (S : TrainState n a r c k) :
    batchCEObjective X y (guardedBatchParetoStepFun X y inputFor action S) ≤
      batchCEObjective X y S := by
  by_cases h : action = 1
  · subst action
    simpa [guardedBatchParetoStepFun] using
      (batchCEObjective_guardedBatchTrainStep_le X y inputFor S)
  · simp [guardedBatchParetoStepFun, h]

/-- Родовой контроллер Парето конечного батча. Индексы операций остаются
логическими модельными единицами, а не измерениями физического выполнения. -/
noncomputable def guardedBatchParetoProblem
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) :
    Hagi.Unified.ParetoExecution.ControllerProblem (Fin 2) (TrainState n a r c k) where
  value := fun S => -batchCEObjective X y S
  step := guardedBatchParetoStepFun X y inputFor
  memory := fun action => action.val
  operations := fun action => B * action.val
  safe := fun action => ∀ S : TrainState n a r c k,
    batchCEObjective X y (guardedBatchParetoStepFun X y inputFor action S) ≤
      batchCEObjective X y S

/-- Каждое родовое действие доказанно безопасно; никакой общей процедуры решения
высказываний или внешнего утверждения безопасности не вводится. -/
noncomputable instance guardedBatchParetoProblemSafeDecidable
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) :
    DecidablePred (guardedBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
      X y inputFor).safe :=
  fun action => isTrue
    (batchCEObjective_guardedBatchParetoStepFun_le X y inputFor action)

/-- Значение родового контроллера — в точности отрицательный фактический средний CE. -/
@[simp] theorem guardedBatchParetoProblem_value
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) :
    (guardedBatchParetoProblem X y inputFor).value S =
      -batchCEObjective X y S := rfl

@[simp] theorem guardedBatchParetoProblem_step_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) :
    (guardedBatchParetoProblem X y inputFor).step 0 S = S := by
  simp [guardedBatchParetoProblem, guardedBatchParetoStepFun]

@[simp] theorem guardedBatchParetoProblem_step_one
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) :
    (guardedBatchParetoProblem X y inputFor).step 1 S =
      guardedBatchTrainStep X y inputFor S := by
  simp [guardedBatchParetoProblem, guardedBatchParetoStepFun]

open Hagi.Unified.ParetoExecution

/-- Действие пребывания родового контроллера допустимо при любой паре логических лимитов. -/
theorem guardedBatchPareto_stay_feasible
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (M C : ℕ) :
    (0 : Fin 2) ∈ feasible (guardedBatchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y inputFor) M C := by
  apply mem_feasible.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact batchCEObjective_guardedBatchParetoStepFun_le X y inputFor 0
  · simp [guardedBatchParetoProblem]
  · simp [guardedBatchParetoProblem]

/-- Допустимость обновления — в точности одна единица памяти и не более `B`
логических единиц операций. -/
theorem guardedBatchPareto_one_feasible_iff
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c) (M C : ℕ) :
    (1 : Fin 2) ∈ feasible (guardedBatchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y inputFor) M C ↔ 1 ≤ M ∧ B ≤ C := by
  constructor
  · intro h
    have hresources := (mem_feasible.mp h).2
    simp only [guardedBatchParetoProblem] at hresources
    omega
  · rintro ⟨hM, hC⟩
    apply mem_feasible.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact batchCEObjective_guardedBatchParetoStepFun_le X y inputFor 1
    · simpa [guardedBatchParetoProblem] using hM
    · simpa [guardedBatchParetoProblem] using hC

/-- Тонкая специализация минимальной нормы родовой задачи Парето конечного батча.
Единственное изменение — генератор входа обучения в текущем состоянии. -/
noncomputable def minimumNormBatchParetoProblem
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Hagi.Unified.ParetoExecution.ControllerProblem (Fin 2) (TrainState n a r c k) :=
  guardedBatchParetoProblem X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write)

/-- Безопасность обоих действий контроллера минимальной нормы наследуется от
родового доказательства, а не от дублированной процедуры решения высказываний. -/
noncomputable instance minimumNormBatchParetoProblemSafeDecidable
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    DecidablePred (minimumNormBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
      X y opCost opRisk write).safe :=
  guardedBatchParetoProblemSafeDecidable X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write)

/-- Значение контроллера минимальной нормы — отрицательный фактический средний CE
заданного батча. -/
@[simp] theorem minimumNormBatchParetoProblem_value
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (minimumNormBatchParetoProblem X y opCost opRisk write).value S =
      -batchCEObjective X y S :=
  guardedBatchParetoProblem_value X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S

/-- Значение контроллера минимальной нормы неположительно. -/
theorem minimumNormBatchParetoProblem_value_nonpos
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (minimumNormBatchParetoProblem X y opCost opRisk write).value S ≤ 0 := by
  rw [minimumNormBatchParetoProblem_value]
  exact neg_nonpos.mpr (batchCEObjective_nonneg X y S)

/-- Действие ноль сохраняет состояние. -/
@[simp] theorem minimumNormBatchParetoProblem_step_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (minimumNormBatchParetoProblem X y opCost opRisk write).step 0 S = S :=
  guardedBatchParetoProblem_step_zero X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S

/-- Действие один выполняет охраняемый шаг батча минимальной нормы. -/
@[simp] theorem minimumNormBatchParetoProblem_step_one
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (minimumNormBatchParetoProblem X y opCost opRisk write).step 1 S =
      batchMinimumNormTrainStep X y S opCost opRisk write :=
  guardedBatchParetoProblem_step_one X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S

/-- Действие пребывания допустимо при любой паре логических лимитов ресурсов. -/
theorem minimumNormBatchPareto_stay_feasible
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (0 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y opCost opRisk write) M C :=
  guardedBatchPareto_stay_feasible X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) M C

/-- Допустимость обновления — в точности одна единица памяти и не более `B`
логических единиц операций также для контроллера минимальной нормы. -/
theorem minimumNormBatchPareto_one_feasible_iff
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (1 : Fin 2) ∈ feasible (minimumNormBatchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y opCost opRisk write) M C ↔ 1 ≤ M ∧ B ≤ C :=
  guardedBatchPareto_one_feasible_iff X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) M C

/-- Повторно используемая специализация на двух образцах родовой задачи Парето
конечного батча с явным входом-отрезком в текущем состоянии. -/
noncomputable def pairMinimumNormBatchParetoProblem
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Hagi.Unified.ParetoExecution.ControllerProblem (Fin 2) (TrainState n a r c k) :=
  guardedBatchParetoProblem X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write)

/-- Оба действия контроллера пары наследуют родовую безопасность; новый решатель
безопасности, модель ресурсов или траектория не строятся. -/
noncomputable instance pairMinimumNormBatchParetoProblemSafeDecidable
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    DecidablePred (pairMinimumNormBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
      X y opCost opRisk write).safe :=
  guardedBatchParetoProblemSafeDecidable X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write)

/-- Явный контроллер пары — в точности прежний контроллер минимальной нормы
по функциональной экстенсиональности его входа в текущем состоянии. -/
theorem pairMinimumNormBatchParetoProblem_eq_minimumNormBatchParetoProblem
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    pairMinimumNormBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
        X y opCost opRisk write =
      minimumNormBatchParetoProblem (n := n) (a := a) (r := r) (k := k)
        X y opCost opRisk write := by
  unfold pairMinimumNormBatchParetoProblem minimumNormBatchParetoProblem
  apply congrArg (guardedBatchParetoProblem X y)
  funext S
  exact batchPairMinimumNormTrainInput_eq_batchMinimumNormTrainInput
    X y S opCost opRisk write

/-- Значение контроллера пары — отрицательный фактический средний CE заданного батча. -/
@[simp] theorem pairMinimumNormBatchParetoProblem_value
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (pairMinimumNormBatchParetoProblem X y opCost opRisk write).value S =
      -batchCEObjective X y S :=
  guardedBatchParetoProblem_value X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write) S

/-- Действие пребывания контроллера пары наследуется без изменений. -/
@[simp] theorem pairMinimumNormBatchParetoProblem_step_zero
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (pairMinimumNormBatchParetoProblem X y opCost opRisk write).step 0 S = S :=
  guardedBatchParetoProblem_step_zero X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write) S

/-- Действие обновления контроллера пары — охраняемый явный шаг пары. -/
@[simp] theorem pairMinimumNormBatchParetoProblem_step_one
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (pairMinimumNormBatchParetoProblem X y opCost opRisk write).step 1 S =
      batchPairMinimumNormTrainStep X y S opCost opRisk write :=
  guardedBatchParetoProblem_step_one X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write) S

/-- Действие пребывания контроллера пары допустимо при любой паре лимитов. -/
theorem pairMinimumNormBatchPareto_stay_feasible
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (0 : Fin 2) ∈ feasible (pairMinimumNormBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y opCost opRisk write) M C :=
  guardedBatchPareto_stay_feasible X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write) M C

/-- Допустимость обновления пары сохраняет родовое логическое условие ресурсов:
одна единица памяти и не более двух единиц индекса операций. -/
theorem pairMinimumNormBatchPareto_one_feasible_iff
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (1 : Fin 2) ∈ feasible (pairMinimumNormBatchParetoProblem
      (n := n) (a := a) (r := r) (k := k) X y opCost opRisk write) M C ↔
        1 ≤ M ∧ 2 ≤ C :=
  guardedBatchPareto_one_feasible_iff X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write) M C

/-- Два последователя управления: тождество и переход батча под guard-ом бюджета и
поточечным guard-ом с теми же входами оптимизатора, ресурсов и опциональной записи. -/
noncomputable def batchParetoStepFun
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (action : Fin 2) (S : TrainState n a r c k) : TrainState n a r c k :=
  guardedBatchParetoStepFun X y
    (fun S => batchTrainInput X y S opCost opRisk write) action S

/-- Контроллер Парето конечного батча. Его модельный индекс операций — `B` на
действие обновления, а не число физических FLOPs или вычислений оценки. -/
noncomputable def batchParetoProblem
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Hagi.Unified.ParetoExecution.ControllerProblem (Fin 2) (TrainState n a r c k) where
  value := fun S => -batchCEObjective X y S
  step := guardedBatchParetoStepFun X y
    (fun S => batchTrainInput X y S opCost opRisk write)
  memory := fun action => action.val
  operations := fun action => B * action.val
  safe := fun action => ∀ S : TrainState n a r c k,
    batchCEObjective X y (guardedBatchParetoStepFun X y
      (fun S => batchTrainInput X y S opCost opRisk write) action S) ≤
      batchCEObjective X y S

/-- Оба конечных действия решаются доказанными guard-ами батчевого CE, а не
необоснованным исполнимым сертификатом безопасности. -/
noncomputable instance batchParetoProblemSafeDecidable
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    DecidablePred (batchParetoProblem (n := n) (a := a) (r := r) (k := k)
      X y opCost opRisk write).safe :=
  guardedBatchParetoProblemSafeDecidable X y
    (fun S => batchTrainInput X y S opCost opRisk write)

@[simp] theorem batchParetoProblem_step_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (batchParetoProblem X y opCost opRisk write).step 0 S = S := by
  exact guardedBatchParetoProblem_step_zero X y
    (fun S => batchTrainInput X y S opCost opRisk write) S

@[simp] theorem batchParetoProblem_step_one
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (batchParetoProblem X y opCost opRisk write).step 1 S =
      budgetedParetoBatchTrainStep X y S opCost opRisk write := by
  exact guardedBatchParetoProblem_step_one X y
    (fun S => batchTrainInput X y S opCost opRisk write) S

open Hagi.Unified.ParetoExecution

/-- Действие пребывания допустимо при любой паре логических лимитов ресурсов. -/
theorem batchPareto_stay_feasible
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (0 : Fin 2) ∈ feasible (batchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y opCost opRisk write) M C := by
  apply mem_feasible.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact batchCEObjective_guardedBatchParetoStepFun_le X y
      (fun S => batchTrainInput X y S opCost opRisk write) 0
  · simp [batchParetoProblem]
  · simp [batchParetoProblem]

/-- Допустимость обновления — в точности одна единица индекса памяти и не более `B`
логических единиц индекса операций. Физическое выполнение не измеряется. -/
theorem batchPareto_one_feasible_iff
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (1 : Fin 2) ∈ feasible (batchParetoProblem (n := n) (a := a) (r := r)
      (k := k) X y opCost opRisk write) M C ↔ 1 ≤ M ∧ B ≤ C := by
  constructor
  · intro h
    have hresources := (mem_feasible.mp h).2
    simp only [batchParetoProblem] at hresources
    omega
  · rintro ⟨hM, hC⟩
    apply mem_feasible.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact batchCEObjective_guardedBatchParetoStepFun_le X y
        (fun S => batchTrainInput X y S opCost opRisk write) 1
    · simpa [batchParetoProblem] using hM
    · simpa [batchParetoProblem] using hC

/-- Конечный батч из одного образца с двухклассной тождественной картой признаков. -/
abbrev minimumNormIdentityFeatures : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ => 1

/-- Его единственный заданный целевой класс — ноль. -/
abbrev minimumNormIdentityLabels : Fin 1 → Fin 2 := fun _ => 0

/-- Точная первая координата сырого градиента остатка при нулевых начальных весах. -/
theorem minimumNormIdentity_residualGradient_zero :
    (batchResidualGradient (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0).ofLp 0 = -1 / 2 := by
  change residualTranspose (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) 0 = -1 / 2
  norm_num [residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- Точная вторая координата сырого градиента остатка при нулевых начальных весах. -/
theorem minimumNormIdentity_residualGradient_one :
    (batchResidualGradient (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0).ofLp 1 = 1 / 2 := by
  change residualTranspose (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) 1 = 1 / 2
  norm_num [residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- В оболочке одного образца само членство в множестве минимальной нормы
отождествляет минимизатор с единственным сырым градиентом остатка. -/
theorem batchGradientMinimizer_minimumNormIdentity :
    batchGradientMinimizer minimumNormIdentityFeatures
      (coreParameters identityInitialState) minimumNormIdentityLabels =
    batchResidualGradient (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 := by
  have hmem := batchGradientMinimizer_mem minimumNormIdentityFeatures
    (coreParameters identityInitialState) minimumNormIdentityLabels
  have hrange : Set.range (fun b => batchResidualGradient
      (minimumNormIdentityFeatures b) (coreParameters identityInitialState)
        (minimumNormIdentityLabels b)) =
      {batchResidualGradient (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (coreParameters identityInitialState) 0} := by
    apply Set.range_eq_singleton
    intro b
    fin_cases b
    rfl
  rw [hrange, convexHull_singleton] at hmem
  exact hmem

/-- Сырой градиент остатка одного образца ненулевой при нулевых начальных весах. -/
theorem minimumNormIdentity_residualGradient_ne_zero :
    batchResidualGradient (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 ≠ 0 := by
  intro h
  have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 0) h
  rw [minimumNormIdentity_residualGradient_zero] at hcoord
  norm_num at hcoord

/-- Следовательно, точка минимальной нормы одного образца ненулевая. -/
theorem batchGradientMinimizer_minimumNormIdentity_ne_zero :
    batchGradientMinimizer minimumNormIdentityFeatures
      (coreParameters identityInitialState) minimumNormIdentityLabels ≠ 0 := by
  rw [batchGradientMinimizer_minimumNormIdentity]
  exact minimumNormIdentity_residualGradient_ne_zero

/-- Конкретный кандидат минимальной нормы под guard, с гипотетическими
абстрактными входами ledgerа, а не измерениями железа. -/
noncomputable def identityMinimumNormBatchStep : TrainState 2 0 0 0 0 :=
  batchMinimumNormTrainStep minimumNormIdentityFeatures minimumNormIdentityLabels
    identityInitialState (1 / 2) (1 / 4) none

/-- Положительная конкретная стоимость по силам при начальном объявленном бюджете. -/
theorem identityMinimumNormBatchStep_cost_feasible :
    0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ identityInitialState.res.budget := by
  change 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 2
  norm_num

/-- Кандидат из одного образца действительно принят и является полным
каноническим переходом на новом входе в текущем состоянии. -/
theorem identityMinimumNormBatchStep_eq_trainStep :
    identityMinimumNormBatchStep =
      trainStep identityInitialState (batchMinimumNormTrainInput
        minimumNormIdentityFeatures minimumNormIdentityLabels identityInitialState
          (1 / 2) (1 / 4) none) :=
  batchMinimumNormTrainStep_of_active minimumNormIdentityFeatures
    minimumNormIdentityLabels identityInitialState (1 / 2) (1 / 4) none
      identityMinimumNormBatchStep_cost_feasible

/-- Принятый конкретный шаг имеет фактические общие параметры минимальной нормы. -/
theorem coreParameters_identityMinimumNormBatchStep :
    coreParameters identityMinimumNormBatchStep =
      batchCommonNextParameters minimumNormIdentityFeatures
        (coreParameters identityInitialState) minimumNormIdentityLabels :=
  coreParameters_batchMinimumNormTrainStep minimumNormIdentityFeatures
    minimumNormIdentityLabels identityInitialState (1 / 2) (1 / 4) none
      identityMinimumNormBatchStep_cost_feasible

/-- У каждого образца батча из одного образца строгий фактический спуск CE. -/
theorem batchSampleCE_identityMinimumNormBatchStep_lt (b : Fin 1) :
    batchSampleCE minimumNormIdentityFeatures minimumNormIdentityLabels b
      identityMinimumNormBatchStep <
    batchSampleCE minimumNormIdentityFeatures minimumNormIdentityLabels b
      identityInitialState :=
  batchSampleCE_batchMinimumNormTrainStep_lt minimumNormIdentityFeatures
    minimumNormIdentityLabels identityInitialState (1 / 2) (1 / 4) none
      identityMinimumNormBatchStep_cost_feasible
      batchGradientMinimizer_minimumNormIdentity_ne_zero b

/-- Фактический средний CE одного образца строго убывает, что наследуется от
общего аргумента строгой суммы, а не от численной оценки экспоненты. -/
theorem batchCEObjective_identityMinimumNormBatchStep_lt :
    batchCEObjective minimumNormIdentityFeatures minimumNormIdentityLabels
      identityMinimumNormBatchStep <
    batchCEObjective minimumNormIdentityFeatures minimumNormIdentityLabels
      identityInitialState :=
  batchCEObjective_batchMinimumNormTrainStep_lt minimumNormIdentityFeatures
    minimumNormIdentityLabels identityInitialState (1 / 2) (1 / 4) none
      identityMinimumNormBatchStep_cost_feasible
      batchGradientMinimizer_minimumNormIdentity_ne_zero

/-- Принятый шаг одного образца добавляет только свою объявленную абстрактную
стоимость входа к существующему каноническому реестру flops; работа QP молча не включена. -/
theorem identityMinimumNormBatchStep_flops :
    identityMinimumNormBatchStep.res.flops =
      identityInitialState.res.flops + (1 / 2 : ℝ) :=
  batchMinimumNormTrainStep_flops_of_active minimumNormIdentityFeatures
    minimumNormIdentityLabels identityInitialState (1 / 2) (1 / 4) none
      identityMinimumNormBatchStep_cost_feasible

end Hagi.Contracts.BudgetedBatchCE
