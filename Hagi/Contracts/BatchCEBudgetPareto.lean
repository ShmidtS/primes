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

namespace Hagi.Contracts.BudgetedBatchCE

/-!
# BatchCEBudgetPareto

Бюджетный батчевый шаг CE по явной паре и гейт Парето по поточечному бюджету..
-/

set_option relaxedAutoImplicit false


open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Model.CEExpansion

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Явный вход по двум образцам, исполняемый через существующий общий гейт
текущего состояния.  Второй гейт или замещающее состояние не вводятся. -/
noncomputable def batchPairMinimumNormTrainStep
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  guardedBatchTrainStep X y
    (fun S => batchPairMinimumNormTrainInput X y S opCost opRisk write) S

/-- Явная парная политика и прежняя политика минимальной нормы дают одно и то
же полное состояние под гейтом, включая и принятие, и отказ. -/
theorem batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    batchPairMinimumNormTrainStep X y S opCost opRisk write =
      batchMinimumNormTrainStep X y S opCost opRisk write := by
  unfold batchPairMinimumNormTrainStep batchMinimumNormTrainStep
  apply congrArg (fun inputFor => guardedBatchTrainStep X y inputFor S)
  funext T
  exact batchPairMinimumNormTrainInput_eq_batchMinimumNormTrainInput
    X y T opCost opRisk write

/-- Неотрицательная допустимая стоимость допускает явного парного кандидата
через старую теорему принятия для минимальной нормы. -/
theorem batchPairMinimumNormTrainStep_of_active
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    batchPairMinimumNormTrainStep X y S opCost opRisk write =
      trainStep S (batchPairMinimumNormTrainInput X y S opCost opRisk write) := by
  calc
    batchPairMinimumNormTrainStep X y S opCost opRisk write =
        batchMinimumNormTrainStep X y S opCost opRisk write :=
      batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep
        X y S opCost opRisk write
    _ = trainStep S (batchMinimumNormTrainInput X y S opCost opRisk write) :=
      batchMinimumNormTrainStep_of_active X y S opCost opRisk write hcost
    _ = trainStep S (batchPairMinimumNormTrainInput X y S opCost opRisk write) := by
      rw [batchPairMinimumNormTrainInput_eq_batchMinimumNormTrainInput]

/-- Неудача стоимостной стороны общего гейта отклоняет всего парного
кандидата — в точности как исходного кандидата с минимальной нормой. -/
theorem batchPairMinimumNormTrainStep_of_inactive
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : ¬ (0 ≤ opCost ∧ opCost ≤ S.res.budget)) :
    batchPairMinimumNormTrainStep X y S opCost opRisk write = S := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact batchMinimumNormTrainStep_of_inactive X y S opCost opRisk write hcost

/-- CE каждого образца пары не возрастает под полным переходом под гейтом. -/
theorem batchSampleCE_batchPairMinimumNormTrainStep_le
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (b : Fin 2) :
    batchSampleCE X y b (batchPairMinimumNormTrainStep X y S opCost opRisk write) ≤
      batchSampleCE X y b S := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact batchSampleCE_batchMinimumNormTrainStep_le X y S opCost opRisk write b

/-- Явный парный переход не увеличивает фактический средний CE поданного батча. -/
theorem batchCEObjective_batchPairMinimumNormTrainStep_le
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    batchCEObjective X y (batchPairMinimumNormTrainStep X y S opCost opRisk write) ≤
      batchCEObjective X y S := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact batchCEObjective_batchMinimumNormTrainStep_le X y S opCost opRisk write

/-- Парный переход наследует каноническое сохранение неотрицательного бюджета. -/
theorem batchPairMinimumNormTrainStep_budget_nonneg
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (hbudget : 0 ≤ S.res.budget) :
    0 ≤ (batchPairMinimumNormTrainStep X y S opCost opRisk write).res.budget := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact batchMinimumNormTrainStep_budget_nonneg
    X y S opCost opRisk write hbudget

/-- Парный переход сохраняет сохранённую внешнюю телеметрию качества. -/
theorem qual_batchPairMinimumNormTrainStep
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (batchPairMinimumNormTrainStep X y S opCost opRisk write).qual = S.qual := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact qual_batchMinimumNormTrainStep X y S opCost opRisk write

/-- После принятия исполнение пары имеет прежние общие параметры минимальной
нормы.  Это то же обновление, а не дополнительный результат оптимизатора. -/
theorem coreParameters_batchPairMinimumNormTrainStep
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    coreParameters (batchPairMinimumNormTrainStep X y S opCost opRisk write) =
      batchCommonNextParameters X (coreParameters S) y := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact coreParameters_batchMinimumNormTrainStep X y S opCost opRisk write hcost

/-- При ненулевом прежнем минимизаторе принятый парный шаг строго уменьшает
CE каждого поданного образца. -/
theorem batchSampleCE_batchPairMinimumNormTrainStep_lt
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hω : batchGradientMinimizer X (coreParameters S) y ≠ 0) (b : Fin 2) :
    batchSampleCE X y b (batchPairMinimumNormTrainStep X y S opCost opRisk write) <
      batchSampleCE X y b S := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact batchSampleCE_batchMinimumNormTrainStep_lt
    X y S opCost opRisk write hcost hω b

/-- Те же посылки ненулевого минимизатора и принятия дают строгий спуск
фактического среднего CE для явного парного шага. -/
theorem batchCEObjective_batchPairMinimumNormTrainStep_lt
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hω : batchGradientMinimizer X (coreParameters S) y ≠ 0) :
    batchCEObjective X y (batchPairMinimumNormTrainStep X y S opCost opRisk write) <
      batchCEObjective X y S := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact batchCEObjective_batchMinimumNormTrainStep_lt
    X y S opCost opRisk write hcost hω

/-- Принятое исполнение пары прибавляет ровно поданную абстрактную `opCost`;
алгебраический двойственный выбор не утверждает физического сокращения флопов. -/
theorem batchPairMinimumNormTrainStep_flops_of_active
    (X : Fin 2 → Matrix V (Fin n) ℝ) (y : Fin 2 → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    (batchPairMinimumNormTrainStep X y S opCost opRisk write).res.flops =
      S.res.flops + opCost := by
  rw [batchPairMinimumNormTrainStep_eq_batchMinimumNormTrainStep]
  exact batchMinimumNormTrainStep_flops_of_active X y S opCost opRisk write hcost

/-- Принимать канонический батчевый переход, только если неотрицательная поданная стоимость
укладывается в объявленный бюджет и каждая компонента конечного батча не возрастает. -/
noncomputable def budgetedParetoBatchTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  guardedBatchTrainStep X y
    (fun S => batchTrainInput X y S opCost opRisk write) S

/-- В полностью допущенной ветви исполняется полный канонический переход. -/
theorem budgetedParetoBatchTrainStep_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
        batchSampleCE X y b S) :
    budgetedParetoBatchTrainStep X y S opCost opRisk write =
      batchTrainStep X y S opCost opRisk write := by
  exact ite_eq_left h

/-- Любое отклонённое бюджетное или поточечное условие возвращает всё входное состояние. -/
theorem budgetedParetoBatchTrainStep_of_inactive
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (h : ¬ ((0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
        batchSampleCE X y b S)) :
    budgetedParetoBatchTrainStep X y S opCost opRisk write = S := by
  exact ite_eq_right h

/-- Переход под гейтом сохраняет каждую компоненту CE поданного батча;
это отсутствие регрессии, а не строгий спуск и не гарантия для holdout. -/
theorem batchSampleCE_budgetedParetoBatchTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (b : Fin B) :
    batchSampleCE X y b (budgetedParetoBatchTrainStep X y S opCost opRisk write) ≤
      batchSampleCE X y b S := by
  by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
        batchSampleCE X y b S
  · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write h]
    exact h.2 b
  · rw [budgetedParetoBatchTrainStep_of_inactive X y S opCost opRisk write h]

/-- Фактический средний CE батча не может возрасти под гейтом поточечного бюджета. -/
theorem batchCEObjective_budgetedParetoBatchTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    batchCEObjective X y (budgetedParetoBatchTrainStep X y S opCost opRisk write) ≤
      batchCEObjective X y S := by
  by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
        batchSampleCE X y b S
  · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write h]
    exact batchCEObjective_batchTrainStep_le X y S opCost opRisk write
  · rw [budgetedParetoBatchTrainStep_of_inactive X y S opCost opRisk write h]

/-- Неотрицательный начальный объявленный бюджет остаётся неотрицательным; вето по
образцам даёт дополнительную причину остаться на месте, не нарушая инвариант. -/
theorem budgetedParetoBatchTrainStep_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hbudget : 0 ≤ S.res.budget) :
    0 ≤ (budgetedParetoBatchTrainStep X y S opCost opRisk write).res.budget := by
  by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
        batchSampleCE X y b S
  · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write h,
      batchTrainStep, trainStep_budget, batchTrainInput]
    exact sub_nonneg.mpr h.1.2
  · rw [budgetedParetoBatchTrainStep_of_inactive X y S opCost opRisk write h]
    exact hbudget

/-- Канонический шаг под гейтом сохраняет хранимую телеметрию, не смешивая её
с фактическим средним CE или с какой-либо из компонент CE образцов. -/
theorem qual_budgetedParetoBatchTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (budgetedParetoBatchTrainStep X y S opCost opRisk write).qual = S.qual := by
  by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
        batchSampleCE X y b S
  · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write h]
    exact qual_batchTrainStep X y S opCost opRisk write
  · rw [budgetedParetoBatchTrainStep_of_inactive X y S opCost opRisk write h]

end Hagi.Contracts.BudgetedBatchCE
