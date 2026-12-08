import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Unified.StepContract
import Hagi.Contracts.BatchCEBudgetPareto

/-!
# Неотрицательный контракт для guarded-перехода батча Парето

Реальный guard по бюджету и поточечному CE допускает как принятые шаги
обучения, так и удержания полного состояния. Этот адаптер записывает CE,
риск и дельты ресурсного бюджета supplied-батча в обычный неотрицательный `StepContract`.
Стоимость операции и риск — абстрактные supplied-входы, а не физические
измерения. Здесь ничто не подменяет CE сохранённой телеметрией или нормами
параметров и не утверждает holdout/оптимальный результат обучения.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.BudgetedParetoStepContract

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BudgetedBatchCE
open Hagi.Unified.StepCert

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Реальное уменьшение CE, приращение риска и расход ресурсного бюджета
бюджетированного шага Парето. Нужен только неотрицательный supplied-прирост риска:
существующий guard стоимости отклоняет отрицательную или непосильную стоимость, а
удержания законно имеют все три дельты, равные нулю. -/
noncomputable def budgetedParetoStepContract
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (hOpRisk : 0 ≤ opRisk) :
    StepContract where
  decrease :=
    batchCEObjective X y S -
      batchCEObjective X y (budgetedParetoBatchTrainStep X y S opCost opRisk write)
  riskCost :=
    (budgetedParetoBatchTrainStep X y S opCost opRisk write).saf.risk - S.saf.risk
  budgetSpend :=
    S.res.budget - (budgetedParetoBatchTrainStep X y S opCost opRisk write).res.budget
  hDecreasePos := sub_nonneg.mpr
    (batchCEObjective_budgetedParetoBatchTrainStep_le X y S opCost opRisk write)
  hRiskNonneg := by
    classical
    by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
        batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
          batchSampleCE X y b S
    · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write h,
        batchTrainStep, trainStep_risk, batchTrainInput]
      linarith
    · rw [budgetedParetoBatchTrainStep_of_inactive X y S opCost opRisk write h]
      simp
  hBudgetNonneg := by
    classical
    by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
        batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
          batchSampleCE X y b S
    · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write h,
        batchTrainStep, trainStep_budget, batchTrainInput]
      linarith [h.1.1]
    · rw [budgetedParetoBatchTrainStep_of_inactive X y S opCost opRisk write h]
      simp

end Hagi.Contracts.BudgetedParetoStepContract
