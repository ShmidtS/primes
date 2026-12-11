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

namespace Hagi.Contracts.BudgetedBatchCE

/-!
# BatchCEBudgetGuard
Гард батчевого CE с бюджетом: базовые факты о выборочном CE,
родовой охраняемый канонический переход и шаг в произвольном направлении.
-/

set_option relaxedAutoImplicit false


open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Model.CEExpansion

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Точный CE одной выборки внутри данного конечного батча, вычисленный на
фактических текущих параметрах хребта. -/
noncomputable def batchSampleCE (X : Fin B → Matrix V (Fin n) ℝ)
    (y : Fin B → V) (b : Fin B) (S : TrainState n a r c k) : ℝ :=
  Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S))

/-- Каждая выборка поставляет непустой словарь для CE с одной целью;
случаи пустого батча не притворяются, что у них есть выборка. -/
theorem batchSampleCE_nonneg (X : Fin B → Matrix V (Fin n) ℝ)
    (y : Fin B → V) (b : Fin B) (S : TrainState n a r c k) :
    0 ≤ batchSampleCE X y b S := by
  let _ : Nonempty V := ⟨y b⟩
  exact Hagi.Model.CEHeldout.ceOneHot_nonneg _ _

/-- Пустой батч сохраняет исходное соглашение о нуле. -/
theorem emptyBatchCEObjective_zero
    (X : Fin 0 → Matrix V (Fin n) ℝ) (y : Fin 0 → V)
    (S : TrainState n a r c k) : batchCEObjective X y S = 0 := by
  exact (empty_batch_convention X (coreParameters S) y).1

/-- Целевая функция — среднее арифметическое — неотрицательна при любом размере батча;
пустой батч обрабатывается без построения несуществующей цели. -/
theorem batchCEObjective_nonneg (X : Fin B → Matrix V (Fin n) ℝ)
    (y : Fin B → V) (S : TrainState n a r c k) :
    0 ≤ batchCEObjective X y S := by
  cases B with
  | zero => rw [emptyBatchCEObjective_zero]
  | succ B =>
      let _ : Nonempty V := ⟨y 0⟩
      exact Hagi.Contracts.BatchCETrajectory.batchLoss_nonneg
        X (coreParameters S) y

/-- Канонический батчевый шаг не увеличивает фактический средний CE без
дополнительной посылки о непустоте словаря. Положительный размах даёт непустой батч. -/
theorem batchCEObjective_batchTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    batchCEObjective X y (batchTrainStep X y S opCost opRisk write) ≤
      batchCEObjective X y S := by
  by_cases hR : batchRangeSquare X (coreParameters S) y = 0
  · rw [batchCEObjective_batchTrainStep_eq_of_rangeSquare_eq_zero
      X y S opCost opRisk write hR]
  · have hRpos : 0 < batchRangeSquare X (coreParameters S) y :=
      lt_of_le_of_ne (batchRangeSquare_nonneg X (coreParameters S) y)
        (Ne.symm hR)
    have hBpos : 0 < B :=
      batch_pos_of_rangeSquare_pos X (coreParameters S) y hRpos
    let _ : Nonempty V := ⟨y ⟨0, hBpos⟩⟩
    exact le_of_lt (batchCEObjective_batchTrainStep_lt
      X y S opCost opRisk write hRpos)

/-- Принимает зависящий от текущего состояния канонический переход только когда его
фактическая стоимость неотрицательна и по карману и CE каждой данной выборки
при полученных параметрах не растёт. При отказе возвращается `S`. -/
noncomputable def guardedBatchTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) : TrainState n a r c k :=
  if (0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (trainStep S (inputFor S)) ≤ batchSampleCE X y b S then
    trainStep S (inputFor S)
  else
    S

/-- Вход, допущенный по текущему состоянию, исполняется через `trainStep`. -/
theorem guardedBatchTrainStep_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k)
    (h : (0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (trainStep S (inputFor S)) ≤ batchSampleCE X y b S) :
    guardedBatchTrainStep X y inputFor S = trainStep S (inputFor S) := by
  exact ite_eq_left h

/-- В допущенной родовой ветке заявленный прирост книги затрат на операции
в точности равен поданной стоимости входа. -/
theorem guardedBatchTrainStep_flops_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k)
    (h : (0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (trainStep S (inputFor S)) ≤ batchSampleCE X y b S) :
    (guardedBatchTrainStep X y inputFor S).res.flops =
      S.res.flops + (inputFor S).opCost := by
  rw [guardedBatchTrainStep_of_active X y inputFor S h, trainStep_flops]

/-- Отклонённый вход текущего состояния оставляет всё состояние неизменным. -/
theorem guardedBatchTrainStep_of_inactive
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k)
    (h : ¬ ((0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧
      ∀ b, batchSampleCE X y b (trainStep S (inputFor S)) ≤
        batchSampleCE X y b S)) :
    guardedBatchTrainStep X y inputFor S = S := by
  exact ite_eq_right h

/-- Родовой гард не увеличивает фактический CE каждой данной выборки. -/
theorem batchSampleCE_guardedBatchTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) (b : Fin B) :
    batchSampleCE X y b (guardedBatchTrainStep X y inputFor S) ≤
      batchSampleCE X y b S := by
  by_cases h : (0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧
      ∀ b, batchSampleCE X y b (trainStep S (inputFor S)) ≤
        batchSampleCE X y b S
  · rw [guardedBatchTrainStep_of_active X y inputFor S h]
    exact h.2 b
  · rw [guardedBatchTrainStep_of_inactive X y inputFor S h]

/-- Усреднение охраняемых неравенств по компонентам доказывает отсутствие регрессии
среднего CE, включая соглашение о делении для пустого батча. -/
theorem batchCEObjective_guardedBatchTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) :
    batchCEObjective X y (guardedBatchTrainStep X y inputFor S) ≤
      batchCEObjective X y S := by
  by_cases h : (0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧
      ∀ b, batchSampleCE X y b (trainStep S (inputFor S)) ≤
        batchSampleCE X y b S
  · rw [guardedBatchTrainStep_of_active X y inputFor S h]
    unfold batchCEObjective batchLoss
    unfold Hagi.Probability.FiniteFamilyConfidence.empiricalMean
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg B)
    exact Finset.sum_le_sum (fun b _hb => h.2 b)
  · rw [guardedBatchTrainStep_of_inactive X y inputFor S h]

/-- Фактический канонический учёт сохраняет неотрицательный начальный бюджет. -/
theorem guardedBatchTrainStep_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) (hbudget : 0 ≤ S.res.budget) :
    0 ≤ (guardedBatchTrainStep X y inputFor S).res.budget := by
  by_cases h : (0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧
      ∀ b, batchSampleCE X y b (trainStep S (inputFor S)) ≤
        batchSampleCE X y b S
  · rw [guardedBatchTrainStep_of_active X y inputFor S h, trainStep_budget]
    exact sub_nonneg.mpr h.1.2
  · rw [guardedBatchTrainStep_of_inactive X y inputFor S h]
    exact hbudget

/-- Родовой охраняемый канонический шаг сохраняет внешнюю телеметрию качества. -/
theorem qual_guardedBatchTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (inputFor : TrainState n a r c k → TrainingInput n c)
    (S : TrainState n a r c k) :
    (guardedBatchTrainStep X y inputFor S).qual = S.qual := by
  by_cases h : (0 ≤ (inputFor S).opCost ∧ (inputFor S).opCost ≤ S.res.budget) ∧
      ∀ b, batchSampleCE X y b (trainStep S (inputFor S)) ≤
        batchSampleCE X y b S
  · rw [guardedBatchTrainStep_of_active X y inputFor S h,
      trainStep_quality_unchanged]
  · rw [guardedBatchTrainStep_of_inactive X y inputFor S h]

/-- Специализация в произвольном направлении существующего родового гарда,
зависящего от текущего состояния.  Второй гард или переход не
вводится; направление и все обучающие поля пересчитываются в `S`. -/
noncomputable def batchDirectionTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  guardedBatchTrainStep X y
    (fun S => batchDirectionTrainInput X y D S opCost opRisk write) S

/-- Родовой поточечный гард защищает каждую данную выборку, в том числе
когда тотализированный сертификат направления не выполняется и выбирает нулевую eta. -/
theorem batchSampleCE_batchDirectionTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (b : Fin B) :
    batchSampleCE X y b (batchDirectionTrainStep X y D S opCost opRisk write) ≤
      batchSampleCE X y b S :=
  batchSampleCE_guardedBatchTrainStep_le X y
    (fun S => batchDirectionTrainInput X y D S opCost opRisk write) S b

/-- Охраняемый переход в произвольном направлении не увеличивает фактический средний CE
данного батча, включая тотализированное соглашение о пустом батче. -/
theorem batchCEObjective_batchDirectionTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    batchCEObjective X y (batchDirectionTrainStep X y D S opCost opRisk write) ≤
      batchCEObjective X y S :=
  batchCEObjective_guardedBatchTrainStep_le X y
    (fun S => batchDirectionTrainInput X y D S opCost opRisk write) S

/-- Канонический учёт под существующим гардом сохраняет неотрицательный
начальный заявленный бюджет. -/
theorem batchDirectionTrainStep_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (hbudget : 0 ≤ S.res.budget) :
    0 ≤ (batchDirectionTrainStep X y D S opCost opRisk write).res.budget :=
  guardedBatchTrainStep_budget_nonneg X y
    (fun S => batchDirectionTrainInput X y D S opCost opRisk write) S hbudget

/-- Специализация в произвольном направлении сохраняет сохранённую внешнюю телеметрию
качества; это не утверждение, что обучение улучшает эту телеметрию. -/
theorem qual_batchDirectionTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (batchDirectionTrainStep X y D S opCost opRisk write).qual = S.qual :=
  qual_guardedBatchTrainStep X y
    (fun S => batchDirectionTrainInput X y D S opCost opRisk write) S

/-- Неотрицательная посильная стоимость и текущий сертификат об отрицательной
производной допускают канонического кандидата в произвольном направлении.  Строгий
спуск CE на уровне модели даёт посылку неувеличения для гарда. -/
theorem batchDirectionTrainStep_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0) :
    batchDirectionTrainStep X y D S opCost opRisk write =
      trainStep S (batchDirectionTrainInput X y D S opCost opRisk write) := by
  let _ : Nonempty (Fin B) := hcert.1
  apply guardedBatchTrainStep_of_active
  refine ⟨hcost, ?_⟩
  intro b
  change Hagi.ceOneHot (y b) (ceLogits (X b)
      (coreParameters (trainStep S
        (batchDirectionTrainInput X y D S opCost opRisk write)))) ≤
    Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S))
  rw [coreParameters_trainStep_batchDirectionTrainInput]
  exact (ceOneHot_batchDirectionNextParameters_lt
    X (coreParameters S) y (D S) hcert.2 b).le

/-- Невыполнение условия неотрицательной/посильной стоимости отклоняет кандидата
целиком через родовой гард, независимо от направления. -/
theorem batchDirectionTrainStep_of_inactive
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : ¬ (0 ≤ opCost ∧ opCost ≤ S.res.budget)) :
    batchDirectionTrainStep X y D S opCost opRisk write = S := by
  apply guardedBatchTrainStep_of_inactive
  intro h
  exact hcost h.1

/-- После допуска каноническое исполнение даёт в точности параметры
произвольного направления на уровне модели в том же текущем состоянии. -/
theorem coreParameters_batchDirectionTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0) :
    coreParameters (batchDirectionTrainStep X y D S opCost opRisk write) =
      batchDirectionNextParameters X (coreParameters S) y (D S) := by
  rw [batchDirectionTrainStep_of_active X y D S opCost opRisk write hcost hcert]
  exact coreParameters_trainStep_batchDirectionTrainInput
    X y D S opCost opRisk write

/-- При посильной стоимости и полном текущем сертификате фактический CE каждой
данной выборки строго убывает после охраняемого исполнения. -/
theorem batchSampleCE_batchDirectionTrainStep_lt
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0) (b : Fin B) :
    batchSampleCE X y b (batchDirectionTrainStep X y D S opCost opRisk write) <
      batchSampleCE X y b S := by
  let _ : Nonempty (Fin B) := hcert.1
  rw [batchDirectionTrainStep_of_active X y D S opCost opRisk write hcost hcert]
  change Hagi.ceOneHot (y b) (ceLogits (X b)
      (coreParameters (trainStep S
        (batchDirectionTrainInput X y D S opCost opRisk write)))) <
    Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S))
  rw [coreParameters_trainStep_batchDirectionTrainInput]
  exact ceOneHot_batchDirectionNextParameters_lt
    X (coreParameters S) y (D S) hcert.2 b

/-- Те же гипотезы о посильной стоимости и текущем сертификате дают строгий спуск
фактического среднего арифметического CE, перенесённый прямо из BatchCEDescent. -/
theorem batchCEObjective_batchDirectionTrainStep_lt
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0) :
    batchCEObjective X y (batchDirectionTrainStep X y D S opCost opRisk write) <
      batchCEObjective X y S := by
  let _ : Nonempty (Fin B) := hcert.1
  rw [batchDirectionTrainStep_of_active X y D S opCost opRisk write hcost hcert]
  rw [batchCEObjective, batchCEObjective,
    coreParameters_trainStep_batchDirectionTrainInput]
  exact batchLoss_batchDirectionNextParameters_lt
    X (coreParameters S) y (D S) hcert.2

/-- При неотрицательной посильной стоимости фактический охраняемый шаг в произвольном
направлении уменьшает CE каждой данной выборки не менее чем на её текущий локальный запас.
Без полного сертификата производной запас исчезает, а существующий родовой гард
по-прежнему даёт неувеличение; утверждения об откате всего состояния нет. -/
theorem batchSampleCE_batchDirectionTrainStep_le_margin
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) (b : Fin B) :
    batchSampleCE X y b (batchDirectionTrainStep X y D S opCost opRisk write) ≤
      batchSampleCE X y b S -
        batchDirectionMargin X (coreParameters S) y (D S) b := by
  by_cases hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0
  · let _ : Nonempty (Fin B) := hcert.1
    rw [batchDirectionTrainStep_of_active X y D S opCost opRisk write hcost hcert]
    change Hagi.ceOneHot (y b) (ceLogits (X b)
        (coreParameters (trainStep S
          (batchDirectionTrainInput X y D S opCost opRisk write)))) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S)) -
        batchDirectionMargin X (coreParameters S) y (D S) b
    rw [coreParameters_trainStep_batchDirectionTrainInput]
    exact ceOneHot_batchDirectionNextParameters_le_margin
      X (coreParameters S) y (D S) b
  · have hmargin : batchDirectionMargin X (coreParameters S) y (D S) b = 0 := by
      simp [batchDirectionMargin,
        batchDirectionSafeEta_eq_zero X (coreParameters S) y (D S) hcert]
    rw [hmargin, sub_zero]
    exact batchSampleCE_batchDirectionTrainStep_le
      X y D S opCost opRisk write b

/-- Фактический охраняемый шаг в произвольном направлении также уменьшает среднее
арифметическое CE не менее чем на среднее арифметическое текущих локальных запасов.
Та же посылка о посильной стоимости сохраняется единообразно; случаям нулевого
знаменателя и неудачного сертификата достаточно неувеличения. -/
theorem batchCEObjective_batchDirectionTrainStep_le_margin_sum
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    batchCEObjective X y (batchDirectionTrainStep X y D S opCost opRisk write) ≤
      batchCEObjective X y S -
        (∑ b, batchDirectionMargin X (coreParameters S) y (D S) b) / (B : ℝ) := by
  by_cases hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0
  · let _ : Nonempty (Fin B) := hcert.1
    rw [batchDirectionTrainStep_of_active X y D S opCost opRisk write hcost hcert]
    rw [batchCEObjective, batchCEObjective,
      coreParameters_trainStep_batchDirectionTrainInput]
    exact batchLoss_batchDirectionNextParameters_le_margin_sum
      X (coreParameters S) y (D S)
  · have hsum : (∑ b, batchDirectionMargin X (coreParameters S) y (D S) b) = 0 := by
      apply Finset.sum_eq_zero
      intro b _hb
      simp [batchDirectionMargin,
        batchDirectionSafeEta_eq_zero X (coreParameters S) y (D S) hcert]
    rw [hsum, zero_div, sub_zero]
    exact batchCEObjective_batchDirectionTrainStep_le
      X y D S opCost opRisk write

/-- Принятое исполнение в произвольном направлении добавляет в точности абстрактную
поданную стоимость `opCost`; выбор направления, проверки сертификата и вычисление CE
не включаются в этот заявленный прирост книги молча. -/
theorem batchDirectionTrainStep_flops_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0) :
    (batchDirectionTrainStep X y D S opCost opRisk write).res.flops =
      S.res.flops + opCost := by
  rw [batchDirectionTrainStep_of_active X y D S opCost opRisk write hcost hcert,
    trainStep_flops]
  rfl

/-- Без полного текущего сертификата шаг в произвольном направлении сохраняет веса
хребта в обеих ветках гарда.  Допущенный кандидат с нулевой eta всё же может
обновить состояние оптимизатора и потратить свою поданную стоимость; здесь не
утверждается ни откат всего состояния, ни нетронутость бюджета. -/
theorem coreParameters_batchDirectionTrainStep_eq_of_not_certificate
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcert : ¬ (Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0)) :
    coreParameters (batchDirectionTrainStep X y D S opCost opRisk write) =
      coreParameters S := by
  by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b
        (trainStep S (batchDirectionTrainInput X y D S opCost opRisk write)) ≤
      batchSampleCE X y b S
  · rw [batchDirectionTrainStep, guardedBatchTrainStep_of_active X y
      (fun S => batchDirectionTrainInput X y D S opCost opRisk write) S h,
      coreParameters_trainStep_batchDirectionTrainInput]
    exact batchDirectionNextParameters_eq_zero
      X (coreParameters S) y (D S) hcert
  · rw [batchDirectionTrainStep, guardedBatchTrainStep_of_inactive X y
      (fun S => batchDirectionTrainInput X y D S opCost opRisk write) S h]

/-!
## Параметрические мосты (SoftmaxHead) обёрток

Обёртки переформулируют утверждения ядра о CE на параметрическом
`Hagi.Model.SoftmaxHead`; двойники нижних оценок `_param`, дублирующие
`batchSampleCE_nonneg` / `batchCEObjective_nonneg`, не переформулируются.
-/

/-- Мост по определению: CE обёртки на выборку — это параметрический `headCE`
в `LogitMap.ident` на основных логитах состояния. -/
theorem batchSampleCE_param (X : Fin B → Matrix V (Fin n) ℝ)
    (y : Fin B → V) (b : Fin B) (S : TrainState n a r c k) :
    batchSampleCE X y b S =
      Hagi.Model.SoftmaxHead.headCE .ident (y b)
        (ceLogits (X b) (coreParameters S)) := rfl

end Hagi.Contracts.BudgetedBatchCE
