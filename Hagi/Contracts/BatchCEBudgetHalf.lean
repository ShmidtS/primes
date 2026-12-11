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

namespace Hagi.Contracts.BudgetedBatchCE

/-!
# BatchCEBudgetHalf

Батчевый CE с бюджетом: шаги половинного окна и минимальной нормы под гейтом.
-/

set_option relaxedAutoImplicit false


open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Model.CEExpansion

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Произвольное направление в текущем состоянии с общим окном половинного запаса,
вычисленным до любого кэпа, как вход того же существующего охраняемого канонического перехода. -/
noncomputable def batchDirectionHalfTrainInput
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainingInput n c where
  grad j := (-D S).ofLp j
  eta := batchDirectionHalfEta X (coreParameters S) y (D S)
  opCost := opCost
  opRisk := opRisk
  write := write

/-- Каноническое исполнение входа с окном половинного запаса даёт в точности его
обновление направления на уровне модели в том же текущем состоянии. -/
theorem coreParameters_trainStep_batchDirectionHalfTrainInput
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    coreParameters (trainStep S
      (batchDirectionHalfTrainInput X y D S opCost opRisk write)) =
      batchDirectionHalfNextParameters X (coreParameters S) y (D S) := by
  apply PiLp.ext
  intro j
  change S.model.weights j -
      batchDirectionHalfEta X (coreParameters S) y (D S) * (-D S).ofLp j =
    S.model.weights j + batchDirectionHalfEta X (coreParameters S) y (D S) *
      (D S).ofLp j
  change S.model.weights j -
      batchDirectionHalfEta X (coreParameters S) y (D S) * -(D S).ofLp j =
    S.model.weights j + batchDirectionHalfEta X (coreParameters S) y (D S) *
      (D S).ofLp j
  ring

/-- Исполняет кандидата с окном половинного запаса через существующий общий гейт,
а не через новый предикат приёма или альтернативное обновление состояния. -/
noncomputable def batchDirectionHalfTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  guardedBatchTrainStep X y
    (fun S => batchDirectionHalfTrainInput X y D S opCost opRisk write) S

/-- Неотрицательная допустимая текущая стоимость и полный сертификат производной
заставляют общий гейт принять более сильного кандидата с окном половинного запаса. -/
theorem batchDirectionHalfTrainStep_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0) :
    batchDirectionHalfTrainStep X y D S opCost opRisk write =
      trainStep S (batchDirectionHalfTrainInput X y D S opCost opRisk write) := by
  let _ : Nonempty (Fin B) := hcert.1
  apply guardedBatchTrainStep_of_active
  refine ⟨hcost, ?_⟩
  intro b
  change Hagi.ceOneHot (y b) (ceLogits (X b)
      (coreParameters (trainStep S
        (batchDirectionHalfTrainInput X y D S opCost opRisk write)))) ≤
    Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S))
  rw [coreParameters_trainStep_batchDirectionHalfTrainInput]
  exact (ceOneHot_batchDirectionHalfNextParameters_lt
    X (coreParameters S) y (D S) hcert.2 b).le

/-- Каждый реальный охраняемый преемник с окном половинного запаса не увеличивает CE
по образцам, включая тотализированные случаи пустого батча и отклонённого кандидата. -/
theorem batchSampleCE_batchDirectionHalfTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (b : Fin B) :
    batchSampleCE X y b (batchDirectionHalfTrainStep X y D S opCost opRisk write) ≤
      batchSampleCE X y b S :=
  batchSampleCE_guardedBatchTrainStep_le X y
    (fun S => batchDirectionHalfTrainInput X y D S opCost opRisk write) S b

theorem batchCEObjective_batchDirectionHalfTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    batchCEObjective X y (batchDirectionHalfTrainStep X y D S opCost opRisk write) ≤
      batchCEObjective X y S :=
  batchCEObjective_guardedBatchTrainStep_le X y
    (fun S => batchDirectionHalfTrainInput X y D S opCost opRisk write) S

theorem batchDirectionHalfTrainStep_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (hbudget : 0 ≤ S.res.budget) :
    0 ≤ (batchDirectionHalfTrainStep X y D S opCost opRisk write).res.budget :=
  guardedBatchTrainStep_budget_nonneg X y
    (fun S => batchDirectionHalfTrainInput X y D S opCost opRisk write) S hbudget

/-- При законной текущей стоимости фактическое исполнение понижает CE каждого образца
минимум на полный новый квадратичный запас. Неудачный сертификат производной
обнуляет запас, но сам по себе не утверждает удержание всего TrainState. -/
theorem batchSampleCE_batchDirectionHalfTrainStep_le_quadraticMargin
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) (b : Fin B) :
    batchSampleCE X y b (batchDirectionHalfTrainStep X y D S opCost opRisk write) ≤
      batchSampleCE X y b S -
        batchDirectionQuadraticMargin X (coreParameters S) y (D S)
          (batchDirectionHalfEta X (coreParameters S) y (D S)) b := by
  by_cases hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0
  · let _ : Nonempty (Fin B) := hcert.1
    rw [batchDirectionHalfTrainStep_of_active X y D S opCost opRisk write hcost hcert]
    change Hagi.ceOneHot (y b) (ceLogits (X b)
        (coreParameters (trainStep S
          (batchDirectionHalfTrainInput X y D S opCost opRisk write)))) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S)) -
        batchDirectionQuadraticMargin X (coreParameters S) y (D S)
          (batchDirectionHalfEta X (coreParameters S) y (D S)) b
    rw [coreParameters_trainStep_batchDirectionHalfTrainInput]
    exact ceOneHot_batchDirectionHalfNextParameters_le_quadraticMargin
      X (coreParameters S) y (D S) b
  · have hmargin :
        batchDirectionQuadraticMargin X (coreParameters S) y (D S)
          (batchDirectionHalfEta X (coreParameters S) y (D S)) b = 0 := by
      simp [batchDirectionQuadraticMargin,
        batchDirectionHalfEta_eq_zero X (coreParameters S) y (D S) hcert]
    rw [hmargin, sub_zero]
    exact batchSampleCE_batchDirectionHalfTrainStep_le
      X y D S opCost opRisk write b

theorem batchCEObjective_batchDirectionHalfTrainStep_le_quadraticMargin_sum
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    batchCEObjective X y (batchDirectionHalfTrainStep X y D S opCost opRisk write) ≤
      batchCEObjective X y S -
        (∑ b, batchDirectionQuadraticMargin X (coreParameters S) y (D S)
          (batchDirectionHalfEta X (coreParameters S) y (D S)) b) / (B : ℝ) := by
  by_cases hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0
  · let _ : Nonempty (Fin B) := hcert.1
    rw [batchDirectionHalfTrainStep_of_active X y D S opCost opRisk write hcost hcert]
    rw [batchCEObjective, batchCEObjective,
      coreParameters_trainStep_batchDirectionHalfTrainInput]
    exact batchLoss_batchDirectionHalfNextParameters_le_quadraticMargin_sum
      X (coreParameters S) y (D S)
  · have hsum :
        (∑ b, batchDirectionQuadraticMargin X (coreParameters S) y (D S)
          (batchDirectionHalfEta X (coreParameters S) y (D S)) b) = 0 := by
      apply Finset.sum_eq_zero
      intro b _hb
      simp [batchDirectionQuadraticMargin,
        batchDirectionHalfEta_eq_zero X (coreParameters S) y (D S) hcert]
    rw [hsum, zero_div, sub_zero]
    exact batchCEObjective_batchDirectionHalfTrainStep_le
      X y D S opCost opRisk write

/-- Принятый переход с окном половинного запаса имеет тот же объявленный абстрактный
прирост стоимости, что и канонический переход. Проверки селекции и гейта в этот
прирост не входят. -/
theorem batchDirectionHalfTrainStep_flops_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hcert : Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0) :
    (batchDirectionHalfTrainStep X y D S opCost opRisk write).res.flops =
      S.res.flops + opCost := by
  rw [batchDirectionHalfTrainStep_of_active X y D S opCost opRisk write hcost hcert,
    trainStep_flops]
  rfl

/-- Без сертификата производной окно половинного запаса всё равно оставляет
параметры остова неизменными в обеих ветвях гейта. Оптимизатор, память и
объявленный реестр не обязаны быть неизменными, если принят кандидат с нулевой eta. -/
theorem coreParameters_batchDirectionHalfTrainStep_eq_of_not_certificate
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (D : TrainState n a r c k → EuclideanSpace ℝ (Fin n))
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcert : ¬ (Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) (coreParameters S) (y b) (D S) < 0)) :
    coreParameters (batchDirectionHalfTrainStep X y D S opCost opRisk write) =
      coreParameters S := by
  by_cases h : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b
        (trainStep S (batchDirectionHalfTrainInput X y D S opCost opRisk write)) ≤
      batchSampleCE X y b S
  · rw [batchDirectionHalfTrainStep, guardedBatchTrainStep_of_active X y
      (fun S => batchDirectionHalfTrainInput X y D S opCost opRisk write) S h,
      coreParameters_trainStep_batchDirectionHalfTrainInput]
    exact batchDirectionHalfNextParameters_eq_zero
      X (coreParameters S) y (D S) hcert
  · rw [batchDirectionHalfTrainStep, guardedBatchTrainStep_of_inactive X y
      (fun S => batchDirectionHalfTrainInput X y D S opCost opRisk write) S h]

/-- Кандидат минимальной нормы использует существующий гейт текущего состояния;
второй предикат приёма или альтернативный переход состояния не вводится. -/
noncomputable def batchMinimumNormTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  guardedBatchTrainStep X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S

/-- Неотрицательная допустимая стоимость допускает канонического кандидата
минимальной нормы: сравнение минимальной нормы уже даёт CE каждой компоненты. -/
theorem batchMinimumNormTrainStep_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    batchMinimumNormTrainStep X y S opCost opRisk write =
      trainStep S (batchMinimumNormTrainInput X y S opCost opRisk write) := by
  apply guardedBatchTrainStep_of_active
  refine ⟨hcost, ?_⟩
  intro b
  change Hagi.ceOneHot (y b) (ceLogits (X b)
      (coreParameters (trainStep S
        (batchMinimumNormTrainInput X y S opCost opRisk write)))) ≤
    Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S))
  rw [coreParameters_trainStep_batchMinimumNormTrainInput]
  exact ceOneHot_batchCommonNextParameters_le X (coreParameters S) y b

/-- Неудача конъюнкции неотрицательной/допустимой стоимости отклоняет кандидата целиком
и возвращает полное старое состояние. -/
theorem batchMinimumNormTrainStep_of_inactive
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : ¬ (0 ≤ opCost ∧ opCost ≤ S.res.budget)) :
    batchMinimumNormTrainStep X y S opCost opRisk write = S := by
  apply guardedBatchTrainStep_of_inactive
  intro h
  exact hcost h.1

/-- Охраняемый переход минимальной нормы не увеличивает CE каждого заданного образца,
независимо от того, принят он или отклонён. -/
theorem batchSampleCE_batchMinimumNormTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (b : Fin B) :
    batchSampleCE X y b (batchMinimumNormTrainStep X y S opCost opRisk write) ≤
      batchSampleCE X y b S :=
  batchSampleCE_guardedBatchTrainStep_le X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S b

/-- Охраняемый переход минимальной нормы не увеличивает фактический средний CE
заданного батча, включая тотализированное соглашение для пустого батча. -/
theorem batchCEObjective_batchMinimumNormTrainStep_le
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    batchCEObjective X y (batchMinimumNormTrainStep X y S opCost opRisk write) ≤
      batchCEObjective X y S :=
  batchCEObjective_guardedBatchTrainStep_le X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S

/-- Канонический учёт под существующим гейтом сохраняет неотрицательный
начальный объявленный бюджет. -/
theorem batchMinimumNormTrainStep_budget_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (hbudget : 0 ≤ S.res.budget) :
    0 ≤ (batchMinimumNormTrainStep X y S opCost opRisk write).res.budget :=
  guardedBatchTrainStep_budget_nonneg X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S hbudget

/-- Специализация минимальной нормы сохраняет внешнюю телеметрию качества. -/
theorem qual_batchMinimumNormTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (batchMinimumNormTrainStep X y S opCost opRisk write).qual = S.qual :=
  qual_guardedBatchTrainStep X y
    (fun S => batchMinimumNormTrainInput X y S opCost opRisk write) S

/-- После принятого охраняемого шага фактические текущие параметры остова
равны в точности общему обновлению минимальной нормы. -/
theorem coreParameters_batchMinimumNormTrainStep
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    coreParameters (batchMinimumNormTrainStep X y S opCost opRisk write) =
      batchCommonNextParameters X (coreParameters S) y := by
  rw [batchMinimumNormTrainStep_of_active X y S opCost opRisk write hcost]
  exact coreParameters_trainStep_batchMinimumNormTrainInput
    X y S opCost opRisk write

/-- В точке ненулевой минимальной нормы принятый охраняемый шаг строго
понижает CE каждого заданного образца по фактическому сравнению минимальной нормы. -/
theorem batchSampleCE_batchMinimumNormTrainStep_lt
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hω : batchGradientMinimizer X (coreParameters S) y ≠ 0) (b : Fin B) :
    batchSampleCE X y b (batchMinimumNormTrainStep X y S opCost opRisk write) <
      batchSampleCE X y b S := by
  rw [batchMinimumNormTrainStep_of_active X y S opCost opRisk write hcost]
  change Hagi.ceOneHot (y b) (ceLogits (X b)
      (coreParameters (trainStep S
        (batchMinimumNormTrainInput X y S opCost opRisk write)))) <
    Hagi.ceOneHot (y b) (ceLogits (X b) (coreParameters S))
  rw [coreParameters_trainStep_batchMinimumNormTrainInput]
  exact ceOneHot_batchCommonNextParameters_lt X (coreParameters S) y hω b

/-- Строгое поточечное убывание и положительный конечный знаменатель дают строгое
убывание фактического среднего CE; при нулевом направлении строгое утверждение не делается. -/
theorem batchCEObjective_batchMinimumNormTrainStep_lt
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget)
    (hω : batchGradientMinimizer X (coreParameters S) y ≠ 0) :
    batchCEObjective X y (batchMinimumNormTrainStep X y S opCost opRisk write) <
      batchCEObjective X y S := by
  let _ : Nonempty (Fin B) :=
    nonempty_fin_batch_of_minimizer_ne_zero X (coreParameters S) y hω
  obtain ⟨b0⟩ := (inferInstance : Nonempty (Fin B))
  let _ : Nonempty V := ⟨y b0⟩
  have hB : 0 < B := by
    by_contra h
    have hB0 : B = 0 := Nat.eq_zero_of_not_pos h
    subst B
    exact Fin.elim0 b0
  unfold batchCEObjective batchLoss
  unfold Hagi.Probability.FiniteFamilyConfidence.empiricalMean
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hB)
  exact Finset.sum_lt_sum
    (fun b _hb =>
      (batchSampleCE_batchMinimumNormTrainStep_lt
        X y S opCost opRisk write hcost hω b).le)
    ⟨b0, Finset.mem_univ b0,
      batchSampleCE_batchMinimumNormTrainStep_lt
        X y S opCost opRisk write hcost hω b0⟩

/-- Принятый охраняемый шаг минимальной нормы добавляет в канонический объявленный реестр
flops в точности абстрактную стоимость заданной операции. -/
theorem batchMinimumNormTrainStep_flops_of_active
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hcost : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    (batchMinimumNormTrainStep X y S opCost opRisk write).res.flops =
      S.res.flops + opCost := by
  rw [batchMinimumNormTrainStep_of_active X y S opCost opRisk write hcost,
    trainStep_flops]
  rfl

end Hagi.Contracts.BudgetedBatchCE
