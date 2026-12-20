/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Contracts.ObjectiveTrajectory
import Hagi.Unified.ParetoExecution
import Natural
import Hagi.Contracts.BatchCEBudgetExpanded
import Hagi.Contracts.BatchCEBudgetHalf


/-!
# Сохраняющий функцию рост батчевого CE с точными счётчиками ёмкости

Здесь же находятся выбор кандидатов роста, выход по допуску, конечный открытый цикл
и проверка совместимости тактик Natural с доказательствами: выбор, цикл и
проверка — в `Hagi.Contracts.BatchCEGrowthSelection`.
-/
/-
Сохраняющий функцию рост с явной ёмкостью и точным узким отказом.
Зависимый батч-носитель хранит данные с их фактической текущей шириной. Его
логические счётчики скалярных ячеек включают сохранённый новый блок признаков, а
счётчик операций — это точная стоимость защиты с приведением Nat. Эти счётчики
не утверждают физические байты, память CUDA, задержку или глобально оптимальную архитектуру.
-/

namespace Hagi.Contracts.BatchCEGrowth

open Hagi.Contracts.BatchCEStep Hagi.Contracts.CEStep
open Hagi.Contracts.BudgetedBatchCE Hagi.Model.BatchCEDescent
open Hagi.Model.CEExpansion Hagi.State Hagi.Model

/-- Текущий батч, модель и оптимизатор одной явно ограниченной ширины. -/
structure BoundedBatchState (V : Type) [Fintype V]
    (B a r c k capacity : ℕ) where
  width : ℕ
  features : Fin B → Matrix V (Fin width) ℝ
  labels : Fin B → V
  state : TrainState width a r c k
  width_le_capacity : width ≤ capacity

/-- Логические скалярные ячейки в сохранённом кэше признаков батча данной ширины. -/
def featurePayloadCells (B : ℕ) (V : Type) [Fintype V] (width : ℕ) : ℕ :=
  expandedFeatureEvaluationCount B V * width

/-- Новые ячейки параметров/моментов плюс новые сохранённые ячейки признаков после одной ширины. -/
def growthMemoryIncrement (B : ℕ) (V : Type) [Fintype V] : ℕ :=
  expandedStateCoefficients + expandedFeatureEvaluationCount B V

/-- Операции, объявленные для охраняемого расширенного полушага со стоимостью Nat. -/
def growthOperations (B : ℕ) (V : Type) [Fintype V] (trainingCost : ℕ) : ℕ :=
  expandedFeatureEvaluationCount B V + trainingCost

/-- Полное допущение до построения какого-либо более широкого состояния.
Согласование стоимости Nat/Real явно выражено в четвёртой посылке. -/
def GrowthLegal (V : Type) [Fintype V] {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) : Prop :=
  S.width + 1 ≤ capacity ∧
    growthMemoryIncrement B V ≤ memoryLimit ∧
    growthOperations B V trainingCost ≤ operationLimit ∧
    ((growthOperations B V trainingCost : ℕ) : ℝ) ≤ S.state.res.budget ∧
    (Nonempty (Fin B) ∧ ∀ b,
      dirAction (expandedFeatures (S.features b) (Z b))
        (coreParameters (expandedTrainState S.state)) (S.labels b) D < 0)

private theorem growthLegal_expandedCost
    {V : Type} [Fintype V] {B a r c k capacity : ℕ}
    {S : BoundedBatchState V B a r c k capacity}
    {Z : Fin B → V → ℝ} {D : EuclideanSpace ℝ (Fin (S.width + 1))}
    {trainingCost memoryLimit operationLimit : ℕ}
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    0 ≤ (trainingCost : ℝ) ∧
      (expandedFeatureEvaluationCount B V : ℝ) + (trainingCost : ℝ) ≤
        S.state.res.budget := by
  refine ⟨by positivity, ?_⟩
  simpa only [growthOperations, Nat.cast_add] using h.2.2.2.1

/-- Фактическое более широкое состояние, допущенное полным сертификатом роста. -/
noncomputable def grownBatchState
    {V : Type} [Fintype V] {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    BoundedBatchState V B a r c k capacity where
  width := S.width + 1
  features := fun b => expandedFeatures (S.features b) (Z b)
  labels := S.labels
  state := expandedHalfTrainStep S.features S.labels Z D S.state
    (trainingCost : ℝ) opRisk write
  width_le_capacity := h.1

/-- Полная предпроверка даёт буквальный отказ старого состояния, а не расширение. -/
noncomputable def boundedGrowStep
    {V : Type} [Fintype V] {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    BoundedBatchState V B a r c k capacity := by
  classical
  exact if h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit then
    grownBatchState S Z D trainingCost memoryLimit operationLimit opRisk write h
  else S

variable {V : Type} [Fintype V] {B a r c k capacity : ℕ}
variable (S : BoundedBatchState V B a r c k capacity)
variable (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
variable (trainingCost memoryLimit operationLimit : ℕ)
variable (opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))

/-- Каждая добавленная ширина сохраняет ровно одну ячейку признаков на образец/класс. -/
theorem featurePayloadCells_succ (width : ℕ) :
    featurePayloadCells B V (width + 1) =
      featurePayloadCells B V width + expandedFeatureEvaluationCount B V := by
  simp [featurePayloadCells, Nat.mul_succ]

/-- Легальный ограниченный шаг по определению есть фактическое более широкое состояние батча. -/
theorem boundedGrowStep_of_legal
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write =
      grownBatchState S Z D trainingCost memoryLimit operationLimit opRisk write h := by
  unfold boundedGrowStep
  exact dite_eq_left h

/-- Любой отклонённый допуск сохраняет буквальную запись всего батча/состояния. -/
theorem boundedGrowStep_of_not_legal
    (h : ¬GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write = S := by
  unfold boundedGrowStep
  exact dite_eq_right h

/-- Один вызов политики либо сохраняет ширину, либо добавляет ровно одну координату. -/
theorem boundedGrowStep_width_le
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).width ≤
      S.width + 1 := by
  by_cases h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit
  · rw [boundedGrowStep_of_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]
    change S.width + 1 ≤ S.width + 1
    rfl
  · rw [boundedGrowStep_of_not_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]
    omega

/-- Преемник сохраняет инвариант ширины-ёмкости вызывающей стороны. -/
theorem boundedGrowStep_width_le_capacity :
    (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).width ≤
      capacity :=
  (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).width_le_capacity

/-- Допущенный батч имеет точный эмпирический спуск CE на каждом образце. -/
theorem batchSampleCE_boundedGrowStep_lt_of_legal
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) (b : Fin B) :
    batchSampleCE (boundedGrowStep S Z D trainingCost memoryLimit operationLimit
      opRisk write).features
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).labels b
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).state <
      batchSampleCE S.features S.labels b S.state := by
  rw [boundedGrowStep_of_legal S Z D trainingCost memoryLimit operationLimit opRisk write h]
  exact batchSampleCE_expandedHalfTrainStep_lt S.features S.labels Z D S.state
    (trainingCost : ℝ) opRisk write (growthLegal_expandedCost h) h.2.2.2.2 b

/-- Даже тотализованный отклонённый допуск не может увеличить эмпирический CE на образце. -/
theorem batchSampleCE_boundedGrowStep_le (b : Fin B) :
    batchSampleCE (boundedGrowStep S Z D trainingCost memoryLimit operationLimit
      opRisk write).features
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).labels b
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).state ≤
      batchSampleCE S.features S.labels b S.state := by
  by_cases h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit
  · exact (batchSampleCE_boundedGrowStep_lt_of_legal S Z D trainingCost memoryLimit
      operationLimit opRisk write h b).le
  · rw [boundedGrowStep_of_not_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]

/-- Полный допуск строго понижает фактический CE батча по среднему арифметическому. -/
theorem batchCEObjective_boundedGrowStep_lt_of_legal
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    batchCEObjective (boundedGrowStep S Z D trainingCost memoryLimit operationLimit
      opRisk write).features
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).labels
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).state <
      batchCEObjective S.features S.labels S.state := by
  have hstrict := batchSampleCE_boundedGrowStep_lt_of_legal S Z D trainingCost
    memoryLimit operationLimit opRisk write h
  obtain ⟨b0⟩ := h.2.2.2.2.1
  have hsum :
      (∑ b, batchSampleCE (boundedGrowStep S Z D trainingCost memoryLimit operationLimit
        opRisk write).features
          (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).labels b
          (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).state) <
        ∑ b, batchSampleCE S.features S.labels b S.state := by
    apply Finset.sum_lt_sum
    · intro b _hb
      exact (hstrict b).le
    · exact ⟨b0, Finset.mem_univ b0, hstrict b0⟩
  have hBnat : 0 < B := by
    simpa only [Fintype.card_fin] using Fintype.card_pos_iff.mpr ⟨b0⟩
  have hB : 0 < (B : ℝ) := by exact_mod_cast hBnat
  exact div_lt_div_of_pos_right hsum hB

/-- Эмпирический CE батча не возрастает, включая все отклонённые ветки и B=0. -/
theorem batchCEObjective_boundedGrowStep_le :
    batchCEObjective (boundedGrowStep S Z D trainingCost memoryLimit operationLimit
      opRisk write).features
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).labels
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).state ≤
      batchCEObjective S.features S.labels S.state := by
  by_cases h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit
  · exact (batchCEObjective_boundedGrowStep_lt_of_legal S Z D trainingCost memoryLimit
      operationLimit opRisk write h).le
  · rw [boundedGrowStep_of_not_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]

/-- Принятая работа гварда списывает точные объявленные единицы операций в реальные флопы. -/
theorem boundedGrowStep_flops_of_legal
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).state.res.flops =
      S.state.res.flops + (growthOperations B V trainingCost : ℝ) := by
  rw [boundedGrowStep_of_legal S Z D trainingCost memoryLimit operationLimit opRisk write h]
  simpa only [grownBatchState, growthOperations, Nat.cast_add] using
    expandedHalfTrainStep_flops_of_active S.features S.labels Z D S.state
      (trainingCost : ℝ) opRisk write (growthLegal_expandedCost h) h.2.2.2.2

/-- Принятая работа гварда вычитает точные объявленные единицы операций из реального бюджета. -/
theorem boundedGrowStep_budget_of_legal
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).state.res.budget =
      S.state.res.budget - (growthOperations B V trainingCost : ℝ) := by
  have hcost := growthLegal_expandedCost h
  have hbudget : (expandedFeatureEvaluationCount B V : ℝ) + (trainingCost : ℝ) ≤
      (expandedTrainState S.state).res.budget := by
    simpa only [expandedTrainState] using hcost.2
  have hactive := batchDirectionHalfTrainStep_of_active
    (fun b => expandedFeatures (S.features b) (Z b)) S.labels (fun _ => D)
    (expandedTrainState S.state) (expandedFeatureEvaluationCount B V + trainingCost)
    opRisk write ⟨add_nonneg (by positivity) hcost.1, hbudget⟩ h.2.2.2.2
  rw [boundedGrowStep_of_legal S Z D trainingCost memoryLimit operationLimit opRisk write h]
  change (expandedHalfTrainStep S.features S.labels Z D S.state
    (trainingCost : ℝ) opRisk write).res.budget =
      S.state.res.budget - (growthOperations B V trainingCost : ℝ)
  unfold expandedHalfTrainStep
  rw [hactive, trainStep_budget]
  simp only [batchDirectionHalfTrainInput, expandedTrainState,
    growthOperations, Nat.cast_add]

/-- Легальный ограниченный рост оставляет неотрицательный остаток реального бюджета вычислений. -/
theorem boundedGrowStep_budget_nonneg_of_legal
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    0 ≤ (boundedGrowStep S Z D trainingCost memoryLimit operationLimit
      opRisk write).state.res.budget := by
  rw [boundedGrowStep_budget_of_legal S Z D trainingCost memoryLimit operationLimit
    opRisk write h]
  have hb := h.2.2.2.1
  linarith

open Filter Topology

/-- Каждый ограниченный переход либо сохраняет ширину, либо добавляет ровно одну. -/
theorem boundedGrowStep_width_eq_or
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).width =
        S.width ∨
      (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).width =
        S.width + 1 := by
  by_cases h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit
  · right
    rw [boundedGrowStep_of_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]
    rfl
  · left
    rw [boundedGrowStep_of_not_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]

/-- Ширина не убывает при любом исходе допуска. -/
theorem boundedGrowStep_width_mono
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    S.width ≤
      (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).width := by
  rcases boundedGrowStep_width_eq_or S Z D trainingCost memoryLimit operationLimit
    opRisk write with h | h
  · rw [h]
  · rw [h]
    omega

/-- Легальный батч и его метки влекут положительное объявленное приращение операций. -/
theorem growthOperations_pos_of_legal
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ)
    (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit) :
    0 < growthOperations B V trainingCost := by
  obtain ⟨b0⟩ := h.2.2.2.2.1
  have hB : 0 < B := by
    simpa only [Fintype.card_fin] using Fintype.card_pos_iff.mpr ⟨b0⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨S.labels b0⟩
  unfold growthOperations expandedFeatureEvaluationCount
  exact Nat.add_pos_left (Nat.mul_pos hB hV) trainingCost

/-- Точное приращение на одну ширину равносильно полному гейту допуска. -/
theorem boundedGrowStep_legal_iff_width_succ
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    GrowthLegal V S Z D trainingCost memoryLimit operationLimit ↔
      (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write).width =
        S.width + 1 := by
  constructor
  · intro h
    rw [boundedGrowStep_of_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]
    rfl
  · intro hwidth
    by_cases h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit
    · exact h
    · rw [boundedGrowStep_of_not_legal S Z D trainingCost memoryLimit operationLimit
        opRisk write h] at hwidth
      omega

/-- Каждый переход сохраняет бюджет плюс накопленные объявленные операции. -/
theorem boundedGrowStep_budget_add_flops
    (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk
      write).state.res.budget +
        (boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk
          write).state.res.flops =
      S.state.res.budget + S.state.res.flops := by
  by_cases h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit
  · rw [boundedGrowStep_budget_of_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h, boundedGrowStep_flops_of_legal S Z D trainingCost memoryLimit
      operationLimit opRisk write h]
    ring
  · rw [boundedGrowStep_of_not_legal S Z D trainingCost memoryLimit operationLimit
      opRisk write h]

/-- Число индексов строго до `T`, в которых последовательность ширин растёт на единицу. -/
def widthIncrementCount (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | T + 1 => widthIncrementCount width T +
      if width (T + 1) = width T + 1 then 1 else 0

@[simp] theorem widthIncrementCount_zero (width : ℕ → ℕ) :
    widthIncrementCount width 0 = 0 := rfl

@[simp] theorem widthIncrementCount_succ (width : ℕ → ℕ) (T : ℕ) :
    widthIncrementCount width (T + 1) = widthIncrementCount width T +
      if width (T + 1) = width T + 1 then 1 else 0 := rfl

private theorem widthIncrementCount_add_initial_of_step
    (width : ℕ → ℕ)
    (hstep : ∀ t, width (t + 1) = width t ∨ width (t + 1) = width t + 1)
    (T : ℕ) :
    widthIncrementCount width T + width 0 = width T := by
  induction T with
  | zero => simp
  | succ T ih =>
      by_cases hinc : width (T + 1) = width T + 1
      · simp only [widthIncrementCount_succ, hinc, ite_true]
        omega
      · have hsame : width (T + 1) = width T := (hstep T).resolve_right hinc
        simp only [widthIncrementCount_succ, hinc, ite_false]
        omega

/-- Эмпирический средний CE состояния с шириной на его собственном батче. -/
noncomputable def growthObjective (S : BoundedBatchState V B a r c k capacity) : ℝ :=
  batchCEObjective S.features S.labels S.state

/-- Тотализованный CE батча неотрицателен, включая пустой батч. -/
theorem growthObjective_nonneg (S : BoundedBatchState V B a r c k capacity) :
    0 ≤ growthObjective S :=
  batchCEObjective_nonneg S.features S.labels S.state

/-- Признаки остатка «цель минус softmax», подаваемые в фактическом текущем состоянии. -/
noncomputable def residualFeatures {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity) : Fin B → V → ℝ :=
  fun b v => -(ceResidual (S.features b) (coreParameters S.state) (S.labels b) v)

/-- Единичное направление, меняющее только вновь добавленный коэффициент считывания. -/
noncomputable def residualDirection {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity) :
    EuclideanSpace ℝ (Fin (S.width + 1)) :=
  expandedParameters (0 : EuclideanSpace ℝ (Fin S.width)) 1

/-- Текущее остаточное направление имеет точное квадратичное действие на каждом образце. -/
theorem dirAction_residual_expandedParameters_zero_one
    {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : V → ℝ) (t : V)
    (hZ : ∀ v, Z v = -(ceResidual X θ t v)) :
    dirAction (expandedFeatures X Z) (expandedParameters θ 0) t
        (expandedParameters (0 : EuclideanSpace ℝ (Fin d)) 1) =
      -∑ v, (ceResidual X θ t v) ^ 2 := by
  have hzero : ceLogits (expandedFeatures X Z) (expandedParameters θ 0) =
      ceLogits X θ := by
    funext v
    simpa using ceLogits_expandedParameters X θ Z 0 v
  have hres : ceResidual (expandedFeatures X Z) (expandedParameters θ 0) t =
      ceResidual X θ t := by
    unfold ceResidual
    rw [hzero]
  have hdir (v : V) : ceLogits (expandedFeatures X Z)
      (expandedParameters (0 : EuclideanSpace ℝ (Fin d)) 1) v = Z v := by
    simpa [ceLogits, Matrix.mulVec, dotProduct] using
      ceLogits_expandedParameters X (0 : EuclideanSpace ℝ (Fin d)) Z 1 v
  unfold dirAction
  rw [hres]
  calc
    (∑ v, ceResidual X θ t v * ceLogits (expandedFeatures X Z)
        (expandedParameters (0 : EuclideanSpace ℝ (Fin d)) 1) v) =
        ∑ v, ceResidual X θ t v * Z v := by
      apply Finset.sum_congr rfl
      intro v _hv
      rw [hdir]
    _ = -∑ v, (ceResidual X θ t v) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _hv
      rw [hZ]
      ring

/-- Словарь минимум с двумя классами даёт положительную энергию остатка. -/
theorem residualEnergy_pos {V : Type} [Fintype V] [Nonempty V]
    [Fact (1 < Fintype.card V)] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V) :
    0 < ∑ v, (ceResidual X θ t v) ^ 2 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp Fact.out
  obtain ⟨v, hvt⟩ := exists_ne t
  have hp : 0 < ceResidual X θ t v := by
    simpa [ceResidual, hvt] using Hagi.Prelude.softDef_pos (ceLogits X θ) v
  exact Finset.sum_pos' (fun w _hw => sq_nonneg (ceResidual X θ t w))
    ⟨v, Finset.mem_univ v, sq_pos_of_pos hp⟩

/-- Явные ресурсные посылки делают остаточную политику легальной в этом состоянии. -/
theorem residualGrowthLegal {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} [Nonempty V]
    [Nonempty (Fin B)] [Fact (1 < Fintype.card V)]
    (S : BoundedBatchState V B a r c k capacity)
    (trainingCost memoryLimit operationLimit : ℕ)
    (hcap : S.width + 1 ≤ capacity)
    (hmem : growthMemoryIncrement B V ≤ memoryLimit)
    (hops : growthOperations B V trainingCost ≤ operationLimit)
    (hbudget : (growthOperations B V trainingCost : ℝ) ≤ S.state.res.budget) :
    GrowthLegal V S (residualFeatures S) (residualDirection S)
      trainingCost memoryLimit operationLimit := by
  refine ⟨hcap, hmem, hops, hbudget, inferInstance, ?_⟩
  intro b
  have haction := dirAction_residual_expandedParameters_zero_one
    (X := S.features b) (θ := coreParameters S.state)
    (Z := residualFeatures S b) (t := S.labels b)
    (fun v => rfl)
  rw [coreParameters_expandedTrainState, residualDirection, haction]
  exact neg_lt_zero.mpr (residualEnergy_pos (S.features b) (coreParameters S.state)
    (S.labels b))

/-- Допущенный остаточный шаг фактически обучает положительный новый вес считывания. -/
theorem coreParameters_residualGrowth_last_pos {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} [Nonempty V] [Nonempty (Fin B)]
    [Fact (1 < Fintype.card V)]
    (S : BoundedBatchState V B a r c k capacity)
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (h : GrowthLegal V S (residualFeatures S) (residualDirection S)
      trainingCost memoryLimit operationLimit) :
    0 < (coreParameters (grownBatchState S (residualFeatures S)
      (residualDirection S) trainingCost memoryLimit operationLimit opRisk write h).state).ofLp
        (Fin.last S.width) := by
  have hcost : 0 ≤ (trainingCost : ℝ) ∧
      (expandedFeatureEvaluationCount B V : ℝ) + (trainingCost : ℝ) ≤
        S.state.res.budget := by
    refine ⟨by positivity, ?_⟩
    simpa only [growthOperations, Nat.cast_add] using h.2.2.2.1
  have hbudget : (expandedFeatureEvaluationCount B V : ℝ) + trainingCost ≤
      (expandedTrainState S.state).res.budget := by
    simpa only [expandedTrainState] using hcost.2
  have hlast := coreParameters_expandedHalfTrainStep_last S.features S.labels
    (residualFeatures S) (residualDirection S) S.state (trainingCost : ℝ) opRisk write
    hcost h.2.2.2.2
  have heta := (batchDirectionHalfEta_pos_iff
    (fun b => expandedFeatures (S.features b) (residualFeatures S b))
    (coreParameters (expandedTrainState S.state)) S.labels (residualDirection S)).2
    h.2.2.2.2
  change 0 < (coreParameters (expandedHalfTrainStep S.features S.labels
    (residualFeatures S) (residualDirection S) S.state (trainingCost : ℝ) opRisk write)).ofLp
      (Fin.last S.width)
  rw [hlast]
  simpa [residualDirection, expandedParameters] using heta

section GrowthTrajectory

variable (S0 : BoundedBatchState V B a r c k capacity)
variable (Zs : ℕ → Fin B → V → ℝ)
variable (Ds : (t : ℕ) → (S : BoundedBatchState V B a r c k capacity) →
  EuclideanSpace ℝ (Fin (S.width + 1)))
variable (costs memoryCaps operationCaps : ℕ → ℕ)
variable (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ))

/-- Повторяющийся фактический ограниченный рост с признаками и направлениями текущей ширины. -/
noncomputable def growthPath
    (S0 : BoundedBatchState V B a r c k capacity)
    (Zs : ℕ → Fin B → V → ℝ)
    (Ds : (t : ℕ) → (S : BoundedBatchState V B a r c k capacity) →
      EuclideanSpace ℝ (Fin (S.width + 1)))
    (costs memoryCaps operationCaps : ℕ → ℕ)
    (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ)) :
    ℕ → BoundedBatchState V B a r c k capacity
  | 0 => S0
  | t + 1 => boundedGrowStep (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)
      (Zs t) (Ds t (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t))
      (costs t) (memoryCaps t) (operationCaps t) (risks t) (writes t)

@[simp] theorem growthPath_zero :
    growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes 0 = S0 := rfl

@[simp] theorem growthPath_succ (t : ℕ) :
    growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes (t + 1) =
      boundedGrowStep (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)
        (Zs t) (Ds t (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t))
        (costs t) (memoryCaps t) (operationCaps t) (risks t) (writes t) := rfl

/-- Один рекурсивный шаг не может уменьшить ширину. -/
theorem growthPath_width_step (t : ℕ) :
    (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width ≤
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes (t + 1)).width := by
  rw [growthPath_succ]
  exact boundedGrowStep_width_mono
    (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)
    (Zs t) (Ds t (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t))
    (costs t) (memoryCaps t) (operationCaps t) (risks t) (writes t)

/-- Ширина монотонна вдоль фактической траектории. -/
theorem growthPath_width_mono :
    Monotone (fun t =>
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width) :=
  monotone_nat_of_le_succ
    (growthPath_width_step S0 Zs Ds costs memoryCaps operationCaps risks writes)

/-- Каждое состояние траектории несёт исходную оценку ёмкости. -/
theorem growthPath_width_le_capacity (t : ℕ) :
    (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width ≤ capacity :=
  (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width_le_capacity

/-- Ограниченная монотонная натуральная ширина в итоге достигает конечного значения. -/
theorem growthPath_width_eventually_constant :
    ∃ width N, ∀ t ≥ N,
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width = width :=
  converges_of_monotone_of_bounded
    (growthPath_width_mono S0 Zs Ds costs memoryCaps operationCaps risks writes)
    (growthPath_width_le_capacity S0 Zs Ds costs memoryCaps operationCaps risks writes)

/-- Как только ширина постоянна, каждая последующая полная запись буквально неизменна.
Конечная ширина не обязана равняться ёмкости. -/
theorem growthPath_eventually_constant :
    ∃ N, ∀ t ≥ N, growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t =
      growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes N := by
  obtain ⟨width, N, hwidth⟩ := growthPath_width_eventually_constant
    S0 Zs Ds costs memoryCaps operationCaps risks writes
  refine ⟨N, ?_⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      have hnwidth :
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes (n + 1)).width =
            (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n).width := by
        rw [hwidth (n + 1) (by omega), hwidth n hn]
      have hnlegal : ¬GrowthLegal V
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n) (Zs n)
          (Ds n (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n))
          (costs n) (memoryCaps n) (operationCaps n) := by
        intro hlegal
        have hinc := (boundedGrowStep_legal_iff_width_succ
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n)
          (Zs n) (Ds n (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n))
          (costs n) (memoryCaps n) (operationCaps n) (risks n) (writes n)).mp hlegal
        rw [← growthPath_succ S0 Zs Ds costs memoryCaps operationCaps risks writes n] at hinc
        omega
      calc
        growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes (n + 1) =
            growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n := by
          rw [growthPath_succ S0 Zs Ds costs memoryCaps operationCaps risks writes n,
            boundedGrowStep_of_not_legal
              (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n)
              (Zs n) (Ds n (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes n))
              (costs n) (memoryCaps n) (operationCaps n) (risks n) (writes n) hnlegal]
        _ = growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes N := ih

/-- Фактический CE батча не возрастает ни на одном рекурсивном шаге. -/
theorem growthPath_objective_step (t : ℕ) :
    growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes (t + 1)) ≤
      growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t) := by
  rw [growthPath_succ]
  exact batchCEObjective_boundedGrowStep_le
    (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)
    (Zs t) (Ds t (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t))
    (costs t) (memoryCaps t) (operationCaps t) (risks t) (writes t)

/-- Фактический эмпирический CE батча антитон, включая каждый отклонённый вызов. -/
theorem growthPath_objective_antitone :
    Antitone (fun t =>
      growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)) :=
  antitone_nat_of_succ_le
    (growthPath_objective_step S0 Zs Ds costs memoryCaps operationCaps risks writes)

/-- Фактический CE поданного батча сходится к собственному историческому инфимуму. -/
theorem growthPath_objective_tendsto_ciInf : Tendsto (fun t =>
      growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)) atTop
    (𝓝 (⨅ t, growthObjective
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t))) :=
  ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg _
    (growthPath_objective_antitone S0 Zs Ds costs memoryCaps operationCaps risks writes)
    (fun t => growthObjective_nonneg
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t))

/-- Как только целые состояния постоянны, фактическая целевая функция батча тоже постоянна. -/
theorem growthPath_objective_eventually_constant :
    ∃ N, ∀ t ≥ N,
      growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t) =
        growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes N) := by
  obtain ⟨N, hN⟩ := growthPath_eventually_constant
    S0 Zs Ds costs memoryCaps operationCaps risks writes
  exact ⟨N, fun t ht => by rw [hN t ht]⟩

/-- Поздно достигнутое состояние реализует точно инфимум CE этой траектории.
Это не минимум по другим архитектурам, входам или отложенным распределениям. -/
theorem growthPath_objective_ciInf_attainment : ∃ N,
    growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes N) =
      ⨅ t, growthObjective (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t) := by
  obtain ⟨N, hN⟩ := growthPath_eventually_constant
    S0 Zs Ds costs memoryCaps operationCaps risks writes
  have hanti := growthPath_objective_antitone
    S0 Zs Ds costs memoryCaps operationCaps risks writes
  refine ⟨N, le_antisymm (le_ciInf ?_) (ciInf_le ?_ N)⟩
  · intro t
    by_cases hNt : N ≤ t
    · rw [hN t hNt]
    · exact hanti (Nat.le_of_lt (Nat.lt_of_not_ge hNt))
  · exact ⟨0, by
      intro x hx
      obtain ⟨t, rfl⟩ := hx
      exact growthObjective_nonneg
        (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)⟩

/-- Число приращений ширины на единицу плюс начальная ширина — это фактическая ширина.
По `boundedGrowStep_legal_iff_width_succ` эти приращения — в точности принятые вызовы. -/
theorem growthPath_widthIncrementCount_add_initial (T : ℕ) :
    widthIncrementCount (fun t =>
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width) T + S0.width =
        (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).width := by
  apply widthIncrementCount_add_initial_of_step
  intro t
  rw [growthPath_succ]
  exact boundedGrowStep_width_eq_or
    (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t)
    (Zs t) (Ds t (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t))
    (costs t) (memoryCaps t) (operationCaps t) (risks t) (writes t)

/-- Может произойти не больше принятых вызовов роста, чем начальная остаточная ёмкость. -/
theorem growthPath_widthIncrementCount_le_remaining_capacity (T : ℕ) :
    widthIncrementCount (fun t =>
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width) T ≤
        capacity - S0.width := by
  have htelescope := growthPath_widthIncrementCount_add_initial
    S0 Zs Ds costs memoryCaps operationCaps risks writes T
  have hcap := growthPath_width_le_capacity
    S0 Zs Ds costs memoryCaps operationCaps risks writes T
  omega

/-- Новые ячейки параметров/моментов по принятым приращениям складываются с исходными. -/
theorem growthPath_model_cells_add_initial (T : ℕ) :
    expandedStateCoefficients * widthIncrementCount (fun t =>
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width) T +
        expandedStateCoefficients * S0.width =
      expandedStateCoefficients *
        (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).width := by
  calc
    expandedStateCoefficients * widthIncrementCount (fun t =>
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width) T +
        expandedStateCoefficients * S0.width =
        expandedStateCoefficients * (widthIncrementCount (fun t =>
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width) T +
          S0.width) := (Nat.mul_add _ _ _).symm
    _ = expandedStateCoefficients *
        (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).width :=
      congrArg (fun width => expandedStateCoefficients * width)
        (growthPath_widthIncrementCount_add_initial
          S0 Zs Ds costs memoryCaps operationCaps risks writes T)

/-- Постоянные ячейки модели/моментов ограничены числом коэффициентов, масштабированным ёмкостью. -/
theorem growthPath_model_cells_le_capacity (T : ℕ) :
    expandedStateCoefficients *
        (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).width ≤
      expandedStateCoefficients * capacity :=
  Nat.mul_le_mul_left expandedStateCoefficients
    (growthPath_width_le_capacity S0 Zs Ds costs memoryCaps operationCaps risks writes T)

/-- Сохранённая нагрузка признаков монотонна по текущей ширине. -/
theorem growthPath_featurePayloadCells_mono :
    Monotone (fun t => featurePayloadCells B V
      (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes t).width) := by
  intro t u htu
  exact Nat.mul_le_mul_left (expandedFeatureEvaluationCount B V)
    (growthPath_width_mono S0 Zs Ds costs memoryCaps operationCaps risks writes htu)

/-- Нагрузка сохранённых признаков остаётся в пределах оценки ячеек, умноженной на ёмкость. -/
theorem growthPath_featurePayloadCells_le_capacity (T : ℕ) :
    featurePayloadCells B V
        (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).width ≤
      featurePayloadCells B V capacity :=
  Nat.mul_le_mul_left (expandedFeatureEvaluationCount B V)
    (growthPath_width_le_capacity S0 Zs Ds costs memoryCaps operationCaps risks writes T)

/-- Бюджет плюс накопленные объявленные операции — точный инвариант траектории. -/
theorem growthPath_budget_add_flops (T : ℕ) :
    (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).state.res.budget +
        (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).state.res.flops =
      S0.state.res.budget + S0.state.res.flops := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [growthPath_succ S0 Zs Ds costs memoryCaps operationCaps risks writes T,
        boundedGrowStep_budget_add_flops
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T)
          (Zs T) (Ds T (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T))
          (costs T) (memoryCaps T) (operationCaps T) (risks T) (writes T)]
      exact ih

/-- Неотрицательный начальный бюджет остаётся таковым на каждом легальном/отклонённом пути. -/
theorem growthPath_budget_nonneg (hinitial : 0 ≤ S0.state.res.budget) (T : ℕ) :
    0 ≤ (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).state.res.budget := by
  induction T with
  | zero => exact hinitial
  | succ T ih =>
      rw [growthPath_succ S0 Zs Ds costs memoryCaps operationCaps risks writes T]
      by_cases hlegal : GrowthLegal V
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T) (Zs T)
          (Ds T (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T))
          (costs T) (memoryCaps T) (operationCaps T)
      · exact boundedGrowStep_budget_nonneg_of_legal
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T)
          (Zs T) (Ds T (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T))
          (costs T) (memoryCaps T) (operationCaps T) (risks T) (writes T) hlegal
      · rw [boundedGrowStep_of_not_legal
          (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T)
          (Zs T) (Ds T (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T))
          (costs T) (memoryCaps T) (operationCaps T) (risks T) (writes T) hlegal]
        exact ih

/-- Начальный бюджет ограничивает суммарные объявленные операции сверх начального аккумулятора. -/
theorem growthPath_flops_le_initial_budget_add_flops
    (hinitial : 0 ≤ S0.state.res.budget) (T : ℕ) :
    (growthPath S0 Zs Ds costs memoryCaps operationCaps risks writes T).state.res.flops ≤
      S0.state.res.budget + S0.state.res.flops := by
  have hbudget := growthPath_budget_nonneg
    S0 Zs Ds costs memoryCaps operationCaps risks writes hinitial T
  have hinvariant := growthPath_budget_add_flops
    S0 Zs Ds costs memoryCaps operationCaps risks writes T
  linarith

end GrowthTrajectory

section ResidualTrajectory

/-- Остаточная политика, вычисленная из завершённого текущего состояния, а
не из внешне фиксированной последовательности признаков. -/
noncomputable def residualPath {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S0 : BoundedBatchState V B a r c k capacity)
    (costs memoryCaps operationCaps : ℕ → ℕ)
    (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ)) :
    ℕ → BoundedBatchState V B a r c k capacity
  | 0 => S0
  | t + 1 =>
    let S := residualPath S0 costs memoryCaps operationCaps risks writes t
    boundedGrowStep S (residualFeatures S) (residualDirection S)
      (costs t) (memoryCaps t) (operationCaps t) (risks t) (writes t)

/-- Выведенная из состояния остаточная политика — точная специализация
существующей общей ограниченной траектории роста. -/
theorem residualPath_eq_growthPath {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S0 : BoundedBatchState V B a r c k capacity)
    (costs memoryCaps operationCaps : ℕ → ℕ)
    (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ)) (t : ℕ) :
    residualPath S0 costs memoryCaps operationCaps risks writes t =
      growthPath S0
        (fun u => residualFeatures (residualPath S0 costs memoryCaps operationCaps risks writes u))
        (fun _ S => residualDirection S) costs memoryCaps operationCaps risks writes t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [residualPath, growthPath_succ]
    rw [ih]

/-- Текущие ресурсы допускают остаточное обновление в каждый момент поданного пути. -/
theorem residualPath_growthLegal {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} [Nonempty V]
    [Nonempty (Fin B)] [Fact (1 < Fintype.card V)]
    (S0 : BoundedBatchState V B a r c k capacity)
    (costs memoryCaps operationCaps : ℕ → ℕ)
    (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ)) (t : ℕ)
    (hcap : (residualPath S0 costs memoryCaps operationCaps risks writes t).width + 1 ≤ capacity)
    (hmem : growthMemoryIncrement B V ≤ memoryCaps t)
    (hops : growthOperations B V (costs t) ≤ operationCaps t)
    (hbudget : (growthOperations B V (costs t) : ℝ) ≤
      (residualPath S0 costs memoryCaps operationCaps risks writes t).state.res.budget) :
    GrowthLegal V (residualPath S0 costs memoryCaps operationCaps risks writes t)
      (residualFeatures (residualPath S0 costs memoryCaps operationCaps risks writes t))
      (residualDirection (residualPath S0 costs memoryCaps operationCaps risks writes t))
      (costs t) (memoryCaps t) (operationCaps t) :=
  residualGrowthLegal (residualPath S0 costs memoryCaps operationCaps risks writes t)
    (costs t) (memoryCaps t) (operationCaps t) hcap hmem hops hbudget

/-- Фактическая целевая функция поданного батча остаётся антитонной на этой траектории. -/
theorem residualPath_objective_antitone {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S0 : BoundedBatchState V B a r c k capacity)
    (costs memoryCaps operationCaps : ℕ → ℕ)
    (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ)) :
    Antitone (fun t => growthObjective
      (residualPath S0 costs memoryCaps operationCaps risks writes t)) := by
  have hanti := growthPath_objective_antitone S0
    (fun u => residualFeatures (residualPath S0 costs memoryCaps operationCaps risks writes u))
    (fun _ S => residualDirection S) costs memoryCaps operationCaps risks writes
  intro t u htu
  change growthObjective (residualPath S0 costs memoryCaps operationCaps risks writes u) ≤
    growthObjective (residualPath S0 costs memoryCaps operationCaps risks writes t)
  rw [residualPath_eq_growthPath S0 costs memoryCaps operationCaps risks writes t,
    residualPath_eq_growthPath S0 costs memoryCaps operationCaps risks writes u]
  exact hanti htu

/-- Конечная ограниченная траектория буквально стабилизируется как целое состояние. -/
theorem residualPath_eventually_constant {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S0 : BoundedBatchState V B a r c k capacity)
    (costs memoryCaps operationCaps : ℕ → ℕ)
    (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ)) :
    ∃ N, ∀ t ≥ N, residualPath S0 costs memoryCaps operationCaps risks writes t =
      residualPath S0 costs memoryCaps operationCaps risks writes N := by
  obtain ⟨N, hN⟩ := growthPath_eventually_constant S0
    (fun u => residualFeatures (residualPath S0 costs memoryCaps operationCaps risks writes u))
    (fun _ S => residualDirection S) costs memoryCaps operationCaps risks writes
  refine ⟨N, ?_⟩
  intro t ht
  rw [residualPath_eq_growthPath S0 costs memoryCaps operationCaps risks writes t,
    residualPath_eq_growthPath S0 costs memoryCaps operationCaps risks writes N]
  exact hN t ht

/-- Неотрицательный начальный реальный бюджет сохраняется всеми допущенными/отклонёнными шагами. -/
theorem residualPath_budget_nonneg {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S0 : BoundedBatchState V B a r c k capacity)
    (costs memoryCaps operationCaps : ℕ → ℕ)
    (risks : ℕ → ℝ) (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ))
    (hinitial : 0 ≤ S0.state.res.budget) (t : ℕ) :
    0 ≤ (residualPath S0 costs memoryCaps operationCaps risks writes t).state.res.budget := by
  rw [residualPath_eq_growthPath S0 costs memoryCaps operationCaps risks writes t]
  exact growthPath_budget_nonneg S0
    (fun u => residualFeatures (residualPath S0 costs memoryCaps operationCaps risks writes u))
    (fun _ S => residualDirection S) costs memoryCaps operationCaps risks writes hinitial t

end ResidualTrajectory

section ProofTier

/-- Уровни свидетельств для одной фактической политики допуска ограниченного роста. -/
inductive GrowthAdmission (V : Type) [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ) where
  | fullyVerified (h : GrowthLegal V S Z D trainingCost memoryLimit operationLimit)
  | conditional (debt : Prop)
      (close : debt → GrowthLegal V S Z D trainingCost memoryLimit operationLimit)
  | empiricalOnly (testRuns : ℕ)
  | budgetViolation (h : S.state.res.budget < 0)
  | unknown

/-- Только разряженное условное свидетельство может стать доказательством легальности. -/
def GrowthAdmission.debt {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} {S : BoundedBatchState V B a r c k capacity}
    {Z : Fin B → V → ℝ} {D : EuclideanSpace ℝ (Fin (S.width + 1))}
    {trainingCost memoryLimit operationLimit : ℕ}
    (a : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit) : Prop :=
  match a with
  | .fullyVerified _ => True
  | .conditional H _ => H
  | .empiricalOnly _ => False
  | .budgetViolation _ => False
  | .unknown => False

/-- Явно разряженный долг даёт в точности существующее доказательство допуска. -/
theorem GrowthAdmission.proof {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} {S : BoundedBatchState V B a r c k capacity}
    {Z : Fin B → V → ℝ} {D : EuclideanSpace ℝ (Fin (S.width + 1))}
    {trainingCost memoryLimit operationLimit : ℕ}
    (a : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit)
    (h : a.debt) : GrowthLegal V S Z D trainingCost memoryLimit operationLimit := by
  cases a with
  | fullyVerified hLegal => exact hLegal
  | conditional _ close => exact close h
  | empiricalOnly _ => exact False.elim h
  | budgetViolation _ => exact False.elim h
  | unknown => exact False.elim h

/-- Повышение доступно только из фактически разряженного доказательного долга. -/
def GrowthAdmission.promote {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} {S : BoundedBatchState V B a r c k capacity}
    {Z : Fin B → V → ℝ} {D : EuclideanSpace ℝ (Fin (S.width + 1))}
    {trainingCost memoryLimit operationLimit : ℕ}
    (a : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit)
    (h : a.debt) : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit :=
  .fullyVerified (a.proof h)

/-- Отрицательный текущий реальный бюджет противоречит существующей ресурсной посылке. -/
theorem not_growthLegal_of_negative_budget {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} {S : BoundedBatchState V B a r c k capacity}
    {Z : Fin B → V → ℝ} {D : EuclideanSpace ℝ (Fin (S.width + 1))}
    {trainingCost memoryLimit operationLimit : ℕ}
    (hneg : S.state.res.budget < 0) :
    ¬ GrowthLegal V S Z D trainingCost memoryLimit operationLimit := by
  intro hlegal
  have hbudget := hlegal.2.2.2.1
  have hnonneg : (0 : ℝ) ≤
      ((growthOperations B V trainingCost : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- До исполнителя ограниченного роста доходит только полностью проверенное свидетельство. -/
noncomputable def quarantinedGrowStep {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ)
    (admission : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit)
    (opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    BoundedBatchState V B a r c k capacity :=
  match admission with
  | .fullyVerified _ => boundedGrowStep S Z D trainingCost memoryLimit operationLimit
      opRisk write
  | .conditional _ _ => S
  | .empiricalOnly _ => S
  | .budgetViolation _ => S
  | .unknown => S

/-- Явное повышение делегирует исходному ограниченному переходу. -/
theorem quarantinedGrowStep_of_promote {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ)
    (a : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit)
    (h : a.debt) (opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    quarantinedGrowStep S Z D trainingCost memoryLimit operationLimit
        (a.promote h) opRisk write =
      boundedGrowStep S Z D trainingCost memoryLimit operationLimit opRisk write := by
  cases a with
  | fullyVerified _ => rfl
  | conditional _ _ => rfl
  | empiricalOnly _ => exact False.elim h
  | budgetViolation _ => exact False.elim h
  | unknown => exact False.elim h

/-- Любой неповышенный конструктор сохраняет полное старое состояние батча. -/
theorem quarantinedGrowStep_of_not_fullyVerified {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ)
    (a : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit)
    (h : ∀ legal, a ≠ .fullyVerified legal) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    quarantinedGrowStep S Z D trainingCost memoryLimit operationLimit a opRisk write = S := by
  cases a with
  | fullyVerified hLegal => exact False.elim (h hLegal rfl)
  | conditional _ _ => rfl
  | empiricalOnly _ => rfl
  | budgetViolation _ => rfl
  | unknown => rfl

/-- После фактического разряжения долга повышенный вызов строго понижает CE поданного батча. -/
theorem growthObjective_quarantinedGrowStep_lt_of_promote {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ)
    (a : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit)
    (h : a.debt) (opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    growthObjective (quarantinedGrowStep S Z D trainingCost memoryLimit operationLimit
      (a.promote h) opRisk write) < growthObjective S := by
  rw [quarantinedGrowStep_of_promote S Z D trainingCost memoryLimit operationLimit
    a h opRisk write]
  exact batchCEObjective_boundedGrowStep_lt_of_legal S Z D trainingCost memoryLimit
    operationLimit opRisk write (a.proof h)

end ProofTier

section ResidualAdmissionMargin

/-- Существующий квадратичный остаток худшего образца при фактическом общем eta. -/
noncomputable def residualStepMargin {V : Type} [Fintype V]
    {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity) : ℝ := by
  classical
  exact if hB : Nonempty (Fin B) then
    let _ : Nonempty (Fin B) := hB
    batchDirectionMinQuadraticMargin
      (fun b => expandedFeatures (S.features b) (residualFeatures S b))
      (coreParameters (expandedTrainState S.state)) S.labels (residualDirection S)
      (batchDirectionHalfEta
        (fun b => expandedFeatures (S.features b) (residualFeatures S b))
        (coreParameters (expandedTrainState S.state)) S.labels (residualDirection S))
  else 0

/-- Чистая остаточная маржа ровно тогда, когда выполняется полный гейт допуска. -/
noncomputable def residualAdmissionMargin {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (trainingCost memoryLimit operationLimit : ℕ) : ℝ := by
  classical
  exact if h : GrowthLegal V S (residualFeatures S) (residualDirection S)
      trainingCost memoryLimit operationLimit then residualStepMargin S else 0

theorem residualAdmissionMargin_pos_of_legal {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (trainingCost memoryLimit operationLimit : ℕ)
    (h : GrowthLegal V S (residualFeatures S) (residualDirection S)
      trainingCost memoryLimit operationLimit) :
    0 < residualAdmissionMargin S trainingCost memoryLimit operationLimit := by
  classical
  let hcert := h.2.2.2.2
  let _ : Nonempty (Fin B) := hcert.1
  rw [residualAdmissionMargin, dite_eq_left h, residualStepMargin, dite_eq_left hcert.1,
    batchDirectionMinQuadraticMargin, ← Finset.inf'_univ_eq_ciInf]
  apply (Finset.lt_inf'_iff Finset.univ_nonempty).2
  intro b _hb
  exact lt_of_lt_of_le
    (batchDirectionHalfMargin_pos_of_neg
      (fun b => expandedFeatures (S.features b) (residualFeatures S b))
      (coreParameters (expandedTrainState S.state)) S.labels (residualDirection S)
      hcert.2 b)
    (batchDirectionHalfMargin_le_quadraticMargin
      (fun b => expandedFeatures (S.features b) (residualFeatures S b))
      (coreParameters (expandedTrainState S.state)) S.labels (residualDirection S) b)

theorem residualAdmissionMargin_nonneg {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (trainingCost memoryLimit operationLimit : ℕ) :
    0 ≤ residualAdmissionMargin S trainingCost memoryLimit operationLimit := by
  classical
  by_cases h : GrowthLegal V S (residualFeatures S) (residualDirection S)
      trainingCost memoryLimit operationLimit
  · exact (residualAdmissionMargin_pos_of_legal S trainingCost memoryLimit
      operationLimit h).le
  · simp [residualAdmissionMargin, h]

theorem residualAdmissionMargin_le_objective_sub {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    residualAdmissionMargin S trainingCost memoryLimit operationLimit ≤
      growthObjective S - growthObjective
        (boundedGrowStep S (residualFeatures S) (residualDirection S)
          trainingCost memoryLimit operationLimit opRisk write) := by
  classical
  by_cases h : GrowthLegal V S (residualFeatures S) (residualDirection S)
      trainingCost memoryLimit operationLimit
  · let hcert := h.2.2.2.2
    let _ : Nonempty (Fin B) := hcert.1
    have hcost : 0 ≤ (trainingCost : ℝ) ∧
        (expandedFeatureEvaluationCount B V : ℝ) + (trainingCost : ℝ) ≤
          S.state.res.budget :=
      growthLegal_expandedCost h
    have hper (b : Fin B) :
        batchSampleCE
            (fun b => expandedFeatures (S.features b) (residualFeatures S b))
            S.labels b
            (expandedHalfTrainStep S.features S.labels (residualFeatures S)
              (residualDirection S) S.state (trainingCost : ℝ) opRisk write) ≤
          batchSampleCE S.features S.labels b S.state - residualStepMargin S := by
      have hb := batchSampleCE_expandedHalfTrainStep_le_minQuadraticMargin
        S.features S.labels (residualFeatures S) (residualDirection S) S.state
        (trainingCost : ℝ) opRisk write hcost hcert b
      simpa only [residualStepMargin, dite_eq_left hcert.1] using hb
    have hsum :
        (∑ b, batchSampleCE
            (fun b => expandedFeatures (S.features b) (residualFeatures S b))
            S.labels b
            (expandedHalfTrainStep S.features S.labels (residualFeatures S)
              (residualDirection S) S.state (trainingCost : ℝ) opRisk write)) ≤
          ∑ b, (batchSampleCE S.features S.labels b S.state - residualStepMargin S) :=
      Finset.sum_le_sum fun b _hb => hper b
    have hBnat : 0 < B := by
      simpa only [Fintype.card_fin] using Fintype.card_pos_iff.mpr hcert.1
    have hB : 0 < (B : ℝ) := by exact_mod_cast hBnat
    have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg B)
    have hmean :
        (∑ b, batchSampleCE
            (fun b => expandedFeatures (S.features b) (residualFeatures S b))
            S.labels b
            (expandedHalfTrainStep S.features S.labels (residualFeatures S)
              (residualDirection S) S.state (trainingCost : ℝ) opRisk write)) /
            (B : ℝ) ≤
          (∑ b, batchSampleCE S.features S.labels b S.state) / (B : ℝ) -
            residualStepMargin S := by
      calc
        _ ≤ (∑ b, (batchSampleCE S.features S.labels b S.state -
            residualStepMargin S)) / (B : ℝ) := hdiv
        _ = (∑ b, batchSampleCE S.features S.labels b S.state) / (B : ℝ) -
            residualStepMargin S := by
          rw [Finset.sum_sub_distrib, sub_div]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          field_simp [ne_of_gt hB]
    rw [residualAdmissionMargin, dite_eq_left h,
      boundedGrowStep_of_legal S (residualFeatures S) (residualDirection S)
        trainingCost memoryLimit operationLimit opRisk write h]
    change residualStepMargin S ≤
      (∑ b, batchSampleCE S.features S.labels b S.state) / (B : ℝ) -
        (∑ b, batchSampleCE
          (fun b => expandedFeatures (S.features b) (residualFeatures S b))
          S.labels b
          (expandedHalfTrainStep S.features S.labels (residualFeatures S)
            (residualDirection S) S.state (trainingCost : ℝ) opRisk write)) / (B : ℝ)
    linarith
  · rw [residualAdmissionMargin, dite_eq_right h,
      boundedGrowStep_of_not_legal S (residualFeatures S) (residualDirection S)
        trainingCost memoryLimit operationLimit opRisk write h, sub_self]

theorem residualPath_sum_admissionMargins_le_initial_sub {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S0 : BoundedBatchState V B a r c k capacity)
    (costs memoryCaps operationCaps : ℕ → ℕ) (risks : ℕ → ℝ)
    (writes : ℕ → Option (Σ _ : ℕ, Fin c → ℝ)) (T : ℕ) :
    (∑ t ∈ Finset.range T, residualAdmissionMargin
      (residualPath S0 costs memoryCaps operationCaps risks writes t)
      (costs t) (memoryCaps t) (operationCaps t)) ≤
      growthObjective (residualPath S0 costs memoryCaps operationCaps risks writes 0) -
        growthObjective (residualPath S0 costs memoryCaps operationCaps risks writes T) := by
  apply Hagi.Contracts.ObjectiveTrajectory.sum_drop_le_initial_sub
    (fun t => growthObjective
      (residualPath S0 costs memoryCaps operationCaps risks writes t))
    (fun t => residualAdmissionMargin
      (residualPath S0 costs memoryCaps operationCaps risks writes t)
      (costs t) (memoryCaps t) (operationCaps t)) T
  intro t
  simpa only [residualPath] using
    (residualAdmissionMargin_le_objective_sub
      (residualPath S0 costs memoryCaps operationCaps risks writes t)
      (costs t) (memoryCaps t) (operationCaps t) (risks t) (writes t))


end ResidualAdmissionMargin

section QuantifiedAdmission

/-- Каждое значение локальной суммы допуска даёт не возрастающий CE поданного батча. -/
theorem growthObjective_quarantinedGrowStep_le {V : Type} [Fintype V]
    {B a r c k capacity : ℕ} (S : BoundedBatchState V B a r c k capacity)
    (Z : Fin B → V → ℝ) (D : EuclideanSpace ℝ (Fin (S.width + 1)))
    (trainingCost memoryLimit operationLimit : ℕ)
    (a : GrowthAdmission V S Z D trainingCost memoryLimit operationLimit)
    (opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    growthObjective (quarantinedGrowStep S Z D trainingCost memoryLimit operationLimit
      a opRisk write) ≤ growthObjective S := by
  cases a with
  | fullyVerified _ =>
      exact batchCEObjective_boundedGrowStep_le S Z D
        trainingCost memoryLimit operationLimit opRisk write
  | conditional _ _ => rfl
  | empiricalOnly _ => rfl
  | budgetViolation _ => rfl
  | unknown => rfl

theorem residualAdmissionMargin_le_growthObjective_sub_quarantinedGrowStep_of_promote
    {V : Type} [Fintype V] {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity)
    (trainingCost memoryLimit operationLimit : ℕ)
    (a : GrowthAdmission V S (residualFeatures S) (residualDirection S)
      trainingCost memoryLimit operationLimit)
    (h : a.debt) (opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    residualAdmissionMargin S trainingCost memoryLimit operationLimit ≤
      growthObjective S - growthObjective
        (quarantinedGrowStep S (residualFeatures S) (residualDirection S)
          trainingCost memoryLimit operationLimit (a.promote h) opRisk write) := by
  rw [quarantinedGrowStep_of_promote S (residualFeatures S) (residualDirection S)
    trainingCost memoryLimit operationLimit a h opRisk write]
  exact residualAdmissionMargin_le_objective_sub S trainingCost memoryLimit operationLimit
    opRisk write


end QuantifiedAdmission

section IteratedQuarantine

variable {V : Type} [Fintype V] {B a r c k capacity : ℕ}
variable (trainingCost memoryLimit operationLimit : ℕ) (opRisk : ℝ)
  (write : Option (Σ _ : ℕ, Fin c → ℝ))
variable (Zs : (T : BoundedBatchState V B a r c k capacity) → Fin B → V → ℝ)
variable (Ds : (T : BoundedBatchState V B a r c k capacity) →
  EuclideanSpace ℝ (Fin (T.width + 1)))
variable (admissions : (T : BoundedBatchState V B a r c k capacity) →
  GrowthAdmission V T (Zs T) (Ds T) trainingCost memoryLimit operationLimit)
variable (S0 : BoundedBatchState V B a r c k capacity)

/-- Рост в карантине с гейтом по текущему состоянию даёт не возрастающий CE поданного батча. -/
theorem growthObjective_iteratedQuarantinedGrowStep_antitone :
    Antitone (fun n : ℕ => growthObjective
      (((fun T : BoundedBatchState V B a r c k capacity =>
        quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
          (admissions T) opRisk write)^[n]) S0)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply']
  exact growthObjective_quarantinedGrowStep_le
    (((fun T : BoundedBatchState V B a r c k capacity =>
      quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
        (admissions T) opRisk write)^[n]) S0)
    (Zs (((fun T : BoundedBatchState V B a r c k capacity =>
      quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
        (admissions T) opRisk write)^[n]) S0))
    (Ds (((fun T : BoundedBatchState V B a r c k capacity =>
      quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
        (admissions T) opRisk write)^[n]) S0))
    trainingCost memoryLimit operationLimit
    (admissions (((fun T : BoundedBatchState V B a r c k capacity =>
      quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
        (admissions T) opRisk write)^[n]) S0)) opRisk write

/-- Неотрицательный начальный бюджет сохраняется вдоль точных итераций текущего состояния. -/
theorem iteratedQuarantinedGrowStep_budget_nonneg
    (hinitial : 0 ≤ S0.state.res.budget) (n : ℕ) :
    0 ≤ (((fun T : BoundedBatchState V B a r c k capacity =>
      quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
        (admissions T) opRisk write)^[n]) S0).state.res.budget := by
  induction n with
  | zero => exact hinitial
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases admissions (((fun T : BoundedBatchState V B a r c k capacity =>
        quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
          (admissions T) opRisk write)^[n]) S0) with
      | fullyVerified hlegal =>
          exact boundedGrowStep_budget_nonneg_of_legal
            (((fun T : BoundedBatchState V B a r c k capacity =>
              quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
                (admissions T) opRisk write)^[n]) S0)
            (Zs (((fun T : BoundedBatchState V B a r c k capacity =>
              quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
                (admissions T) opRisk write)^[n]) S0))
            (Ds (((fun T : BoundedBatchState V B a r c k capacity =>
              quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
                (admissions T) opRisk write)^[n]) S0))
            trainingCost memoryLimit operationLimit opRisk write hlegal
      | conditional _ _ => exact ih
      | empiricalOnly _ => exact ih
      | budgetViolation _ => exact ih
      | unknown => exact ih

/-- Неотрицательный антитонный путь целевой функции текущего состояния сходится к инфимуму. -/
theorem growthObjective_iteratedQuarantinedGrowStep_tendsto_ciInf :
    Tendsto (fun t : ℕ => growthObjective
      (((fun T : BoundedBatchState V B a r c k capacity =>
        quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
          (admissions T) opRisk write)^[t]) S0)) atTop
      (𝓝 (⨅ t : ℕ, growthObjective
        (((fun T : BoundedBatchState V B a r c k capacity =>
          quarantinedGrowStep T (Zs T) (Ds T) trainingCost memoryLimit operationLimit
            (admissions T) opRisk write)^[t]) S0))) := by
  exact ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg _
    (growthObjective_iteratedQuarantinedGrowStep_antitone
      trainingCost memoryLimit operationLimit opRisk write Zs Ds admissions S0)
    (fun _ => growthObjective_nonneg _)

end IteratedQuarantine

end Hagi.Contracts.BatchCEGrowth
