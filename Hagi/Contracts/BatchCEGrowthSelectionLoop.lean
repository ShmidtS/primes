import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Contracts.ObjectiveTrajectory
import Hagi.Unified.ParetoExecution
import Natural
import Hagi.Contracts.BatchCEBudgetExpanded
import Hagi.Contracts.BatchCEBudgetHalf
import Hagi.Contracts.BatchCEGrowth
import Hagi.Contracts.BatchCEGrowthSelection

/-!
# BatchCEGrowthSelectionLoop — конечный разомкнутый цикл, границы, трасса жадного
# выбора и учёт ресурсов плана (вынесено из `BatchCEGrowthSelection`)

Секции: `FiniteOpenLoop`, `Boundaries`, `RealizedGreedyTrace`, `PlanResourceAccounting`.
Импортирует родительский модуль (там определены `growthObjective`, преемники, отбор).
-/
namespace Hagi.Contracts.BatchCEGrowthSelection

open Hagi.Contracts.BatchCEGrowth Hagi.Contracts.BudgetedBatchCE
open Hagi.Model.CEExpansion Hagi.State
open Hagi.Unified.ParetoExecution Hagi.Unified.QualityResourceMin
open Prod.Lex

variable {A : Type} {V : Type} [Fintype V] {B a r c k capacity : ℕ}
section FiniteOpenLoop

variable
    (Zs : A → (_ : BoundedBatchState V B a r c k capacity) → Fin B → V → ℝ)
    (Ds : A → ∀ S : BoundedBatchState V B a r c k capacity,
      EuclideanSpace ℝ (Fin (S.width + 1)))
    (costs memoryCaps operationCaps : A → ℕ)
    (risks : A → ℝ) (writes : A → Option (Σ _ : ℕ, Fin c → ℝ))
    (admissions : ∀ (idx : A) (T : BoundedBatchState V B a r c k capacity),
      GrowthAdmission V T (Zs idx T) (Ds idx T) (costs idx) (memoryCaps idx)
        (operationCaps idx))

/-- Один шаг в карантине текущего состояния и учитывающие конструктор итоги его ресурсов. -/
noncomputable def growthAdmissionPlanStep
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (idx : A) :
    BoundedBatchState V B a r c k capacity × ℕ × ℕ :=
  (quarantinedGrowStep w.1 (Zs idx w.1) (Ds idx w.1) (costs idx) (memoryCaps idx)
      (operationCaps idx) (admissions idx w.1) (risks idx) (writes idx),
    w.2.1 + growthAdmissionMemoryIncrement Zs Ds costs memoryCaps operationCaps
      admissions w.1 idx,
    w.2.2 + growthAdmissionOperationIncrement Zs Ds costs memoryCaps operationCaps
      admissions w.1 idx)

/-- Один шаг разомкнутого развёртывания никогда не увеличивает CE поданного батча. -/
theorem growthAdmissionPlanStep_objective_le
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (idx : A) :
    growthObjective (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes admissions w idx).1 ≤ growthObjective w.1 := by
  exact growthObjective_quarantinedGrowStep_le w.1 (Zs idx w.1) (Ds idx w.1)
    (costs idx) (memoryCaps idx) (operationCaps idx) (admissions idx w.1)
    (risks idx) (writes idx)

/-- Все пять конструкторов допуска сохраняют изначально неотрицательный бюджет. -/
theorem growthAdmissionPlanStep_budget_nonneg
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (idx : A)
    (hinitial : 0 ≤ w.1.state.res.budget) :
    0 ≤ (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
      risks writes admissions w idx).1.state.res.budget := by
  change 0 ≤ (quarantinedGrowStep w.1 (Zs idx w.1) (Ds idx w.1) (costs idx)
    (memoryCaps idx) (operationCaps idx) (admissions idx w.1) (risks idx)
    (writes idx)).state.res.budget
  cases admissions idx w.1 with
  | fullyVerified hlegal =>
      exact boundedGrowStep_budget_nonneg_of_legal w.1 (Zs idx w.1) (Ds idx w.1)
        (costs idx) (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal
  | conditional _ _ => exact hinitial
  | empiricalOnly _ => exact hinitial
  | budgetViolation _ => exact hinitial
  | unknown => exact hinitial

variable [Fintype A]

omit [Fintype A] in
/-- Не возрастание CE списочного развёртывания не требует посылки о пределе операций. -/
theorem growthAdmissionPlanFold_objective_le
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (xs : List A) :
    growthObjective (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps
        operationCaps risks writes admissions) w xs).1 ≤ growthObjective w.1 := by
  induction xs generalizing w with
  | nil => exact le_rfl
  | cons idx xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (ih (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes admissions w idx))
        (growthAdmissionPlanStep_objective_le Zs Ds costs memoryCaps operationCaps
          risks writes admissions w idx)

omit [Fintype A] in
/-- Четырёхсторонний контракт для произвольного списка и произвольного аккумулятора ресурсов. -/
theorem growthAdmissionPlanFold_contract [Finite A]
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget)
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (xs : List A) :
    growthObjective (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps
        operationCaps risks writes admissions) w xs).1 ≤ growthObjective w.1 ∧
      (0 ≤ w.1.state.res.budget →
        0 ≤ (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps
          operationCaps risks writes admissions) w xs).1.state.res.budget) ∧
      (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
          risks writes admissions) w xs).2.1 ≤
        w.2.1 + xs.length * growthMemoryIncrement B V ∧
      (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
          risks writes admissions) w xs).2.2 ≤
        w.2.2 + xs.length * operationBudget := by
  let _ := Fintype.ofFinite A
  induction xs generalizing w with
  | nil =>
      simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨le_rfl, fun h => h, le_rfl, le_rfl⟩
  | cons idx xs ih =>
      have hstepCE := growthAdmissionPlanStep_objective_le Zs Ds costs memoryCaps
        operationCaps risks writes admissions w idx
      have hstepBudget := growthAdmissionPlanStep_budget_nonneg Zs Ds costs memoryCaps
        operationCaps risks writes admissions w idx
      have hfeasible := growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps
        risks writes admissions w.1 operationBudget hop idx
      have hmemStep : growthAdmissionMemoryIncrement Zs Ds costs memoryCaps operationCaps
          admissions w.1 idx ≤ growthMemoryIncrement B V := by
        simpa only [growthAdmissionProblemAt] using (mem_feasible.mp hfeasible).2.1
      have hopsStep : growthAdmissionOperationIncrement Zs Ds costs memoryCaps operationCaps
          admissions w.1 idx ≤ operationBudget := by
        simpa only [growthAdmissionProblemAt] using (mem_feasible.mp hfeasible).2.2
      have h := ih (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes admissions w idx)
      have hmem : (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
          risks writes admissions)
          (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
            risks writes admissions w idx) xs).2.1 ≤
          w.2.1 + growthAdmissionMemoryIncrement Zs Ds costs memoryCaps operationCaps
            admissions w.1 idx + xs.length * growthMemoryIncrement B V := by
        simpa only [growthAdmissionPlanStep, Nat.add_assoc] using h.2.2.1
      have hops : (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
          risks writes admissions)
          (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
            risks writes admissions w idx) xs).2.2 ≤
          w.2.2 + growthAdmissionOperationIncrement Zs Ds costs memoryCaps operationCaps
            admissions w.1 idx + xs.length * operationBudget := by
        simpa only [growthAdmissionPlanStep, Nat.add_assoc] using h.2.2.2
      simp only [List.foldl_cons]
      refine ⟨le_trans h.1 hstepCE, ?_, ?_, ?_⟩
      · intro hw
        exact h.2.1 (hstepBudget hw)
      · simp only [List.length_cons, Nat.succ_mul]
        omega
      · simp only [List.length_cons, Nat.succ_mul]
        omega

/-- Полная оценка плана из одного текущего состояния с изначально нулевыми объявленными итогами. -/
noncomputable def growthAdmissionPlanRollout {H : ℕ}
    (S : BoundedBatchState V B a r c k capacity) (plan : Fin H → A) :
    BoundedBatchState V B a r c k capacity × ℕ × ℕ :=
  List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
    risks writes admissions) (S, 0, 0) (List.ofFn plan)

/-- Конечная задача контроллера в фиксированном состоянии с точными разомкнутыми планами. -/
noncomputable def growthAdmissionPlanProblemAt (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) :
    ControllerProblem (Fin H → A) (BoundedBatchState V B a r c k capacity) := by
  classical
  exact
    { value := fun T => -growthObjective T
      step := fun plan T =>
        (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions T plan).1
      memory := fun plan =>
        (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0 plan).2.1
      operations := fun plan =>
        (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0 plan).2.2
      safe := fun plan => ∀ T,
        growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions T plan).1 ≤ growthObjective T }

/-- Безопасность развёртывания текущего состояния даёт локальный для плана разрешимый предикат. -/
noncomputable instance growthAdmissionPlanProblemAt_decidable_safe (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) :
    DecidablePred (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0).safe := by
  intro plan
  apply isTrue
  intro T
  exact growthAdmissionPlanFold_objective_le Zs Ds costs memoryCaps operationCaps
    risks writes admissions (T, 0, 0) (List.ofFn plan)

/-- Каждый поданный план безопасен и имеет два предела ресурсов, масштабированных горизонтом. -/
theorem growthAdmissionPlan_mem_feasible (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (plan : Fin H → A) :
    plan ∈ feasible (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
        risks writes admissions H S0)
      (H * growthMemoryIncrement B V) (H * operationBudget) := by
  apply mem_feasible.mpr
  have h := growthAdmissionPlanFold_contract Zs Ds costs memoryCaps operationCaps
    risks writes admissions operationBudget hop (S0, 0, 0) (List.ofFn plan)
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact growthAdmissionPlanFold_objective_le Zs Ds costs memoryCaps operationCaps
      risks writes admissions (T, 0, 0) (List.ofFn plan)
  · simpa only [growthAdmissionPlanProblemAt, growthAdmissionPlanRollout,
      List.length_ofFn, Nat.zero_add] using h.2.2.1
  · simpa only [growthAdmissionPlanProblemAt, growthAdmissionPlanRollout,
      List.length_ofFn, Nat.zero_add] using h.2.2.2

/-- Точный существующий конечный выбор с постоянным поданным действием в качестве свидетеля. -/
noncomputable def growthAdmissionPlanSelection (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) : Fin H → A :=
  selection (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0) S0
    (H * growthMemoryIncrement B V) (H * operationBudget) (fun _ : Fin H => a0)
    (growthAdmissionPlan_mem_feasible Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0 operationBudget hop (fun _ : Fin H => a0))

/-- Выбранный план имеет минимальный конечный CE поданного батча среди всех допустимых планов. -/
theorem growthAdmissionPlanSelection_objective_le (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A)
    (plan : Fin H → A)
    (hfeasible : plan ∈ feasible (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps
        operationCaps risks writes admissions H S0)
      (H * growthMemoryIncrement B V) (H * operationBudget)) :
    growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0
        (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop a0)).1 ≤
      growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0 plan).1 := by
  have h := selection_quality_optimal
    (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0) S0
    (H * growthMemoryIncrement B V) (H * operationBudget) (fun _ : Fin H => a0)
    (growthAdmissionPlan_mem_feasible Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0 operationBudget hop (fun _ : Fin H => a0)) plan hfeasible
  change -growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
      risks writes admissions S0 plan).1 ≤
    -growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
      risks writes admissions S0
      (selection (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0) S0
        (H * growthMemoryIncrement B V) (H * operationBudget) (fun _ : Fin H => a0)
        (growthAdmissionPlan_mem_feasible Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop (fun _ : Fin H => a0)))).1 at h
  simpa only [growthAdmissionPlanSelection] using neg_le_neg_iff.mp h

/-- Выбранная объявленная память ограничена пределом, масштабированным горизонтом. -/
theorem growthAdmissionPlanSelection_memory_le (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps risks writes admissions S0
        (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop a0)).2.1 ≤
      H * growthMemoryIncrement B V := by
  have h := selection_memory_le
    (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0) S0
    (H * growthMemoryIncrement B V) (H * operationBudget) (fun _ : Fin H => a0)
    (growthAdmissionPlan_mem_feasible Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0 operationBudget hop (fun _ : Fin H => a0))
  simpa only [growthAdmissionPlanProblemAt, growthAdmissionPlanSelection] using h

/-- Выбранные объявленные операции ограничены пределом, масштабированным горизонтом. -/
theorem growthAdmissionPlanSelection_operations_le (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps risks writes admissions S0
        (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop a0)).2.2 ≤
      H * operationBudget := by
  have h := selection_operations_le
    (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0) S0
    (H * growthMemoryIncrement B V) (H * operationBudget) (fun _ : Fin H => a0)
    (growthAdmissionPlan_mem_feasible Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0 operationBudget hop (fun _ : Fin H => a0))
  simpa only [growthAdmissionPlanProblemAt, growthAdmissionPlanSelection] using h

/-- Неотрицательный начальный реальный бюджет переживает всё выбранное развёртывание. -/
theorem growthAdmissionPlanSelection_budget_nonneg (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A)
    (hinitial : 0 ≤ S0.state.res.budget) :
    0 ≤ (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
      risks writes admissions S0
      (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
        risks writes admissions H S0 operationBudget hop a0)).1.state.res.budget := by
  exact (growthAdmissionPlanFold_contract Zs Ds costs memoryCaps operationCaps
    risks writes admissions operationBudget hop (S0, 0, 0)
    (List.ofFn (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0 operationBudget hop a0))).2.1 hinitial

/-- Полное лексикографическое сравнение конечной цели/ресурсов с любым допустимым планом. -/
theorem growthAdmissionPlanSelection_lt_or_eq_and_resource_lex (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A)
    (plan : Fin H → A)
    (hfeasible : plan ∈ feasible (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps
        operationCaps risks writes admissions H S0)
      (H * growthMemoryIncrement B V) (H * operationBudget)) :
    growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0
        (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop a0)).1 <
        growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0 plan).1 ∨
      (growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
            risks writes admissions H S0 operationBudget hop a0)).1 =
        growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0 plan).1 ∧
        toLex
          (-((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0 plan).2.1 : ℤ),
            -((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0 plan).2.2 : ℤ)) ≤
        toLex
          (-((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0
              (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
                risks writes admissions H S0 operationBudget hop a0)).2.1 : ℤ),
            -((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0
              (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
                risks writes admissions H S0 operationBudget hop a0)).2.2 : ℤ))) := by
  have h := selection_optimal
    (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0) S0
    (H * growthMemoryIncrement B V) (H * operationBudget) (fun _ : Fin H => a0)
    (growthAdmissionPlan_mem_feasible Zs Ds costs memoryCaps operationCaps
      risks writes admissions H S0 operationBudget hop (fun _ : Fin H => a0)) plan hfeasible
  change toLex
      (-growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0 plan).1,
        toLex
          (-((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0 plan).2.1 : ℤ),
            -((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0 plan).2.2 : ℤ))) ≤
    toLex
      (-growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
            risks writes admissions H S0 operationBudget hop a0)).1,
        toLex
          (-((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0
              (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
                risks writes admissions H S0 operationBudget hop a0)).2.1 : ℤ),
            -((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0
              (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
                risks writes admissions H S0 operationBudget hop a0)).2.2 : ℤ))) at h
  rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨heq, hresources⟩
  · exact Or.inl (neg_lt_neg_iff.mp hlt)
  · exact Or.inr ⟨by linarith, hresources⟩

/-- Конечная мощность расписания — факт о размере, а не оценка времени исполнения. -/
theorem fintypeCard_growthAdmissionPlan (H : ℕ) :
    Fintype.card (Fin H → A) = Fintype.card A ^ H := by
  classical
  exact Fintype.card_pi_const A H

end FiniteOpenLoop

section Boundaries

variable
    (Zs : A → (_ : BoundedBatchState V B a r c k capacity) → Fin B → V → ℝ)
    (Ds : A → ∀ S : BoundedBatchState V B a r c k capacity,
      EuclideanSpace ℝ (Fin (S.width + 1)))
    (costs memoryCaps operationCaps : A → ℕ)
    (risks : A → ℝ) (writes : A → Option (Σ _ : ℕ, Fin c → ℝ))

/-- При нулевом горизонте развёртывание даёт исходное состояние с нулевыми накопленными итогами. -/
theorem growthAdmissionPlanRollout_zero
    (admissions : ∀ (idx : A) (T : BoundedBatchState V B a r c k capacity),
      GrowthAdmission V T (Zs idx T) (Ds idx T) (costs idx) (memoryCaps idx)
        (operationCaps idx))
    (S : BoundedBatchState V B a r c k capacity) (plan : Fin 0 → A) :
    growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
      risks writes admissions S plan = (S, 0, 0) := by
  rfl

/-- Полностью неизвестные планы удерживают на каждом шаге и потребляют ноль объявленных ресурсов. -/
theorem growthAdmissionPlanRollout_unknown {H : ℕ}
    (S : BoundedBatchState V B a r c k capacity) (plan : Fin H → A) :
    growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps risks writes
      (fun _ _ => .unknown) S plan = (S, 0, 0) := by
  unfold growthAdmissionPlanRollout
  generalize List.ofFn plan = xs
  induction xs generalizing S with
  | nil => rfl
  | cons idx xs ih =>
      rw [List.foldl_cons]
      change List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes (fun _ _ => .unknown)) (S, 0, 0) xs = (S, 0, 0)
      exact ih S

/-- Одни лишь эмпирические метаданные — тоже буквальное удержание с нулём объявленных ресурсов. -/
theorem growthAdmissionPlanRollout_empiricalOnly {H : ℕ} (testRuns : ℕ)
    (S : BoundedBatchState V B a r c k capacity) (plan : Fin H → A) :
    growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps risks writes
      (fun _ _ => .empiricalOnly testRuns) S plan = (S, 0, 0) := by
  unfold growthAdmissionPlanRollout
  generalize List.ofFn plan = xs
  induction xs generalizing S with
  | nil => rfl
  | cons idx xs ih =>
      rw [List.foldl_cons]
      change List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes (fun _ _ => .empiricalOnly testRuns)) (S, 0, 0) xs = (S, 0, 0)
      exact ih S

end Boundaries

section RealizedGreedyTrace

variable
    (Zs : A → (_ : BoundedBatchState V B a r c k capacity) → Fin B → V → ℝ)
    (Ds : A → ∀ S : BoundedBatchState V B a r c k capacity,
      EuclideanSpace ℝ (Fin (S.width + 1)))
    (costs memoryCaps operationCaps : A → ℕ)
    (risks : A → ℝ) (writes : A → Option (Σ _ : ℕ, Fin c → ℝ))
    (admissions : ∀ (idx : A) (T : BoundedBatchState V B a r c k capacity),
      GrowthAdmission V T (Zs idx T) (Ds idx T) (costs idx) (memoryCaps idx)
        (operationCaps idx))

variable [Fintype A]

/-- Действие, выбранное в каждом состоянии, фактически достигнутом селектором текущего состояния. -/
noncomputable def growthAdmissionSelectionTrace (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) : Fin H → A :=
  fun t => growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes admissions
    (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps risks writes admissions S0
      operationBudget hop a0 t.val) operationBudget hop a0

/-- Развёртывание реализованного следа сохраняет выбранный путь и произвольные итоги ресурсов. -/
theorem growthAdmissionSelectionTrace_fold_state
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (H : ℕ) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes admissions) w
      (List.ofFn (growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps
        risks writes admissions H w.1 operationBudget hop a0))).1 =
      growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps risks writes admissions
        w.1 operationBudget hop a0 H := by
  induction H generalizing w with
  | zero => rfl
  | succ H ih =>
      rw [List.ofFn_succ, List.foldl_cons]
      have hstep :
          (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps risks writes admissions w
            (growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps risks writes
              admissions (H + 1) w.1 operationBudget hop a0 0)).1 =
            growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes
              admissions w.1 operationBudget hop a0 := by
        simp only [growthAdmissionSelectionTrace, Fin.val_zero, growthAdmissionSelectionPath,
          Function.iterate_zero_apply, growthAdmissionPlanStep]
        rw [growthAdmissionSelectionNext_eq_quarantinedGrowStep]
      have htail :
          (fun i : Fin H => growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps
              risks writes admissions (H + 1) w.1 operationBudget hop a0 i.succ) =
            growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps risks writes
              admissions H
                (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes
                  admissions w.1 operationBudget hop a0) operationBudget hop a0 := by
        funext i
        simp only [growthAdmissionSelectionTrace, Fin.val_succ, growthAdmissionSelectionPath,
          Function.iterate_succ_apply]
      rw [htail, growthAdmissionSelectionPath, Function.iterate_succ_apply]
      simpa only [hstep, growthAdmissionSelectionPath] using
        ih (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps risks writes admissions w
          (growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps risks writes
            admissions (H + 1) w.1 operationBudget hop a0 0))

/-- Точный конечный разомкнутый выбор даёт конечный CE не больший, чем реализованный жадный путь. -/
theorem growthAdmissionPlanSelection_objective_le_realized_path (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0
        (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop a0)).1 ≤
      growthObjective (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0 operationBudget hop a0 H) := by
  have hstate := growthAdmissionSelectionTrace_fold_state Zs Ds costs memoryCaps operationCaps
    risks writes admissions (S0, 0, 0) H operationBudget hop a0
  change (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps risks writes admissions
    S0 (growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps risks writes admissions
      H S0 operationBudget hop a0)).1 =
    growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps risks writes admissions S0
      operationBudget hop a0 H at hstate
  have hfeasible := growthAdmissionPlan_mem_feasible Zs Ds costs memoryCaps operationCaps
    risks writes admissions H S0 operationBudget hop
    (growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps risks writes admissions
      H S0 operationBudget hop a0)
  have hle := growthAdmissionPlanSelection_objective_le Zs Ds costs memoryCaps operationCaps
    risks writes admissions H S0 operationBudget hop a0
    (growthAdmissionSelectionTrace Zs Ds costs memoryCaps operationCaps risks writes admissions
      H S0 operationBudget hop a0) hfeasible
  rw [hstate] at hle
  exact hle

end RealizedGreedyTrace

section PlanResourceAccounting

variable
    (Zs : A → (_ : BoundedBatchState V B a r c k capacity) → Fin B → V → ℝ)
    (Ds : A → ∀ S : BoundedBatchState V B a r c k capacity,
      EuclideanSpace ℝ (Fin (S.width + 1)))
    (costs memoryCaps operationCaps : A → ℕ)
    (risks : A → ℝ) (writes : A → Option (Σ _ : ℕ, Fin c → ℝ))
    (admissions : ∀ (idx : A) (T : BoundedBatchState V B a r c k capacity),
      GrowthAdmission V T (Zs idx T) (Ds idx T) (costs idx) (memoryCaps idx)
        (operationCaps idx))

/-- Один произвольный шаг плана ровно прибавляет учитывающие конструктор объявленные операции. -/
theorem growthAdmissionPlanStep_flops
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (idx : A) :
    (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps risks writes admissions
        w idx).1.state.res.flops =
      w.1.state.res.flops +
        (growthAdmissionOperationIncrement Zs Ds costs memoryCaps operationCaps
          admissions w.1 idx : ℝ) := by
  change (quarantinedGrowStep w.1 (Zs idx w.1) (Ds idx w.1) (costs idx)
      (memoryCaps idx) (operationCaps idx) (admissions idx w.1) (risks idx)
      (writes idx)).state.res.flops =
    w.1.state.res.flops +
      (growthAdmissionOperationIncrement Zs Ds costs memoryCaps operationCaps
        admissions w.1 idx : ℝ)
  cases hadm : admissions idx w.1 with
  | fullyVerified _ =>
      simpa only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm,
        growthCandidateStep] using
        (growthCandidate_flops Zs Ds costs memoryCaps operationCaps risks writes w.1 idx)
  | conditional _ _ =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm,
        Nat.cast_zero, add_zero]
  | empiricalOnly _ =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm,
        Nat.cast_zero, add_zero]
  | budgetViolation _ =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm,
        Nat.cast_zero, add_zero]
  | unknown =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm,
        Nat.cast_zero, add_zero]

/-- Точный баланс объявленных флопов для свёртки из произвольных итогов памяти/операций. -/
theorem growthAdmissionPlanFold_flops
    (w : BoundedBatchState V B a r c k capacity × ℕ × ℕ) (xs : List A) :
    (List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes admissions) w xs).1.state.res.flops + (w.2.2 : ℝ) =
      w.1.state.res.flops +
        ((List.foldl (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
          risks writes admissions) w xs).2.2 : ℝ) := by
  induction xs generalizing w with
  | nil => simp only [List.foldl_nil]
  | cons idx xs ih =>
      rw [List.foldl_cons]
      have hfold := ih (growthAdmissionPlanStep Zs Ds costs memoryCaps operationCaps
        risks writes admissions w idx)
      rw [growthAdmissionPlanStep_flops Zs Ds costs memoryCaps operationCaps
        risks writes admissions w idx] at hfold
      simp only [growthAdmissionPlanStep, Nat.cast_add] at hfold ⊢
      linarith only [hfold]

/-- Развёртывание из нулевых итогов кончается начальными флопами плюс конечными операциями. -/
theorem growthAdmissionPlanRollout_flops {H : ℕ}
    (S : BoundedBatchState V B a r c k capacity) (plan : Fin H → A) :
    (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps risks writes admissions
        S plan).1.state.res.flops =
      S.state.res.flops +
        ((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S plan).2.2 : ℝ) := by
  have h := growthAdmissionPlanFold_flops Zs Ds costs memoryCaps operationCaps
    risks writes admissions (S, 0, 0) (List.ofFn plan)
  simpa only [growthAdmissionPlanRollout, Nat.cast_zero, add_zero] using h


/-- При равных конечном CE и объявленной памяти точный выбор плана также использует не
больше конечных реальных объявленных флопов, чем любой допустимый альтернативный план. -/
theorem growthAdmissionPlanSelection_flops_le_of_objective_eq_and_memory_eq
    [Fintype A] (H : ℕ)
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A)
    (plan : Fin H → A)
    (hfeasible : plan ∈ feasible (growthAdmissionPlanProblemAt Zs Ds costs memoryCaps
        operationCaps risks writes admissions H S0)
      (H * growthMemoryIncrement B V) (H * operationBudget))
    (hce :
      growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
        (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop a0)).1 =
      growthObjective (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0 plan).1)
    (hmemory :
      (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
        (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions H S0 operationBudget hop a0)).2.1 =
      (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0 plan).2.1) :
    (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0
      (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
        risks writes admissions H S0 operationBudget hop a0)).1.state.res.flops ≤
      (growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0 plan).1.state.res.flops := by
  rcases growthAdmissionPlanSelection_lt_or_eq_and_resource_lex Zs Ds costs memoryCaps
      operationCaps risks writes admissions H S0 operationBudget hop a0 plan hfeasible with
    hce_lt | ⟨_, hresources⟩
  · exact (ne_of_lt hce_lt hce).elim
  · rcases Prod.Lex.toLex_le_toLex.mp hresources with hmemory_lt | ⟨_, hoperations⟩
    · rw [hmemory] at hmemory_lt
      exact (lt_irrefl _ hmemory_lt).elim
    · have hopsZ :
          ((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0
            (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
              risks writes admissions H S0 operationBudget hop a0)).2.2 : ℤ) ≤
          ((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0 plan).2.2 : ℤ) := by
        exact neg_le_neg_iff.mp hoperations
      have hopsReal :
          ((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0
            (growthAdmissionPlanSelection Zs Ds costs memoryCaps operationCaps
              risks writes admissions H S0 operationBudget hop a0)).2.2 : ℝ) ≤
          ((growthAdmissionPlanRollout Zs Ds costs memoryCaps operationCaps
              risks writes admissions S0 plan).2.2 : ℝ) := by
        exact_mod_cast hopsZ
      rw [growthAdmissionPlanRollout_flops Zs Ds costs memoryCaps operationCaps
        risks writes admissions S0 (growthAdmissionPlanSelection Zs Ds costs memoryCaps
          operationCaps risks writes admissions H S0 operationBudget hop a0),
        growthAdmissionPlanRollout_flops Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0 plan]
      linarith only [hopsReal]

end PlanResourceAccounting

end Hagi.Contracts.BatchCEGrowthSelection
