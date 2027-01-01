import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Contracts.ObjectiveTrajectory
import Hagi.Unified.ParetoExecution
import Natural
import Hagi.Contracts.BatchCEBudgetExpanded
import Hagi.Contracts.BatchCEBudgetHalf
import Hagi.Contracts.BatchCEGrowth

/-!
Точный конечный выбор на фактических преемниках ограниченного роста.
Поля ресурсов замыкаются на текущем состоянии и считают только его условные
зависящие от ширины ячейки и единицы операций защищённого обучения. Производство кандидатов,
вычисление селектора и физическая память/время вне этого учёта.
-/


namespace Hagi.Contracts.BatchCEGrowthSelection

open Hagi.Contracts.BatchCEGrowth Hagi.Contracts.BudgetedBatchCE
open Hagi.Model.CEExpansion Hagi.State
open Hagi.Unified.ParetoExecution Hagi.Unified.QualityResourceMin
open Prod.Lex

variable {A : Type} {V : Type} [Fintype V] {B a r c k capacity : ℕ}

section Candidates

variable
    (Zs : A → (_ : BoundedBatchState V B a r c k capacity) → Fin B → V → ℝ)
    (Ds : A → ∀ S : BoundedBatchState V B a r c k capacity,
      EuclideanSpace ℝ (Fin (S.width + 1)))
    (costs memoryCaps operationCaps : A → ℕ)
    (risks : A → ℝ) (writes : A → Option (Σ _ : ℕ, Fin c → ℝ))

/-- Фактический охраняемый преемник для одного кандидата в текущем состоянии. -/
noncomputable def growthCandidateStep (S : BoundedBatchState V B a r c k capacity) (idx : A) :
    BoundedBatchState V B a r c k capacity :=
  boundedGrowStep S (Zs idx S) (Ds idx S) (costs idx)
    (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx)

/-- Новые логические ячейки модели/моментов и сохранённых признаков, если кандидат допущен. -/
noncomputable def growthCandidateMemoryIncrement
    (S : BoundedBatchState V B a r c k capacity) (idx : A) : ℕ := by
  classical
  exact if GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) then
    growthMemoryIncrement B V
  else 0

/-- Объявленные операции охраняемого обучения при допуске и ноль при отказе. -/
noncomputable def growthCandidateOperationIncrement
    (S : BoundedBatchState V B a r c k capacity) (idx : A) : ℕ := by
  classical
  exact if GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) then
    growthOperations B V (costs idx)
  else 0

/-- Конечная задача контроллера, специализированная в опорном состоянии `S`.
Ресурсы условны относительно того же состояния; шаги кандидата используют каждое
входное состояние, которое им дано. -/
noncomputable def growthProblemAt (S : BoundedBatchState V B a r c k capacity) :
    ControllerProblem A (BoundedBatchState V B a r c k capacity) := by
  classical
  exact
    { value := fun T => -growthObjective T
      step := fun idx T => growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes T idx
      memory := fun idx =>
        growthCandidateMemoryIncrement Zs Ds costs memoryCaps operationCaps S idx
      operations := fun idx =>
        growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S idx
      safe := fun idx => ∀ T,
        growthObjective
          (growthCandidateStep Zs Ds costs memoryCaps operationCaps
            risks writes T idx) ≤ growthObjective T }

/-- Приращения ячеек — в точности изменение ячеек модели/моментов плюс сохранённых признаков. -/
theorem growthCandidate_cell_increment (S : BoundedBatchState V B a r c k capacity) (idx : A) :
    growthCandidateMemoryIncrement Zs Ds costs memoryCaps operationCaps S idx +
        (expandedStateCoefficients * S.width + featurePayloadCells B V S.width) =
      expandedStateCoefficients *
          (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx).width +
        featurePayloadCells B V
          (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx).width := by
  classical
  by_cases hlegal : GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx)
  · have hwidth :
        (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx).width =
          S.width + 1 :=
      (boundedGrowStep_legal_iff_width_succ S (Zs idx S) (Ds idx S) (costs idx)
        (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx)).mp hlegal
    simp only [growthCandidateMemoryIncrement, hlegal, ite_true, hwidth,
      featurePayloadCells, growthMemoryIncrement]
    ring
  · have hnext : growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx = S :=
      boundedGrowStep_of_not_legal S (Zs idx S) (Ds idx S) (costs idx)
        (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal
    simp only [growthCandidateMemoryIncrement, hlegal, ite_false, hnext, zero_add]

/-- Условное приращение операций ровно прибавляется к накопленным объявленным флопам. -/
theorem growthCandidate_flops (S : BoundedBatchState V B a r c k capacity) (idx : A) :
    (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx).state.res.flops =
      S.state.res.flops +
        (growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S idx : ℝ) := by
  classical
  unfold growthCandidateStep
  by_cases hlegal : GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx)
  · rw [boundedGrowStep_flops_of_legal S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal]
    simp only [growthCandidateOperationIncrement, hlegal, ite_true]
  · rw [boundedGrowStep_of_not_legal S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal]
    simp [growthCandidateOperationIncrement, hlegal]

/-- Строгий фактический спуск CE допускает кандидата и определяет его точные объявленные ресурсы. -/
theorem growthCandidate_legal_width_succ_flops_of_objective_lt_current
    (S : BoundedBatchState V B a r c k capacity) (idx : A)
    (hlt : growthObjective
      (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx) <
        growthObjective S) :
    GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx) (memoryCaps idx)
        (operationCaps idx) ∧
      (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx).width =
        S.width + 1 ∧
      (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S
        idx).state.res.flops =
        S.state.res.flops + (growthOperations B V (costs idx) : ℝ) := by
  classical
  by_cases hlegal : GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx)
  · refine ⟨hlegal, ?_, ?_⟩
    · exact (boundedGrowStep_legal_iff_width_succ S (Zs idx S) (Ds idx S) (costs idx)
        (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx)).mp hlegal
    · have hflops := growthCandidate_flops Zs Ds costs memoryCaps operationCaps
        risks writes S idx
      simp only [growthCandidateOperationIncrement, hlegal, ite_true] at hflops
      exact hflops
  · have hnext : growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S idx = S :=
      boundedGrowStep_of_not_legal S (Zs idx S) (Ds idx S) (costs idx)
        (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal
    rw [hnext] at hlt
    exact (lt_irrefl _ hlt).elim

/-- Условное приращение операций ровно вычитается из реального остатка бюджета. -/
theorem growthCandidate_budget (S : BoundedBatchState V B a r c k capacity) (idx : A) :
    (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx).state.res.budget =
      S.state.res.budget -
        (growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S idx : ℝ) := by
  classical
  unfold growthCandidateStep
  by_cases hlegal : GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx)
  · rw [boundedGrowStep_budget_of_legal S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal]
    simp only [growthCandidateOperationIncrement, hlegal, ite_true]
  · rw [boundedGrowStep_of_not_legal S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal]
    simp [growthCandidateOperationIncrement, hlegal]

/-- Неотрицательный остаток бюджета сохраняется при любом тотализованном исходе кандидата. -/
theorem growthCandidate_budget_nonneg (S : BoundedBatchState V B a r c k capacity)
    (idx : A) (hinitial : 0 ≤ S.state.res.budget) :
    0 ≤
      (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes
        S idx).state.res.budget := by
  classical
  unfold growthCandidateStep
  by_cases hlegal : GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx)
  · exact boundedGrowStep_budget_nonneg_of_legal S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal
  · rw [boundedGrowStep_of_not_legal S (Zs idx S) (Ds idx S) (costs idx)
      (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal]
    exact hinitial

/-- CE известного батча каждого фактического кандидата не возрастает. -/
theorem growthCandidate_objective_le (S : BoundedBatchState V B a r c k capacity) (idx : A) :
    growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx) ≤
      growthObjective S := by
  exact batchCEObjective_boundedGrowStep_le S (Zs idx S) (Ds idx S) (costs idx)
    (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx)

/-- Универсальный предикат безопасности модели разрешим из доказанного
неубывания CE каждого кандидата без выполнения поиска архитектуры. -/
noncomputable instance growthProblemAt_decidable_safe
    (S : BoundedBatchState V B a r c k capacity) :
    DecidablePred (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S).safe := by
  intro idx
  exact isTrue (fun T =>
    growthCandidate_objective_le Zs Ds costs memoryCaps operationCaps risks writes T idx)

variable [Fintype A]

/-- Все кандидаты осуществимы со своими точными условными приращениями ресурсов. -/
theorem growthCandidate_mem_feasible (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (idx : A) :
    idx ∈ feasible (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S)
      (growthMemoryIncrement B V) operationBudget := by
  classical
  apply mem_feasible.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact growthCandidate_objective_le Zs Ds costs memoryCaps operationCaps risks writes T idx
  · by_cases hlegal : GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
        (memoryCaps idx) (operationCaps idx)
    · simp only [growthProblemAt, growthCandidateMemoryIncrement, hlegal, ite_true]
      exact le_rfl
    · simp only [growthProblemAt, growthCandidateMemoryIncrement, hlegal, ite_false]
      exact Nat.zero_le _
  · by_cases hlegal : GrowthLegal V S (Zs idx S) (Ds idx S) (costs idx)
        (memoryCaps idx) (operationCaps idx)
    · simpa only [growthProblemAt, growthCandidateOperationIncrement, hlegal, ite_true] using
        hop idx
    · simp only [growthProblemAt, growthCandidateOperationIncrement, hlegal, ite_false]
      exact Nat.zero_le _

/-- Каждый поданный кандидат приемлем по полу эмпирической нерегрессии. -/
theorem growthCandidate_quality_eligible (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (idx : A) :
    qualityEligible (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
      (growthMemoryIncrement B V) operationBudget (-growthObjective S) idx := by
  classical
  refine ⟨growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes S
    operationBudget hop idx, ?_⟩
  exact neg_le_neg
    (growthCandidate_objective_le Zs Ds costs memoryCaps operationCaps risks writes S idx)

/-- Существующий точный конечный лексикографический селектор на этом семействе кандидатов. -/
noncomputable def growthSelection (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) : A :=
  selection (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
    (growthMemoryIncrement B V) operationBudget a0
    (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0)

/-- Фактический охраняемый преемник, порождённый выбранным кандидатом. -/
noncomputable def growthSelectionNext (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    BoundedBatchState V B a r c k capacity :=
  growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S
    (growthSelection
            Zs Ds costs memoryCaps operationCaps risks writes S
            operationBudget hop a0)

/-- Точная оптимальность CE среди поданных конечных кандидатов при их общих пределах. -/
theorem growthSelection_objective_le_candidate (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A) :
    growthObjective (growthSelectionNext Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0) ≤
    growthObjective
      (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx) := by
  have h := selection_quality_optimal
    (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
    (growthMemoryIncrement B V) operationBudget a0
    (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0)
    idx (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop idx)
  simpa only [selectedNext, growthProblemAt, growthSelectionNext, growthSelection,
    neg_neg] using neg_le_neg h

/-- Положительный запас остаточного допуска на данном компараторе даёт
строгий спуск фактического канонического выбранного преемника и его точные ресурсы. -/
theorem growthSelection_legal_width_succ_flops_of_residualAdmissionMargin_pos
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A)
    (hZ : Zs idx S = residualFeatures S)
    (hD : Ds idx S = residualDirection S)
    (hpositive : 0 < residualAdmissionMargin S (costs idx) (memoryCaps idx)
      (operationCaps idx)) :
    let sel := growthSelection Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0
    GrowthLegal V S (Zs sel S) (Ds sel S) (costs sel) (memoryCaps sel)
        (operationCaps sel) ∧
      (growthSelectionNext Zs Ds costs memoryCaps operationCaps risks writes S
        operationBudget hop a0).width = S.width + 1 ∧
      (growthSelectionNext Zs Ds costs memoryCaps operationCaps risks writes S
        operationBudget hop a0).state.res.flops =
        S.state.res.flops + (growthOperations B V (costs sel) : ℝ) := by
  dsimp only
  have hbound :
      residualAdmissionMargin S (costs idx) (memoryCaps idx)
          (operationCaps idx) ≤
        growthObjective S -
          growthObjective (growthCandidateStep Zs Ds costs
            memoryCaps operationCaps risks writes S idx) := by
    simpa only [growthCandidateStep, hZ, hD] using
      (residualAdmissionMargin_le_objective_sub S (costs idx)
        (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx))
  have hcomparator :
      growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S idx) < growthObjective S := by
    linarith only [hbound, hpositive]
  have hselected :=
    lt_of_le_of_lt
      (growthSelection_objective_le_candidate Zs Ds costs memoryCaps operationCaps
        risks writes S operationBudget hop a0 idx) hcomparator
  have hselected' :
      growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S (growthSelection Zs Ds costs memoryCaps operationCaps
          risks writes S operationBudget hop a0)) < growthObjective S := by
    simpa only [growthSelectionNext] using hselected
  have h := growthCandidate_legal_width_succ_flops_of_objective_lt_current
    Zs Ds costs memoryCaps operationCaps risks writes S
    (growthSelection Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0) hselected'
  simpa only [growthSelectionNext] using h

/-- Равномерная ошибка CE данного батча ограничивает фактического преемника, выбранного оценкой;
это не даёт ни оценщика, ни гарантии точности на отложенных данных. -/
theorem growthDominatingSelection_objective_le_candidate_of_uniform_error
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A)
    (estimate : BoundedBatchState V B a r c k capacity → ℝ) (eps : ℝ)
    (heps : 0 ≤ eps)
    (herr : ∀ idx, |estimate (growthCandidateStep Zs Ds costs memoryCaps operationCaps
      risks writes S idx) -
      growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S idx)| ≤ eps) :
    let p := growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S
    let pE := withEstimatedValue p (fun T => -estimate T)
    let E := scoreDominatingIn pE S (growthMemoryIncrement B V) operationBudget Finset.univ
    let hStayE : a0 ∈ E := Finset.mem_filter.mpr
      ⟨(mem_feasible_withEstimatedValue p (fun T => -estimate T)).mpr
          (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps
            risks writes S operationBudget hop a0),
        a0, Finset.mem_univ a0, le_rfl⟩
    growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S (selectionIn pE S E a0 hStayE)) ≤
      growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S idx) + 2 * eps := by
  classical
  let p := growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S
  let pE := withEstimatedValue p (fun T => -estimate T)
  let E := scoreDominatingIn pE S (growthMemoryIncrement B V) operationBudget Finset.univ
  let hStayE : a0 ∈ E := Finset.mem_filter.mpr
    ⟨(mem_feasible_withEstimatedValue p (fun T => -estimate T)).mpr
        (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps
          risks writes S operationBudget hop a0),
      a0, Finset.mem_univ a0, le_rfl⟩
  have hsub : Finset.univ ⊆ feasible p (growthMemoryIncrement B V) operationBudget := by
    intro i _
    exact growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps
      risks writes S operationBudget hop i
  have herr' : ∀ i : A,
      |p.value (p.step i S) - (fun T => -estimate T) (p.step i S)| ≤ eps := by
    intro i
    simpa only [p, growthProblemAt, neg_sub_neg] using herr i
  have h := robust_quality_lower_selectionIn_scoreDominatingIn p
    (fun T => -estimate T) S (growthMemoryIncrement B V) operationBudget
    Finset.univ a0 (Finset.mem_univ a0) hsub eps heps herr' idx
    (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps
      risks writes S operationBudget hop idx)
  change -growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
      risks writes S idx) - 2 * eps ≤
    -growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
      risks writes S (selectionIn pE S E a0 hStayE)) at h
  linarith

/-- Строгий прогресс CE на данном батче, когда фактический запас кандидата превосходит
равномерную ошибку CE данного батча; оценщик или оракул не предоставляются. -/
theorem growthDominatingSelection_objective_lt_current_of_margin
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A)
    (estimate : BoundedBatchState V B a r c k capacity → ℝ) (eps : ℝ)
    (heps : 0 ≤ eps)
    (herr : ∀ idx, |estimate (growthCandidateStep Zs Ds costs memoryCaps operationCaps
      risks writes S idx) -
      growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S idx)| ≤ eps)
    (hmargin : growthObjective
        (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx) +
      2 * eps < growthObjective S) :
    let p := growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S
    let pE := withEstimatedValue p (fun T => -estimate T)
    let E := scoreDominatingIn pE S (growthMemoryIncrement B V) operationBudget Finset.univ
    let hStayE : a0 ∈ E := Finset.mem_filter.mpr
      ⟨(mem_feasible_withEstimatedValue p (fun T => -estimate T)).mpr
          (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps
            risks writes S operationBudget hop a0),
        a0, Finset.mem_univ a0, le_rfl⟩
    growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S (selectionIn pE S E a0 hStayE)) < growthObjective S := by
  have h := growthDominatingSelection_objective_le_candidate_of_uniform_error
    Zs Ds costs memoryCaps operationCaps risks writes S operationBudget hop a0 idx
    estimate eps heps herr
  dsimp only at h ⊢
  exact lt_of_le_of_lt h hmargin

/-- Строгий прогресс CE на данном батче, когда удвоенная равномерная ошибка меньше
фактического запаса остаточного допуска данного кандидата. -/
theorem growthDominatingSelection_objective_lt_current_of_residualAdmissionMargin
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A)
    (estimate : BoundedBatchState V B a r c k capacity → ℝ) (eps : ℝ)
    (heps : 0 ≤ eps)
    (herr : ∀ idx, |estimate (growthCandidateStep Zs Ds costs memoryCaps operationCaps
      risks writes S idx) -
      growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S idx)| ≤ eps)
    (hZ : Zs idx S = residualFeatures S)
    (hD : Ds idx S = residualDirection S)
    (hsep : 2 * eps < residualAdmissionMargin S (costs idx) (memoryCaps idx)
      (operationCaps idx)) :
    let p := growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S
    let pE := withEstimatedValue p (fun T => -estimate T)
    let E := scoreDominatingIn pE S (growthMemoryIncrement B V) operationBudget Finset.univ
    let hStayE : a0 ∈ E := Finset.mem_filter.mpr
      ⟨(mem_feasible_withEstimatedValue p (fun T => -estimate T)).mpr
          (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps
            risks writes S operationBudget hop a0),
        a0, Finset.mem_univ a0, le_rfl⟩
    growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps
        risks writes S (selectionIn pE S E a0 hStayE)) < growthObjective S := by
  have hbound :
      residualAdmissionMargin S (costs idx) (memoryCaps idx)
          (operationCaps idx) ≤
        growthObjective S -
          growthObjective (growthCandidateStep Zs Ds costs
            memoryCaps operationCaps risks writes S idx) := by
    simpa only [growthCandidateStep, hZ, hD] using
      (residualAdmissionMargin_le_objective_sub S (costs idx)
        (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx))
  have hmargin :
      growthObjective (growthCandidateStep Zs Ds costs memoryCaps
          operationCaps risks writes S idx) +
        2 * eps < growthObjective S := by
    linarith only [hbound, hsep]
  exact growthDominatingSelection_objective_lt_current_of_margin
    Zs Ds costs memoryCaps operationCaps risks writes S
    operationBudget hop a0 idx estimate eps heps herr hmargin

/-- Нерегрессия идёт через поданного свидетеля, а не через предположение тождественного действия. -/
theorem growthSelection_objective_le_current (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    growthObjective (growthSelectionNext Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0) ≤ growthObjective S := by
  calc
    _ ≤ growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes
        S a0) :=
      growthSelection_objective_le_candidate Zs Ds costs memoryCaps operationCaps risks writes S
        operationBudget hop a0 a0
    _ ≤ growthObjective S :=
      growthCandidate_objective_le Zs Ds costs memoryCaps operationCaps risks writes S a0

/-- Трёхкоординатная Парето-недоминируемость внутри этого точного конечного семейства. -/
theorem growthSelection_pareto (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) {idx : A}
    (hquality : growthObjective
        (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx) ≤
      growthObjective (growthSelectionNext Zs Ds costs memoryCaps operationCaps risks writes S
        operationBudget hop a0))
    (hmemory : growthCandidateMemoryIncrement Zs Ds costs memoryCaps operationCaps S idx ≤
      growthCandidateMemoryIncrement Zs Ds costs memoryCaps operationCaps S
        (growthSelection
            Zs Ds costs memoryCaps operationCaps risks writes S
            operationBudget hop a0))
    (hoperations : growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S idx ≤
      growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S
        (growthSelection
            Zs Ds costs memoryCaps operationCaps risks writes S
            operationBudget hop a0)) :
    growthObjective (growthCandidateStep Zs Ds costs memoryCaps operationCaps risks writes S idx) =
        growthObjective (growthSelectionNext Zs Ds costs memoryCaps operationCaps risks writes S
          operationBudget hop a0) ∧
      growthCandidateMemoryIncrement Zs Ds costs memoryCaps operationCaps S idx =
        growthCandidateMemoryIncrement Zs Ds costs memoryCaps operationCaps S
          (growthSelection
            Zs Ds costs memoryCaps operationCaps risks writes S
            operationBudget hop a0) ∧
      growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S idx =
        growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S
          (growthSelection
            Zs Ds costs memoryCaps operationCaps risks writes S
            operationBudget hop a0) := by
  have hfeasible := growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes S
    operationBudget hop idx
  have hq := neg_le_neg hquality
  have hmem :
      (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S).memory idx ≤
      (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S).memory
        (selection
          (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
          (growthMemoryIncrement B V) operationBudget a0
          (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes
            S operationBudget hop a0)) := by
    simpa only [growthProblemAt, growthSelection] using hmemory
  have hops :
      (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S).operations idx ≤
      (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S).operations
        (selection
          (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
          (growthMemoryIncrement B V) operationBudget a0
          (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes
            S operationBudget hop a0)) := by
    simpa only [growthProblemAt, growthSelection] using hoperations
  have hpareto := selection_pareto
    (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
    (growthMemoryIncrement B V) operationBudget a0
    (growthCandidate_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0)
    hfeasible hq hmem hops
  simpa only [selectedNext, growthProblemAt, growthSelectionNext, growthSelection, neg_inj] using
    hpareto

/-- Точный условный минимум ресурса среди кандидатов, удовлетворяющих полу CE.
Это отдельный результат «ресурс прежде всего», а не «качество прежде всего» и не оптимальность по трём координатам. -/
theorem growthMinResource_cost_min (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    ∀ b, qualityEligible (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
        (growthMemoryIncrement B V) operationBudget (-growthObjective S) b →
      resourceCost (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S)
        (minimumResource (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
          (growthMemoryIncrement B V) operationBudget (-growthObjective S) a0
          (growthCandidate_quality_eligible Zs Ds costs memoryCaps operationCaps risks writes S
            operationBudget hop a0)) ≤
      resourceCost (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) b := by
  exact minimumResource_cost_min
    (growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S) S
    (growthMemoryIncrement B V) operationBudget (-growthObjective S) a0
    (growthCandidate_quality_eligible Zs Ds costs memoryCaps operationCaps risks writes S
      operationBudget hop a0)

end Candidates

section AdmissionYield

variable
    (Zs : A → (_ : BoundedBatchState V B a r c k capacity) → Fin B → V → ℝ)
    (Ds : A → ∀ S : BoundedBatchState V B a r c k capacity,
      EuclideanSpace ℝ (Fin (S.width + 1)))
    (costs memoryCaps operationCaps : A → ℕ)
    (risks : A → ℝ) (writes : A → Option (Σ _ : ℕ, Fin c → ℝ))
    (admissions : ∀ (idx : A) (T : BoundedBatchState V B a r c k capacity),
      GrowthAdmission V T (Zs idx T) (Ds idx T) (costs idx) (memoryCaps idx)
        (operationCaps idx))

/-- Маржа CE поданного батча на единицу приращения аддитивного счётчика операций модели. -/
noncomputable def smoothedGrowthYield (S T : BoundedBatchState V B a r c k capacity) : ℝ :=
  (growthObjective S - growthObjective T) / (T.state.res.flops - S.state.res.flops + 1)

/-- Сырые допуски бесплатны, пока их конструктор полностью не проверен. -/
noncomputable def growthAdmissionMemoryIncrement
    (S : BoundedBatchState V B a r c k capacity) (idx : A) : ℕ :=
  match admissions idx S with
  | .fullyVerified _ =>
      growthCandidateMemoryIncrement Zs Ds costs memoryCaps operationCaps S idx
  | .conditional _ _ => 0
  | .empiricalOnly _ => 0
  | .budgetViolation _ => 0
  | .unknown => 0

/-- Сырые допуски не потребляют объявленных операций охраняемого обучения без проверки. -/
noncomputable def growthAdmissionOperationIncrement
    (S : BoundedBatchState V B a r c k capacity) (idx : A) : ℕ :=
  match admissions idx S with
  | .fullyVerified _ =>
      growthCandidateOperationIncrement Zs Ds costs memoryCaps operationCaps S idx
  | .conditional _ _ => 0
  | .empiricalOnly _ => 0
  | .budgetViolation _ => 0
  | .unknown => 0

/-- Конечная задача с фактическими шагами в карантине и стоимостями опорного состояния. -/
noncomputable def growthAdmissionProblemAt (S : BoundedBatchState V B a r c k capacity) :
    ControllerProblem A (BoundedBatchState V B a r c k capacity) := by
  classical
  exact
    { growthProblemAt Zs Ds costs memoryCaps operationCaps risks writes S with
      value := smoothedGrowthYield S
      step := fun idx T => quarantinedGrowStep T (Zs idx T) (Ds idx T) (costs idx)
        (memoryCaps idx) (operationCaps idx) (admissions idx T) (risks idx) (writes idx)
      safe := fun idx => ∀ T,
        growthObjective (quarantinedGrowStep T (Zs idx T) (Ds idx T) (costs idx)
          (memoryCaps idx) (operationCaps idx) (admissions idx T) (risks idx)
          (writes idx)) ≤ growthObjective T
      memory := growthAdmissionMemoryIncrement Zs Ds costs memoryCaps operationCaps admissions S
      operations := growthAdmissionOperationIncrement Zs Ds costs memoryCaps operationCaps
        admissions S }

/-- Карантинное не возрастание разрешает предикат безопасности уровня модели. -/
noncomputable instance growthAdmissionProblemAt_decidable_safe
    (S : BoundedBatchState V B a r c k capacity) :
    DecidablePred (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes
      admissions S).safe := by
  intro idx
  exact isTrue (fun T => growthObjective_quarantinedGrowStep_le T (Zs idx T) (Ds idx T)
    (costs idx) (memoryCaps idx) (operationCaps idx) (admissions idx T) (risks idx)
    (writes idx))

variable [Fintype A]

/-- Каждый кандидат в карантине осуществим при общем пределе проверенных операций. -/
theorem growthAdmission_mem_feasible (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (idx : A) :
    idx ∈ feasible (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes
      admissions S) (growthMemoryIncrement B V) operationBudget := by
  classical
  apply mem_feasible.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact growthObjective_quarantinedGrowStep_le T (Zs idx T) (Ds idx T) (costs idx)
      (memoryCaps idx) (operationCaps idx) (admissions idx T) (risks idx) (writes idx)
  · cases hadm : admissions idx S with
    | fullyVerified hlegal =>
        simp only [growthAdmissionProblemAt, growthAdmissionMemoryIncrement, hadm,
          growthCandidateMemoryIncrement, hlegal, ite_true]
        exact le_rfl
    | conditional _ _ =>
        simp only [growthAdmissionProblemAt, growthAdmissionMemoryIncrement, hadm]
        exact Nat.zero_le _
    | empiricalOnly _ =>
        simp only [growthAdmissionProblemAt, growthAdmissionMemoryIncrement, hadm]
        exact Nat.zero_le _
    | budgetViolation _ =>
        simp only [growthAdmissionProblemAt, growthAdmissionMemoryIncrement, hadm]
        exact Nat.zero_le _
    | unknown =>
        simp only [growthAdmissionProblemAt, growthAdmissionMemoryIncrement, hadm]
        exact Nat.zero_le _
  · cases hadm : admissions idx S with
    | fullyVerified hlegal =>
        simpa only [growthAdmissionProblemAt, growthAdmissionOperationIncrement, hadm,
          growthCandidateOperationIncrement, hlegal, ite_true] using hop idx
    | conditional _ _ =>
        simp only [growthAdmissionProblemAt, growthAdmissionOperationIncrement, hadm]
        exact Nat.zero_le _
    | empiricalOnly _ =>
        simp only [growthAdmissionProblemAt, growthAdmissionOperationIncrement, hadm]
        exact Nat.zero_le _
    | budgetViolation _ =>
        simp only [growthAdmissionProblemAt, growthAdmissionOperationIncrement, hadm]
        exact Nat.zero_le _
    | unknown =>
        simp only [growthAdmissionProblemAt, growthAdmissionOperationIncrement, hadm]
        exact Nat.zero_le _

/-- Тонкое переиспользование существующего точного конечного селектора. -/
noncomputable def growthAdmissionSelection (S : BoundedBatchState V B a r c k capacity)
    (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) : A :=
  selection (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes
    admissions S) S (growthMemoryIncrement B V) operationBudget a0
    (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes admissions S
      operationBudget hop a0)

/-- Выбранный преемник в карантине максимизирует выход в этом осуществимом конечном банке. -/
theorem growthAdmissionSelection_smoothedGrowthYield_ge_candidate
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A)
    (hfeasible : idx ∈ feasible
      (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes admissions S)
      (growthMemoryIncrement B V) operationBudget) :
    smoothedGrowthYield S (quarantinedGrowStep S (Zs idx S) (Ds idx S) (costs idx)
        (memoryCaps idx) (operationCaps idx) (admissions idx S) (risks idx) (writes idx)) ≤
      smoothedGrowthYield S (selectedNext
        (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes admissions S)
        S (growthMemoryIncrement B V) operationBudget a0
        (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes admissions
          S operationBudget hop a0)) :=
  selection_quality_optimal
    (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes admissions S)
    S (growthMemoryIncrement B V) operationBudget a0
    (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes admissions S
      operationBudget hop a0) idx hfeasible

/-- Выбранная карантинная безопасность даёт не возрастание CE батча в опорном состоянии. -/
theorem growthAdmissionSelection_objective_le_current
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    growthObjective (selectedNext
      (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes admissions S)
      S (growthMemoryIncrement B V) operationBudget a0
      (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0)) ≤ growthObjective S := by
  have hselected := selection_admissible
    (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes admissions S)
    S (growthMemoryIncrement B V) operationBudget a0
    (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes admissions S
      operationBudget hop a0)
  have hsafe := (mem_feasible.mp hselected).1
  exact hsafe S

omit [Fintype A] in
/-- Фактические преемники в карантине никогда не уменьшают счётчик операций модели. -/
theorem quarantinedGrowStep_flops_sub_nonneg
    (T : BoundedBatchState V B a r c k capacity) (idx : A) :
    0 ≤ (quarantinedGrowStep T (Zs idx T) (Ds idx T) (costs idx) (memoryCaps idx)
      (operationCaps idx) (admissions idx T) (risks idx) (writes idx)).state.res.flops -
        T.state.res.flops := by
  cases admissions idx T with
  | fullyVerified hlegal =>
      rw [quarantinedGrowStep, boundedGrowStep_flops_of_legal T (Zs idx T) (Ds idx T)
        (costs idx) (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal]
      simpa only [add_sub_cancel_left] using
        Nat.cast_nonneg (α := ℝ) (growthOperations B V (costs idx))
  | conditional _ _ => simp only [quarantinedGrowStep, sub_self, le_refl]
  | empiricalOnly _ => simp only [quarantinedGrowStep, sub_self, le_refl]
  | budgetViolation _ => simp only [quarantinedGrowStep, sub_self, le_refl]
  | unknown => simp only [quarantinedGrowStep, sub_self, le_refl]

omit [Fintype A] in
/-- Фактические преемники в карантине имеют неотрицательный one-additive сглаженный выход. -/
theorem smoothedGrowthYield_quarantinedGrowStep_nonneg
    (T : BoundedBatchState V B a r c k capacity) (idx : A) :
    0 ≤ smoothedGrowthYield T (quarantinedGrowStep T (Zs idx T) (Ds idx T) (costs idx)
      (memoryCaps idx) (operationCaps idx) (admissions idx T) (risks idx) (writes idx)) := by
  have hnumerator : 0 ≤ growthObjective T - growthObjective
      (quarantinedGrowStep T (Zs idx T) (Ds idx T) (costs idx) (memoryCaps idx)
        (operationCaps idx) (admissions idx T) (risks idx) (writes idx)) :=
    sub_nonneg.mpr (growthObjective_quarantinedGrowStep_le T (Zs idx T) (Ds idx T)
      (costs idx) (memoryCaps idx) (operationCaps idx) (admissions idx T) (risks idx)
      (writes idx))
  have hflops := quarantinedGrowStep_flops_sub_nonneg Zs Ds costs memoryCaps operationCaps
    risks writes admissions T idx
  exact div_nonneg hnumerator (by linarith)

/-- У равных фактических преемников нулевой сглаженный выход без случая нулевого знаменателя. -/
theorem smoothedGrowthYield_self (S : BoundedBatchState V B a r c k capacity) :
    smoothedGrowthYield S S = 0 := by
  simp [smoothedGrowthYield]

open Filter Topology

/-- Фактический преемник в карантине, выбранный в текущем состоянии. -/
noncomputable def growthAdmissionSelectionNext
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    BoundedBatchState V B a r c k capacity :=
  selectedNext
    (growthAdmissionProblemAt Zs Ds costs memoryCaps operationCaps risks writes admissions S)
    S (growthMemoryIncrement B V) operationBudget a0
    (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes admissions S
      operationBudget hop a0)

/-- Выбранный преемник — шаг в карантине по выбранному индексу текущего состояния. -/
theorem growthAdmissionSelectionNext_eq_quarantinedGrowStep
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0 =
      quarantinedGrowStep S
        (Zs (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S
          operationBudget hop a0) S)
        (Ds (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S
          operationBudget hop a0) S)
        (costs (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S
          operationBudget hop a0))
        (memoryCaps (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes
          admissions S operationBudget hop a0))
        (operationCaps (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes
          admissions S operationBudget hop a0))
        (admissions
          (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes admissions S
            operationBudget hop a0) S)
        (risks (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S operationBudget hop a0))
        (writes (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S operationBudget hop a0)) := by
  rfl

/-- Стандартная итерация фактического выбранного преемника, без отдельной рамки состояний. -/
noncomputable def growthAdmissionSelectionPath
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) (n : ℕ) :
    BoundedBatchState V B a r c k capacity :=
  (fun T => growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes
    admissions T operationBudget hop a0)^[n] S0

/-- Объявленные операции вносит только выбранный конструктор;
  	  оценка банка не оплачивается. -/
theorem growthAdmissionSelectionNext_flops
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0).state.res.flops =
      S.state.res.flops +
        (growthAdmissionOperationIncrement Zs Ds costs memoryCaps operationCaps admissions S
          (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes admissions S
            operationBudget hop a0) : ℝ) := by
  rw [growthAdmissionSelectionNext_eq_quarantinedGrowStep]
  cases hadm : admissions
      (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0) S with
  | fullyVerified hlegal =>
      rw [quarantinedGrowStep, boundedGrowStep_flops_of_legal S
        (Zs (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S
          operationBudget hop a0) S)
        (Ds (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S
          operationBudget hop a0) S)
        (costs (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
          risks writes admissions S
          operationBudget hop a0))
        (memoryCaps (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes
          admissions S operationBudget hop a0))
        (operationCaps (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes
          admissions S operationBudget hop a0)) (risks _) (writes _) hlegal]
      simp only [growthAdmissionOperationIncrement, hadm, growthCandidateOperationIncrement,
        hlegal, ite_true]
  | conditional _ _ =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm, Nat.cast_zero,
        add_zero]
  | empiricalOnly _ =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm, Nat.cast_zero,
        add_zero]
  | budgetViolation _ =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm, Nat.cast_zero,
        add_zero]
  | unknown =>
      simp only [quarantinedGrowStep, growthAdmissionOperationIncrement, hadm, Nat.cast_zero,
        add_zero]

/-- Положительный выход фактического кандидата влечёт строгий прогресс CE поданного батча. -/
theorem growthAdmissionSelectionNext_objective_lt_of_candidate_pos
    (S : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A)
    (hpositive : 0 < smoothedGrowthYield S
      (quarantinedGrowStep S (Zs idx S) (Ds idx S) (costs idx) (memoryCaps idx)
        (operationCaps idx) (admissions idx S) (risks idx) (writes idx))) :
    growthObjective
      (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps
        risks writes admissions S operationBudget hop a0) < growthObjective S := by
  have hle : smoothedGrowthYield S
      (quarantinedGrowStep S (Zs idx S) (Ds idx S) (costs idx) (memoryCaps idx)
        (operationCaps idx) (admissions idx S) (risks idx) (writes idx)) ≤
      smoothedGrowthYield S (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps
        risks writes admissions S operationBudget hop a0) := by
    simpa only [growthAdmissionSelectionNext] using
      growthAdmissionSelection_smoothedGrowthYield_ge_candidate
        Zs Ds costs memoryCaps operationCaps risks writes admissions S operationBudget hop a0 idx
        (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps
          risks writes admissions S
          operationBudget hop idx)
  have hselectedPos : 0 < smoothedGrowthYield S
      (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0) := lt_of_lt_of_le hpositive hle
  have hflops : 0 ≤
      (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0).state.res.flops - S.state.res.flops := by
    rw [growthAdmissionSelectionNext_eq_quarantinedGrowStep]
    exact quarantinedGrowStep_flops_sub_nonneg Zs Ds costs memoryCaps operationCaps risks writes
      admissions S
      (growthAdmissionSelection Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0)
  have hdenom : 0 <
      (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions S
        operationBudget hop a0).state.res.flops - S.state.res.flops + 1 := by
    linarith
  unfold smoothedGrowthYield at hselectedPos
  have hnumerator : 0 < growthObjective S -
      growthObjective (growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps
        risks writes admissions S operationBudget hop a0) :=
    (div_pos_iff_of_pos_right hdenom).mp hselectedPos
  exact sub_pos.mp hnumerator

/-- CE поданного батча антитонен вдоль выбранных итераций. -/
theorem growthObjective_iteratedGrowthAdmissionSelection_antitone
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    Antitone (fun n : ℕ => growthObjective
      (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
        operationBudget hop a0 n)) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold growthAdmissionSelectionPath
  rw [Function.iterate_succ_apply']
  simpa only [growthAdmissionSelectionNext] using
    growthAdmissionSelection_objective_le_current Zs Ds costs memoryCaps operationCaps risks writes
      admissions
      (((fun T : BoundedBatchState V B a r c k capacity =>
        growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions T
          operationBudget hop a0)^[n]) S0)
      operationBudget hop a0

/-- Неотрицательный начальный бюджет сохраняется вдоль каждой выбранной итерации в карантине. -/
theorem iteratedGrowthAdmissionSelection_budget_nonneg
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A)
    (hinitial : 0 ≤ S0.state.res.budget) (n : ℕ) :
    0 ≤ (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
      operationBudget hop a0 n).state.res.budget := by
  unfold growthAdmissionSelectionPath
  induction n with
  | zero => exact hinitial
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      set S := ((fun T : BoundedBatchState V B a r c k capacity =>
        growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions T
          operationBudget hop a0)^[n]) S0
      rw [growthAdmissionSelectionNext_eq_quarantinedGrowStep]
      let idx := growthAdmissionSelection Zs Ds costs memoryCaps operationCaps
        risks writes admissions S operationBudget hop a0
      change 0 ≤ (quarantinedGrowStep S (Zs idx S) (Ds idx S) (costs idx) (memoryCaps idx)
        (operationCaps idx) (admissions idx S) (risks idx) (writes idx)).state.res.budget
      cases admissions idx S with
      | fullyVerified hlegal =>
          exact boundedGrowStep_budget_nonneg_of_legal S (Zs idx S) (Ds idx S) (costs idx)
            (memoryCaps idx) (operationCaps idx) (risks idx) (writes idx) hlegal
      | conditional _ _ => exact ih
      | empiricalOnly _ => exact ih
      | budgetViolation _ => exact ih
      | unknown => exact ih

/-- Сравнение фиксированного кандидата в каждом выбранном состоянии, а не
   траекторий с фиксированным кандидатом и не оптимальность по глобальному горизонту. -/
theorem growthAdmissionSelection_sum_smoothedGrowthYield_ge_candidate
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 idx : A) (T : ℕ) :
    (∑ t ∈ Finset.range T, smoothedGrowthYield
      (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
        operationBudget hop a0 t)
      (quarantinedGrowStep
        (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          operationBudget hop a0 t)
        (Zs idx (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps risks writes
          admissions S0 operationBudget hop a0 t))
        (Ds idx (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps risks writes
          admissions S0 operationBudget hop a0 t))
        (costs idx) (memoryCaps idx) (operationCaps idx)
        (admissions idx (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes
          admissions S0 operationBudget hop a0 t))
        (risks idx) (writes idx))) ≤
      ∑ t ∈ Finset.range T, smoothedGrowthYield
        (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          operationBudget hop a0 t)
        (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          operationBudget hop a0 (t + 1)) := by
  have hstep (t : ℕ) :
      growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          operationBudget hop a0 (t + 1) =
        growthAdmissionSelectionNext Zs Ds costs memoryCaps operationCaps risks writes admissions
          (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
            operationBudget hop a0 t) operationBudget hop a0 := by
    unfold growthAdmissionSelectionPath
    rw [Function.iterate_succ_apply']
  apply Finset.sum_le_sum
  intro t _ht
  rw [hstep]
  simpa only [growthAdmissionSelectionNext] using
    growthAdmissionSelection_smoothedGrowthYield_ge_candidate
      Zs Ds costs memoryCaps operationCaps risks writes admissions
      (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
        operationBudget hop a0 t)
      operationBudget hop a0 idx
      (growthAdmission_mem_feasible Zs Ds costs memoryCaps operationCaps risks writes admissions
        (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          operationBudget hop a0 t) operationBudget hop idx)

/-- Неотрицательный антитонный выбранный путь сходится только к своему историческому инфимуму. -/
theorem growthObjective_iteratedGrowthAdmissionSelection_tendsto_ciInf
    (S0 : BoundedBatchState V B a r c k capacity) (operationBudget : ℕ)
    (hop : ∀ i, growthOperations B V (costs i) ≤ operationBudget) (a0 : A) :
    Tendsto (fun t : ℕ => growthObjective
      (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
        operationBudget hop a0 t)) atTop
      (𝓝 (⨅ t : ℕ, growthObjective
        (growthAdmissionSelectionPath Zs Ds costs memoryCaps operationCaps
          risks writes admissions S0
          operationBudget hop a0 t))) := by
  exact ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg _
    (growthObjective_iteratedGrowthAdmissionSelection_antitone
      Zs Ds costs memoryCaps operationCaps risks writes admissions S0 operationBudget hop a0)
    (fun _ => growthObjective_nonneg _)


end AdmissionYield

end Hagi.Contracts.BatchCEGrowthSelection

/-! Проверенная совместимость закреплённых тактик Natural с доказательствами Hagi. -/
namespace Hagi.Contracts

open Hagi.Contracts.BatchCEGrowth Hagi.Contracts.BatchCEGrowthSelection

example {V : Type} [Fintype V] {B a r c k capacity : ℕ}
    (S : BoundedBatchState V B a r c k capacity) :
    smoothedGrowthYield S S = 0 := by
  default_apply smoothedGrowthYield_self

end Hagi.Contracts
