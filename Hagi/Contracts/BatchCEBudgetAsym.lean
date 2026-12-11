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
import Hagi.Contracts.BatchCEBudgetIdentity

namespace Hagi.Contracts.BudgetedBatchCE

/-!
# BatchCEBudgetAsym

Фикстуры для сравнения двухвыборочного асимметричного CE-гейта..
-/

set_option relaxedAutoImplicit false


open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Model.CEExpansion

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-! ## Сравнение двухвыборочного асимметричного CE-гейта -/

open InnerProductSpace

/-- Два образца, строки признаков при нулевой цели которых равны `(1,1)` и
`(1,3)` соответственно; обе строки при единичной цели нулевые. -/
abbrev asymmetricFeatures : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun b v j => if v = 0 then
    (if j = 0 then 1 else if b = 0 then 1 else 3) else 0

/-- Две заданные метки равны нулю и единице соответственно. -/
def asymmetricLabels : Fin 2 → Fin 2 := fun b => if b = 0 then 0 else 1

/-- Первая координата первого сырого градиента остатка при нулевых весах. -/
theorem asymmetric_residualGradient_zero_zero :
    (batchResidualGradient (asymmetricFeatures 0)
      (coreParameters identityInitialState) (asymmetricLabels 0)).ofLp 0 = -1 / 2 := by
  change residualTranspose (asymmetricFeatures 0)
    (0 : EuclideanSpace ℝ (Fin 2)) (asymmetricLabels 0) 0 = -1 / 2
  norm_num [asymmetricFeatures, asymmetricLabels, residualTranspose, ceResidual,
    ceLogits, Hagi.Prelude.softDef, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, smul_eq_mul]

/-- Вторая координата первого сырого градиента остатка при нулевых весах. -/
theorem asymmetric_residualGradient_zero_one :
    (batchResidualGradient (asymmetricFeatures 0)
      (coreParameters identityInitialState) (asymmetricLabels 0)).ofLp 1 = -1 / 2 := by
  change residualTranspose (asymmetricFeatures 0)
    (0 : EuclideanSpace ℝ (Fin 2)) (asymmetricLabels 0) 1 = -1 / 2
  norm_num [asymmetricFeatures, asymmetricLabels, residualTranspose, ceResidual,
    ceLogits, Hagi.Prelude.softDef, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, smul_eq_mul]

/-- Первая координата второго сырого градиента остатка при нулевых весах. -/
theorem asymmetric_residualGradient_one_zero :
    (batchResidualGradient (asymmetricFeatures 1)
      (coreParameters identityInitialState) (asymmetricLabels 1)).ofLp 0 = 1 / 2 := by
  change residualTranspose (asymmetricFeatures 1)
    (0 : EuclideanSpace ℝ (Fin 2)) (asymmetricLabels 1) 0 = 1 / 2
  norm_num [asymmetricFeatures, asymmetricLabels, residualTranspose, ceResidual,
    ceLogits, Hagi.Prelude.softDef, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, smul_eq_mul]

/-- Вторая координата второго сырого градиента остатка при нулевых весах. -/
theorem asymmetric_residualGradient_one_one :
    (batchResidualGradient (asymmetricFeatures 1)
      (coreParameters identityInitialState) (asymmetricLabels 1)).ofLp 1 = 3 / 2 := by
  change residualTranspose (asymmetricFeatures 1)
    (0 : EuclideanSpace ℝ (Fin 2)) (asymmetricLabels 1) 1 = 3 / 2
  norm_num [asymmetricFeatures, asymmetricLabels, residualTranspose, ceResidual,
    ceLogits, Hagi.Prelude.softDef, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, smul_eq_mul]

/-- Общее среднее направление спуска имеет нулевую первую координату. -/
theorem asymmetric_meanDirection_zero :
    (batchMeanDirection asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels).ofLp 0 = 0 := by
  change (batchMeanDirection asymmetricFeatures 0 asymmetricLabels).ofLp 0 = 0
  norm_num [batchMeanDirection, asymmetricFeatures, asymmetricLabels, ceDirection,
    residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smul_eq_mul]

/-- Общее среднее направление спуска имеет вторую координату `-1/2`. -/
theorem asymmetric_meanDirection_one :
    (batchMeanDirection asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels).ofLp 1 = -1 / 2 := by
  change (batchMeanDirection asymmetricFeatures 0 asymmetricLabels).ofLp 1 = -1 / 2
  norm_num [batchMeanDirection, asymmetricFeatures, asymmetricLabels, ceDirection,
    residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smul_eq_mul]

/-- Точное выравнивание среднего остатка асимметричной фикстуры. -/
theorem asymmetric_alignment : batchAlignment asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels = 1 / 4 := by
  change batchAlignment asymmetricFeatures 0 asymmetricLabels = 1 / 4
  norm_num [batchAlignment, meanResidualTranspose, asymmetricFeatures,
    asymmetricLabels, residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smul_eq_mul]

/-- Средний квадратичный разброс вдоль реального общего направления равен пяти. -/
theorem asymmetric_rangeSquare : batchRangeSquare asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels = 5 := by
  change batchRangeSquare asymmetricFeatures 0 asymmetricLabels = 5
  norm_num [batchRangeSquare, batchMeanDirection, dirRange,
    asymmetricFeatures, asymmetricLabels, ceDirection, residualTranspose,
    ceResidual, ceLogits, Hagi.Prelude.softDef,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]

/-- Средний сырой остаток имеет нулевую первую координату. -/
theorem asymmetric_meanResidualTranspose_zero :
    meanResidualTranspose asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels 0 = 0 := by
  change meanResidualTranspose asymmetricFeatures 0 asymmetricLabels 0 = 0
  norm_num [meanResidualTranspose, asymmetricFeatures, asymmetricLabels,
    residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smul_eq_mul]

/-- Средний сырой остаток имеет вторую координату `1/2`. -/
theorem asymmetric_meanResidualTranspose_one :
    meanResidualTranspose asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels 1 = 1 / 2 := by
  change meanResidualTranspose asymmetricFeatures 0 asymmetricLabels 1 = 1 / 2
  norm_num [meanResidualTranspose, asymmetricFeatures, asymmetricLabels,
    residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smul_eq_mul]

/-- Точный безопасный средний шаг, вычисленный из выравнивания и разброса, равен `1/5`. -/
theorem asymmetric_safeStep : batchSafeStep asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels = 1 / 5 := by
  rw [batchSafeStep, asymmetric_rangeSquare, asymmetric_alignment]
  norm_num

/-- Преемник на уровне модели по среднему имеет параметры `(0,-1/10)`. -/
theorem asymmetric_nextParameters :
    batchNextParameters asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels =
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else -1 / 10) := by
  rw [batchNextParameters, alongNext, asymmetric_safeStep]
  apply PiLp.ext
  intro i
  fin_cases i
  · change (0 : ℝ) + (1 / 5 : ℝ) *
      (batchMeanDirection asymmetricFeatures
        (coreParameters identityInitialState) asymmetricLabels).ofLp 0 = 0
    rw [asymmetric_meanDirection_zero]
    norm_num
  · change (0 : ℝ) + (1 / 5 : ℝ) *
      (batchMeanDirection asymmetricFeatures
        (coreParameters identityInitialState) asymmetricLabels).ofLp 1 = -1 / 10
    rw [asymmetric_meanDirection_one]
    norm_num

/-- Реальный канонический кандидат по среднему градиенту для асимметричного батча. -/
noncomputable def asymmetricMeanBatchStep : TrainState 2 0 0 0 0 :=
  batchTrainStep asymmetricFeatures asymmetricLabels identityInitialState
    (1 / 2) (1 / 4) none

/-- Канонический кандидат для гейта, а не сфабрикованное заменяющее состояние,
имеет параметры `(0,-1/10)`. -/
theorem coreParameters_asymmetricMeanBatchStep :
    coreParameters asymmetricMeanBatchStep =
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else -1 / 10) := by
  rw [asymmetricMeanBatchStep, coreParameters_batchTrainStep]
  exact asymmetric_nextParameters

/-- Изначально первый образец имеет точный loss для двух классов `log 2`. -/
theorem batchSampleCE_asymmetric_initial_zero :
    batchSampleCE asymmetricFeatures asymmetricLabels 0 identityInitialState =
      Real.log 2 := by
  norm_num [batchSampleCE, asymmetricFeatures, asymmetricLabels,
    identityInitialState, coreParameters, ceLogits, Hagi.ceOneHot, Hagi.Core.lse,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- После реального среднего шага CE первого образца по натуральному логарифму
равен `log (1 + exp (1/10))`. -/
theorem batchSampleCE_asymmetricMeanBatchStep_zero :
    batchSampleCE asymmetricFeatures asymmetricLabels 0 asymmetricMeanBatchStep =
      Real.log (1 + Real.exp (1 / 10 : ℝ)) := by
  rw [batchSampleCE, coreParameters_asymmetricMeanBatchStep]
  norm_num [asymmetricFeatures, asymmetricLabels, ceLogits, Hagi.ceOneHot,
    Hagi.Core.lse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hexp : (1 : ℝ) + Real.exp (1 / 10 : ℝ) =
      Real.exp (1 / 10 : ℝ) * (Real.exp (-1 / 10 : ℝ) + 1) := by
    rw [show (-1 / 10 : ℝ) = -(1 / 10 : ℝ) by ring, Real.exp_neg]
    field_simp
  rw [hexp, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
  ring_nf

/-- Реальный кандидат по среднему градиенту строго увеличивает CE первого образца. -/
theorem batchSampleCE_asymmetricMeanBatchStep_zero_gt :
    batchSampleCE asymmetricFeatures asymmetricLabels 0 identityInitialState <
      batchSampleCE asymmetricFeatures asymmetricLabels 0 asymmetricMeanBatchStep := by
  rw [batchSampleCE_asymmetric_initial_zero,
    batchSampleCE_asymmetricMeanBatchStep_zero]
  apply Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
  have hpos : (1 / 10 : ℝ) + 1 < Real.exp (1 / 10 : ℝ) :=
    Real.add_one_lt_exp (by norm_num)
  linarith

/-- CE второго образца после среднего шага имеет точную логарифмическую форму. -/
theorem batchSampleCE_asymmetricMeanBatchStep_one :
    batchSampleCE asymmetricFeatures asymmetricLabels 1 asymmetricMeanBatchStep =
      Real.log (1 + Real.exp (-3 / 10 : ℝ)) := by
  rw [batchSampleCE, coreParameters_asymmetricMeanBatchStep]
  norm_num [asymmetricFeatures, asymmetricLabels, ceLogits, Hagi.ceOneHot,
    Hagi.Core.lse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [add_comm]

/-- Тот же кандидат по среднему строго уменьшает CE второго образца; это
не отменяет строгого роста CE первого образца в поточечном гейте. -/
theorem batchSampleCE_asymmetricMeanBatchStep_one_lt :
    batchSampleCE asymmetricFeatures asymmetricLabels 1 asymmetricMeanBatchStep <
      batchSampleCE asymmetricFeatures asymmetricLabels 1 identityInitialState := by
  have hinitial :
      batchSampleCE asymmetricFeatures asymmetricLabels 1 identityInitialState =
        Real.log 2 := by
    norm_num [batchSampleCE, asymmetricFeatures, asymmetricLabels,
      identityInitialState, coreParameters, ceLogits, Hagi.ceOneHot, Hagi.Core.lse,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [batchSampleCE_asymmetricMeanBatchStep_one, hinitial]
  apply Real.log_lt_log (by positivity : (0 : ℝ) < 1 + Real.exp (-3 / 10 : ℝ))
  have hexp : Real.exp (-3 / 10 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Точный общий разброс положителен. -/
theorem asymmetricRangeSquare_pos :
    0 < batchRangeSquare asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels := by
  rw [asymmetric_rangeSquare]
  norm_num

/-- Хотя гейт отклоняет кандидата по среднему, его реальный CE по среднему
по батчу строго убывает. Спуск в среднем не влечёт спуска по каждой компоненте. -/
theorem batchCEObjective_asymmetricMeanBatchStep_lt :
    batchCEObjective asymmetricFeatures asymmetricLabels asymmetricMeanBatchStep <
      batchCEObjective asymmetricFeatures asymmetricLabels identityInitialState :=
  batchCEObjective_batchTrainStep_lt asymmetricFeatures asymmetricLabels
    identityInitialState (1 / 2) (1 / 4) none asymmetricRangeSquare_pos

/-- Общая заданная стоимость неотрицательна и укладывается в начальный бюджет, равный двум. -/
alias asymmetric_cost_feasible := identityMinimumNormBatchStep_cost_feasible

/-- Существующий комбинированный гейт бюджет/поточечный отклоняет кандидата по среднему
и возвращает полное старое состояние исключительно из-за роста CE образца с номером ноль. -/
theorem budgetedParetoBatchTrainStep_asymmetric_eq_fallback :
    budgetedParetoBatchTrainStep asymmetricFeatures asymmetricLabels
      identityInitialState (1 / 2) (1 / 4) none = identityInitialState := by
  apply budgetedParetoBatchTrainStep_of_inactive
  intro h
  have hle := h.2 0
  have hgt := batchSampleCE_asymmetricMeanBatchStep_zero_gt
  exact (not_le_of_gt hgt) hle

/-- Первый сырой градиент остатка как точный евклидов вектор. -/
theorem asymmetric_rawGradient_zero :
    batchResidualGradient (asymmetricFeatures 0)
      (coreParameters identityInitialState) (asymmetricLabels 0) =
      !₂[(-1 / 2 : ℝ), -1 / 2] := by
  apply PiLp.ext
  intro j
  fin_cases j
  · exact asymmetric_residualGradient_zero_zero
  · exact asymmetric_residualGradient_zero_one

/-- Второй сырой градиент остатка как точный евклидов вектор. -/
theorem asymmetric_rawGradient_one :
    batchResidualGradient (asymmetricFeatures 1)
      (coreParameters identityInitialState) (asymmetricLabels 1) =
      !₂[(1 / 2 : ℝ), 3 / 2] := by
  apply PiLp.ext
  intro j
  fin_cases j
  · exact asymmetric_residualGradient_one_zero
  · exact asymmetric_residualGradient_one_one

/-- Точное вычисление коэффициента минимизатора на отрезке по двум реальным
сырым градиентам: разность ненулевая, квадрат её нормы равен пяти, а требуемое
вещественное скалярное произведение равно `-3/2`. -/
theorem asymmetric_segmentMinNormCoefficient :
    Hagi.Step.segmentMinNormCoefficient
      (batchResidualGradient (asymmetricFeatures 0)
        (coreParameters identityInitialState) (asymmetricLabels 0))
      (batchResidualGradient (asymmetricFeatures 1)
        (coreParameters identityInitialState) (asymmetricLabels 1)) = 3 / 10 := by
  let g0 := batchResidualGradient (asymmetricFeatures 0)
    (coreParameters identityInitialState) (asymmetricLabels 0)
  let g1 := batchResidualGradient (asymmetricFeatures 1)
    (coreParameters identityInitialState) (asymmetricLabels 1)
  have h00 : residualTranspose (asymmetricFeatures 0)
      (coreParameters identityInitialState) (asymmetricLabels 0) 0 = -1 / 2 :=
    asymmetric_residualGradient_zero_zero
  have h01 : residualTranspose (asymmetricFeatures 0)
      (coreParameters identityInitialState) (asymmetricLabels 0) 1 = -1 / 2 :=
    asymmetric_residualGradient_zero_one
  have h10 : residualTranspose (asymmetricFeatures 1)
      (coreParameters identityInitialState) (asymmetricLabels 1) 0 = 1 / 2 :=
    asymmetric_residualGradient_one_zero
  have h11 : residualTranspose (asymmetricFeatures 1)
      (coreParameters identityInitialState) (asymmetricLabels 1) 1 = 3 / 2 :=
    asymmetric_residualGradient_one_one
  have hd : g1 - g0 ≠ 0 := by
    intro h
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 0) h
    dsimp [g0, g1] at hcoord
    norm_num [h00, h10] at hcoord
  have hnorm : ‖g1 - g0‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    dsimp [g0, g1]
    norm_num [h00, h01, h10, h11, Fin.sum_univ_two, RCLike.inner_apply]
  have hinner : ⟪g0, g1 - g0⟫_ℝ = -3 / 2 := by
    rw [PiLp.inner_apply]
    dsimp [g0, g1]
    norm_num [h00, h01, h10, h11, Fin.sum_univ_two, RCLike.inner_apply]
  rw [Hagi.Step.segmentMinNormCoefficient, ite_eq_right hd, hnorm, hinner]
  norm_num

/-- Явный минимум на отрезке — это реальный вектор `(-1/5,1/10)`. -/
theorem asymmetric_segmentMinNorm :
    Hagi.Step.segmentMinNorm
      (batchResidualGradient (asymmetricFeatures 0)
        (coreParameters identityInitialState) (asymmetricLabels 0))
      (batchResidualGradient (asymmetricFeatures 1)
        (coreParameters identityInitialState) (asymmetricLabels 1)) =
      !₂[(-1 / 5 : ℝ), 1 / 10] := by
  rw [Hagi.Step.segmentMinNorm, asymmetric_segmentMinNormCoefficient]
  rw [asymmetric_rawGradient_zero, asymmetric_rawGradient_one]
  apply PiLp.ext
  intro j
  fin_cases j <;> norm_num

/-- Выбранный минимизатор на выпуклой оболочке двух образцов совпадает
с той явной точкой отрезка в силу существующей теоремы для пары. -/
theorem batchGradientMinimizer_asymmetric :
    batchGradientMinimizer asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels =
      !₂[(-1 / 5 : ℝ), 1 / 10] := by
  rw [batchGradientMinimizer_pair]
  exact asymmetric_segmentMinNorm

/-- Реальный минимизатор на отрезке ненулевой в силу своей первой координаты. -/
theorem batchGradientMinimizer_asymmetric_ne_zero :
    batchGradientMinimizer asymmetricFeatures
      (coreParameters identityInitialState) asymmetricLabels ≠ 0 := by
  rw [batchGradientMinimizer_asymmetric]
  intro h
  have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 0) h
  norm_num at hcoord

/-- Явный кандидат-минимум для пары, пропущенный через существующий полный гейт
с той же неотрицательной допустимой стоимостью, что и кандидат по среднему. -/
noncomputable def asymmetricPairMinimumNormBatchStep : TrainState 2 0 0 0 0 :=
  batchPairMinimumNormTrainStep asymmetricFeatures asymmetricLabels
    identityInitialState (1 / 2) (1 / 4) none

/-- Существующий гейт для пары действительно принимает и исполняет `trainStep`. -/
theorem asymmetricPairMinimumNormBatchStep_eq_trainStep :
    asymmetricPairMinimumNormBatchStep =
      trainStep identityInitialState (batchPairMinimumNormTrainInput
        asymmetricFeatures asymmetricLabels identityInitialState
          (1 / 2) (1 / 4) none) :=
  batchPairMinimumNormTrainStep_of_active asymmetricFeatures asymmetricLabels
    identityInitialState (1 / 2) (1 / 4) none asymmetric_cost_feasible

/-- После принятого шага для пары каждый заданный образец имеет строгий спуск
реального CE, унаследованный от доказанной теоремы безопасности при ненулевом минимизаторе. -/
theorem batchSampleCE_asymmetricPairMinimumNormBatchStep_lt (b : Fin 2) :
    batchSampleCE asymmetricFeatures asymmetricLabels b
      asymmetricPairMinimumNormBatchStep <
    batchSampleCE asymmetricFeatures asymmetricLabels b identityInitialState :=
  batchSampleCE_batchPairMinimumNormTrainStep_lt asymmetricFeatures
    asymmetricLabels identityInitialState (1 / 2) (1 / 4) none
    asymmetric_cost_feasible batchGradientMinimizer_asymmetric_ne_zero b

/-- Принятый шаг для пары также строго уменьшает реальный CE по среднему по батчу. -/
theorem batchCEObjective_asymmetricPairMinimumNormBatchStep_lt :
    batchCEObjective asymmetricFeatures asymmetricLabels
      asymmetricPairMinimumNormBatchStep <
    batchCEObjective asymmetricFeatures asymmetricLabels identityInitialState :=
  batchCEObjective_batchPairMinimumNormTrainStep_lt asymmetricFeatures
    asymmetricLabels identityInitialState (1 / 2) (1 / 4) none
    asymmetric_cost_feasible batchGradientMinimizer_asymmetric_ne_zero

/-- Принятое исполнение для пары записывает в точности свою абстрактную заданную `opCost`;
это не измерение работы оборудования или оптимизатора. -/
theorem asymmetricPairMinimumNormBatchStep_flops :
    asymmetricPairMinimumNormBatchStep.res.flops =
      identityInitialState.res.flops + (1 / 2 : ℝ) :=
  batchPairMinimumNormTrainStep_flops_of_active asymmetricFeatures
    asymmetricLabels identityInitialState (1 / 2) (1 / 4) none
    asymmetric_cost_feasible



/-!
# Исполненный спуск CE арифметического батча через канонический trainStep

Этот модуль вычисляет общее направление по батчу и безопасный шаг из реальных текущих
весов магистрали и заданных отображений признаков/меток, затем исполняет `State.trainStep`.
Он доказывает, что это обновление — то же `batchNextParameters` из `Model.BatchCEDescent`.

Сертификаты относятся к реальной категориальной кросс-энтропии по среднему
арифметическому на заданном батче, а не к независимому спуску по каждому примеру,
свежим отложенным данным, глобальной сходимости или внешней телеметрии качества.
Стоимость, риск и необязательные записи в память остаются заданными логическими
входами, а не физическими измерениями.
-/

namespace Hagi.Contracts.BatchCEStepCertificate
end Hagi.Contracts.BatchCEStepCertificate

end Hagi.Contracts.BudgetedBatchCE
