import Mathlib.Tactic
import Hagi.Contracts.BatchCETrajectory

/-!
# Кривизна признаков управляет суммой квадратов средних невязок

Для фиксированного конечного батча признаков конечные неравенства треугольника и оценки
нормы через корень управляют фактическим общим диапазоном логитов через абсолютную массу
признаков и норму общей средней невязки.  Это
превращает просуммированные по траектории невязки мажоранты в явную оценку на
сумму квадратов средних невязок.  Непустой словарь используется для
неотрицательности CE; посылки IID, holdout, внешнего качества или стоимости на
железе не вводится.

Среднее Чезаро квадратов невязок стремится к нулю.  Это не утверждает,
что каждая невязка, параметры или фактический разрыв loss стремятся к нулю.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.BatchCEAlignmentBudget

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BatchCETrajectory
open Filter Topology

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Явный коэффициент кривизны полной массы признаков для конечного батча. -/
noncomputable def rangeCurvature (X : Fin B → Matrix V (Fin n) ℝ) : ℝ :=
  Hagi.Model.BatchCEDescent.batchFeatureRangeCoefficient X / (B : ℝ)

/-- Кривизна признаков неотрицательна, включая её нуль для пустого батча. -/
theorem rangeCurvature_nonneg (X : Fin B → Matrix V (Fin n) ℝ) :
    0 ≤ rangeCurvature X :=
  div_nonneg
    (Hagi.Model.BatchCEDescent.batchFeatureRangeCoefficient_nonneg X)
    (Nat.cast_nonneg B)

/-- Одна координата ограничена заданной конечной нормой в квадрате. -/
theorem abs_coordinate_le_sqrt_sum_sq (D : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : |D.ofLp j| ≤ Real.sqrt (∑ i, D.ofLp i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun i _hi => sq_nonneg (D.ofLp i))
    (Finset.mem_univ j)

/-- Направленный логит ограничен абсолютной массой своей строки признаков и
евклидовой нормой направления. -/
theorem abs_ceLogits_le_rowMass_mul_sqrt (X : Matrix V (Fin n) ℝ)
    (D : EuclideanSpace ℝ (Fin n)) (v : V) :
    |ceLogits X D v| ≤ (∑ j, |X v j|) *
      Real.sqrt (∑ j, D.ofLp j ^ 2) := by
  change |∑ j, X v j * D.ofLp j| ≤ _
  calc
    |∑ j, X v j * D.ofLp j| ≤ ∑ j, |X v j * D.ofLp j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |X v j| * |D.ofLp j| := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [abs_mul]
    _ ≤ ∑ j, |X v j| * Real.sqrt (∑ i, D.ofLp i ^ 2) := by
      apply Finset.sum_le_sum
      intro j _hj
      exact mul_le_mul_of_nonneg_left (abs_coordinate_le_sqrt_sum_sq D j)
        (abs_nonneg (X v j))
    _ = (∑ j, |X v j|) * Real.sqrt (∑ j, D.ofLp j ^ 2) := by
      rw [Finset.sum_mul]

/-- Диапазон по общему направлению при согласовании `A` ограничен массой признаков и её
буквальным квадратом нормы, без усреднения согласований по своему примеру. -/
theorem dirRange_le_featureMass_mul_sqrt (X : Fin B → Matrix V (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : Fin B → V) (b : Fin B) :
    dirRange (X b) (batchMeanDirection X θ y) ≤
      2 * CEGroupedScale.featureAbsSum (X b) *
        Real.sqrt (batchAlignment X θ y) := by
  let D := batchMeanDirection X θ y
  have hDnorm : (∑ j, D.ofLp j ^ 2) = batchAlignment X θ y := by
    have hj : ∀ j, D.ofLp j = -meanResidualTranspose X θ y j := by
      intro j
      change (∑ b, (ceDirection (X b) θ (y b)).ofLp j) / (B : ℝ) =
        -meanResidualTranspose X θ y j
      simp only [ceDirection_ofLp, meanResidualTranspose, Finset.sum_neg_distrib]
      ring
    unfold batchAlignment
    apply Finset.sum_congr rfl
    intro j _hj
    rw [hj j]
    ring
  calc
    dirRange (X b) D = 2 * ∑ v, |ceLogits (X b) D v| := rfl
    _ ≤ 2 * ∑ v, ((∑ j, |(X b) v j|) *
        Real.sqrt (∑ j, D.ofLp j ^ 2)) := by
      gcongr with v
      exact abs_ceLogits_le_rowMass_mul_sqrt (X b) D v
    _ = 2 * CEGroupedScale.featureAbsSum (X b) *
        Real.sqrt (batchAlignment X θ y) := by
      rw [← Finset.sum_mul, hDnorm, CEGroupedScale.featureAbsSum]
      ring

/-- Кривизна признаков управляет фактическим средним квадратом диапазона по общему
направлению, включая пустые батчи по естественному для Lean соглашению `0 / 0 = 0`. -/
theorem batchRangeSquare_le_rangeCurvature_mul_alignment
    (X : Fin B → Matrix V (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : Fin B → V) :
    batchRangeSquare X θ y ≤ rangeCurvature X * batchAlignment X θ y := by
  have hA : 0 ≤ batchAlignment X θ y := batchAlignment_nonneg X θ y
  have hpoint (b : Fin B) :
      (dirRange (X b) (batchMeanDirection X θ y)) ^ 2 ≤
        (2 * CEGroupedScale.featureAbsSum (X b) *
          Real.sqrt (batchAlignment X θ y)) ^ 2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self (dirRange_nonneg (X b) (batchMeanDirection X θ y))
        (dirRange_le_featureMass_mul_sqrt X θ y b)
  calc
    batchRangeSquare X θ y =
        (∑ b, (dirRange (X b) (batchMeanDirection X θ y)) ^ 2) / (B : ℝ) := rfl
    _ ≤ (∑ b, (2 * CEGroupedScale.featureAbsSum (X b) *
        Real.sqrt (batchAlignment X θ y)) ^ 2) / (B : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _hb => hpoint b)
        (Nat.cast_nonneg B)
    _ = rangeCurvature X * batchAlignment X θ y := by
      have hs := Real.sq_sqrt hA
      have heq : (∑ b, (2 * CEGroupedScale.featureAbsSum (X b) *
          Real.sqrt (batchAlignment X θ y)) ^ 2) =
          4 * (∑ b, (CEGroupedScale.featureAbsSum (X b)) ^ 2) *
            batchAlignment X θ y := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _hb
        calc
          (2 * CEGroupedScale.featureAbsSum (X b) *
              Real.sqrt (batchAlignment X θ y)) ^ 2 =
              4 * CEGroupedScale.featureAbsSum (X b) ^ 2 *
                Real.sqrt (batchAlignment X θ y) ^ 2 := by ring
          _ = 4 * CEGroupedScale.featureAbsSum (X b) ^ 2 *
              batchAlignment X θ y := by rw [hs]
      rw [heq, rangeCurvature,
        Hagi.Model.BatchCEDescent.batchFeatureRangeCoefficient]
      ring

/-- Нулевой средний диапазон по общему направлению влечёт нулевое согласование общего
градиента.  Нулевые направленные логиты делают каждое поэлементное действие нулевым;
усреднение даёт минус согласование, значит само согласование равно нулю.  Это не выводится
лишь из того, что произвольный вектор лежит в нуль-пространстве признаков. -/
theorem batchAlignment_eq_zero_of_rangeSquare_eq_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : Fin B → V) (hR : batchRangeSquare X θ y = 0) :
    batchAlignment X θ y = 0 := by
  have hzero (b : Fin B) : dirRange (X b) (batchMeanDirection X θ y) = 0 := by
    have hB : B ≠ 0 := by
      intro hB
      subst B
      exact Fin.elim0 b
    have hsum : (∑ c, (dirRange (X c) (batchMeanDirection X θ y)) ^ 2) = 0 := by
      unfold batchRangeSquare at hR
      exact (div_eq_zero_iff.mp hR).resolve_right (Nat.cast_ne_zero.mpr hB)
    have hsq : (dirRange (X b) (batchMeanDirection X θ y)) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun c _hc => sq_nonneg _)).mp hsum b (Finset.mem_univ b)
    exact sq_eq_zero_iff.mp hsq
  have hlogits (b : Fin B) (v : V) :
      ceLogits (X b) (batchMeanDirection X θ y) v = 0 :=
    (dirRange_eq_zero_iff (X b) (batchMeanDirection X θ y)).mp (hzero b) v
  have haction : batchMeanAction X θ y (batchMeanDirection X θ y) = 0 := by
    simp [batchMeanAction, dirAction, hlogits]
  have hcommon := batchMeanAction_common X θ y
  linarith

/-- Явно положительный делитель кривизны признаков превращает сертифицированную
невязку безопасного шага в нижнюю оценку общего квадрата средней невязки. -/
theorem alignment_le_scaled_certifiedDrop
    (X : Fin B → Matrix V (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : Fin B → V) :
    2 * batchAlignment X θ y / (rangeCurvature X + 1) ≤
      batchCertifiedDrop X θ y := by
  by_cases hR : batchRangeSquare X θ y = 0
  · rw [batchAlignment_eq_zero_of_rangeSquare_eq_zero X θ y hR,
      batchCertifiedDrop, hR]
    norm_num
  · have hRpos : 0 < batchRangeSquare X θ y :=
      lt_of_le_of_ne (batchRangeSquare_nonneg X θ y) (Ne.symm hR)
    have hA : 0 ≤ batchAlignment X θ y := batchAlignment_nonneg X θ y
    have hK : 0 < rangeCurvature X + 1 := by
      have := rangeCurvature_nonneg X
      linarith
    have hcurve : batchRangeSquare X θ y ≤
        (rangeCurvature X + 1) * batchAlignment X θ y := by
      calc
        batchRangeSquare X θ y ≤ rangeCurvature X * batchAlignment X θ y :=
          batchRangeSquare_le_rangeCurvature_mul_alignment X θ y
        _ ≤ (rangeCurvature X + 1) * batchAlignment X θ y := by
          nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcurve
      (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) hA)
    rw [batchCertifiedDrop, ite_eq_right hR]
    apply (div_le_div_iff₀ hK hRpos).2
    calc
      2 * batchAlignment X θ y * batchRangeSquare X θ y ≤
          (2 * batchAlignment X θ y) *
            ((rangeCurvature X + 1) * batchAlignment X θ y) := hmul
      _ = 2 * batchAlignment X θ y ^ 2 * (rangeCurvature X + 1) := by ring

/-- Бюджет невязок конечного батча: средний loss CE доминирует над явно
взвешенной по кривизне суммой общих квадратов средних невязок. -/
theorem fixedBatch_weighted_sum_alignment_le_initial [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (T : ℕ) :
    (2 / (rangeCurvature X + 1)) *
        ∑ t ∈ Finset.range T, batchAlignment X
          (coreParameters (fixedBatchState X y S opCost opRisk write t)) y ≤
      batchCEObjective X y S := by
  have hterms := Finset.sum_le_sum (fun t (_ht : t ∈ Finset.range T) =>
    alignment_le_scaled_certifiedDrop X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y)
  have hmaj := fixedBatchObjective_sum_certifiedDrop_le_telescope
    X y S opCost opRisk write T
  have hloss := fixedBatchObjective_nonneg X y S opCost opRisk write T
  calc
    (2 / (rangeCurvature X + 1)) *
        ∑ t ∈ Finset.range T, batchAlignment X
          (coreParameters (fixedBatchState X y S opCost opRisk write t)) y =
        ∑ t ∈ Finset.range T,
          2 * batchAlignment X
            (coreParameters (fixedBatchState X y S opCost opRisk write t)) y /
            (rangeCurvature X + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _ht
          ring
    _ ≤ ∑ t ∈ Finset.range T, batchCertifiedDrop X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y := hterms
    _ ≤ batchCEObjective X y S -
        fixedBatchObjective X y S opCost opRisk write T := hmaj
    _ ≤ batchCEObjective X y S := by linarith

/-- Невзвешенная конечная сумма имеет явную не зависящую от траектории верхнюю
оценку `(curvature + 1) / 2` от начального среднего CE. -/
theorem fixedBatch_sum_alignment_le_initial [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (T : ℕ) :
    ∑ t ∈ Finset.range T, batchAlignment X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y ≤
      ((rangeCurvature X + 1) / 2) * batchCEObjective X y S := by
  have hK : 0 < rangeCurvature X + 1 := by
    have := rangeCurvature_nonneg X
    linarith
  have hw := fixedBatch_weighted_sum_alignment_le_initial
    X y S opCost opRisk write T
  have hmul := mul_le_mul_of_nonneg_left hw
    (div_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2))
  calc
    ∑ t ∈ Finset.range T, batchAlignment X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y =
        ((rangeCurvature X + 1) / 2) * ((2 / (rangeCurvature X + 1)) *
          ∑ t ∈ Finset.range T, batchAlignment X
            (coreParameters (fixedBatchState X y S opCost opRisk write t)) y) := by
      field_simp [ne_of_gt hK]
    _ ≤ ((rangeCurvature X + 1) / 2) * batchCEObjective X y S := hmul

/-- Вдоль фактического пути с фиксированным батчем квадрат нормы точки минимальной
нормы в текущей оболочке градиентов невязки суммируем, с той же
взвешенной по кривизне оценкой через начальный CE, что и бюджет согласования.  Минимизатор —
геометрический наблюдатель в каждом текущем состоянии, а не направление шага. -/
theorem fixedBatch_minNormSq_summable_and_tsum_le [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Summable (fun t => ‖batchGradientMinimizer X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y‖ ^ 2) ∧
      ∑' t, ‖batchGradientMinimizer X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y‖ ^ 2 ≤
      ((rangeCurvature X + 1) / 2) * batchCEObjective X y S := by
  have hbudget (T : ℕ) :
      ∑ t ∈ Finset.range T, ‖batchGradientMinimizer X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y‖ ^ 2 ≤
        ((rangeCurvature X + 1) / 2) * batchCEObjective X y S :=
    (Finset.sum_le_sum (fun t _ =>
      batchGradientMinimizer_norm_sq_le_batchAlignment X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y)).trans
      (fixedBatch_sum_alignment_le_initial X y S opCost opRisk write T)
  have hs : Summable (fun t => ‖batchGradientMinimizer X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y‖ ^ 2) :=
    summable_of_sum_range_le (fun t => sq_nonneg
      ‖batchGradientMinimizer X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y‖) hbudget
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbudget⟩

/-- Сходимость квадрата нормы поднимается до сходимости наблюдаемой точки минимальной
нормы в оболочке вдоль фактического пути с фиксированным батчем.  Это не сходимость
параметров и не сходимость целевой функции CE. -/
theorem fixedBatch_minNorm_tendsto_zero [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Tendsto (fun t => batchGradientMinimizer X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y)
      atTop (𝓝 0) := by
  have hsquared :=
    (fixedBatch_minNormSq_summable_and_tsum_le X y S opCost opRisk write).1.tendsto_atTop_zero
  have hnorm : Tendsto (fun t => ‖batchGradientMinimizer X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y‖)
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsquared.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm

/-- Среднее арифметическое фактических общих квадратов невязок до момента `T`. -/
noncomputable def fixedAlignmentCesaro
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, batchAlignment X
    (coreParameters (fixedBatchState X y S opCost opRisk write t)) y) / (T : ℝ)

/-- Каждое конечное среднее Чезаро неотрицательно. -/
theorem fixedAlignmentCesaro_nonneg
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (T : ℕ) :
    0 ≤ fixedAlignmentCesaro X y S opCost opRisk write T := by
  unfold fixedAlignmentCesaro
  exact div_nonneg (Finset.sum_nonneg fun t _ht => batchAlignment_nonneg _ _ _)
    (Nat.cast_nonneg T)

/-- Среднее не превосходит фиксированного числителя, делённого на индекс времени,
включая пустой префикс по соглашению о голом делении. -/
theorem fixedAlignmentCesaro_le [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (T : ℕ) :
    fixedAlignmentCesaro X y S opCost opRisk write T ≤
      (((rangeCurvature X + 1) / 2) * batchCEObjective X y S) / (T : ℝ) := by
  unfold fixedAlignmentCesaro
  exact div_le_div_of_nonneg_right
    (fixedBatch_sum_alignment_le_initial X y S opCost opRisk write T)
    (Nat.cast_nonneg T)

/-- Общий квадрат средней невязки в среднем равен нулю в пределе Чезаро.
Это слабее утверждения о поточечной сходимости невязок или параметров. -/
theorem fixedAlignmentCesaro_tendsto_zero [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Tendsto (fixedAlignmentCesaro X y S opCost opRisk write) atTop (𝓝 0) := by
  apply squeeze_zero (fixedAlignmentCesaro_nonneg X y S opCost opRisk write)
    (fixedAlignmentCesaro_le X y S opCost opRisk write)
  exact tendsto_const_div_atTop_nhds_zero_nat _

/-- Существующий конечный бюджет согласования с фиксированным батчем даёт суммируемость. -/
theorem fixedBatch_alignment_summable [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Summable (fun t => batchAlignment X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y) := by
  exact summable_of_sum_range_le (fun t => batchAlignment_nonneg _ _ _)
    (fixedBatch_sum_alignment_le_initial X y S opCost opRisk write)

/-- Суммарный бюджет квадратов средних невязок ограничен начальным CE батча. -/
theorem fixedBatch_tsum_alignment_le_initial [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    ∑' t, batchAlignment X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y ≤
      ((rangeCurvature X + 1) / 2) * batchCEObjective X y S := by
  exact (fixedBatch_alignment_summable X y S opCost opRisk write).tsum_le_of_sum_range_le
    (fixedBatch_sum_alignment_le_initial X y S opCost opRisk write)

/-- Реализация стационарности среднего градиента при непустом словаре. -/
private theorem fixedBatch_meanGradient_tendsto_zero_of_nonempty [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Tendsto (fun t => WithLp.toLp 2 (meanResidualTranspose X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y))
      atTop (𝓝 0) := by
  have hsquared :=
    (fixedBatch_alignment_summable X y S opCost opRisk write).tendsto_atTop_zero
  have hsq (t : ℕ) :
      ‖WithLp.toLp 2 (meanResidualTranspose X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y)‖ ^ 2 =
      batchAlignment X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [← hsq] at hsquared
  have hnorm := hsquared.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hnorm)

/-- Фактическая транспонированная средняя невязка последней итераты стремится к нулю по
евклидовой норме вдоль траектории безопасных шагов с фиксированным батчем. -/
theorem fixedBatch_meanGradient_tendsto_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Tendsto (fun t => WithLp.toLp 2 (meanResidualTranspose X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y))
      atTop (𝓝 0) := by
  cases B with
  | zero =>
      have hzero : (fun t => WithLp.toLp 2 (meanResidualTranspose X
          (coreParameters (fixedBatchState X y S opCost opRisk write t)) y)) =
          (fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin n))) := by
        funext t
        apply PiLp.ext
        intro j
        simp [meanResidualTranspose]
      rw [hzero]
      exact tendsto_const_nhds
  | succ B =>
      let _ : Nonempty V := ⟨y 0⟩
      exact fixedBatch_meanGradient_tendsto_zero_of_nonempty X y S opCost opRisk write

/-- Фактическое общее направление отрицательной средней невязки стремится к нулю вдоль
той же траектории безопасных шагов с фиксированным батчем. -/
theorem fixedBatch_meanDirection_tendsto_zero
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Tendsto (fun t => batchMeanDirection X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y)
      atTop (𝓝 0) := by
  have h := fixedBatch_meanGradient_tendsto_zero X y S opCost opRisk write
  have hEq : (fun t => batchMeanDirection X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y) =
      (fun t => -(WithLp.toLp 2 (meanResidualTranspose X
        (coreParameters (fixedBatchState X y S opCost opRisk write t)) y))) := by
    funext t
    rw [batchMeanDirection_eq_neg_meanResidualTranspose]
    apply PiLp.ext
    intro j
    rfl
  rw [hEq]
  simpa using h.neg

/-! ## Сводка точного диапазона -/

/-- Квадрат точного среднего диапазона логитов управляется тем же явным
коэффициентом кривизны признаков, что и квадрат диапазона движка: транзитивность
`batchLogitRangeSquare` ≤ `batchRangeSquare` через
`batchRangeSquare_le_rangeCurvature_mul_alignment`. -/
theorem batchLogitRangeSquare_le_rangeCurvature_mul_alignment [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : Fin B → V) :
    batchLogitRangeSquare X θ y ≤ rangeCurvature X * batchAlignment X θ y :=
  (Hagi.Model.BatchCEDescent.batchLogitRangeSquare_le_batchRangeSquare X θ y).trans
    (batchRangeSquare_le_rangeCurvature_mul_alignment X θ y)

/-- При положительном квадрате точного среднего диапазона константа бюджета
`2 / (rangeCurvature + 1)` сертифицирует невязку ТОЧНОГО диапазона
`batchLogitCertifiedDrop` (точное выражение гейта), а не только
невязку движка: старая оценка переносится через
`batchCertifiedDrop_le_batchLogitCertifiedDrop`. -/
theorem alignment_le_scaled_logitCertifiedDrop [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : Fin B → V) (hR : 0 < batchLogitRangeSquare X θ y) :
    2 * batchAlignment X θ y / (rangeCurvature X + 1) ≤
      Hagi.Contracts.BatchCETrajectory.batchLogitCertifiedDrop X θ y :=
  (alignment_le_scaled_certifiedDrop X θ y).trans
    (Hagi.Contracts.BatchCETrajectory.batchCertifiedDrop_le_batchLogitCertifiedDrop
      X θ y hR)

end Hagi.Contracts.BatchCEAlignmentBudget
