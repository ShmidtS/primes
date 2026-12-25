import Hagi.Model.CEDescent
import Hagi.Probability.FiniteFamilyConfidenceEmpirical
import Hagi.Step.SafeQPStep
import Hagi.Step.ProjectionDescent
import Hagi.Model.CEGroupedScale

/-!
# BatchCEDescent — канон спуска CE по арифметическому батчу

Примитивы общего направления, направление арифметического батча, безопасные
размеры шага и сертификаты строгого спуска.  Сателлиты (`Fixtures`,
`HalfEta`, `LogitRange`, `ResidualNorm`, `Stochastic`) импортируют этот модуль.
-/

/-!
# BatchCEDescentCommon

Примитивы общего направления для спуска CE по арифметическому батчу: `alongNext`, `dirRange`, `dirAction`, `dirMajorizer` и верхние оценки CE one-hot.
-/


open scoped Matrix
open InnerProductSpace

namespace Hagi.Model.BatchCEDescent

/-- Одно обновление параметров вдоль произвольного общего направления. -/
noncomputable def alongNext {d : ℕ} (θ D : EuclideanSpace ℝ (Fin d)) (eta : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  θ + eta • D

/-- Коэффициент единичного диапазона для произвольного направления. -/
noncomputable def dirRange {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (D : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ∑ v, |ceLogits X D v|

/-- Оценка только по признакам для квадрата диапазона произвольного
направления каждого образца.  Сумма по батчу делает оценку независимой
от выбранного образца, сохраняя фактические массы признаков каждого образца. -/
noncomputable def batchFeatureRangeCoefficient {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) : ℝ :=
  4 * ∑ b, (CEGroupedScale.featureAbsSum (X b)) ^ 2

/-- Батчевый коэффициент диапазона признаков неотрицателен на каждом конечном
носителе, включая пустые батчи и пустые типы логитов или параметров. -/
theorem batchFeatureRangeCoefficient_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) :
    0 ≤ batchFeatureRangeCoefficient X := by
  unfold batchFeatureRangeCoefficient
  positivity

/-- Точное остаточное действие на логитах, порождённых произвольным направлением. -/
noncomputable def dirAction {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (D : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ v, ceResidual X θ t v * ceLogits X D v

/-- Полный квадратичный мажоризатор в произвольном направлении. -/
noncomputable def dirMajorizer {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (D : EuclideanSpace ℝ (Fin d)) (eta : ℝ) : ℝ :=
  Hagi.ceOneHot t (ceLogits X θ) + eta * dirAction X θ t D
    + (eta * dirRange X D) ^ 2 / 8

@[simp] theorem alongNext_zero {d : ℕ} (θ D : EuclideanSpace ℝ (Fin d)) :
    alongNext θ D 0 = θ := by
  simp [alongNext]

/-- Умножение матриц превращает общее смещение параметров в одно и то же
отмасштабированное на eta смещение логитов для каждого образца. -/
theorem ceLogits_alongNext_apply {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d))
    (eta : ℝ) (v : V) :
    ceLogits X (alongNext θ D eta) v = ceLogits X θ v + eta * ceLogits X D v := by
  simp only [alongNext, ceLogits, Matrix.mulVec, dotProduct, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- Точный закон смещения первого порядка для произвольного направления. -/
theorem dir_first_order_eq {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d)) (t : V)
    (eta : ℝ) :
    ∑ v, ceResidual X θ t v *
      (ceLogits X (alongNext θ D eta) v - ceLogits X θ v) =
      eta * dirAction X θ t D := by
  simp only [ceLogits_alongNext_apply, add_sub_cancel_left, dirAction,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _hv
  ring

set_option linter.unusedDecidableInType false in
/-- Существующая производная Фреше имеет в точности форму `dirAction`. -/
theorem fderiv_dirAction {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d))
    (t : V) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      Hagi.ceOneHot t (ceLogits X w)) θ D = dirAction X θ t D := by
  simp only [ceLogits]
  rw [CEGradient.fderiv_ceOneHot_mulVec]
  apply Finset.sum_congr rfl
  intro v _hv
  by_cases hv : v = t <;>
    simp [ceResidual, ceLogits, Hagi.Prelude.softDef, hv]

/-- Коэффициент диапазона произвольного направления неотрицателен. -/
theorem dirRange_nonneg {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (D : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dirRange X D := by
  unfold dirRange
  positivity

/-- Масса признаков и евклидова норма оценивают сверху точный квадрат диапазона
каждого образца.  Координатная оценка использует проверенный мост Mathlib
`EuclideanSpace.real_norm_sq_eq` из
`Analysis.InnerProductSpace.PiL2`; предположение о непустоте носителя не требуется. -/
theorem dirRange_sq_le_batchFeatureRangeCoefficient_mul_norm_sq
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) :
    (dirRange (X b) D) ^ 2 ≤ batchFeatureRangeCoefficient X * ‖D‖ ^ 2 := by
  have hcoord (j : Fin d) : |D.ofLp j| ≤ ‖D‖ := by
    have hsq : (D.ofLp j) ^ 2 ≤ ‖D‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun k _hk => sq_nonneg (D.ofLp k))
        (Finset.mem_univ j)
    have habs := sq_le_sq.mp hsq
    simpa only [abs_of_nonneg (norm_nonneg D)] using habs
  have hlogit (v : V) : |ceLogits (X b) D v| ≤
      (∑ j, |(X b) v j|) * ‖D‖ := by
    calc
      |ceLogits (X b) D v| = |∑ j, (X b) v j * D.ofLp j| := rfl
      _ ≤ ∑ j, |(X b) v j * D.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |(X b) v j| * |D.ofLp j| := by simp only [abs_mul]
      _ ≤ ∑ j, |(X b) v j| * ‖D‖ := by
        exact Finset.sum_le_sum fun j _hj =>
          mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
      _ = (∑ j, |(X b) v j|) * ‖D‖ := by rw [Finset.sum_mul]
  have hsum : (∑ v, |ceLogits (X b) D v|) ≤
      CEGroupedScale.featureAbsSum (X b) * ‖D‖ := by
    calc
      (∑ v, |ceLogits (X b) D v|) ≤
          ∑ v, (∑ j, |(X b) v j|) * ‖D‖ :=
        Finset.sum_le_sum fun v _hv => hlogit v
      _ = CEGroupedScale.featureAbsSum (X b) * ‖D‖ := by
        rw [CEGroupedScale.featureAbsSum, Finset.sum_mul]
  have hsq : (∑ v, |ceLogits (X b) D v|) ^ 2 ≤
      (CEGroupedScale.featureAbsSum (X b) * ‖D‖) ^ 2 := by
    have hnonneg : 0 ≤ ∑ v, |ceLogits (X b) D v| := by positivity
    nlinarith [mul_self_le_mul_self hnonneg hsum]
  have hfeature : (CEGroupedScale.featureAbsSum (X b)) ^ 2 ≤
      ∑ c, (CEGroupedScale.featureAbsSum (X c)) ^ 2 :=
    Finset.single_le_sum
      (fun c _hc => sq_nonneg (CEGroupedScale.featureAbsSum (X c)))
      (Finset.mem_univ b)
  calc
    (dirRange (X b) D) ^ 2 = 4 * (∑ v, |ceLogits (X b) D v|) ^ 2 := by
      unfold dirRange
      ring
    _ ≤ 4 * (CEGroupedScale.featureAbsSum (X b) * ‖D‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = (4 * (CEGroupedScale.featureAbsSum (X b)) ^ 2) * ‖D‖ ^ 2 := by ring
    _ ≤ (4 * ∑ c, (CEGroupedScale.featureAbsSum (X c)) ^ 2) * ‖D‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfeature (by norm_num)) (sq_nonneg _)
    _ = batchFeatureRangeCoefficient X * ‖D‖ ^ 2 := rfl

/-- При неотрицательном eta фактическое смещение удовлетворяет посылке
диапазона, нужной существующему `lse_shift_upper`, без пропущенных посылок. -/
theorem dir_displacement_range {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d))
    {eta : ℝ} (heta : 0 ≤ eta) (u v : V) :
    (ceLogits X (alongNext θ D eta) u - ceLogits X θ u)
      - (ceLogits X (alongNext θ D eta) v - ceLogits X θ v)
      ≤ eta * dirRange X D := by
  have hsub : ∀ w : V, |ceLogits X D w| ≤ ∑ z, |ceLogits X D z| := by
    intro w
    exact Finset.single_le_sum
      (fun z _hz => abs_nonneg (ceLogits X D z)) (Finset.mem_univ w)
  have htri : ceLogits X D u - ceLogits X D v ≤
      |ceLogits X D u| + |ceLogits X D v| := by
    exact le_trans (le_abs_self _) (abs_sub _ _)
  rw [ceLogits_alongNext_apply, ceLogits_alongNext_apply]
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add (hsub u) (hsub v)) heta
  have hmul' := mul_le_mul_of_nonneg_left htri heta
  dsimp [dirRange]
  linarith

/-- Нулевой диапазон — это в точности совместное обращение в нуль всех направленных логитов. -/
theorem dirRange_eq_zero_iff {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (D : EuclideanSpace ℝ (Fin d)) :
    dirRange X D = 0 ↔ ∀ v, ceLogits X D v = 0 := by
  constructor
  · intro hr v
    have hsum : ∑ w, |ceLogits X D w| = 0 := by
      dsimp [dirRange] at hr
      linarith
    have habs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _hw => abs_nonneg (ceLogits X D w))).mp hsum
      v (Finset.mem_univ v)
    exact abs_eq_zero.mp habs
  · intro hv
    simp [dirRange, hv]

/-- Общая верхняя оценка Бёнинга вдоль произвольного направления для одного примера. -/
theorem ceOneHot_alongNext_le_majorizer {V : Type} [Fintype V] [Nonempty V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d))
    (t : V) {eta : ℝ} (heta : 0 ≤ eta) :
    Hagi.ceOneHot t (ceLogits X (alongNext θ D eta)) ≤
      dirMajorizer X θ t D eta := by
  have hlse := Hagi.Energy.lse_shift_upper (ceLogits X θ)
    (ceLogits X (alongNext θ D eta)) (eta * dirRange X D)
    (dir_displacement_range X θ D heta)
  have hlin := dir_first_order_eq X θ D t eta
  have ht := ceLogits_alongNext_apply X θ D eta t
  classical
  have honehot : ∑ v, (if v = t then (1 : ℝ) else 0) *
      (ceLogits X (alongNext θ D eta) v - ceLogits X θ v) =
      ceLogits X (alongNext θ D eta) t - ceLogits X θ t := by
    simp
  simp only [ceResidual, sub_mul, Finset.sum_sub_distrib] at hlin
  rw [honehot, ht] at hlin
  have hsoft : ∑ v, Hagi.Prelude.softDef (ceLogits X θ) v *
      (ceLogits X (alongNext θ D eta) v - ceLogits X θ v) =
      eta * dirAction X θ t D + eta * ceLogits X D t := by
    linarith
  rw [Hagi.Energy.smax_eq_softDef (ceLogits X θ)] at hlse
  rw [hsoft] at hlse
  unfold Hagi.ceOneHot Hagi.Core.lse
  unfold dirMajorizer
  rw [ht]
  dsimp [Hagi.Core.ceOneHot, Hagi.Core.lse]
  linarith

/-- Развёрнутый общий сертификат мажоризации, сохраняющий eta и диапазон. -/
theorem ceOneHot_alongNext_le {V : Type} [Fintype V] [Nonempty V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d))
    (t : V) {eta : ℝ} (heta : 0 ≤ eta) :
    Hagi.ceOneHot t (ceLogits X (alongNext θ D eta)) ≤
      Hagi.ceOneHot t (ceLogits X θ) + eta * dirAction X θ t D
        + (eta * dirRange X D) ^ 2 / 8 :=
  ceOneHot_alongNext_le_majorizer X θ D t heta

end Hagi.Model.BatchCEDescent

/-!
# BatchCEDescentArithmetic

Семейство среднего направления арифметического батча: `batchMeanDirection`, `batchAlignment`, `batchCommonSafeWindow`/`SafeEta`/`NextParameters` и строгий спуск среднего loss батча.
-/


open scoped Matrix
open InnerProductSpace

namespace Hagi.Model.BatchCEDescent

/-! ## Арифметический батч: одно общее усреднённое направление -/

/-- Сырое среднее арифметическое CE по заданным образцам.  Значение для пустого батча —
алгебраическая конвенция Lean `0 / 0 = 0`, а не статистическая оценка. -/
noncomputable def batchLoss {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : ℝ :=
  Hagi.Probability.FiniteFamilyConfidence.empiricalMean
    (fun b t => Hagi.ceOneHot t (ceLogits (X b) θ)) y

/-- Поточечное среднее арифметическое точных остаточных транспонирований. -/
noncomputable def meanResidualTranspose {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : Fin d → ℝ :=
  fun j => (∑ b, residualTranspose (X b) θ (y b) j) / (B : ℝ)

/-- Среднее арифметическое отдельных направлений отрицательного остатка.  Это
единое общее направление, используемое в каждом мажоризаторе ниже. -/
noncomputable def batchMeanDirection {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j =>
    (∑ b, (ceDirection (X b) θ (y b)).ofLp j) / (B : ℝ))

/-- Согласование основано на среднем транспонировании остатка, а не на среднем
индивидуальных согласований. -/
noncomputable def batchAlignment {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : ℝ :=
  ∑ j, (meanResidualTranspose X θ y j) ^ 2

/-- Среднее арифметическое квадратов диапазонов *одного и того же* общего направления. -/
noncomputable def batchRangeSquare {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : ℝ :=
  (∑ b, (dirRange (X b) (batchMeanDirection X θ y)) ^ 2) / (B : ℝ)

/-- Среднее направленное действие до специализации к общему направлению. -/
noncomputable def batchMeanAction {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ b, dirAction (X b) θ (y b) D) / (B : ℝ)

@[simp] theorem batchMeanDirection_ofLp {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (j : Fin d) :
    (batchMeanDirection X θ y).ofLp j =
      (∑ b, (ceDirection (X b) θ (y b)).ofLp j) / (B : ℝ) := rfl

/-- Среднее собственных отрицательных направлений — это минус среднее
транспонирование остатка; это координатное равенство, а не утверждение о согласовании. -/
theorem batchMeanDirection_eq_neg_meanResidualTranspose
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) :
    batchMeanDirection X θ y =
      WithLp.toLp 2 (fun j => -meanResidualTranspose X θ y j) := by
  apply PiLp.ext
  intro j
  rw [batchMeanDirection_ofLp]
  simp only [ceDirection_ofLp, meanResidualTranspose]
  rw [Finset.sum_neg_distrib]
  ring

/-! ## Общее направление минимальной нормы для сырого градиента -/

/-- Сырой градиент транспонирования остатка одного образца на евклидовом
носителе.  Его отрицание — существующий `ceDirection`. -/
noncomputable def batchResidualGradient {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (residualTranspose X θ t)

@[simp] theorem batchResidualGradient_ofLp {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (j : Fin d) :
    (batchResidualGradient X θ t).ofLp j = residualTranspose X θ t j := rfl

/-- На непустом конечном батче компактность выпуклой оболочки даёт
выпуклую комбинацию сырых градиентов минимальной нормы. -/
theorem exists_batchGradientMinimizer {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)] :
    ∃ ω ∈ convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b)),
      ∀ c ∈ convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b)),
        ‖ω‖ ≤ ‖c‖ := by
  let C := convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b))
  have hCcompact : IsCompact C :=
    (Set.finite_range _).isCompact_convexHull ℝ
  have hCnonempty : C.Nonempty :=
    (Set.range_nonempty _).mono
      (subset_convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b)))
  obtain ⟨ω, hω, hmin⟩ := hCcompact.exists_isMinOn hCnonempty
    continuous_norm.continuousOn
  exact ⟨ω, hω, fun c hc => hmin hc⟩

/-- Тотализированная классическая точка минимальной нормы выпуклой оболочки
сырых градиентов.  Для пустого батча выбора на симплексе нет, и значение равно нулю. -/
noncomputable def batchGradientMinimizer {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hB : Nonempty (Fin B) then
    letI := hB
    Classical.choose (exists_batchGradientMinimizer X θ y)
  else 0

theorem batchGradientMinimizer_spec {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [hB : Nonempty (Fin B)] :
    batchGradientMinimizer X θ y ∈
        convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b)) ∧
      ∀ c ∈ convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b)),
        ‖batchGradientMinimizer X θ y‖ ≤ ‖c‖ := by
  classical
  rw [batchGradientMinimizer, dite_eq_left hB]
  exact Classical.choose_spec (exists_batchGradientMinimizer X θ y)

theorem batchGradientMinimizer_mem {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)] :
    batchGradientMinimizer X θ y ∈
      convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b)) :=
  (batchGradientMinimizer_spec X θ y).1

theorem batchGradientMinimizer_norm_le {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)]
    {c : EuclideanSpace ℝ (Fin d)}
    (hc : c ∈ convexHull ℝ
      (Set.range fun b => batchResidualGradient (X b) θ (y b))) :
    ‖batchGradientMinimizer X θ y‖ ≤ ‖c‖ :=
  (batchGradientMinimizer_spec X θ y).2 c hc

@[simp] theorem batchGradientMinimizer_empty {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) : batchGradientMinimizer X θ y = 0 := by
  simp [batchGradientMinimizer]

/-- Фактический сырой градиент арифметического среднего — равномерная выпуклая
комбинация градиентов образцов. -/
theorem meanResidualTranspose_mem_convexHull {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)] :
    WithLp.toLp 2 (meanResidualTranspose X θ y) ∈
      convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b)) := by
  classical
  let b0 : Fin B := Classical.choice (inferInstance : Nonempty (Fin B))
  have hB : (B : ℝ) ≠ 0 := by
    intro h
    have hB0 : B = 0 := Nat.cast_eq_zero.mp h
    subst B
    exact Fin.elim0 b0
  have hmean :
      (∑ b, (B : ℝ)⁻¹ • batchResidualGradient (X b) θ (y b)) =
        WithLp.toLp 2 (meanResidualTranspose X θ y) := by
    apply PiLp.ext
    intro j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, batchResidualGradient_ofLp, meanResidualTranspose]
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [← hmean]
  apply (convex_convexHull ℝ _).sum_mem
  · intro b _hb
    exact inv_nonneg.mpr (Nat.cast_nonneg B)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hB
  · intro b _hb
    exact subset_convexHull ℝ _ ⟨b, rfl⟩

theorem batchGradientMinimizer_norm_le_mean {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)] :
    ‖batchGradientMinimizer X θ y‖ ≤
      ‖WithLp.toLp 2 (meanResidualTranspose X θ y)‖ :=
  batchGradientMinimizer_norm_le X θ y (meanResidualTranspose_mem_convexHull X θ y)

/-- Допустимый средний сырой остаток доминирует над квадратом евклидовой
нормы точки оболочки минимальной нормы. Пустые батчи обрабатываются тем же тотализированным средним. -/
theorem batchGradientMinimizer_norm_sq_le_batchAlignment
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) :
    ‖batchGradientMinimizer X θ y‖ ^ 2 ≤ batchAlignment X θ y := by
  by_cases hB : B = 0
  · subst B
    simp [batchAlignment, meanResidualTranspose]
  let _ : Nonempty (Fin B) := ⟨⟨0, Nat.pos_of_ne_zero hB⟩⟩
  have hnorm := batchGradientMinimizer_norm_le_mean X θ y
  have hsq : ‖batchGradientMinimizer X θ y‖ ^ 2 ≤
      ‖WithLp.toLp 2 (meanResidualTranspose X θ y)‖ ^ 2 := by
    simpa only [pow_two] using
      (mul_self_le_mul_self (norm_nonneg _) hnorm)
  calc
    ‖batchGradientMinimizer X θ y‖ ^ 2 ≤
        ‖WithLp.toLp 2 (meanResidualTranspose X θ y)‖ ^ 2 := hsq
    _ = batchAlignment X θ y := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl

/-- На батче из двух образцов индексированные сырые градиенты остатка — это в точности
неупорядоченная пара двух градиентов образцов. -/
theorem batchGradientRange_pair {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 2 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 2 → V) :
    Set.range (fun b : Fin 2 => batchResidualGradient (X b) θ (y b)) =
      {batchResidualGradient (X 0) θ (y 0),
        batchResidualGradient (X 1) θ (y 1)} := by
  apply Set.ext
  intro g
  constructor
  · rintro ⟨b, rfl⟩
    fin_cases b
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro hg
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Для двух образцов выпуклая оболочка сырых градиентов остатка — это отрезок
между двумя фактическими градиентами при текущих параметрах. -/
theorem batchGradientHull_pair {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 2 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 2 → V) :
    convexHull ℝ (Set.range fun b : Fin 2 =>
        batchResidualGradient (X b) θ (y b)) =
      segment ℝ (batchResidualGradient (X 0) θ (y 0))
        (batchResidualGradient (X 1) θ (y 1)) := by
  rw [batchGradientRange_pair, convexHull_pair]

/-- Выбранная точка минимальной нормы на оболочке остаточных градиентов двух образцов
— это в точности минимум отрезка в замкнутой форме из `Hagi.Step`. -/
theorem batchGradientMinimizer_pair {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 2 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 2 → V) :
    batchGradientMinimizer X θ y =
      Hagi.Step.segmentMinNorm (batchResidualGradient (X 0) θ (y 0))
        (batchResidualGradient (X 1) θ (y 1)) := by
  apply Hagi.Step.eq_segmentMinNorm_of_mem_of_forall_norm_le
  · rw [← batchGradientHull_pair X θ y]
    exact batchGradientMinimizer_mem X θ y
  · intro p hp
    rw [← batchGradientHull_pair X θ y] at hp
    exact batchGradientMinimizer_norm_le X θ y hp

/-- Остаточное действие — скалярное произведение с порождающим направлением. -/
theorem dirAction_eq_dot {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d)) (t : V) :
    dirAction X θ t D = ∑ j, residualTranspose X θ t j * D.ofLp j := by
  simp only [dirAction, ceLogits, residualTranspose, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro v _hv
  ring

/-- Действие в конечномерном пространстве — евклидово внутреннее произведение с
сырым градиентом остатка. -/
theorem dirAction_eq_inner {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ D : EuclideanSpace ℝ (Fin d)) (t : V) :
    dirAction X θ t D = ⟪batchResidualGradient X θ t, D⟫_ℝ := by
  rw [dirAction_eq_dot, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _hj
  simp [batchResidualGradient_ofLp, RCLike.inner_apply, mul_comm]

/-- Вариационное неравенство проекции при `g0 = 0`: каждый сырой градиент
образца имеет согласование не меньше квадрата нормы минимизатора. -/
theorem batchGradientMinimizer_kkt {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (b : Fin B) :
    ‖batchGradientMinimizer X θ y‖ ^ 2 ≤
      ⟪batchResidualGradient (X b) θ (y b), batchGradientMinimizer X θ y⟫_ℝ := by
  letI : Nonempty (Fin B) := ⟨b⟩
  let C := convexHull ℝ (Set.range fun b => batchResidualGradient (X b) θ (y b))
  have hdist : ∀ c ∈ C,
      dist (batchGradientMinimizer X θ y) 0 ≤ dist c 0 := by
    intro c hc
    simpa [dist_eq_norm] using batchGradientMinimizer_norm_le X θ y hc
  have hvi := Hagi.Step.min_dist_to_vi C (convex_convexHull ℝ _) 0
    (batchGradientMinimizer X θ y) (batchGradientMinimizer_mem X θ y) hdist
    (batchResidualGradient (X b) θ (y b))
    (subset_convexHull ℝ _ ⟨b, rfl⟩)
  rw [zero_sub, inner_neg_left, inner_sub_right,
    real_inner_self_eq_norm_sq,
    real_inner_comm (batchResidualGradient (X b) θ (y b))
      (batchGradientMinimizer X θ y)] at hvi
  linarith

/-- Движение вдоль минус градиента минимальной нормы даёт точную верхнюю
оценку направленного действия каждого образца, без использования шага только для среднего. -/
theorem dirAction_neg_batchGradientMinimizer_le {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (b : Fin B) :
    dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) ≤
      -‖batchGradientMinimizer X θ y‖ ^ 2 := by
  rw [dirAction_eq_inner, inner_neg_right]
  exact neg_le_neg (batchGradientMinimizer_kkt X θ y b)

/-- Ненулевой минимизатор возможен только на непустом батче. -/
theorem nonempty_fin_batch_of_minimizer_ne_zero {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) : Nonempty (Fin B) := by
  classical
  by_contra hB
  apply hω
  simp [batchGradientMinimizer, hB]

/-- Строгое ККТ при ненулевом минимизаторе заставляет точный диапазон CE
каждого образца вдоль `-ω` быть положительным. -/
theorem dirRange_neg_batchGradientMinimizer_pos {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) (b : Fin B) :
    0 < dirRange (X b) (-batchGradientMinimizer X θ y) := by
  by_contra hpos
  have hR : dirRange (X b) (-batchGradientMinimizer X θ y) = 0 :=
    le_antisymm (le_of_not_gt hpos) (dirRange_nonneg _ _)
  have hzero := (dirRange_eq_zero_iff
    (X b) (-batchGradientMinimizer X θ y)).mp hR
  have hA := dirAction_neg_batchGradientMinimizer_le X θ y b
  have hA0 : dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) = 0 := by
    simp [dirAction, hzero]
  have hn : 0 < ‖batchGradientMinimizer X θ y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hω)
  rw [hA0] at hA
  linarith

/-- Ненулевой сырой градиент минимальной нормы делает батчевый коэффициент
диапазона только по признакам строго положительным через те же точные факты о диапазоне и норме. -/
theorem batchFeatureRangeCoefficient_pos_of_minimizer_ne_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) :
    0 < batchFeatureRangeCoefficient X := by
  letI : Nonempty (Fin B) := nonempty_fin_batch_of_minimizer_ne_zero X θ y hω
  let b : Fin B := Classical.choice (inferInstance : Nonempty (Fin B))
  have hR := dirRange_neg_batchGradientMinimizer_pos X θ y hω b
  have hN : 0 < ‖batchGradientMinimizer X θ y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hω)
  have hbound := dirRange_sq_le_batchFeatureRangeCoefficient_mul_norm_sq
    X (-batchGradientMinimizer X θ y) b
  rw [norm_neg] at hbound
  by_contra hC
  have hCzero : batchFeatureRangeCoefficient X = 0 :=
    le_antisymm (le_of_not_gt hC) (batchFeatureRangeCoefficient_nonneg X)
  rw [hCzero, zero_mul] at hbound
  nlinarith [sq_pos_of_pos hR]

/-- Общее свободное от конфликтов конечное окно, использующее точную алгебру диапазона CE.
Метки `eps` и `L` — не эмпирические предположения гладкости. -/
noncomputable def batchCommonSafeWindow {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)] : ℝ :=
  Hagi.Step.safeqpEtaMaxConflictFree
    (fun _ : Fin B => ‖batchGradientMinimizer X θ y‖ ^ 2)
    (fun b => (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
      (4 * ‖batchGradientMinimizer X θ y‖ ^ 2))
    (batchGradientMinimizer X θ y)

theorem batchCommonSafeWindow_pos {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)]
    (hω : batchGradientMinimizer X θ y ≠ 0) : 0 < batchCommonSafeWindow X θ y := by
  unfold batchCommonSafeWindow
  apply Hagi.Step.safeqpEtaMaxConflictFree_pos
  · intro b
    exact div_pos (sq_pos_of_pos (dirRange_neg_batchGradientMinimizer_pos X θ y hω b))
      (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hω)))
  · intro b
    exact sq_pos_of_pos (norm_pos_iff.mpr hω)
  · exact hω

/-- Каждый порог SafeQP для сырого градиента упрощается до точного порога диапазона CE. -/
theorem batchCommonSafeWindow_le_threshold {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)]
    (hω : batchGradientMinimizer X θ y ≠ 0) (b : Fin B) :
    batchCommonSafeWindow X θ y ≤
      8 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 := by
  have hraw := ((Hagi.Step.le_safeqpEtaMaxConflictFree_iff
    (fun _ : Fin B => ‖batchGradientMinimizer X θ y‖ ^ 2)
    (fun b => (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
      (4 * ‖batchGradientMinimizer X θ y‖ ^ 2))
    (batchGradientMinimizer X θ y)).mp
      (le_refl (batchCommonSafeWindow X θ y))).2 b
  have hn : ‖batchGradientMinimizer X θ y‖ ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hω))
  have hR : (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos (dirRange_neg_batchGradientMinimizer_pos X θ y hω b))
  unfold batchCommonSafeWindow
  calc
    Hagi.Step.safeqpEtaMaxConflictFree
        (fun _ : Fin B => ‖batchGradientMinimizer X θ y‖ ^ 2)
        (fun b => (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
          (4 * ‖batchGradientMinimizer X θ y‖ ^ 2))
        (batchGradientMinimizer X θ y) ≤
      2 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        ((dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
          (4 * ‖batchGradientMinimizer X θ y‖ ^ 2) *
            ‖batchGradientMinimizer X θ y‖ ^ 2) := hraw
    _ = 8 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 := by
      field_simp [hn, hR]
      ring

/-- Канонический тотализированный общий шаг: половина положительного конечного окна при
ненулевом минимизаторе и нуль при пустом батче или нулевом направлении. -/
noncomputable def batchCommonSafeEta {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : ℝ := by
  classical
  exact if hB : Nonempty (Fin B) then
    letI := hB
    if hω : batchGradientMinimizer X θ y = 0 then 0
    else batchCommonSafeWindow X θ y / 2
  else 0

@[simp] theorem batchCommonSafeEta_of_minimizer_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y = 0) :
    batchCommonSafeEta X θ y = 0 := by
  classical
  by_cases hB : Nonempty (Fin B)
  · simp [batchCommonSafeEta, hB, hω]
  · simp [batchCommonSafeEta, hB]

@[simp] theorem batchCommonSafeEta_empty {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) : batchCommonSafeEta X θ y = 0 := by
  simp [batchCommonSafeEta]

theorem batchCommonSafeEta_pos_of_minimizer_ne_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) :
    0 < batchCommonSafeEta X θ y := by
  classical
  letI : Nonempty (Fin B) := nonempty_fin_batch_of_minimizer_ne_zero X θ y hω
  rw [batchCommonSafeEta, dite_eq_left (inferInstance : Nonempty (Fin B)), dite_eq_right hω]
  exact half_pos (batchCommonSafeWindow_pos X θ y hω)

theorem batchCommonSafeEta_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : 0 ≤ batchCommonSafeEta X θ y := by
  by_cases hω : batchGradientMinimizer X θ y = 0
  · rw [batchCommonSafeEta_of_minimizer_eq_zero X θ y hω]
  · exact (batchCommonSafeEta_pos_of_minimizer_ne_zero X θ y hω).le

/-- Уменьшение окна вдвое делает eta строго меньше порога
квадратичного спуска каждого образца. -/
theorem batchCommonSafeEta_lt_threshold {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) (b : Fin B) :
    batchCommonSafeEta X θ y <
      8 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 := by
  classical
  letI : Nonempty (Fin B) := nonempty_fin_batch_of_minimizer_ne_zero X θ y hω
  have heta : batchCommonSafeEta X θ y = batchCommonSafeWindow X θ y / 2 := by
    rw [batchCommonSafeEta, dite_eq_left (inferInstance : Nonempty (Fin B)), dite_eq_right hω]
  rw [heta]
  have hM := batchCommonSafeWindow_pos X θ y hω
  have hle := batchCommonSafeWindow_le_threshold X θ y hω b
  have hR : 0 < (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 :=
    sq_pos_of_pos (dirRange_neg_batchGradientMinimizer_pos X θ y hω b)
  have hth : 0 < 8 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
      (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hω))) hR
  linarith

/-- Обновление параметров в общем отрицательном направлении минимальной нормы. -/
noncomputable def batchCommonNextParameters {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : EuclideanSpace ℝ (Fin d) :=
  alongNext θ (-batchGradientMinimizer X θ y) (batchCommonSafeEta X θ y)

@[simp] theorem batchCommonNextParameters_of_minimizer_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y = 0) :
    batchCommonNextParameters X θ y = θ := by
  rw [batchCommonNextParameters, batchCommonSafeEta_of_minimizer_eq_zero X θ y hω,
    alongNext_zero]

@[simp] theorem batchCommonNextParameters_empty {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) : batchCommonNextParameters X θ y = θ := by
  rw [batchCommonNextParameters, batchCommonSafeEta_empty, alongNext_zero]

/-- Половина окна даёт строгий фактический спуск CE на каждом образце. -/
theorem ceOneHot_batchCommonNextParameters_lt {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchCommonNextParameters X θ y)) <
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  letI : Nonempty V := ⟨y b⟩
  have heta := batchCommonSafeEta_pos_of_minimizer_ne_zero X θ y hω
  have hA := dirAction_neg_batchGradientMinimizer_le X θ y b
  have hR := dirRange_neg_batchGradientMinimizer_pos X θ y hω b
  have hwindow := batchCommonSafeEta_lt_threshold X θ y hω b
  have hscaled := (lt_div_iff₀ (sq_pos_of_pos hR)).mp hwindow
  have hlinear : batchCommonSafeEta X θ y *
      dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) ≤
      -batchCommonSafeEta X θ y * ‖batchGradientMinimizer X θ y‖ ^ 2 := by
    calc
      batchCommonSafeEta X θ y *
          dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) ≤
        batchCommonSafeEta X θ y * (-‖batchGradientMinimizer X θ y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hA heta.le
      _ = -batchCommonSafeEta X θ y * ‖batchGradientMinimizer X θ y‖ ^ 2 := by ring
  have hquadratic :
      (batchCommonSafeEta X θ y *
          dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 / 8 <
        batchCommonSafeEta X θ y * ‖batchGradientMinimizer X θ y‖ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hscaled heta
    nlinarith [hmul]
  calc
    Hagi.ceOneHot (y b) (ceLogits (X b) (batchCommonNextParameters X θ y)) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) + batchCommonSafeEta X θ y *
        dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) +
        (batchCommonSafeEta X θ y *
          dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 / 8 := by
      rw [batchCommonNextParameters]
      exact ceOneHot_alongNext_le (X b) θ (-batchGradientMinimizer X θ y)
        (y b) heta.le
    _ ≤ Hagi.ceOneHot (y b) (ceLogits (X b) θ) -
        batchCommonSafeEta X θ y * ‖batchGradientMinimizer X θ y‖ ^ 2 +
        (batchCommonSafeEta X θ y *
          dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 / 8 := by
      linarith
    _ < Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
      linarith

/-- Каждый образец не возрастает при выбранном общем обновлении; ветка нулевого
направления — это фактическое сохранение, а не пустой строгий прогресс. -/
theorem ceOneHot_batchCommonNextParameters_le {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchCommonNextParameters X θ y)) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  by_cases hω : batchGradientMinimizer X θ y = 0
  · rw [batchCommonNextParameters_of_minimizer_eq_zero X θ y hω]
  · exact (ceOneHot_batchCommonNextParameters_lt X θ y hω b).le

@[simp] theorem ceOneHot_batchCommonNextParameters_of_minimizer_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y = 0) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchCommonNextParameters X θ y)) =
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  rw [batchCommonNextParameters_of_minimizer_eq_zero X θ y hω]

@[simp] theorem batchLoss_batchCommonNextParameters_empty
    {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) : batchLoss X (batchCommonNextParameters X θ y) y = batchLoss X θ y := by
  rw [batchCommonNextParameters_empty]

end Hagi.Model.BatchCEDescent

/-!
# BatchCEDescentSafeStep

Безопасный батчевый шаг: `batchMeanAction`, `batchSafeStep`, `batchMajorizer`, `batchNextParameters` и их сертификаты спуска.
-/


open scoped Matrix
open InnerProductSpace

namespace Hagi.Model.BatchCEDescent

/-- Усреднение точных действий на общем направлении даёт минус его
согласование.  При `B = 0` обе стороны — нуль по алгебраической конвенции. -/
theorem batchMeanAction_common {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) :
    batchMeanAction X θ y (batchMeanDirection X θ y) =
      -batchAlignment X θ y := by
  classical
  by_cases hB : B = 0
  · subst B
    simp [batchMeanAction, batchAlignment, meanResidualTranspose]
  have hBreal : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB
  have hdir_at (b : Fin B) :
      dirAction (X b) θ (y b) (batchMeanDirection X θ y) =
        -∑ j, residualTranspose (X b) θ (y b) j *
          meanResidualTranspose X θ y j := by
    rw [dirAction_eq_dot, batchMeanDirection_eq_neg_meanResidualTranspose]
    simp only [meanResidualTranspose]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hsum : (∑ b, dirAction (X b) θ (y b) (batchMeanDirection X θ y)) =
      -∑ j, (∑ b, residualTranspose (X b) θ (y b) j) *
        meanResidualTranspose X θ y j := by
    rw [Finset.sum_congr rfl (fun b _hb => hdir_at b), Finset.sum_neg_distrib,
      Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _hj
    rw [Finset.sum_mul]
  have hcoord (j : Fin d) :
      (∑ b, residualTranspose (X b) θ (y b) j) =
        (B : ℝ) * meanResidualTranspose X θ y j := by
    simp only [meanResidualTranspose]
    field_simp
  have havg :
      (∑ j, (∑ b, residualTranspose (X b) θ (y b) j) *
        meanResidualTranspose X θ y j) / (B : ℝ) =
      ∑ j, (meanResidualTranspose X θ y j) ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [hcoord j]
    field_simp
  unfold batchMeanAction batchAlignment
  rw [hsum, neg_div, havg]

/-- Оба скалярных батчевых коэффициента неотрицательны. -/
theorem batchAlignment_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : 0 ≤ batchAlignment X θ y := by
  unfold batchAlignment
  positivity

theorem batchRangeSquare_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : 0 ≤ batchRangeSquare X θ y := by
  unfold batchRangeSquare
  positivity

/-- Положительный квадрат диапазона принадлежит классу действительно непустых батчей. -/
theorem batch_pos_of_rangeSquare_pos
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hR : 0 < batchRangeSquare X θ y) : 0 < B := by
  apply Nat.pos_of_ne_zero
  intro hB
  subst B
  simp [batchRangeSquare] at hR

/-- Нулевое среднее согласование обращает само общее направление в нуль. -/
theorem batchMeanDirection_eq_zero_of_alignment_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hA : batchAlignment X θ y = 0) :
    batchMeanDirection X θ y = 0 := by
  have hm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      meanResidualTranspose X θ y j = 0 := by
    apply (Finset.sum_sq_eq_zero_iff Finset.univ
      (meanResidualTranspose X θ y)).mp
    simpa [batchAlignment] using hA
  rw [batchMeanDirection_eq_neg_meanResidualTranspose]
  apply PiLp.ext
  intro j
  simp [hm j (Finset.mem_univ j)]

/-- Положительный квадрат диапазона среднего общего направления даёт положительное согласование,
заставляя общее направление быть ненулевым; положительность — не предположение. -/
theorem batchAlignment_pos_of_rangeSquare_pos
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hR : 0 < batchRangeSquare X θ y) :
    0 < batchAlignment X θ y := by
  apply lt_of_le_of_ne (batchAlignment_nonneg X θ y)
  intro hne
  have hA : batchAlignment X θ y = 0 := hne.symm
  have hD := batchMeanDirection_eq_zero_of_alignment_eq_zero X θ y hA
  have hR0 : batchRangeSquare X θ y = 0 := by
    simp [batchRangeSquare, dirRange, ceLogits, hD, Matrix.mulVec, dotProduct]
  exact (ne_of_gt hR) hR0

/-- Безопасный минимизатор усреднённого квадратичного мажоризатора общего направления. -/
noncomputable def batchSafeStep {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : ℝ :=
  if batchRangeSquare X θ y = 0 then 0
  else 4 * batchAlignment X θ y / batchRangeSquare X θ y

/-- Усреднённый мажоризатор для одного общего шага. -/
noncomputable def batchMajorizer {V : Type} [Fintype V] [Nonempty V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (eta : ℝ) : ℝ :=
  batchLoss X θ y - eta * batchAlignment X θ y
    + eta ^ 2 * batchRangeSquare X θ y / 8

/-- Фактическое обновление параметров, общее для каждого образца. -/
noncomputable def batchNextParameters {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : EuclideanSpace ℝ (Fin d) :=
  alongNext θ (batchMeanDirection X θ y) (batchSafeStep X θ y)

/-- Усреднение общих индивидуальных оценок, все — вдоль одного и того же общего
направления.  Универсальный спуск для каждого примера не утверждается. -/
theorem batchLoss_alongNext_le_batchMajorizer
    {V : Type} [Fintype V] [Nonempty V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) {eta : ℝ} (heta : 0 ≤ eta) :
    batchLoss X (alongNext θ (batchMeanDirection X θ y) eta) y ≤
      batchMajorizer X θ y eta := by
  let D := batchMeanDirection X θ y
  have hsum : (∑ b, Hagi.ceOneHot (y b)
        (ceLogits (X b) (alongNext θ D eta))) ≤
      ∑ b, (Hagi.ceOneHot (y b) (ceLogits (X b) θ)
        + eta * dirAction (X b) θ (y b) D
        + (eta * dirRange (X b) D) ^ 2 / 8) := by
    exact Finset.sum_le_sum (fun b _hb =>
      ceOneHot_alongNext_le (X b) θ D (y b) heta)
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg B)
  have hsumAction :
      (∑ b, eta * dirAction (X b) θ (y b) D) =
        eta * ∑ b, dirAction (X b) θ (y b) D := by
    rw [Finset.mul_sum]
  have hsumRange :
      (∑ b, (eta * dirRange (X b) D) ^ 2 / 8) =
        eta ^ 2 * (∑ b, (dirRange (X b) D) ^ 2) / 8 := by
    calc
      (∑ b, (eta * dirRange (X b) D) ^ 2 / 8) =
          ∑ b, eta ^ 2 * ((dirRange (X b) D) ^ 2 / 8) := by
        apply Finset.sum_congr rfl
        intro b _hb
        ring
      _ = eta ^ 2 * ∑ b, (dirRange (X b) D) ^ 2 / 8 := by
        rw [Finset.mul_sum]
      _ = eta ^ 2 * ((∑ b, (dirRange (X b) D) ^ 2) / 8) := by
        rw [Finset.sum_div]
      _ = eta ^ 2 * (∑ b, (dirRange (X b) D) ^ 2) / 8 := by ring
  simp only [Finset.sum_add_distrib, hsumAction, hsumRange] at hdiv
  have hmean := batchMeanAction_common X θ y
  unfold batchMeanAction at hmean
  dsimp [D] at hdiv hmean
  unfold batchMajorizer batchLoss batchRangeSquare
  unfold Hagi.Probability.FiniteFamilyConfidence.empiricalMean
  calc
    (∑ b, Hagi.ceOneHot (y b)
        (ceLogits (X b) (alongNext θ (batchMeanDirection X θ y) eta))) /
        (B : ℝ) ≤
      (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)
        + eta * (∑ b, dirAction (X b) θ (y b) (batchMeanDirection X θ y))
        + eta ^ 2 * (∑ b, (dirRange (X b) (batchMeanDirection X θ y)) ^ 2) / 8) /
        (B : ℝ) := hdiv
    _ = (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)) / (B : ℝ)
        - eta * batchAlignment X θ y
        + eta ^ 2 *
          ((∑ b, (dirRange (X b) (batchMeanDirection X θ y)) ^ 2) / (B : ℝ)) / 8 := by
      linear_combination eta * hmean

/-- Положительный квадрат диапазона делает выбранный общий шаг положительным. -/
theorem batchSafeStep_pos_of_rangeSquare_pos
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hR : 0 < batchRangeSquare X θ y) :
    0 < batchSafeStep X θ y := by
  have hA := batchAlignment_pos_of_rangeSquare_pos X θ y hR
  rw [batchSafeStep, ite_eq_right (ne_of_gt hR)]
  exact div_pos (by positivity) hR

/-- Ветка нулевого диапазона и все ветки положительного диапазона неотрицательны. -/
theorem batchSafeStep_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) : 0 ≤ batchSafeStep X θ y := by
  by_cases hR : batchRangeSquare X θ y = 0
  · simp [batchSafeStep, hR]
  · have hRpos : 0 < batchRangeSquare X θ y :=
      lt_of_le_of_ne (batchRangeSquare_nonneg X θ y) (Ne.symm hR)
    exact (batchSafeStep_pos_of_rangeSquare_pos X θ y hRpos).le

/-- Точный остаток минимизатора для усреднённого мажоризатора. -/
theorem batchMajorizer_safeStep_eq {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (hR : 0 < batchRangeSquare X θ y) :
    batchMajorizer X θ y (batchSafeStep X θ y) =
      batchLoss X θ y
        - 2 * (batchAlignment X θ y) ^ 2 / batchRangeSquare X θ y := by
  simp only [batchMajorizer, batchSafeStep, ite_eq_right (ne_of_gt hR)]
  field_simp
  ring

/-- Общий безопасный шаг минимизирует усреднённый мажоризатор по всем вещественным eta. -/
theorem batchMajorizer_safeStep_le {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (hR : 0 < batchRangeSquare X θ y) (eta : ℝ) :
    batchMajorizer X θ y (batchSafeStep X θ y) ≤
      batchMajorizer X θ y eta := by
  have hne : batchRangeSquare X θ y ≠ 0 := ne_of_gt hR
  have hdiff : batchMajorizer X θ y eta
      - batchMajorizer X θ y (batchSafeStep X θ y) =
      batchRangeSquare X θ y / 8 *
        (eta - 4 * batchAlignment X θ y / batchRangeSquare X θ y) ^ 2 := by
    simp only [batchMajorizer, batchSafeStep, ite_eq_right hne]
    field_simp
    ring
  have hsquare : 0 ≤ batchRangeSquare X θ y / 8 *
      (eta - 4 * batchAlignment X θ y / batchRangeSquare X θ y) ^ 2 := by
    positivity
  linarith

/-- Усреднённый фактический CE, а не только его мажоризатор, подчиняется точной оценке остатка. -/
theorem batchLoss_safeStep_le_residual {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (hR : 0 < batchRangeSquare X θ y) :
    batchLoss X (batchNextParameters X θ y) y ≤
      batchLoss X θ y
        - 2 * (batchAlignment X θ y) ^ 2 / batchRangeSquare X θ y := by
  rw [← batchMajorizer_safeStep_eq X θ y hR]
  exact batchLoss_alongNext_le_batchMajorizer X θ y (batchSafeStep_nonneg X θ y)

/-- Положительный квадрат среднего диапазона даёт строгий спуск среднего арифметического CE
для заданного батча, включая смешанные метки, при общем безопасном обновлении. -/
theorem batchLoss_safeStep_lt {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (hR : 0 < batchRangeSquare X θ y) :
    batchLoss X (batchNextParameters X θ y) y < batchLoss X θ y := by
  have hA := batchAlignment_pos_of_rangeSquare_pos X θ y hR
  have hbound := batchLoss_safeStep_le_residual X θ y hR
  have hpos : 0 < 2 * (batchAlignment X θ y) ^ 2 /
      batchRangeSquare X θ y := by positivity
  linarith

@[simp] theorem batchSafeStep_of_rangeSquare_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hR : batchRangeSquare X θ y = 0) :
    batchSafeStep X θ y = 0 := by
  simp [batchSafeStep, hR]

/-- При нулевом квадрате среднего диапазона *выбранное* обновление в точности равно нулю.  Значит,
оно сохраняет каждый логит и каждый loss, без сфабрикованного положительного сертификата. -/
theorem batchNextParameters_eq_of_rangeSquare_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hR : batchRangeSquare X θ y = 0) :
    batchNextParameters X θ y = θ := by
  rw [batchNextParameters, batchSafeStep_of_rangeSquare_eq_zero X θ y hR,
    alongNext_zero]

theorem ceLogits_batchNext_eq_of_rangeSquare_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hR : batchRangeSquare X θ y = 0) (b : Fin B) :
    ceLogits (X b) (batchNextParameters X θ y) = ceLogits (X b) θ := by
  rw [batchNextParameters_eq_of_rangeSquare_eq_zero X θ y hR]

theorem batchLoss_batchNext_eq_of_rangeSquare_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hR : batchRangeSquare X θ y = 0) :
    batchLoss X (batchNextParameters X θ y) y = batchLoss X θ y := by
  rw [batchNextParameters_eq_of_rangeSquare_eq_zero X θ y hR]

end Hagi.Model.BatchCEDescent

/-!
# BatchCEDescentDirection

Семейство безопасного шага в произвольном направлении: `batchDirectionSafeWindow`/`SafeEta`/`NextParameters`, маржи и сравнение с окном общего минимизатора.
-/


open scoped Matrix
open InnerProductSpace

namespace Hagi.Model.BatchCEDescent

/-- Отрицательное направленное действие влечёт положительный точный диапазон логитов CE. -/
theorem dirRange_pos_of_dirAction_neg {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (D : EuclideanSpace ℝ (Fin d)) (hA : dirAction X θ t D < 0) :
    0 < dirRange X D := by
  by_contra hpos
  have hR : dirRange X D = 0 :=
    le_antisymm (le_of_not_gt hpos) (dirRange_nonneg _ _)
  have hzero := (dirRange_eq_zero_iff X D).mp hR
  have hA0 : dirAction X θ t D = 0 := by
    simp [dirAction, hzero]
  linarith

/-- Сертифицированное отрицательное действие на каждом образце исключает и нулевой
направление параметров без каких-либо гипотез о выпуклой оболочке или минимизаторе. -/
theorem batchDirection_ne_zero_of_forall_dirAction_neg
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) : D ≠ 0 := by
  let b0 : Fin B := Classical.choice (inferInstance : Nonempty (Fin B))
  intro hD
  have hA := hneg b0
  rw [dirAction_eq_inner, hD, inner_zero_right] at hA
  exact (lt_irrefl 0) hA

/-- Свободное от конфликтов окно для произвольного направления, использующее каждое точное
отрицательное направленное действие CE как его маржу.  Знаменатель кривизны —
`‖D‖²`, поэтому нормировка обобщённого SafeQP даёт точный порог CE. -/
noncomputable def batchDirectionSafeWindow {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)] : ℝ :=
  Hagi.Step.safeqpEtaMaxConflictFree
    (fun b => -dirAction (X b) θ (y b) D)
    (fun b => (dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2))
    D

/-- Окно произвольного направления положительно при поточечном сертификате
отрицательной производной CE. -/
theorem batchDirectionSafeWindow_pos {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) :
    0 < batchDirectionSafeWindow X θ y D := by
  have hD := batchDirection_ne_zero_of_forall_dirAction_neg X θ y D hneg
  unfold batchDirectionSafeWindow
  apply Hagi.Step.safeqpEtaMaxConflictFree_pos
  · intro b
    exact div_pos (sq_pos_of_pos (dirRange_pos_of_dirAction_neg
      (X b) θ (y b) D (hneg b)))
      (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hD)))
  · intro b
    exact neg_pos.mpr (hneg b)
  · exact hD

/-- Каждый порог SafeQP для сырого градиента — в точности порог мажоризатора CE
для произвольного направления; два множителя квадрата нормы сокращаются. -/
theorem batchDirectionSafeWindow_le_threshold {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    batchDirectionSafeWindow X θ y D ≤
      8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
  have hraw := ((Hagi.Step.le_safeqpEtaMaxConflictFree_iff
    (fun b => -dirAction (X b) θ (y b) D)
    (fun b => (dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2)) D).mp
      (le_refl (batchDirectionSafeWindow X θ y D))).2 b
  have hD := batchDirection_ne_zero_of_forall_dirAction_neg X θ y D hneg
  have hN : ‖D‖ ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hD))
  have hR : (dirRange (X b) D) ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos
      (dirRange_pos_of_dirAction_neg (X b) θ (y b) D (hneg b)))
  unfold batchDirectionSafeWindow
  calc
    Hagi.Step.safeqpEtaMaxConflictFree
        (fun b => -dirAction (X b) θ (y b) D)
        (fun b => (dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2)) D ≤
      2 * (-dirAction (X b) θ (y b) D) /
        ((dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2) * ‖D‖ ^ 2) := hraw
    _ = 8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
      field_simp [hN, hR]
      ring

/-- Половина сертифицированного окна произвольного направления.  Тотализированное значение
равно нулю, если только батч не непуст и каждая направленная производная CE не
строго отрицательна. -/
noncomputable def batchDirectionSafeEta {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0 then
    letI := hcert.1
    batchDirectionSafeWindow X θ y D / 2
  else 0

/-- На сертифицированной ветке выбранный шаг — в точности половина окна. -/
theorem batchDirectionSafeEta_of_neg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) :
    batchDirectionSafeEta X θ y D = batchDirectionSafeWindow X θ y D / 2 := by
  classical
  have hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0 := ⟨inferInstance, hneg⟩
  rw [batchDirectionSafeEta, dite_eq_left hcert]

/-- Положительность тотализированного шага — это в точности полный сертификат.  В
частности, пустой батч не может за счёт пустого выполнения универсального условия
дать положительный шаг. -/
theorem batchDirectionSafeEta_pos_iff {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    0 < batchDirectionSafeEta X θ y D ↔
      Nonempty (Fin B) ∧ ∀ b, dirAction (X b) θ (y b) D < 0 := by
  classical
  constructor
  · intro heta
    by_contra hcert
    have hzero : batchDirectionSafeEta X θ y D = 0 := by
      simp [batchDirectionSafeEta, hcert]
    linarith
  · intro hcert
    let _ : Nonempty (Fin B) := hcert.1
    rw [batchDirectionSafeEta_of_neg X θ y D hcert.2]
    exact half_pos (batchDirectionSafeWindow_pos X θ y D hcert.2)

/-- Невыполнение любого из конъюнктов выбирает точный нулевой шаг. -/
theorem batchDirectionSafeEta_eq_zero {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d))
    (hcert : ¬ (Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0)) :
    batchDirectionSafeEta X θ y D = 0 := by
  classical
  simp [batchDirectionSafeEta, hcert]

theorem batchDirectionSafeEta_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    0 ≤ batchDirectionSafeEta X θ y D := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · exact ((batchDirectionSafeEta_pos_iff X θ y D).2 hcert).le
  · rw [batchDirectionSafeEta_eq_zero X θ y D hcert]

@[simp] theorem batchDirectionSafeEta_empty {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchDirectionSafeEta X θ y D = 0 := by
  simp [batchDirectionSafeEta]

/-- Половина конечного окна строго ниже точного порога квадратичного спуска CE
каждого образца. -/
theorem batchDirectionSafeEta_lt_threshold {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    batchDirectionSafeEta X θ y D <
      8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
  rw [batchDirectionSafeEta_of_neg X θ y D hneg]
  have hwindow := batchDirectionSafeWindow_pos X θ y D hneg
  have hle := batchDirectionSafeWindow_le_threshold X θ y D hneg b
  have hR : 0 < (dirRange (X b) D) ^ 2 :=
    sq_pos_of_pos (dirRange_pos_of_dirAction_neg (X b) θ (y b) D (hneg b))
  have hthreshold : 0 < 8 * (-dirAction (X b) θ (y b) D) /
      (dirRange (X b) D) ^ 2 :=
    div_pos (mul_pos (by norm_num) (neg_pos.mpr (hneg b))) hR
  linarith

/-- Обновление параметров вдоль произвольного направления с его тотализированным
сертифицированным шагом. -/
noncomputable def batchDirectionNextParameters {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  alongNext θ D (batchDirectionSafeEta X θ y D)

/-- Без полного сертификата обновление по направлению сохраняет фактические
параметры модели; это ничего не говорит о других полях состояния обучения. -/
theorem batchDirectionNextParameters_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d))
    (hcert : ¬ (Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0)) :
    batchDirectionNextParameters X θ y D = θ := by
  rw [batchDirectionNextParameters,
    batchDirectionSafeEta_eq_zero X θ y D hcert, alongNext_zero]

@[simp] theorem batchDirectionNextParameters_empty
    {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchDirectionNextParameters X θ y D = θ := by
  rw [batchDirectionNextParameters, batchDirectionSafeEta_empty, alongNext_zero]

/-- Точный полный квадратичный остаток при произвольном заданном eta.  Это
остаток мажоризатора, а не точная фактическая разность CE. -/
noncomputable def batchDirectionQuadraticMargin {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (eta : ℝ) (b : Fin B) : ℝ :=
  eta * (-dirAction (X b) θ (y b) D) - (eta * dirRange (X b) D) ^ 2 / 8

/-- При любом eta внутри половины порога образца его полулинейная маржа не
больше полного квадратичного остатка.  Положительный диапазон поставляется
реальным сертификатом отрицательной производной в месте вызова. -/
theorem halfAction_le_quadraticMargin_of_le_threshold
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (eta : ℝ) (b : Fin B)
    (heta : 0 ≤ eta) (hR : 0 < dirRange (X b) D)
    (hbound : eta ≤ 4 * (-dirAction (X b) θ (y b) D) /
      (dirRange (X b) D) ^ 2) :
    eta * (-dirAction (X b) θ (y b) D) / 2 ≤
      batchDirectionQuadraticMargin X θ y D eta b := by
  have hscaled : eta * (dirRange (X b) D) ^ 2 ≤
      4 * (-dirAction (X b) θ (y b) D) :=
    (le_div_iff₀ (sq_pos_of_pos hR)).mp hbound
  have hmul := mul_le_mul_of_nonneg_left hscaled heta
  unfold batchDirectionQuadraticMargin
  nlinarith

/-- Точная локальная маржа CE каждого образца, даваемая шагом в половину окна.
Это математическая нижняя оценка гарантированного падения, а не физическая
стоимость, эмпирическая скорость или скидка на всю траекторию. -/
noncomputable def batchDirectionMargin {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) : ℝ :=
  batchDirectionSafeEta X θ y D * (-dirAction (X b) θ (y b) D) / 2

/-- Локальная маржа неотрицательна даже без полного сертификата:
на этой ветке тотализированный шаг равен нулю. -/
theorem batchDirectionMargin_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) :
    0 ≤ batchDirectionMargin X θ y D b := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · exact div_nonneg
      (mul_nonneg (batchDirectionSafeEta_nonneg X θ y D)
        (neg_nonneg.mpr (hcert.2 b).le)) (by norm_num)
  · simp [batchDirectionMargin, batchDirectionSafeEta_eq_zero X θ y D hcert]

/-- Полный сертификат отрицательной производной делает каждую локальную маржу
строго положительной. -/
theorem batchDirectionMargin_pos_of_neg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    0 < batchDirectionMargin X θ y D b := by
  have heta := (batchDirectionSafeEta_pos_iff X θ y D).2 ⟨inferInstance, hneg⟩
  exact div_pos (mul_pos heta (neg_pos.mpr (hneg b))) (by norm_num)

/-- Каждое обновление в произвольном направлении уменьшает фактический CE каждого образца
по крайней мере на его точную локальную маржу.  Без полного сертификата исчезают и шаг, и
маржа, поэтому в формулировке не нужна условная посылка. -/
theorem ceOneHot_batchDirectionNextParameters_le_margin
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) -
        batchDirectionMargin X θ y D b := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · let _ : Nonempty (Fin B) := hcert.1
    let _ : Nonempty V := ⟨y b⟩
    have heta := batchDirectionSafeEta_nonneg X θ y D
    have hR := dirRange_pos_of_dirAction_neg (X b) θ (y b) D (hcert.2 b)
    have hwindow := batchDirectionSafeWindow_le_threshold X θ y D hcert.2 b
    have heta_le : batchDirectionSafeEta X θ y D ≤
        4 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
      rw [batchDirectionSafeEta_of_neg X θ y D hcert.2]
      calc
        batchDirectionSafeWindow X θ y D / 2 ≤
            (8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2) / 2 :=
          div_le_div_of_nonneg_right hwindow (by norm_num)
        _ = 4 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by ring
    have hmargin := halfAction_le_quadraticMargin_of_le_threshold
      X θ y D (batchDirectionSafeEta X θ y D) b heta hR heta_le
    have hbase := ceOneHot_alongNext_le (X b) θ D (y b) heta
    rw [← batchDirectionNextParameters] at hbase
    unfold batchDirectionQuadraticMargin at hmargin
    unfold batchDirectionMargin
    linarith
  · rw [batchDirectionNextParameters_eq_zero X θ y D hcert]
    simp [batchDirectionMargin, batchDirectionSafeEta_eq_zero X θ y D hcert]

/-- Loss арифметического среднего уменьшается по крайней мере на арифметическое среднее тех же
точных локальных марж.  Конвенция Lean для нулевого знаменателя обрабатывает
пустой батч без введения посылки о ненулевом батче. -/
theorem batchLoss_batchDirectionNextParameters_le_margin_sum
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchLoss X (batchDirectionNextParameters X θ y D) y ≤
      batchLoss X θ y - (∑ b, batchDirectionMargin X θ y D b) / (B : ℝ) := by
  have hsum : (∑ b, Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D))) ≤
      ∑ b, (Hagi.ceOneHot (y b) (ceLogits (X b) θ) -
        batchDirectionMargin X θ y D b) :=
    Finset.sum_le_sum (fun b _hb =>
      ceOneHot_batchDirectionNextParameters_le_margin X θ y D b)
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg B)
  unfold batchLoss Hagi.Probability.FiniteFamilyConfidence.empiricalMean
  calc
    (∑ b, Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D))) / (B : ℝ) ≤
      (∑ b, (Hagi.ceOneHot (y b) (ceLogits (X b) θ) -
        batchDirectionMargin X θ y D b)) / (B : ℝ) := hdiv
    _ = (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)) / (B : ℝ) -
        (∑ b, batchDirectionMargin X θ y D b) / (B : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div]

/-- Точная половина окна даёт строгий фактический спуск CE на каждом образце
только при сертификате отрицательной направленной производной. -/
theorem ceOneHot_batchDirectionNextParameters_lt
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) <
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  have hbound := ceOneHot_batchDirectionNextParameters_le_margin X θ y D b
  have hmargin := batchDirectionMargin_pos_of_neg X θ y D hneg b
  linarith

/-- Каждый образец не возрастает, включая ветку точного нулевого шага, когда
у какого-либо образца нет отрицательной направленной производной. -/
theorem ceOneHot_batchDirectionNextParameters_le
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · let _ : Nonempty (Fin B) := hcert.1
    exact (ceOneHot_batchDirectionNextParameters_lt X θ y D hcert.2 b).le
  · rw [batchDirectionNextParameters_eq_zero X θ y D hcert]

@[simp] theorem ceOneHot_batchDirectionNextParameters_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d))
    (hcert : ¬ (Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0)) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) =
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  rw [batchDirectionNextParameters_eq_zero X θ y D hcert]

@[simp] theorem batchLoss_batchDirectionNextParameters_empty
    {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchLoss X (batchDirectionNextParameters X θ y D) y = batchLoss X θ y := by
  rw [batchDirectionNextParameters_empty]

/-- Строгий спуск по компонентам и непустой конечный знаменатель дают
строгий спуск среднего арифметического CE на заданном батче. -/
theorem batchLoss_batchDirectionNextParameters_lt
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) :
    batchLoss X (batchDirectionNextParameters X θ y D) y < batchLoss X θ y := by
  obtain ⟨b0⟩ := (inferInstance : Nonempty (Fin B))
  have hB : 0 < B := by
    by_contra h
    have hB0 : B = 0 := Nat.eq_zero_of_not_pos h
    subst B
    exact Fin.elim0 b0
  have hsum : 0 < ∑ b, batchDirectionMargin X θ y D b :=
    Finset.sum_pos (fun b _hb => batchDirectionMargin_pos_of_neg X θ y D hneg b)
      Finset.univ_nonempty
  have hmean : 0 < (∑ b, batchDirectionMargin X θ y D b) / (B : ℝ) :=
    div_pos hsum (Nat.cast_pos.mpr hB)
  have hbound := batchLoss_batchDirectionNextParameters_le_margin_sum X θ y D
  linarith

/-- При ненулевом точном сыром градиенте минимальной нормы ККТ делает каждую фактическую
направленную производную CE вдоль `-ω` строго отрицательной. -/
theorem dirAction_neg_batchGradientMinimizer_lt
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) (b : Fin B) :
    dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) < 0 := by
  have hA := dirAction_neg_batchGradientMinimizer_le X θ y b
  have hN : 0 < ‖batchGradientMinimizer X θ y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hω)
  linarith

/-- Старый точный минимизатор даёт полный сертификат для произвольного направления,
включая настоящую непустоту батча. -/
theorem neg_batchGradientMinimizer_descent_certificate
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) :
    Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) < 0 :=
  ⟨nonempty_fin_batch_of_minimizer_ne_zero X θ y hω,
    dirAction_neg_batchGradientMinimizer_lt X θ y hω⟩

/-- Старое консервативное окно не больше окна, учитывающего сертификат,
вдоль `-ω`; их семейства кривизны совпадают после `norm_neg`. -/
theorem batchCommonSafeWindow_le_batchDirectionSafeWindow_neg_minimizer
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)]
    (hω : batchGradientMinimizer X θ y ≠ 0) :
    batchCommonSafeWindow X θ y ≤
      batchDirectionSafeWindow X θ y (-batchGradientMinimizer X θ y) := by
  have hNpos : 0 < ‖batchGradientMinimizer X θ y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hω)
  have hN : ‖batchGradientMinimizer X θ y‖ ^ 2 ≠ 0 := ne_of_gt hNpos
  have hone : batchCommonSafeWindow X θ y ≤ 1 := by
    unfold batchCommonSafeWindow Hagi.Step.safeqpEtaMaxConflictFree
    exact min_le_left _ _
  unfold batchDirectionSafeWindow
  apply (Hagi.Step.le_safeqpEtaMaxConflictFree_iff _ _ _).2
  refine ⟨hone, ?_⟩
  intro b
  have hold := ((Hagi.Step.le_safeqpEtaMaxConflictFree_iff
    (fun _ : Fin B => ‖batchGradientMinimizer X θ y‖ ^ 2)
    (fun b => (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
      (4 * ‖batchGradientMinimizer X θ y‖ ^ 2))
    (batchGradientMinimizer X θ y)).mp
      (le_refl (batchCommonSafeWindow X θ y))).2 b
  have heps : ‖batchGradientMinimizer X θ y‖ ^ 2 ≤
      -dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) := by
    have hA := dirAction_neg_batchGradientMinimizer_le X θ y b
    linarith
  have hR : (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos
      (dirRange_neg_batchGradientMinimizer_pos X θ y hω b))
  calc
    batchCommonSafeWindow X θ y ≤
      2 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        ((dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
          (4 * ‖batchGradientMinimizer X θ y‖ ^ 2) *
            ‖batchGradientMinimizer X θ y‖ ^ 2) := hold
    _ = 8 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 := by
      field_simp [hN, hR]
      ring
    _ ≤ 8 * (-dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y)) /
        (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left heps (by norm_num)) (sq_nonneg _)
    _ = 2 * (-dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y)) /
        ((dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
          (4 * ‖-batchGradientMinimizer X θ y‖ ^ 2) *
            ‖-batchGradientMinimizer X θ y‖ ^ 2) := by
      rw [norm_neg]
      field_simp [hN, hR]
      ring

/-- Старый выбранный шаг консервативно не больше нового шага для
каждого старого тотализированного минимизатора.  Это неравенство, а не равенство eta или
сравнение их фактических значений CE. -/
theorem batchCommonSafeEta_le_batchDirectionSafeEta_neg_minimizer
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) :
    batchCommonSafeEta X θ y ≤
      batchDirectionSafeEta X θ y (-batchGradientMinimizer X θ y) := by
  classical
  by_cases hω : batchGradientMinimizer X θ y = 0
  · rw [batchCommonSafeEta_of_minimizer_eq_zero X θ y hω]
    exact batchDirectionSafeEta_nonneg X θ y _
  · let _ : Nonempty (Fin B) := nonempty_fin_batch_of_minimizer_ne_zero X θ y hω
    have hneg := dirAction_neg_batchGradientMinimizer_lt X θ y hω
    rw [batchCommonSafeEta, dite_eq_left (inferInstance : Nonempty (Fin B)),
      dite_eq_right hω, batchDirectionSafeEta_of_neg X θ y _ hneg]
    exact div_le_div_of_nonneg_right
      (batchCommonSafeWindow_le_batchDirectionSafeWindow_neg_minimizer
        X θ y hω) (by norm_num)

end Hagi.Model.BatchCEDescent

namespace Hagi.Model.BatchCEDescent

/-- Мост 55 ↔ 58 для линейных логитов: CE вдоль `θ + η•u` имеет в нуле производную
`dirAction X θ t u`; сигнал шага Беннетта `A = −dirAction` — первая производная CE по
параметру вдоль `u`. Логиты линейны ⇒ JVP точен, `direction_fd_error` равно 0. -/
theorem hasDerivAt_ce_along (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ u : EuclideanSpace ℝ (Fin d)) (t : V) :
    HasDerivAt (fun η : ℝ => Hagi.ceOneHot t (ceLogits X (θ + η • u))) (dirAction X θ t u) (0:ℝ) := by
  have hceL : ∀ η w : ℝ → EuclideanSpace ℝ (Fin d), True := fun _ _ => trivial
  have hf : HasFDerivAt (fun w => Hagi.ceOneHot t (ceLogits X w)) _ θ :=
    Hagi.Model.CEGradient.hasFDerivAt_ceOneHot_linear X t θ
  have hf' : HasFDerivAt (fun w => Hagi.ceOneHot t (ceLogits X w))
      (fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ) ((fun η : ℝ => θ + η • u) 0) := by
    rw [hf.fderiv]
    simpa using hf
  have hc : HasDerivAt (fun η : ℝ => θ + η • u) u 0 :=
    by simpa [id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add θ
  have hf' : HasFDerivAt (fun w => Hagi.ceOneHot t (ceLogits X w))
      (fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ) ((fun η : ℝ => θ + η • u) 0) := by
    rw [hf.fderiv]
    simpa using hf
  have hcomp := HasFDerivAt.comp (x := (0:ℝ)) hf' hc
  have hceSmul : ∀ η : ℝ, ceLogits X (η • u) = η • ceLogits X u := by
    intro η; funext v; simp [ceLogits, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hlin' : ∀ η : ℝ, dirAction X θ t (η • u) = η * dirAction X θ t u := by
    intro η
    unfold dirAction
    simp only [hceSmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
  rw [hasDerivAt_iff_hasFDerivAt]
  have hfd : fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ = (fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ) := rfl
  have hfd' : ∀ D : EuclideanSpace ℝ (Fin d), fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ D = dirAction X θ t D :=
    fun D => fderiv_dirAction X θ D t
  apply HasFDerivAt.congr_fderiv hcomp
  ext η
  simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.comp_apply]
  rw [hfd', hlin', one_mul, one_smul]

/-! ## Оптимальный шаг квадратичного мажоризатора

То, что реализует certified_step в HAGI_v2: `η* = −4·dirAction/dirRange²` и гарантированное
убытие `2·dirAction²/dirRange²`. -/

/-- **Значение параболы в оптимуме.** Квадратичный мажоризатор `a·η + (R·η)²/8`
(первый член `CE` опущен) в точке `η* = −4a/R²` равен `−2a²/R²`. -/
theorem majorizer_parabola_value (a R : ℝ) (hR : R ≠ 0) :
    (-4 * a / R ^ 2) * a + ((-4 * a / R ^ 2) * R) ^ 2 / 8 = -2 * a ^ 2 / R ^ 2 := by
  field_simp
  ring

/-- **Оптимум — глобальный минимум.** Для любого `η` значение параболы не меньше
`−2a²/R²`: разность равна `(4a + η·R²)²/(8R²) ≥ 0`. При `R = 0` парабола вырождена
(линейна), минимума нет — поэтому `R ≠ 0` существенно. -/
theorem majorizer_parabola_min (a R η : ℝ) (hR : R ≠ 0) :
    -2 * a ^ 2 / R ^ 2 ≤ η * a + (η * R) ^ 2 / 8 := by
  have key : η * a + (η * R) ^ 2 / 8 - (-2 * a ^ 2 / R ^ 2)
      = (4 * a + η * R ^ 2) ^ 2 / (8 * R ^ 2) := by
    field_simp
    ring
  have h : 0 ≤ (4 * a + η * R ^ 2) ^ 2 / (8 * R ^ 2) := by positivity
  linarith

/-- **Гарантированное убывание.** Если CE после шага мажорируется параболой, то шаг
`η* = −4a/R²` даёт `CE_after ≤ CE0 − 2a²/R²`. Вместе с `ceOneHot_alongNext_le`
(парабола мажорирует CE вдоль направления) это замыкает цепочку: мажоризатор →
оптимальный шаг → гарантированное убывание. -/
theorem majorizer_guaranteed_drop (CE0 CE_after a R : ℝ) (hR : R ≠ 0)
    (hmaj : CE_after ≤ CE0 + ((-4 * a / R ^ 2) * a + ((-4 * a / R ^ 2) * R) ^ 2 / 8)) :
    CE_after ≤ CE0 - 2 * a ^ 2 / R ^ 2 := by
  rw [majorizer_parabola_value a R hR] at hmaj
  have h : CE0 + -2 * a ^ 2 / R ^ 2 = CE0 - 2 * a ^ 2 / R ^ 2 := by ring
  rw [h] at hmaj
  exact hmaj

/-! ## Спуск по мажоризатору без L-гладкости -/


/-- **Гарантия спуска не нуждается в L-гладкости.** Если посылка мажоризатора выполнена и
`a ≠ 0`, то `CE_after < CE0` — строгое убывание. В посылке нет ни `L`, ни нормы шага:
вся гладкость уже «съедена» неравенством мажоризатора. -/
theorem majorizer_strict_drop (CE0 CE_after a R : ℝ) (hR : R ≠ 0) (ha : a ≠ 0)
    (hmaj : CE_after ≤ CE0 + ((-4 * a / R ^ 2) * a + ((-4 * a / R ^ 2) * R) ^ 2 / 8)) :
    CE_after < CE0 := by
  have h := majorizer_guaranteed_drop CE0 CE_after a R hR hmaj
  have hpos : 0 < 2 * a ^ 2 / R ^ 2 := by positivity
  linarith

end Hagi.Model.BatchCEDescent
