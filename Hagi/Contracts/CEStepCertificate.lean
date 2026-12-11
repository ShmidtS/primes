import Hagi.Contracts.StepCertificate
import Hagi.Model.CEDescent
import Hagi.Probability.FiniteFamilyConfidence

/-!
# Выполнение категориальной CE через канонический переход обучения

Этот аддитивный мост исполняет существующий `State.trainStep` на точном
градиенте по транспонированному остатку и безопасном шаге из `Model.CEDescent`.
Его целевая функция — фактическая категориальная cross-entropy весов backbone
состояния; его сертификат убывания — существующая строгая теорема о безопасном шаге.
Переданные стоимость, риск и необязательная запись сохраняют исходную семантику.
Это логические входы, а не физические измерения, сделанные этим модулем.
Не утверждается, что категориальная CE равна внешней телеметрии качества.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.CEStep

open Hagi.State Hagi.Model
open Hagi.Unified.HonestTransition Hagi.Unified.CertifiedLoop

variable {V : Type} [Fintype V]
variable {n a r c k : ℕ}

/-- Фактические веса backbone состояния на евклидовом носителе CE. -/
noncomputable def coreParameters (S : TrainState n a r c k) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 S.model.weights

/-- Категориальная CE фактических весов backbone, цель перед состоянием. -/
noncomputable def coreCEObjective (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) : ℝ :=
  Hagi.ceOneHot t (ceLogits X (coreParameters S))

/-- Обычный вход обучения, вычисленный из текущих параметров CE.
`opCost`, `opRisk` и `write` передаются в переход извне. -/
noncomputable def ceTrainInput (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainingInput n c where
  grad := residualTranspose X (coreParameters S) t
  eta := safeStepSize X (coreParameters S) t
  opCost := opCost
  opRisk := opRisk
  write := write

/-- Исполнение немодифицированного канонического перехода обучения. -/
noncomputable def ceTrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  trainStep S (ceTrainInput X t S opCost opRisk write)

/-- Исполненное вычитание транспонированного остатка — это в точности
прибавление CE в его отрицательном направлении. -/
theorem coreParameters_ceTrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    coreParameters (ceTrainStep X t S opCost opRisk write) =
      ceNextParameters X (coreParameters S) t
        (safeStepSize X (coreParameters S) t) := by
  apply PiLp.ext
  intro i
  change S.model.weights i -
      safeStepSize X (coreParameters S) t * residualTranspose X (coreParameters S) t i =
    S.model.weights i + safeStepSize X (coreParameters S) t *
      (ceDirection X (coreParameters S) t).ofLp i
  rw [ceDirection_ofLp]
  ring

/-- Обобщённый шаг параметров не меняет координаты адаптера. -/
theorem adapters_ceTrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (ceTrainStep X t S opCost opRisk write).model.adapters = S.model.adapters :=
  rfl

/-- Внешняя телеметрия качества хранится без изменений, её улучшение не утверждается. -/
theorem qual_ceTrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (ceTrainStep X t S opCost opRisk write).qual = S.qual :=
  rfl

/-- Положительный вычисленный диапазон делает исполненную скорость обучения положительной. -/
theorem ceTrainInput_eta_pos (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hr : 0 < ceStepRange X (coreParameters S) t) :
    0 < (ceTrainInput X t S opCost opRisk write).eta :=
  safeStepSize_pos_of_range_pos X (coreParameters S) t hr

/-- Строгое фактическое убывание CE исполненного состояния, а не переданное уменьшение. -/
theorem coreCEObjective_ceTrainStep_lt [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hr : 0 < ceStepRange X (coreParameters S) t) :
    coreCEObjective X t (ceTrainStep X t S opCost opRisk write) <
      coreCEObjective X t S := by
  rw [coreCEObjective, coreCEObjective, coreParameters_ceTrainStep]
  exact ceOneHot_safeStep_lt X (coreParameters S) t hr

/-- Минимальный сертификат, падение которого равно старой CE минус новая CE. -/
noncomputable def ceTrainStepMinimalCert [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hr : 0 < ceStepRange X (coreParameters S) t) :
    CertStep (coreCEObjective X t) S (ceTrainStep X t S opCost opRisk write) where
  drop := coreCEObjective X t S -
    coreCEObjective X t (ceTrainStep X t S opCost opRisk write)
  drop_pos := sub_pos.mpr (coreCEObjective_ceTrainStep_lt X t S opCost opRisk write hr)
  descent := by
    have hlt := coreCEObjective_ceTrainStep_lt X t S opCost opRisk write hr
    linarith
  budgetSpend := 0
  riskSpend := 0
  delta := 0

/-- Полный канонический сертификат для реальной целевой функции CE. Для нижней
границы сохраняется только внешняя хранимая `qual`: убывание CE не влечёт
изменения качества. Моменты оптимизатора, счётчики ресурсов и необязательные
записи в память всё ещё могут меняться согласно `trainStep`. -/
noncomputable def ceTrainStepCert [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (floor : QualityVector) (riskLim : ℝ)
    (hr : 0 < ceStepRange X (coreParameters S) t)
    (hrisk : 0 ≤ opRisk) (hcost : 0 ≤ opCost)
    (hriskLim : opRisk ≤ riskLim) (hfloor : FloorHeld S floor)
    (hbudget : opCost ≤ S.res.budget) :
    StepCert (coreCEObjective X t) trainMeasured floor riskLim S
      (ceTrainStep X t S opCost opRisk write) S.res.budget
      (ceTrainStep X t S opCost opRisk write).res.budget where
  riskSpend := opRisk
  budgetSpend := opCost
  trans :=
    { objectiveDrop := (ceTrainStepMinimalCert X t S opCost opRisk write hr).drop
      objectiveDrop_pos :=
        (ceTrainStepMinimalCert X t S opCost opRisk write hr).drop_pos
      actualDescent := (ceTrainStepMinimalCert X t S opCost opRisk write hr).descent
      riskBound := hriskLim
      budgetBound := by
        rw [ceTrainStep, trainStep_budget, ceTrainInput]
        exact sub_nonneg.mpr hbudget }
  hriskSpend_nn := hrisk
  hbudgetSpend_nn := hcost
  hdec := le_of_eq (trainStep_budget S (ceTrainInput X t S opCost opRisk write))
  quality := by
    intro i
    change floor i ≤ (ceTrainStep X t S opCost opRisk write).qual i
    rw [qual_ceTrainStep]
    exact hfloor i

/-- Сырое эмпирическое среднее CE на переданных метках и фактических текущих весах.
Это наблюдение, привязанное к параметрам и данным, а не отдельно измеренный
оценочный балл и не утверждение о статистической уверенности или обобщении.
При `m = 0` алгебра Lean делает пустое выражение нулём; это ничего не говорит
об уверенности или обобщении. -/
noncomputable def batchCEObservation {m : ℕ} (X : Matrix V (Fin n) ℝ)
    (S : TrainState n a r c k) (y : Fin m → V) : ℝ :=
  Hagi.Probability.FiniteFamilyConfidence.empiricalMean
    (fun _i t => Hagi.ceOneHot t (ceLogits X (coreParameters S))) y

/-- Состояние с нулевыми весами и двумя классами для конкретного невырожденного шага.
Нулевой ранг адаптера и нулевое хранимое качество — честные свидетели, а не утверждения
об архитектуре или бенчмарках. Бюджет `2`, имевшиеся ранее счётчики `11`, `7`, `5` и
позднейшие входы стоимости/риска — гипотетические записи журнала, а не образцы с железа. -/
noncomputable def identityInitialState : TrainState 2 0 0 0 0 where
  model := { weights := fun _ => 0, adapters := fun _ => 0, version := 0 }
  opt := { m := fun _ => 0, v := fun _ => 0, schedStep := 0 }
  mem := { ram := 0, lowRank := 0, consolidated := 0 }
  res := { budget := 2, flops := 11, gpuMem := 7, latency := 5 }
  saf := { risk := 0, riskLim := 1, protectedChannels := ∅ }
  qual := fun _ => 0

/-- Исполненный шаг с тождественными признаками при переданной логической
стоимости `1/2`, риске `1/4` и без записи в память. -/
noncomputable def identityCEStep : TrainState 2 0 0 0 0 :=
  ceTrainStep (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityInitialState
    (1 / 2) (1 / 4) none

/-- Конкретный начальный диапазон — существующее вычисленное значение `2`. -/
theorem identity_range_pos :
    0 < ceStepRange (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 := by
  change 0 < ceStepRange (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  rw [identityTwoClass_range_test]
  norm_num

/-- Фактически исполненные параметры: безопасная eta равна `1/2`, направление
`(1/2,-1/2)`, и состояние-замена с заранее выбранными весами не строится. -/
theorem coreParameters_identityCEStep :
    coreParameters identityCEStep =
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else -1 / 4) := by
  rw [identityCEStep, coreParameters_ceTrainStep]
  have hzero : coreParameters identityInitialState = 0 := rfl
  rw [hzero, identityTwoClass_safeStepSize_test]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [ceNextParameters, ceDirection, residualTranspose, ceResidual,
      ceLogits, Hagi.Prelude.softDef, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- Строгое убывание CE для конкретного исполненного состояния. -/
theorem coreCEObjective_identityCEStep_lt :
    coreCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityCEStep <
      coreCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityInitialState :=
  coreCEObjective_ceTrainStep_lt _ _ _ _ _ _ identity_range_pos

/-- Полный конкретный канонический сертификат. Ненулевые стоимость/риск и бюджет
— конечные гипотетические входы, а не физические измерения ресурсов. -/
noncomputable def identityStepCert :
    StepCert (coreCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
      trainMeasured (fun _ => 0) (1 / 2) identityInitialState identityCEStep
      identityInitialState.res.budget identityCEStep.res.budget :=
  ceTrainStepCert (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityInitialState
    (1 / 2) (1 / 4) none (fun _ => 0) (1 / 2) identity_range_pos
    (by norm_num) (by norm_num) (by norm_num)
    (by intro i; change (0 : ℝ) ≤ 0; exact le_rfl)
    (by change (1 / 2 : ℝ) ≤ 2; norm_num)

/-- При нулевых весах две одинаковые переданные метки дают сырое среднее CE `log 2`.
Метки — явный образец-свидетель, а не свежие данные или holdout. -/
theorem batchCEObservation_identityInitial_eq :
    batchCEObservation (1 : Matrix (Fin 2) (Fin 2) ℝ) identityInitialState
      (fun _ : Fin 2 => (0 : Fin 2)) = Real.log 2 := by
  norm_num [batchCEObservation,
    Hagi.Probability.FiniteFamilyConfidence.empiricalMean, coreParameters,
    identityInitialState, ceLogits, Hagi.ceOneHot, Hagi.Core.lse, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- То же сырое наблюдение по двум меткам строго убывает после исполненного
обновления параметров, так что проверка по батчу также использует параметрический мост. -/
theorem batchCEObservation_identityCEStep_lt :
    batchCEObservation (1 : Matrix (Fin 2) (Fin 2) ℝ) identityCEStep
      (fun _ : Fin 2 => (0 : Fin 2)) <
    batchCEObservation (1 : Matrix (Fin 2) (Fin 2) ℝ) identityInitialState
      (fun _ : Fin 2 => (0 : Fin 2)) := by
  have hlt := coreCEObjective_identityCEStep_lt
  unfold batchCEObservation Hagi.Probability.FiniteFamilyConfidence.empiricalMean
  simp only [Fin.sum_univ_two]
  norm_num [coreCEObjective] at hlt ⊢
  linarith

end Hagi.Contracts.CEStep
