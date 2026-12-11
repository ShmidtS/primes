import Hagi.Contracts.CEStepCertificate
import Hagi.Contracts.ObjectiveTrajectory
import Hagi.Model.GatedCEDescent
import Hagi.Model.CEHeldout
import Hagi.Unified.ParetoExecution

/-! # Гейтированное исполнение категориальной CE через канонический обучающий переход

Этот аддитивный адаптер исполняет существующий `TrainState.trainStep` с фактическим градиентом через
транспонирование гейтированного остатка и явным нелинейным безопасным шагом. Его цель —
категориальная перекрёстная энтропия с одной целью для текущих весов магистрали через
`gatedForward`. Теорема строгого спуска использует доказанную мажоранту безопасного шага, снижение
которой — лишь нижняя оценка фактического уменьшения цели.

Поданные извне стоимость, риск и необязательная запись остаются логическими входами перехода.
Хранимые `qual` и координаты адаптера сохраняются; категориальная CE — не хранимая телеметрия
качества. Модуль не утверждает ничего ни о батче, обобщении, физических ресурсах, ни о повторном
обучении/траектории.


-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.GatedCEStep

open Hagi.State Hagi.Model
open Hagi.Model.GatedCEGradient Hagi.Model.GatedCEDescent
open Hagi.Model.GatedCESafeStep
open Hagi.Contracts.CEStep
open Hagi.Unified.HonestTransition Hagi.Unified.CertifiedLoop

variable {V : Type} [Fintype V]
variable {n a r c k : ℕ}

/-- Фактическая гейтированная категориальная CE текущих весов магистрали состояния для одной
поданной цели. -/
noncomputable def gatedCEObjective (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) : ℝ :=
  Hagi.ceOneHot t (gatedForward X (coreParameters S))

/-- Обычный обучающий вход, вычисленный по текущим параметрам гейтированной CE. `opCost`, `opRisk` и
`write` подаются переходу извне. -/
noncomputable def gatedCETrainInput (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainingInput n c where
  grad := gatedResidualTranspose X (coreParameters S) t
  eta := gatedSafeStepSize X (coreParameters S) t
  opCost := opCost
  opRisk := opRisk
  write := write

/-- Исполнение немодифицированного канонического обучающего перехода. -/
noncomputable def gatedCETrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  trainStep S (gatedCETrainInput X t S opCost opRisk write)

/-- Каноническое вычитание транспонированного гейтированного остатка — в точности прибавление явного
безопасного шага в отрицательном гейтированном направлении. -/
theorem coreParameters_gatedCETrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    coreParameters (gatedCETrainStep X t S opCost opRisk write) =
      gatedNextParameters X (coreParameters S) t
        (gatedSafeStepSize X (coreParameters S) t) := by
  apply PiLp.ext
  intro i
  change S.model.weights i -
      gatedSafeStepSize X (coreParameters S) t *
        gatedResidualTranspose X (coreParameters S) t i =
    S.model.weights i + gatedSafeStepSize X (coreParameters S) t *
      (gatedDirection X (coreParameters S) t).ofLp i
  rw [gatedDirection_ofLp]
  ring

/-- Канонический шаг по параметрам сохраняет все координаты адаптера. -/
theorem adapters_gatedCETrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (gatedCETrainStep X t S opCost opRisk write).model.adapters =
      S.model.adapters :=
  rfl

/-- Хранимая внешняя телеметрия качества не меняется и не отождествляется с CE. -/
theorem qual_gatedCETrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (gatedCETrainStep X t S opCost opRisk write).qual = S.qual :=
  rfl

/-- По положительному согласованию безопасная скорость обучения канонического входа положительна. -/
theorem gatedCETrainInput_eta_pos (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hA : 0 < gatedAlignment X (coreParameters S) t) :
    0 < (gatedCETrainInput X t S opCost opRisk write).eta :=
  gatedSafeStepSize_pos_of_alignment_pos X (coreParameters S) t hA

/-- Строгий фактический спуск гейтированной CE с одной целью для исполняемого состояния. -/
theorem gatedCEObjective_gatedCETrainStep_lt [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hA : 0 < gatedAlignment X (coreParameters S) t) :
    gatedCEObjective X t (gatedCETrainStep X t S opCost opRisk write) <
      gatedCEObjective X t S := by
  rw [gatedCEObjective, gatedCEObjective, coreParameters_gatedCETrainStep]
  exact gated_ceOneHot_safeStep_lt X (coreParameters S) t hA

/-- Снижение по мажоранте модели оценивает снизу точное фактическое уменьшение CE; сертификат ниже
не отождествляет эти две, вообще говоря, разные величины. -/
theorem gatedSafeDrop_le_gatedCETrainStep_drop [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    gatedSafeDrop X (coreParameters S) t ≤
      gatedCEObjective X t S -
        gatedCEObjective X t (gatedCETrainStep X t S opCost opRisk write) := by
  have hbound := gated_ceOneHot_safeStep_le_drop X (coreParameters S) t
  rw [gatedCEObjective, gatedCEObjective, coreParameters_gatedCETrainStep]
  linarith

/-- Минимальный канонический сертификат, снижение которого — в точности старая фактическая
гейтированная CE минус новая. -/
noncomputable def gatedCETrainStepMinimalCert [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hA : 0 < gatedAlignment X (coreParameters S) t) :
    CertStep (gatedCEObjective X t) S
      (gatedCETrainStep X t S opCost opRisk write) where
  drop := gatedCEObjective X t S -
    gatedCEObjective X t (gatedCETrainStep X t S opCost opRisk write)
  drop_pos := sub_pos.mpr
    (gatedCEObjective_gatedCETrainStep_lt X t S opCost opRisk write hA)
  descent := by
    have hlt := gatedCEObjective_gatedCETrainStep_lt X t S opCost opRisk write hA
    linarith
  budgetSpend := 0
  riskSpend := 0
  delta := 0

/-- Полный существующий канонический сертификат фактической гейтированной CE с одной целью. Его
нижняя оценка качества касается только сохраняемой телеметрии. Моменты оптимизатора, счётчики
ресурсов и необязательные записи в память всё ещё могут меняться согласно `trainStep`; поданные
значения книги учёта — не физические измерения. -/
noncomputable def gatedCETrainStepCert [Nonempty V]
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (floor : QualityVector) (riskLim : ℝ)
    (hA : 0 < gatedAlignment X (coreParameters S) t)
    (hrisk : 0 ≤ opRisk) (hcost : 0 ≤ opCost)
    (hriskLim : opRisk ≤ riskLim) (hfloor : FloorHeld S floor)
    (hbudget : opCost ≤ S.res.budget) :
    StepCert (gatedCEObjective X t) trainMeasured floor riskLim S
      (gatedCETrainStep X t S opCost opRisk write) S.res.budget
      (gatedCETrainStep X t S opCost opRisk write).res.budget where
  riskSpend := opRisk
  budgetSpend := opCost
  trans :=
    { objectiveDrop :=
        (gatedCETrainStepMinimalCert X t S opCost opRisk write hA).drop
      objectiveDrop_pos :=
        (gatedCETrainStepMinimalCert X t S opCost opRisk write hA).drop_pos
      actualDescent :=
        (gatedCETrainStepMinimalCert X t S opCost opRisk write hA).descent
      riskBound := hriskLim
      budgetBound := by
        rw [gatedCETrainStep, trainStep_budget, gatedCETrainInput]
        exact sub_nonneg.mpr hbudget }
  hriskSpend_nn := hrisk
  hbudgetSpend_nn := hcost
  hdec := le_of_eq
    (trainStep_budget S (gatedCETrainInput X t S opCost opRisk write))
  quality := by
    intro i
    change floor i ≤ (gatedCETrainStep X t S opCost opRisk write).qual i
    rw [qual_gatedCETrainStep]
    exact hfloor i

/-- Согласование по тождественным признакам при нулевых начальных весах, вычисленное по фактическим
параметрам состояния. -/
theorem identity_gatedAlignment :
    gatedAlignment (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 = 1 / 2 := by
  change gatedAlignment (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 / 2
  exact identityTwoClass_gatedAlignment_test

/-- Положительное согласование тождественных признаков даёт гипотезу строгого спуска. -/
theorem identity_gatedAlignment_pos :
    0 < gatedAlignment (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 := by
  rw [identity_gatedAlignment]
  norm_num

/-- Кривизна безопасного шага для тождественных признаков равна `1`. -/
theorem identity_gatedCurvature :
    gatedCurvature (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 = 1 := by
  change gatedCurvature (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1
  exact identityTwoClass_gatedCurvature_test

/-- Фактический канонический вход использует безопасный шаг `1/4`. -/
theorem identity_gatedSafeStepSize :
    gatedSafeStepSize (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 = 1 / 4 := by
  change gatedSafeStepSize (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 / 4
  exact identityTwoClass_gatedSafeStepSize_test

/-- Снижение по мажоранте модели равно `1/16`; это не утверждение, что точное фактическое уменьшение
CE равно этой нижней оценке. -/
theorem identity_gatedSafeDrop :
    gatedSafeDrop (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (coreParameters identityInitialState) 0 = 1 / 16 := by
  change gatedSafeDrop (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 / 16
  exact identityTwoClass_gatedSafeDrop_test

/-- Конкретное невырожденное исполнение через `trainStep` с поданной логической стоимостью `1/2`,
риском `1/4` и без записи в память. -/
noncomputable def identityGatedCEStep : TrainState 2 0 0 0 0 :=
  gatedCETrainStep (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityInitialState
    (1 / 2) (1 / 4) none

/-- Фактический канонический переход даёт веса `(1/8,-1/8)`. -/
theorem coreParameters_identityGatedCEStep :
    coreParameters identityGatedCEStep =
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 8 else -1 / 8) := by
  rw [identityGatedCEStep, coreParameters_gatedCETrainStep]
  have hzero : coreParameters identityInitialState = 0 := rfl
  rw [hzero, identityTwoClass_gatedSafeStepSize_test]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [gatedNextParameters, gatedDirection, gatedResidualTranspose,
      gatedForward, Hagi.Prelude.softDef, Fin.sum_univ_two]

/-- Строгий фактический спуск CE с одной целью для конкретного исполняемого состояния. -/
theorem gatedCEObjective_identityGatedCEStep_lt :
    gatedCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityGatedCEStep <
      gatedCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityInitialState :=
  gatedCEObjective_gatedCETrainStep_lt _ _ _ _ _ _ identity_gatedAlignment_pos

/-- Полный конкретный канонический сертификат. Ненулевые стоимость/риск и бюджет — конечные
гипотетические входы, а не измерения физических ресурсов. -/
noncomputable def identityGatedStepCert :
    StepCert (gatedCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
      trainMeasured (fun _ => 0) (1 / 2) identityInitialState identityGatedCEStep
      identityInitialState.res.budget identityGatedCEStep.res.budget :=
  gatedCETrainStepCert (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityInitialState
    (1 / 2) (1 / 4) none (fun _ => 0) (1 / 2) identity_gatedAlignment_pos
    (by norm_num) (by norm_num) (by norm_num)
    (by intro i; change (0 : ℝ) ≤ 0; exact le_rfl)
    (by change (1 / 2 : ℝ) ≤ 2; norm_num)

end Hagi.Contracts.GatedCEStep

/-! # Бюджетно-гейтированное управление канонической гейтированной CE двумя действиями

Новый переход исполняет существующий канонический `gatedCETrainStep` только при
`0 ≤ opCost ∧ opCost ≤ S.res.budget`; иначе он тождественен на полном `TrainState`. Старый переход
не меняется. Фактическая гейтированная CE с одной целью не может возрасти ни в одной ветви — с
использованием существующего сертификата безопасного шага и без посылки положительного согласования.
Неотрицательный объявленный бюджет остаётся неотрицательным, хранимая телеметрия качества
сохраняется.

Контроллер на `Fin 2` имеет тождественное действие «остаться» и действие обновления, гейтируемое
бюджетом. Его значение — отрицательная фактическая гейтированная CE. `memory = a.val` и
`operations = 2 * a.val` — логические модельные единицы индекса действия, а не счётчики ресурсов в
`TrainState` и не физические измерения. Безопасность — фактическая нерегрессия CE для каждого
полного обучающего состояния.

Оценка значения — истинное значение с постоянным пессимистическим смещением `-1 / 2`. Её поточечная
абсолютная ошибка равна в точности `1 / 2`, поэтому она удовлетворяет интерфейсу ошибки допустимого
преемника из `Hagi.Unified.GuardedRobustSelection.guardedRobustNext`. Это точная детерминированная
арифметика, а не гарантия IID, вероятностная или калибровочная. Никаких утверждений о траектории,
физических ресурсах или обобщении здесь не делается.


-/

namespace Hagi.Contracts.BudgetedGatedCE

open Hagi.State Hagi.Model
open Hagi.Model.GatedCESafeStep
open Hagi.Contracts.GatedCEStep Hagi.Contracts.CEStep
open Hagi.Unified.ParetoExecution

variable {V : Type} [Fintype V]
variable {n a r c k : ℕ}

/-- Исполнять существующий канонический шаг гейтированной CE в точности тогда, когда его поданная
неотрицательная логическая стоимость укладывается в текущий объявленный бюджет; иначе остаться. -/
noncomputable def budgetedGatedCETrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  if 0 ≤ opCost ∧ opCost ≤ S.res.budget then
    gatedCETrainStep X t S opCost opRisk write
  else
    S

/-- В активной бюджетной ветви новый шаг — в точности старый канонический переход, включая все его
обновления оптимизатора, памяти, ресурсов и риска. -/
theorem budgetedGatedCETrainStep_of_active (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (h : 0 ≤ opCost ∧ opCost ≤ S.res.budget) :
    budgetedGatedCETrainStep X t S opCost opRisk write =
      gatedCETrainStep X t S opCost opRisk write := by
  exact ite_eq_left h

/-- Отрицательная или превышающая бюджет стоимость делает переход под контролем тождественным на
всём состоянии. -/
theorem budgetedGatedCETrainStep_of_inactive (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (h : ¬ (0 ≤ opCost ∧ opCost ≤ S.res.budget)) :
    budgetedGatedCETrainStep X t S opCost opRisk write = S := by
  exact ite_eq_right h

/-- Фактическая гейтированная CE с одной целью никогда не возрастает при любых поданных стоимости,
риске и необязательной записи. Гипотеза положительного согласования не нужна. -/
theorem gatedCEObjective_budgetedGatedCETrainStep_le
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    gatedCEObjective X t (budgetedGatedCETrainStep X t S opCost opRisk write) ≤
      gatedCEObjective X t S := by
  letI : Nonempty V := ⟨t⟩
  by_cases h : 0 ≤ opCost ∧ opCost ≤ S.res.budget
  · rw [budgetedGatedCETrainStep_of_active X t S opCost opRisk write h]
    have hdrop := gatedSafeDrop_le_gatedCETrainStep_drop
      X t S opCost opRisk write
    have hnonneg := gatedSafeDrop_nonneg X (coreParameters S) t
    linarith
  · rw [budgetedGatedCETrainStep_of_inactive X t S opCost opRisk write h]

/-- Переход под контролем сохраняет неотрицательный объявленный бюджет. -/
theorem budgetedGatedCETrainStep_budget_nonneg
    (X : Matrix V (Fin n) ℝ) (t : V) (S : TrainState n a r c k)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hbudget : 0 ≤ S.res.budget) :
    0 ≤ (budgetedGatedCETrainStep X t S opCost opRisk write).res.budget := by
  by_cases h : 0 ≤ opCost ∧ opCost ≤ S.res.budget
  · rw [budgetedGatedCETrainStep_of_active X t S opCost opRisk write h,
      gatedCETrainStep, trainStep_budget, gatedCETrainInput]
    exact sub_nonneg.mpr h.2
  · rw [budgetedGatedCETrainStep_of_inactive X t S opCost opRisk write h]
    exact hbudget

/-- Переход под контролем сохраняет хранимую телеметрию качества; это не отождествление этой
телеметрии с фактической целью CE. -/
theorem qual_budgetedGatedCETrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (budgetedGatedCETrainStep X t S opCost opRisk write).qual = S.qual := by
  by_cases h : 0 ≤ opCost ∧ opCost ≤ S.res.budget
  · rw [budgetedGatedCETrainStep_of_active X t S opCost opRisk write h]
    exact qual_gatedCETrainStep X t S opCost opRisk write
  · rw [budgetedGatedCETrainStep_of_inactive X t S opCost opRisk write h]

/-- При неотрицательной поданной стоимости объявленная книга учёта FLOP не убывает. Это касается
только `res.flops`, а не работы физического оборудования. -/
theorem flops_le_budgetedGatedCETrainStep (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (hcost : 0 ≤ opCost) :
    S.res.flops ≤
      (budgetedGatedCETrainStep X t S opCost opRisk write).res.flops := by
  by_cases h : 0 ≤ opCost ∧ opCost ≤ S.res.budget
  · rw [budgetedGatedCETrainStep_of_active X t S opCost opRisk write h,
      gatedCETrainStep, trainStep_flops, gatedCETrainInput]
    exact le_add_of_nonneg_right hcost
  · rw [budgetedGatedCETrainStep_of_inactive X t S opCost opRisk write h]

/-- Два преемника контроллера: действие ноль остаётся, действие один исполняет новый канонический
переход, гейтируемый бюджетом. -/
noncomputable def gatedCEStepFun (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (action : Fin 2) (S : TrainState n a r c k) : TrainState n a r c k :=
  if action = 1 then budgetedGatedCETrainStep X t S opCost opRisk write else S

/-- Канонический контроллер гейтированной CE на полном состоянии с двумя действиями. -/
noncomputable def gatedCEProblem (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    ControllerProblem (Fin 2) (TrainState n a r c k) where
  value := fun S => -gatedCEObjective X t S
  step := gatedCEStepFun X t opCost opRisk write
  memory := fun action => action.val
  operations := fun action => 2 * action.val
  safe := fun action => ∀ S : TrainState n a r c k,
    gatedCEObjective X t (gatedCEStepFun X t opCost opRisk write action S) ≤
      gatedCEObjective X t S

/-- Два конечных действия решаются по своей доказанной нерегрессии CE. -/
noncomputable instance gatedCEProblemSafeDecidable
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    DecidablePred (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write).safe :=
  fun action =>
    if h : action = 0 then
      isTrue (by
        subst action
        intro S
        simp [gatedCEStepFun])
    else
      isTrue (by
        have ha_one : action = 1 := by
          have hval : action.val = 0 ∨ action.val = 1 := by omega
          rcases hval with hzero | hone
          · exact False.elim (h (Fin.ext hzero))
          · exact Fin.ext hone
        subst action
        intro S
        simpa [gatedCEStepFun] using
          (gatedCEObjective_budgetedGatedCETrainStep_le
            X t S opCost opRisk write))

@[simp] theorem gatedCEProblem_step_zero (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (gatedCEProblem X t opCost opRisk write).step 0 S = S := by
  simp [gatedCEProblem, gatedCEStepFun]

@[simp] theorem gatedCEProblem_step_one (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (gatedCEProblem X t opCost opRisk write).step 1 S =
      budgetedGatedCETrainStep X t S opCost opRisk write := by
  simp [gatedCEProblem, gatedCEStepFun]

/-- Тождественное действие «остаться» допустимо при любой паре логических лимитов. -/
theorem gatedCE_stay_feasible (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) M C := by
  apply mem_feasible.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro S
    rw [show gatedCEStepFun X t opCost opRisk write 0 S = S by
      simp [gatedCEStepFun]]
  · simp [gatedCEProblem]
  · simp [gatedCEProblem]

/-- Действие один допустимо в точности когда его объявленные стоимости в модельных единицах памяти и
операций укладываются: `1 ≤ M` и `2 ≤ C`. -/
theorem gatedCE_one_feasible_iff (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ)) (M C : ℕ) :
    (1 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) M C ↔
      1 ≤ M ∧ 2 ≤ C := by
  constructor
  · intro h
    have hresources := (mem_feasible.mp h).2
    simp only [gatedCEProblem] at hresources
    omega
  · rintro ⟨hM, hC⟩
    apply mem_feasible.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro S
      rw [show gatedCEStepFun X t opCost opRisk write 1 S =
        budgetedGatedCETrainStep X t S opCost opRisk write by
          simp [gatedCEStepFun]]
      exact gatedCEObjective_budgetedGatedCETrainStep_le
        X t S opCost opRisk write
    · simpa [gatedCEProblem] using hM
    · simpa [gatedCEProblem] using hC

/-- Детерминированная пессимистическая оценка значения: истинное значение контроллера минус
постоянное смещение `1 / 2`. -/
noncomputable def gatedCEValueEstimate (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) : ℝ :=
  (gatedCEProblem X t opCost opRisk write).value S - 1 / 2

/-- Абсолютная поточечная ошибка оценки значения равна в точности `1 / 2`. -/
theorem gatedCEValueEstimate_error (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    |(gatedCEProblem X t opCost opRisk write).value S -
      gatedCEValueEstimate X t opCost opRisk write S| = 1 / 2 := by
  unfold gatedCEValueEstimate
  norm_num

/-- Точная оценка ошибки допустимого преемника в интерфейсе, используемом
`Hagi.Unified.GuardedRobustSelection.guardedRobustNext`; допустимость явна, вероятности нет.
 -/
theorem gatedCEValueEstimate_error_le (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) (M C : ℕ) (action : Fin 2)
    (_ha : action ∈ feasible (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) M C) :
    |(gatedCEProblem X t opCost opRisk write).value
        ((gatedCEProblem X t opCost opRisk write).step action S) -
      gatedCEValueEstimate X t opCost opRisk write
        ((gatedCEProblem X t opCost opRisk write).step action S)| ≤ 1 / 2 :=
  le_of_eq (gatedCEValueEstimate_error X t opCost opRisk write _)

open Hagi.Unified.FixedBiasBinaryProgress
open Hagi.Unified.GuardedRobustTrajectory
open Hagi.Unified.GuardedRobustSelection
open Filter Topology

/-- Фактическая гейтированная CE с одной целью неотрицательна на каждом обычном состоянии. -/
theorem gatedCEObjective_nonneg (X : Matrix V (Fin n) ℝ) (t : V)
    (S : TrainState n a r c k) : 0 ≤ gatedCEObjective X t S := by
  let _ : Nonempty V := ⟨t⟩
  exact Hagi.Model.CEHeldout.ceOneHot_nonneg t _

/-- Неотрицательная CE даёт внутреннюю верхнюю оценку нуль для значения контроллера. -/
theorem gatedCEProblem_value_le_zero (X : Matrix V (Fin n) ℝ) (t : V)
    (opCost opRisk : ℝ) (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (S : TrainState n a r c k) :
    (gatedCEProblem X t opCost opRisk write).value S ≤ 0 := by
  exact neg_nonpos.mpr (gatedCEObjective_nonneg X t S)

/-- В отличие от хранимой телеметрии качества, фактическая гейтированная CE с одной целью монотонно
невозрастает вдоль пути под контролем. -/
theorem gatedCEPath_antitone
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    Antitone (fun i => gatedCEObjective X t
      (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 i)) := by
  apply antitone_nat_of_succ_le
  intro i
  have hstep := scaledBiasBinaryPath_quality_step
    (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) i
  simpa only [gatedCEProblem, neg_neg] using neg_le_neg hstep

/-- Фактическая гейтированная CE сходится к своему условному инфимуму; этот инфимум не обязан быть
нулём, и никакое отождествление полного состояния/параметров здесь не утверждается. -/
theorem gatedCEPath_tendsto_ciInf
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    Tendsto (fun i => gatedCEObjective X t
      (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 i)) atTop
      (𝓝 (⨅ i, gatedCEObjective X t
        (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
          X t opCost opRisk write) δ M C h0 S0 i))) :=
  Hagi.Contracts.ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg _
    (gatedCEPath_antitone X t opCost opRisk write δ hδ M C h0 S0)
    (fun _ => gatedCEObjective_nonneg X t _)

/-- Конечный счёт положительных приростов на гейтированном контроллере не требует отдельно поданной
верхней оценки качества: его разрыв значения — в точности начальная CE. -/
theorem gatedCEProgressCount_le_div
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryProgressCount
      (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 T : ℝ) ≤
      gatedCEObjective X t S0 / δ := by
  have hcount := scaledBiasBinaryProgressCount_le_div
    (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) 0
    (fun _ => gatedCEProblem_value_le_zero X t opCost opRisk write _) T
  rw [scaledBiasBinaryPath_zero] at hcount
  simpa only [gatedCEProblem, zero_sub, neg_neg] using hcount

/-- Траектория гейтированного контроллера с положительным порогом в конце концов имеет стационарных
преемников полного состояния; это не утверждение глобальной оптимальности или нулевой CE. -/
theorem gatedCEPath_eventually_succ_eq
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 (i + 1) =
      scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 i :=
  scaledBiasBinaryPath_eventually_succ_eq
    (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) 0
    (fun _ => gatedCEProblem_value_le_zero X t opCost opRisk write _)

/-- Гейтированный путь в конце концов равен одному из своих конечных состояний пути. -/
theorem gatedCEPath_eventually_eq
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, ∀ i ≥ N,
      scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 i =
      scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 N :=
  scaledBiasBinaryPath_eventually_eq
    (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) 0
    (fun _ => gatedCEProblem_value_le_zero X t opCost opRisk write _)

/-- При любой поданной топологии полного состояния гейтированная траектория сходится к конечному
состоянию пути. Это не отождествляет данное состояние с минимизатором. -/
theorem gatedCEPath_tendsto_eventual_state
    [TopologicalSpace (TrainState n a r c k)]
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) :
    ∃ N, Filter.Tendsto
      (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0) Filter.atTop
      (𝓝 (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a)
        (r := r) (k := k) X t opCost opRisk write) δ M C h0 S0 N)) :=
  scaledBiasBinaryPath_tendsto_eventual_value
    (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
      X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) 0
    (fun _ => gatedCEProblem_value_le_zero X t opCost opRisk write _)

/-- Неотрицательный начальный объявленный бюджет остаётся неотрицательным на каждом состоянии
гейтированного пути, включая неактивные шаги и тождественные переходы. -/
theorem gatedCEPath_budget_nonneg
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (hbudget : 0 ≤ S0.res.budget) (T : ℕ) :
    0 ≤ (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r)
      (k := k) X t opCost opRisk write) δ M C h0 S0 T).res.budget := by
  induction T with
  | zero => exact hbudget
  | succ T ih =>
      rw [scaledBiasBinaryPath_succ]
      obtain ⟨action, ha, hstep⟩ := guardedRobustNext_exists
        (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
          X t opCost opRisk write)
        (scaledBiasBinaryValueEstimate
          (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
            X t opCost opRisk write) δ) (δ / 2)
        (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r)
          (k := k) X t opCost opRisk write) δ M C h0 S0 T) M C (0 : Fin 2) h0
      rw [hstep]
      have hcases : action.val = 0 ∨ action.val = 1 := by omega
      rcases hcases with hzero | hone
      · have ha0 : action = 0 := Fin.ext hzero
        subst action
        rw [gatedCEProblem_step_zero]
        exact ih
      · have ha1 : action = 1 := Fin.ext hone
        subst action
        rw [gatedCEProblem_step_one]
        exact budgetedGatedCETrainStep_budget_nonneg X t _ opCost opRisk write ih

/-- При положительном фактическом приросте гейтированного значения канонический переход с бюджетом
действительно исполняется; следовательно, этот шаг вносит `opCost`, а каждый другой шаг — нуль в
объявленный счётчик `res.flops`. -/
theorem gatedCEPath_flops_succ
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (i : ℕ) :
    (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 (i + 1)).res.flops =
      (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 i).res.flops +
      if 0 < scaledBiasBinaryGain (gatedCEProblem (n := n) (a := a) (r := r)
        (k := k) X t opCost opRisk write) δ M C h0 S0 i then opCost else 0 := by
  classical
  by_cases hpos : 0 < scaledBiasBinaryGain
      (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 i
  · have hsucc := scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
      (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ hδ M C h0 S0
      (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) i hpos
    rw [gatedCEProblem_step_one] at hsucc
    have hactive : 0 ≤ opCost ∧ opCost ≤
        (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r)
          (k := k) X t opCost opRisk write) δ M C h0 S0 i).res.budget := by
      by_contra hinactive
      have hzero : scaledBiasBinaryGain
          (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
            X t opCost opRisk write) δ M C h0 S0 i = 0 := by
        rw [scaledBiasBinaryGain_eq_sub, hsucc,
          budgetedGatedCETrainStep_of_inactive X t _ opCost opRisk write hinactive,
          sub_self]
      linarith
    rw [hsucc, budgetedGatedCETrainStep_of_active X t _ opCost opRisk write hactive,
      gatedCETrainStep, trainStep_flops, gatedCETrainInput, ite_eq_left hpos]
  · have hnoup : ¬ estimatedUpgrade
        (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
          X t opCost opRisk write)
        (scaledBiasBinaryValueEstimate
          (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
            X t opCost opRisk write) δ) (δ / 2)
        (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r)
          (k := k) X t opCost opRisk write) δ M C h0 S0 i)
        M C (0 : Fin 2) := by
      intro hup
      exact hpos (scaledBiasBinaryGain_pos_of_upgrade
        (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
          X t opCost opRisk write) δ hδ M C h0 S0
        (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) i hup)
    rw [scaledBiasBinaryPath_succ,
      guardedRobustNext_of_no_upgrade
        (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
          X t opCost opRisk write)
        (scaledBiasBinaryValueEstimate
          (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
            X t opCost opRisk write) δ) (δ / 2) _ M C (0 : Fin 2) h0 hnoup]
    rw [gatedCEProblem_step_zero, ite_eq_right hpos, add_zero]

/-- Точная конечная телескопия для объявленного счётчика гейтированных FLOP. -/
theorem gatedCEPath_flops_eq
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) :
    (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 T).res.flops =
      S0.res.flops + opCost * (scaledBiasBinaryProgressCount
        (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
          X t opCost opRisk write) δ M C h0 S0 T : ℝ) := by
  apply scaledBiasBinaryTrainPath_flops_eq
    (gatedCEProblem X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) opCost ?_ T
  intro i hpos
  have h := gatedCEPath_flops_succ X t opCost opRisk write δ hδ M C h0 S0 i
  rw [scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
    (gatedCEProblem X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) i hpos,
    ite_eq_left hpos] at h
  exact h

/-- При неотрицательной поданной стоимости конечное приращение объявленной книги учёта не более
`(opCost / δ) * initialCE`. Вычисления оценки это по-прежнему не считает. -/
theorem gatedCEPath_flops_le
    (X : Matrix V (Fin n) ℝ) (t : V) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (gatedCEProblem (n := n) (a := a)
      (r := r) (k := k) X t opCost opRisk write) M C)
    (S0 : TrainState n a r c k) (T : ℕ) (hcost : 0 ≤ opCost) :
    (scaledBiasBinaryPath (gatedCEProblem (n := n) (a := a) (r := r) (k := k)
        X t opCost opRisk write) δ M C h0 S0 T).res.flops ≤
      S0.res.flops + (opCost / δ) * gatedCEObjective X t S0 := by
  have h_value : (gatedCEProblem X t opCost opRisk write).value S0 =
      -gatedCEObjective X t S0 := rfl
  have hbound := scaledBiasBinaryTrainPath_flops_le_of_value_nonpos
    (gatedCEProblem X t opCost opRisk write) δ hδ M C h0 S0
    (fun S => gatedCEProblem_step_zero X t opCost opRisk write S)
    opCost hcost (fun S => gatedCEProblem_value_le_zero X t opCost opRisk write S)
    (by
      intro i hpos
      have h := gatedCEPath_flops_succ X t opCost opRisk write δ hδ M C h0 S0 i
      rw [scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
        (gatedCEProblem X t opCost opRisk write) δ hδ M C h0 S0
        (fun S => gatedCEProblem_step_zero X t opCost opRisk write S) i hpos,
        ite_eq_left hpos] at h
      exact h) T
  rw [h_value, neg_neg] at hbound
  exact hbound

/-- Конкретный первый путь с порогом `1/16`, точной смещённой оценкой и единичными лимитами один и
два. Его единственные параметры управления остаются каноническим входом. -/
noncomputable def identityScaledGatedCEPath : ℕ → TrainState 2 0 0 0 0 :=
  scaledBiasBinaryPath
    (gatedCEProblem (n := 2) (a := 0) (r := 0) (c := 0) (k := 0)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 / 2) (1 / 4) none)
    (1 / 16) 1 2
    (gatedCE_stay_feasible (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (1 / 2) (1 / 4) none 1 2) identityInitialState

/-- Первое по-настоящему выбранное повышение порога исполняет настоящий канонический
`identityGatedCEStep`, а не тождественный переход и не замену полей ресурсов. -/
theorem identityScaledGatedCEPath_one :
    identityScaledGatedCEPath 1 = identityGatedCEStep := by
  let p : ControllerProblem (Fin 2) (TrainState 2 0 0 0 0) :=
    gatedCEProblem (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 / 2) (1 / 4) none
  let h0 : (0 : Fin 2) ∈ feasible p 1 2 := by
    dsimp only [p]
    exact gatedCE_stay_feasible (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (1 / 2) (1 / 4) none 1 2
  have h1 : (1 : Fin 2) ∈ feasible p 1 2 := by
    dsimp only [p]
    exact (gatedCE_one_feasible_iff _ _ _ _ _ _ _).mpr (by norm_num)
  have hactive : 0 ≤ (1 / 2 : ℝ) ∧
      (1 / 2) ≤ identityInitialState.res.budget := by
    constructor
    · norm_num
    · change (1 / 2 : ℝ) ≤ 2
      norm_num
  have hstep : p.step (1 : Fin 2) identityInitialState = identityGatedCEStep := by
    change budgetedGatedCETrainStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
      0 identityInitialState (1 / 2) (1 / 4) none = identityGatedCEStep
    rw [budgetedGatedCETrainStep_of_active _ _ _ _ _ _ hactive]
    rfl
  have hstay : ∀ S : TrainState 2 0 0 0 0, p.step (0 : Fin 2) S = S := by
    intro S
    dsimp only [p]
    exact gatedCEProblem_step_zero _ _ _ _ _ _
  have hdrop := gatedSafeDrop_le_gatedCETrainStep_drop
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityInitialState (1 / 2) (1 / 4) none
  rw [identity_gatedSafeDrop] at hdrop
  change (1 / 16 : ℝ) ≤ gatedCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ)
      0 identityInitialState -
    gatedCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 identityGatedCEStep at hdrop
  have hup : estimatedUpgrade p
      (scaledBiasBinaryValueEstimate p (1 / 16)) (1 / 16 / 2)
      (scaledBiasBinaryPath p (1 / 16) 1 2 h0 identityInitialState 0) 1 2 0 := by
    refine ⟨1, h1, ?_⟩
    change (-gatedCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (p.step 0 (scaledBiasBinaryPath p (1 / 16) 1 2 h0 identityInitialState 0)) -
        (1 / 16 : ℝ) / 2) + 2 * ((1 / 16 : ℝ) / 2) ≤
      -gatedCEObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (p.step 1 (scaledBiasBinaryPath p (1 / 16) 1 2 h0 identityInitialState 0)) -
        (1 / 16 : ℝ) / 2
    rw [scaledBiasBinaryPath_zero, hstay, hstep]
    linarith
  have hnext := scaledBiasBinaryPath_succ_eq_step_one_of_upgrade p
    (1 / 16) (by norm_num) 1 2 h0 identityInitialState hstay 0 hup
  rw [scaledBiasBinaryPath_zero] at hnext
  unfold identityScaledGatedCEPath
  exact hnext.trans hstep

end Hagi.Contracts.BudgetedGatedCE
