import Mathlib.Tactic
import Hagi.State.CanonicalTrainState
import Hagi.Cert.EvalBinding

/-!
# EvalBindingCert — демонстрационная теорема на каноническом носителе 

Демонстрация: полный сертификат на `CanonicalTrainState`, несущий
`Hagi.Cert.EvalBinding`, где `L_before`/`L_after` сертификата — это
ТЕ ЖЕ САМЫЕ значения, о которых говорит теорема спуска:

* `FullEvalCert` — `FullStepCert` ПЛЮС `EvalBinding` при
  `evalFn := fun st _ _ => fullObjective st` на записанных
  состояниях до/после (θ несёт сам канонический носитель);
* `fullEvalCert_descent` — спуск, переформулированный на числах
  сертификата: `L_after ≤ L_before − drop`. Значения целевой функции
  из теоремы спуска и отчётные потери сертификата совпадают
  ПО ДОКАЗАТЕЛЬСТВУ (`hbefore`/`hafter` из привязки, равные по
  определению `fullObjective s`/`fullObjective s'`), а не по договорённости;
* `fullEvalCert_machine_drop` — машинное падение отличается от
  границы `L_before − L_after` не более чем на `2·eps_eval` (посылка
  округления `MachineEvalBridge`, конкретизируемая потребителями
  леммами округления из Runtime).

Честная фиксация: `evalFn` абстрагирует реальную оценку; здесь она
КОНКРЕТИЗИРОВАНА как `fullObjective` (веса + буферы оптимизатора) —
целевая функция, которую сертификаты канонического носителя уже несут.
-/


namespace Hagi.State

variable {n a e q r c k : ℕ}
variable {Arch Batch : Type*}

/-- Функция оценки канонического носителя: параметры ЕСТЬ
каноническое состояние, оцениваемое ПОЛНОЙ целевой функцией (веса плюс
буферы оптимизатора — дрейф буферов не может спрятаться за спуском весов
).  Архитектура и батч — абстрактные параметры. -/
noncomputable def canonicalEval (st : CanonicalTrainState n a e q r c k)
    (_a : Arch) (_b : Batch) : ℝ := fullObjective st

/-- Полный сертификат на каноническом носителе С привязкой оценки:
сертификат шага плюс привязка отчётных чисел к оценке записанных
состояний. -/
structure FullEvalCert (s s' : CanonicalTrainState n a e q r c k) where
  /-- Сертифицированный шаг прогресса (полная целевая функция, законы
  бухгалтерии бюджета/риска). -/
  cert : FullStepCert s s'
  /-- Привязка оценки на тех же состояниях. -/
  binding : Hagi.Cert.EvalBinding
    (CanonicalTrainState n a e q r c k) Arch Batch canonicalEval
  /-- Параметры «до» из привязки ЕСТЬ предсостояние сертификата. -/
  thetaBefore_eq : binding.thetaBefore = s
  /-- Параметры «после» из привязки ЕСТЬ постсостояние сертификата. -/
  thetaAfter_eq : binding.thetaAfter = s'

/-- Отчётная потеря «после» ЕСТЬ полная целевая функция постсостояния
(раскрывает привязку через отождествление состояний). -/
theorem FullEvalCert.lafter_eq
    (fc : FullEvalCert (Arch := Arch) (Batch := Batch) s s') :
    fc.binding.Lafter = fullObjective s' := by
  have h := fc.binding.hafter
  rw [fc.thetaAfter_eq] at h
  exact h

/-- Отчётная потеря «до» ЕСТЬ полная целевая функция предсостояния. -/
theorem FullEvalCert.lbefore_eq
    (fc : FullEvalCert (Arch := Arch) (Batch := Batch) s s') :
    fc.binding.Lbefore = fullObjective s := by
  have h := fc.binding.hbefore
  rw [fc.thetaBefore_eq] at h
  exact h

/-- ДЕМОНСТРАЦИОННАЯ ТЕОРЕМА (отсоединение закрыто): закон спуска,
сертификат, сформулированный ЦЕЛИКОМ на числах сертификата границы —
`L_after ≤ L_before − drop`. Значения, о которых говорит теорема спуска,
и числа, которые отчётает сертификат, — ОДНИ И ТЕ ЖЕ, по доказательствам
привязки выше. -/
theorem fullEvalCert_descent (s s' : CanonicalTrainState n a e q r c k)
    (fc : FullEvalCert (Arch := Arch) (Batch := Batch) s s') :
    fc.binding.Lafter ≤ fc.binding.Lbefore - fc.cert.drop := by
  have hd := fc.cert.descent
  rw [← fc.lbefore_eq, ← fc.lafter_eq] at hd
  exact hd

/-- Честность машинного падения: при наличии моста округления над
канонической оценкой отчётное машиной падение отличается от
сертифицированной границы `L_before − L_after` не более чем на `2·eps_eval`
(никакого притворства `machine = real`). -/
theorem fullEvalCert_machine_drop (s s' : CanonicalTrainState n a e q r c k)
    (fc : FullEvalCert (Arch := Arch) (Batch := Batch) s s')
    (br : Hagi.Cert.MachineEvalBridge
      (CanonicalTrainState n a e q r c k) Arch Batch canonicalEval) :
    |(br.machineEval fc.binding.thetaBefore fc.binding.archBefore
        fc.binding.batch
      - br.machineEval fc.binding.thetaAfter fc.binding.archAfter
        fc.binding.batch)
      - (fc.binding.Lbefore - fc.binding.Lafter)| ≤ 2 * br.eps :=
  fc.binding.machine_drop_gap br

end Hagi.State
