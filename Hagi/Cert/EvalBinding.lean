import Mathlib.Tactic
import Hagi.Cert.StepGen

/-!
# EvalBinding — сертификаты, привязанные к реальной оценке

Каждый сертификат должен быть привязан к реальной оценке `Eval(θ, A, B)` —
loss для параметров θ, архитектуры A, батча B — и канал риска
разбит на ТРИ различных по типам понятия вместо одного
смешанного в кучу риска типа `ℝ`.

* `RiskExposure` / `RiskRemaining` / `ConfidenceRadius` — три
  РАЗНЫЕ структуры (одно поле + доказательство).  Разные типы означают:
  случайное смешение (передача радиуса доверия там, где ожидается
  считывание оставшегося риска) — это ОШИБКА ТИПА, а не тихое
  приведение к `ℝ`.  Адаптер `CertStepGen.toRiskRemaining` отображает
  поле ядра `CertStepGen.riskRem` в типизированный мир.
* `EvalFn` / `MachineEvalBridge` / `EvalBinding` — привязка
  оценки: числа сертификата `L_before`/`L_after` несут ДОКАЗАТЕЛЬСТВА
  `hbefore : L_before = evalFn θ_t A_t B`,
  `hafter : L_after = evalFn θ_{t+1} A_{t+1} B`.  Значит, числа, которые
  сообщает сертификат, обязаны быть оценкой записанных
  параметров/архитектуры/батча, а не оторванными счётчиками.
* Разрыв между машинным и абстрактным — посылка: `MachineEvalBridge` — это
  `|machineEval − evalFn| ≤ ε_eval`, конкретизируемый потребителями из
  лемм округления исполнительного слоя (TernaryExact / BF16Delta); Runtime здесь
  не импортируется.

`evalFn (θ, A, B) → ℝ` остаётся абстрактным ПАРАМЕТРОМ — реальная оценка
сети вне области Lean.  Привязка гарантирует СОГЛАСОВАННОСТЬ
чисел, используемых в разных сертификатах.  Демо-теорема на
каноническом носителе — в `Hagi/State/EvalBindingCert.lean` (слой
State; Cert не может импортировать State).
-/

set_option relaxedAutoImplicit false

namespace Hagi.Cert

/-! ## Словарь перегрузок: `EvalBinding`
Канон-носитель связывания сертификата с реальной оценкой — этот
файл. Одноимённые записи в нём отличаются ролей (binding/unwrap);
определения `CertStepGen` искать в `Hagi.Cert.StepGen`.
-/

/-! ## Три различных по типам понятия риска -/

/-- Риск, которому ПОДВЕРЖЕНО состояние: уровень риска до шага, как
типизированное значение, привязанное к считыванию состояния. -/
structure RiskExposure (S : Type*) (risk : S → ℝ) (s : S) where
  /-- Значение подверженного риска. -/
  val : ℝ
  /-- Это в точности уровень риска состояния. -/
  hval : val = risk s

/-- Риск, ОСТАЮЩИЙСЯ в состоянии: считывание риска после шага, тип
ОТЛИЧАЕТСЯ от `RiskExposure`, чтобы их нельзя было тихо смешать. -/
structure RiskRemaining (S : Type*) (risk : S → ℝ) (s : S) where
  /-- Значение оставшегося риска. -/
  val : ℝ
  /-- Это в точности уровень риска состояния. -/
  hval : val = risk s

/-- Радиус доверия: НЕОТРИЦАТЕЛЬНАЯ статистическая неопределённость
оценки (например, запас LCB).  Отдельный тип: радиус — не уровень
риска, и хранить его в уровне риска нельзя. -/
structure ConfidenceRadius where
  /-- Значение радиуса. -/
  val : ℝ
  /-- Радиусы неотрицательны. -/
  nonneg : 0 ≤ val

/-- Считывание подверженного риска в состоянии (типизированный конструктор из
функции уровня). -/
def riskExposure (S : Type*) (risk : S → ℝ) (s : S) : RiskExposure S risk s where
  val := risk s
  hval := rfl

/-- Считывание оставшегося риска в состоянии (типизированный конструктор). -/
def riskRemaining (S : Type*) (risk : S → ℝ) (s : S) : RiskRemaining S risk s where
  val := risk s
  hval := rfl

/-- АДАПТЕР: поле `CertStepGen.riskRem` ядра типа ℝ явно отображается
в типизированный `RiskRemaining` состояния после шага. -/
def CertStepGen.toRiskRemaining {S TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGen M obl deltaLevel s s') :
    RiskRemaining S M.risk s' where
  val := h.riskRem
  hval := h.risk_next.symm

/-- Трата ядра, обёрнутая как подверженность риску ДО шага минус
типизированный остаток (согласованность типизированных считываний с законом
расщепления ядра). -/
theorem CertStepGen.riskExposure_split {S TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGen M obl deltaLevel s s')
    (e : RiskExposure S M.risk s) :
    e.val = h.riskSpend + (h.toRiskRemaining).val := by
  change e.val = h.riskSpend + h.riskRem
  rw [← h.risk_split, ← e.hval]

/-! ## Привязка оценки -/

variable {Θ A B : Type*}

/-- Абстрактная функция оценки `Eval(θ, A, B)` — параметры,
архитектура, батч → loss.  ПАРАМЕТР; реальная оценка сети
вне области Lean. -/
abbrev EvalFn (Θ A B : Type*) : Type _ := Θ → A → B → ℝ

/-- Мост округления между машинным и абстрактным (паттерн посылки): машинная
оценка всюду отличается от абстрактной не более чем на `eps`.  Потребители
конкретизируют `bound` из лемм округления исполнительного слоя (TernaryExact / BF16Delta);
никакого притворства `machine = real`. -/
structure MachineEvalBridge (Θ A B : Type*) (evalFn : EvalFn Θ A B) where
  /-- Машинная оценка (округляющий бэкенд). -/
  machineEval : Θ → A → B → ℝ
  /-- Оценка ошибки округления. -/
  eps : ℝ
  /-- Оценка неотрицательна. -/
  eps_nonneg : 0 ≤ eps
  /-- Доказанная оценка ошибки округления, равномерная по θ, A, B. -/
  bound : ∀ θ : Θ, ∀ a : A, ∀ b : B, |machineEval θ a b - evalFn θ a b| ≤ eps

/-- Привязка оценки: числа loss сертификата привязаны к реальной оценке
записанных параметров, архитектуры и батча:
`L_before`/`L_after` ДОКАЗАТЕЛЬНО равны оценке `θ_t`/`θ_{t+1}`
на ТОМ ЖЕ батче `B`, поэтому они не могут быть оторванными счётчиками. -/
structure EvalBinding (Θ A B : Type*) (evalFn : EvalFn Θ A B) where
  /-- Параметры до шага. -/
  thetaBefore : Θ
  /-- Параметры после шага. -/
  thetaAfter : Θ
  /-- Архитектура до шага. -/
  archBefore : A
  /-- Архитектура после шага. -/
  archAfter : A
  /-- Батч оценки (общий для до/после). -/
  batch : B
  /-- Сообщённый loss до шага. -/
  Lbefore : ℝ
  /-- Сообщённый loss после шага. -/
  Lafter : ℝ
  /-- ДОКАЗАТЕЛЬСТВО: сообщённый loss до шага — это оценка записанных
  параметров/архитектуры до шага на батче. -/
  hbefore : Lbefore = evalFn thetaBefore archBefore batch
  /-- ДОКАЗАТЕЛЬСТВО: сообщённый loss после шага — это оценка записанных
  параметров/архитектуры после шага на том же батче. -/
  hafter : Lafter = evalFn thetaAfter archAfter batch

/-- Сертифицированное падение привязки: `L_before − L_after` —
в точности разрыв оценки записанного перехода. -/
theorem EvalBinding.drop_eq {evalFn : EvalFn Θ A B}
    (evb : EvalBinding Θ A B evalFn) :
    evb.Lbefore - evb.Lafter
      = evalFn evb.thetaBefore evb.archBefore evb.batch
        - evalFn evb.thetaAfter evb.archAfter evb.batch := by
  rw [evb.hbefore, evb.hafter]

/-- Машинное считывание loss до шага лежит в пределах ДОКАЗАННОЙ
оценки округления `eps` от `L_before` сертификата (числовой мост:
числа сертификата ↔ машинные числа). -/
theorem EvalBinding.machine_before {evalFn : EvalFn Θ A B}
    (br : MachineEvalBridge Θ A B evalFn)
    (evb : EvalBinding Θ A B evalFn) :
    |br.machineEval evb.thetaBefore evb.archBefore evb.batch - evb.Lbefore|
      ≤ br.eps := by
  rw [evb.hbefore]
  exact br.bound _ _ _

/-- Машинное считывание loss после шага лежит в пределах `eps` от
`L_after` сертификата. -/
theorem EvalBinding.machine_after {evalFn : EvalFn Θ A B}
    (br : MachineEvalBridge Θ A B evalFn)
    (evb : EvalBinding Θ A B evalFn) :
    |br.machineEval evb.thetaAfter evb.archAfter evb.batch - evb.Lafter|
      ≤ br.eps := by
  rw [evb.hafter]
  exact br.bound _ _ _

/-- Сертифицированное падение на машинной стороне отличается от
абстрактного не более чем на `2·eps` (оба считывания несут оценку округления). -/
theorem EvalBinding.machine_drop_gap {evalFn : EvalFn Θ A B}
    (br : MachineEvalBridge Θ A B evalFn)
    (evb : EvalBinding Θ A B evalFn) :
    |(br.machineEval evb.thetaBefore evb.archBefore evb.batch
        - br.machineEval evb.thetaAfter evb.archAfter evb.batch)
      - (evb.Lbefore - evb.Lafter)| ≤ 2 * br.eps := by
  have h1 := evb.machine_before br
  have h2 := evb.machine_after br
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  apply abs_le.mpr
  constructor <;> linarith

end Hagi.Cert
