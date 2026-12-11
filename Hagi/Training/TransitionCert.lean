import Mathlib.Tactic
import Hagi.State.EvalBindingCert
import Hagi.Training.MacroStatCert

/-!
# FourCertTransition — композиция четырёх сертификатов на одном
версионированном переходе)

ЧЕТЫРЕ сертификата — микро-оптимизация
(`FullStepCert`), ресурсная книга, рост качества, макро-статистика
(`MacroStatCert`) — все ссылаются на ОДНО версионированное изменение
состояния `S_t → S_{t+1}` на каноническом носителе
`Hagi.State.CanonicalTrainState`. Согласованность версий — по построению:
запись несёт доказательства hversion `macro_before`/`macro_after`, что
состояния макро-сертификата ЕСТЬ состояния, по которым индексируются
сертификаты микро/ресурс/рост — смешения переходов нет.

* `ResourceCert` — тонкая ресурсная книга: точные законы книги
  бюджета/риска перехода (пошаговая форма счёта бюджета
  `data_compute_budget`; адаптер `fullStepCert_resource`
  извлекает её из любого сертификата);
* `GrowthCert` — недостающий четвёртый сертификат (форма посылок):
  каналы качества канонического состояния меняются ТОЧНО на записанные
  по-канальные дельты `growth` (сертификат уровня Transition — единственное
  место привязки изменения качества к переходу), и ни один канал не деградирует;
* `FourCertTransition` — запись версионированной композиции;
* `fourCert_commit_descent` — корректность композиции (положительная
  согласованность): решение COMMIT исполняет сертифицированное микро
  постсостояние `s'` И полная целевая функция убывает на микро-падение —
  решение макро и спуск микро доказуемо действуют на ОДНОМ переходе;
* `fourCert_hold_sound` — решение HOLD точно сохраняет предсостояние.

Честная оговорка (откат): решение ROLLBACK восстанавливает
`macro.sCheckpoint`, которое по построению ВНЕ сертифицированной пары
`s, s'` — НИКАКОЙ когерентности микро/рост для цели отката не
утверждается (`rollback_sound` применим без изменений).
 -/

set_option relaxedAutoImplicit false

namespace Hagi.Training

open Hagi.State Hagi.Training

variable {n a e q r c k : ℕ}

/-! ## ResourceCert — ресурсная книга одного перехода -/

/-- Ресурсный сертификат ОДНОГО перехода: точные законы книги бюджета и
книги риска (поля `FullStepCert`, в пошаговой форме счёта
 `data_compute_budget`). -/
structure ResourceCert (s s' : CanonicalTrainState n a e q r c k) where
  /-- Бюджет, потраченный переходом (канал вычислений). -/
  budgetSpend : ℝ
  /-- Точный закон книги бюджета. -/
  budget_next : s'.core.res.budget = s.core.res.budget - budgetSpend
  /-- Остаток бюджета неотрицателен. -/
  budget_nonneg : 0 ≤ s'.core.res.budget
  /-- Риск, потраченный переходом (независимый канал). -/
  riskSpend : ℝ
  /-- Остаток риска (свободный остаток, не прибит к 0). -/
  riskRem : ℝ
  /-- Закон книги риска следующего состояния. -/
  risk_next : s'.core.saf.risk = riskRem
  /-- Точное разбиение риска в книге. -/
  risk_split : s.core.saf.risk = riskSpend + riskRem
  /-- Остаток риска неотрицателен. -/
  risk_nonneg : 0 ≤ riskRem

/-- Адаптер: каждый `FullStepCert` уже несёт законы ресурсной книги —
извлечь ресурсную книгу ТОГО ЖЕ перехода. -/
def fullStepCert_resource (h : FullStepCert s s') : ResourceCert s s' where
  budgetSpend := h.budgetSpend
  budget_next := h.budget_next
  budget_nonneg := h.budget_nonneg
  riskSpend := h.riskSpend
  riskRem := h.riskRem
  risk_next := h.risk_next
  risk_split := h.risk_split
  risk_nonneg := h.risk_nonneg

/-! ## GrowthCert — сертификат роста качества (форма посылок) -/

/-- Сертификат роста ОДНОГО перехода (форма посылок): каналы качества канонического состояния
меняются ТОЧНО на записанные по-канальные дельты (`qual_tie`: переход не может задать качество
произвольно), и ни один защищённый канал не деградирует (`protected_ok` — блокировка
безопасности на `SafetyState.protectedChannels`). Утверждения о росте качества нет:
дельты — записанная телеметрия, их знаки дисконтирует потребитель вне
защищённых каналов. -/
structure GrowthCert (s s' : CanonicalTrainState n a e q r c k) where
  /-- По-канальные дельты качества (записанная телеметрия). -/
  growth : Fin 5 → ℝ
  /-- Привязка телеметрии: качество меняется ровно на записанные дельты. -/
  qual_tie : ∀ i, s'.core.qual i = s.core.qual i + growth i
  /-- Блокировка безопасности: ни один защищённый канал не деградирует. -/
  protected_ok : ∀ i ∈ s.core.saf.protectedChannels, 0 ≤ growth i

/-! ## Версионированная запись композиции -/

/-- Композиция четырёх сертификатов на ОДНОМ версионированном переходе
`S_t → S_{t+1}` (состояния `s`, `s'` канонического носителя): микро,
ресурс, рост, макро. Согласованность версий — по построению:
`macro_before`/`macro_after` — доказательства hversion, что записанные
состояния макро-сертификата ЕСТЬ `s` и `s'` — все четыре сертификата
связаны с одной и той же парой, смешение переходов в этом типе
невыразимо. -/
structure FourCertTransition (s s' : CanonicalTrainState n a e q r c k) where
  /-- Сертификат микро-оптимизации (полный шаг). -/
  micro : FullStepCert s s'
  /-- Ресурсная книга того же перехода. -/
  resource : ResourceCert s s'
  /-- Книга роста качества того же перехода. -/
  growth : GrowthCert s s'
  /-- Макро-статистический сертификат по полной целевой функции. -/
  macroStat : MacroStatCert (CanonicalTrainState n a e q r c k) fullObjective
  /-- hversion: предсостояние макро ЕСТЬ предсостояние микро/ресурс/рост
  `s`. -/
  macro_before : macroStat.sBefore = s
  /-- hversion: постсостояние макро ЕСТЬ постсостояние микро/ресурс/рост
  `s'`. -/
  macro_after : macroStat.sAfter = s'

/-- Лемма сборки (демо на каноническом носителе): имеющиеся части —
микро-сертификат, книга роста и макро-сертификат с записанными
состояниями `s`/`s'` — собираются в версионированную запись перехода, а
ресурсная книга извлекается из микро-сертификата через
`fullStepCert_resource`. -/
def fourCert_of_parts (micro : FullStepCert s s') (growth : GrowthCert s s')
    (mcert : MacroStatCert (CanonicalTrainState n a e q r c k) fullObjective)
    (hb : mcert.sBefore = s) (ha : mcert.sAfter = s') :
    FourCertTransition s s' where
  micro := micro
  resource := fullStepCert_resource micro
  growth := growth
  macroStat := mcert
  macro_before := hb
  macro_after := ha

/-! ## Корректность композиции (нет смешения переходов) -/

/-- КОРРЕКТНОСТЬ КОМПОЗИЦИИ, случай commit: если решение макро — `commit`,
исполненное состояние ЕСТЬ сертифицированное микро постсостояние `s'`
(через доказательство hversion `FourCertTransition.macro_after`), и
полная целевая функция убывает на микро-падение — решение на уровне
макро и спуск на уровне микро доказуемо действуют на ОДНОМ переходе, а
не на двух раздельно версионируемых копиях состояний. -/
theorem fourCert_commit_descent (s s' : CanonicalTrainState n a e q r c k)
    (tc : FourCertTransition s s')
    (h : tc.macroStat.decision = MacroDecision.commit) :
    applyDecision tc.macroStat = s'
      ∧ fullObjective s' ≤ fullObjective s - tc.micro.drop := by
  have hexe : applyDecision tc.macroStat
      = applyStep tc.macroStat.sBefore (Outcome.progress tc.macroStat.sAfter) := by
    simp only [applyDecision, h]
  rw [tc.macro_before, tc.macro_after] at hexe
  simp only [applyStep] at hexe
  exact ⟨hexe, tc.micro.descent⟩

/-- КОРРЕКТНОСТЬ КОМПОЗИЦИИ, случай hold: если решение макро — `hold`,
исполненное состояние ЕСТЬ предсостояние `s` (через `macro_before` и
инвариант полного отката за `hold_safe`) — hold вообще не исполняет
переход, поэтому ни одна книга записи не обходится. -/
theorem fourCert_hold_sound (s s' : CanonicalTrainState n a e q r c k)
    (tc : FourCertTransition s s')
    (h : tc.macroStat.decision = MacroDecision.hold) :
    applyDecision tc.macroStat = s := by
  rw [hold_safe tc.macroStat h, tc.macro_before]

end Hagi.Training
