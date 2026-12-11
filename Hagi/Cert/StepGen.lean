/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Cert.Core
import Hagi.Cert.Telescope
import Hagi.Math.Foundations.Telescope

/-!
# Ядро общей сертификации

ОДНА структура сертифицированного шага, а остальные носители шага —
представления/адаптеры.  `CertStepGen` обобщает носитель `CertStep` в двух
направлениях:

* общий тип индекса: `TaskId` остаётся произвольным параметром типа —
           жёсткий индекс пола `Fin 5` носителей цикла (StepCert,
           NCStepCert) — это КОНКРЕТИЗАЦИЯ потребителя, а не ограничение ядра;
* остаток риска как ПОЛЕ: `riskRem` — явные данные с законом
           разбиения `M.risk s = riskSpend + riskRem`, так что шаг может оставить риск
  нетраченым вместо закрепления остатка за нулём;
* свёрнутый бюджет дельты: четвёртый ресурс `CertStepDelta`
           (бюджет вероятности ложного коммита) — поле ядра с тем же
           точным телескопическим законом.

Мосты: `certStep_to_gen` вкладывает каждый `CertStep` (на нулевом
уровне дельты); `CertStepGen.toCertStep` проецирует обратно (отбрасывая
канал дельты); `certStepDelta_to_gen` сворачивает надстройку.  Композиция
`CertStepGen.trans` и телескопы падений/дельт отражают
законы ядра.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Cert

/-! ## Словарь перегрузок: `CertStepGen`, `CertStepGenBounded`
Канон-носители генераторов шаговых сертификатов — этот файл.
Одноимённые вспомогательные объявления в `Hagi.Cert.EvalBinding`
связывают генератор с реальной оценкой; определение искать здесь.
-/

variable {S TaskId : Type*}
variable (M : SystemMetrics S TaskId) (obl : StepObligations TaskId)

/-- Общий сертифицированный шаг прогресса: положительное
падение, реальный спуск, точный закон бюджета, закон риска, РАЗБИТЫЙ на явную
трату и явное ОСТАТОЧНОЕ поле с допустимым ненулём (не закреплено за
нулём), свёрнутый бюджет дельты (вероятность ложного коммита) против
явного носителя `deltaLevel`, а полы сохраняются в состоянии после. -/
structure CertStepGen (deltaLevel : S → ℝ) (s s' : S) where
  /-- Сертифицированная нижняя оценка падения целевой функции. -/
  drop : ℝ
  drop_pos : 0 < drop
  descent : M.objective s' ≤ M.objective s - drop
  /-- Бюджет вычислений, потраченный шагом. -/
  budgetSpend : ℝ
  budget_next : M.budget s' = M.budget s - budgetSpend
  budget_nonneg : 0 ≤ M.budget s'
  /-- Бюджет риска, потраченный шагом. -/
  riskSpend : ℝ
  /-- Остаток риска как явные данные: адаптеры могут сохранять ненулевой
           остаток. -/
  riskRem : ℝ
  /-- Уровень после риска ЕСТЬ остаток. -/
  risk_next : M.risk s' = riskRem
  /-- Уровень до риска в точности распадается на трату плюс остаток. -/
  risk_split : M.risk s = riskSpend + riskRem
  risk_nonneg : 0 ≤ riskRem
  /-- Бюджет дельты (вероятность ложного коммита), потраченный шагом. -/
  delta : ℝ
  /-- Точный закон дельты против явного носителя (форма). -/
  delta_next : deltaLevel s' = deltaLevel s - delta
  delta_nonneg : 0 ≤ deltaLevel s'
  floorsKept : FloorsKept M obl s'

/-- Выведенная поточечная оценка: трата риска ограничена
доступным уровнем риска (из закона разбиения и неотрицательного
остатка). -/
theorem CertStepGen.riskBound {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGen M obl deltaLevel s s') :
    h.riskSpend ≤ M.risk s := by
  have e1 := h.risk_split
  have e2 := h.risk_nonneg
  linarith

/-- Выведенная поточечная оценка: трата бюджета ограничена
доступным бюджетом. -/
theorem CertStepGen.budgetBound {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGen M obl deltaLevel s s') :
    h.budgetSpend ≤ M.budget s :=
  sub_nonneg.mp (by rw [← h.budget_next]; exact h.budget_nonneg)

/-! ## Мосты к ядру -/

/-- Вложение: каждый `CertStep` — это `CertStepGen` на нулевом
уровне дельты с остатком риска, считанным из состояния после
(неявный остаток ядра сделан явным). -/
def certStep_to_gen {s s' : S} (h : CertStep M obl s s') :
    CertStepGen M obl (fun _ => 0) s s' where
  drop := h.drop
  drop_pos := h.drop_pos
  descent := h.descent
  budgetSpend := h.budgetSpend
  budget_next := h.budget_next
  budget_nonneg := h.budget_nonneg
  riskSpend := h.riskSpend
  riskRem := M.risk s'
  risk_next := rfl
  risk_split := by
    have e := h.risk_next
    linarith
  risk_nonneg := h.risk_nonneg
  delta := 0
  delta_next := by simp
  delta_nonneg := by norm_num
  floorsKept := h.floorsKept

/-- Проекция: `CertStepGen` — это `CertStep`; закон риска
схлопывается в одноуравнительную форму по закону разбиения, а канал
дельты отбрасывается. -/
def CertStepGen.toCertStep {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGen M obl deltaLevel s s') :
    CertStep M obl s s' where
  drop := h.drop
  drop_pos := h.drop_pos
  descent := h.descent
  budgetSpend := h.budgetSpend
  budget_next := h.budget_next
  budget_nonneg := h.budget_nonneg
  riskSpend := h.riskSpend
  risk_next := by
    have e1 := h.risk_next
    have e2 := h.risk_split
    linarith
  risk_nonneg := by rw [h.risk_next]; exact h.risk_nonneg
  floorsKept := h.floorsKept

/-- Свёртка надстройки четвёртого ресурса: каждый `CertStepDelta`
— это `CertStepGen` на том же уровне дельты (остаток риска считан
из состояния после). -/
def certStepDelta_to_gen {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepDelta M obl deltaLevel s s') :
    CertStepGen M obl deltaLevel s s' where
  drop := h.step.drop
  drop_pos := h.step.drop_pos
  descent := h.step.descent
  budgetSpend := h.step.budgetSpend
  budget_next := h.step.budget_next
  budget_nonneg := h.step.budget_nonneg
  riskSpend := h.step.riskSpend
  riskRem := M.risk s'
  risk_next := rfl
  risk_split := by
    have e := h.step.risk_next
    linarith
  risk_nonneg := h.step.risk_nonneg
  delta := h.delta
  delta_next := h.delta_next
  delta_nonneg := h.delta_nonneg
  floorsKept := h.step.floorsKept

/-! ## Composition -/

/-- Композиция двух общих шагов против тех же метрик,
обязательств и уровня дельты: падения, траты и дельты складываются; разбиение
риска композиции имеет ОСТАТОК ВТОРОГО шага (остаток первого
шага — в точности уровень риска до второго шага). -/
def CertStepGen.trans {deltaLevel : S → ℝ} {s₁ s₂ s₃ : S}
    (h₁ : CertStepGen M obl deltaLevel s₁ s₂)
    (h₂ : CertStepGen M obl deltaLevel s₂ s₃) :
    CertStepGen M obl deltaLevel s₁ s₃ where
  drop := h₁.drop + h₂.drop
  drop_pos := add_pos h₁.drop_pos h₂.drop_pos
  descent := by
    have e₁ := h₁.descent
    have e₂ := h₂.descent
    linarith
  budgetSpend := h₁.budgetSpend + h₂.budgetSpend
  budget_next := by
    rw [h₂.budget_next, h₁.budget_next]
    ring
  budget_nonneg := h₂.budget_nonneg
  riskSpend := h₁.riskSpend + h₂.riskSpend
  riskRem := h₂.riskRem
  risk_next := h₂.risk_next
  risk_split := by
    have e₁ := h₁.risk_split
    have e₂ := h₂.risk_split
    have e₁' := h₁.risk_next
    linarith
  risk_nonneg := h₂.risk_nonneg
  delta := h₁.delta + h₂.delta
  delta_next := by
    rw [h₂.delta_next, h₁.delta_next]
    ring
  delta_nonneg := h₂.delta_nonneg
  floorsKept := h₂.floorsKept

/-! ## Telescopes -/

/-! ### AdditiveLedger инстансы: CertStepGen-каналы -/

/-- `CertStepGen`: objective-канал (declared drop, ≤-закон). -/
instance certStepGen_objective {deltaLevel : S → ℝ} :
    AdditiveLedger S M.objective (CertStepGen M obl deltaLevel) where
  spend c := c.drop
  step_descend c := c.descent

/-- `CertStepGen`: δ-канал (точный закон `delta_next`). -/
instance certStepGen_delta {deltaLevel : S → ℝ} :
    ExactAdditiveLedger S deltaLevel (CertStepGen M obl deltaLevel) where
  spend c := c.delta
  step_exact c := c.delta_next

/-- `CertStepGen`: budget-канал (точный закон `budget_next`). -/
instance certStepGen_budget {deltaLevel : S → ℝ} :
    ExactAdditiveLedger S M.budget (CertStepGen M obl deltaLevel) where
  spend c := c.budgetSpend
  step_exact c := c.budget_next

/-- `CertStepGen`: risk-канал (точный закон из split: post-risk =
остаток, риск до = трата + остаток). -/
instance certStepGen_risk {deltaLevel : S → ℝ} :
    ExactAdditiveLedger S M.risk (CertStepGen M obl deltaLevel) where
  spend c := c.riskSpend
  step_exact c := by rw [c.risk_next, c.risk_split]; ring

/-- Телескоп падений для общего ядра: конечная цель
ограничена начальной целью минус сумма сертифицированных падений. -/
theorem trajectory_telescope_gen (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStepGen M obl deltaLevel (t j) (t (j + 1))) :
    M.objective (t n) ≤ M.objective (t 0)
      - ∑ j ∈ Finset.range n, (steps j).drop :=
  Hagi.Cert.additive_ledger_telescope (level := M.objective) n t steps

/-- Телескоп дельты для общего ядра (
сумма побюджетных бюджетов ложного коммита ограничена начальным уровнем дельты
при условии неотрицательности начального уровня). -/
theorem delta_telescope_gen (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (h0 : 0 ≤ deltaLevel (t 0))
    (steps : ∀ j : ℕ, CertStepGen M obl deltaLevel (t j) (t (j + 1))) :
    ∑ j ∈ Finset.range n, (steps j).delta ≤ deltaLevel (t 0) := by
  have hnn : 0 ≤ deltaLevel (t n) := by
    match n with
    | 0 => exact h0
    | m + 1 => exact (steps m).delta_nonneg
  exact Hagi.Cert.additive_ledger_telescope_floor
    (level := deltaLevel) n t hnn steps

/-- Телескоп риска для общего ядра: сумма трат риска
по шагам ограничена начальным уровнем риска (поле остатка делает
учёт явным).  Неотрицательность начального уровня —
явная посылка (траты по шагам не ограничены по знаку). -/
theorem risk_telescope_gen (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (h0 : 0 ≤ M.risk (t 0))
    (steps : ∀ j : ℕ, CertStepGen M obl deltaLevel (t j) (t (j + 1))) :
    ∑ j ∈ Finset.range n, (steps j).riskSpend ≤ M.risk (t 0) := by
  have hnn : 0 ≤ M.risk (t n) := by
    match n with
    | 0 => exact h0
    | m + 1 =>
      have h := (steps m).risk_nonneg
      rw [(steps m).risk_next]
      exact h
  exact Hagi.Cert.additive_ledger_telescope_floor
    (level := M.risk) n t hnn steps

/-! ## Ограниченный вариант: конструктор с законом ≤

 Точное ядро требует законов потребления РАВЕНСТВА; носители
цикла (например, `StepCert`) сертифицируют только закон ≤ (hdec).  Ограниченный
вариант отражает поля носителя законами ≤, а мост
`CertStepGenBounded.toExact` повышает его до точного
ядра БЕЗ ПОСЫЛОК: точные траты ОПРЕДЕЛЕНЫ как фактические
разности состояний, поэтому равенство выполняется по построению. -/

/-- Ограниченный сертифицированный шаг прогресса (линза закона ≤ на ядре
gen): положительное падение, спуск ≤, законы потребления
бюджет/риск/дельта ≤ с неотрицательными уровнями после, полы сохранены.  Остатки —
сами считывания состояния после (отдельных полей нет).
fields). -/
structure CertStepGenBounded (deltaLevel : S → ℝ) (s s' : S) where
  /-- Сертифицированная нижняя оценка падения целевой функции. -/
  drop : ℝ
  drop_pos : 0 < drop
  descent : M.objective s' ≤ M.objective s - drop
  /-- Объявленная трата бюджета вычислений (нижнее обязательство). -/
  budgetSpend : ℝ
  budget_next_le : M.budget s' ≤ M.budget s - budgetSpend
  budget_nonneg : 0 ≤ M.budget s'
  /-- Объявленная трата бюджета риска. -/
  riskSpend : ℝ
  risk_next_le : M.risk s' ≤ M.risk s - riskSpend
  risk_nonneg : 0 ≤ M.risk s'
  /-- Объявленная трата дельты (вероятность ложного коммита). -/
  delta : ℝ
  delta_next_le : deltaLevel s' ≤ deltaLevel s - delta
  delta_nonneg : 0 ≤ deltaLevel s'
  floorsKept : FloorsKept M obl s'

/-- Объявленная трата бюджета ограничена ДЕФИНИЦИАЛЬНОЙ тратой
(фактической разностью состояний): при повышении до точного ядра может
быть потрачено больше объявленного нижнего обязательства. -/
theorem CertStepGenBounded.budgetSpend_le_actual
    {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGenBounded M obl deltaLevel s s') :
    h.budgetSpend ≤ M.budget s - M.budget s' := by
  have e := h.budget_next_le
  have e' := h.budget_nonneg
  linarith

/-- Объявленная трата риска ограничена дефинициональной тратой. -/
theorem CertStepGenBounded.riskSpend_le_actual
    {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGenBounded M obl deltaLevel s s') :
    h.riskSpend ≤ M.risk s - M.risk s' := by
  have e := h.risk_next_le
  have e' := h.risk_nonneg
  linarith

/-- Объявленная трата дельты ограничена дефинициональной тратой. -/
theorem CertStepGenBounded.delta_le_actual
    {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGenBounded M obl deltaLevel s s') :
    h.delta ≤ deltaLevel s - deltaLevel s' := by
  have e := h.delta_next_le
  have e' := h.delta_nonneg
  linarith

/-- Мост ограниченное→точное без посылок: из ограниченного сертификата
получается точный `CertStepGen` без дополнительных свидетелей — точные
траты определены как фактические разности состояний
(`budgetSpend := M.budget s - M.budget s'` и т.п.), поэтому равенства
выполняются по построению. -/
def CertStepGenBounded.toExact {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepGenBounded M obl deltaLevel s s') :
    CertStepGen M obl deltaLevel s s' where
  drop := h.drop
  drop_pos := h.drop_pos
  descent := h.descent
  budgetSpend := M.budget s - M.budget s'
  budget_next := by
    show M.budget s' = M.budget s - (M.budget s - M.budget s')
    rw [sub_sub_cancel]
  budget_nonneg := h.budget_nonneg
  riskSpend := M.risk s - M.risk s'
  riskRem := M.risk s'
  risk_next := rfl
  risk_split := by
    show M.risk s = (M.risk s - M.risk s') + M.risk s'
    rw [sub_add_cancel]
  risk_nonneg := h.risk_nonneg
  delta := deltaLevel s - deltaLevel s'
  delta_next := by
    show deltaLevel s'
      = deltaLevel s - (deltaLevel s - deltaLevel s')
    rw [sub_sub_cancel]
  delta_nonneg := h.delta_nonneg
  floorsKept := h.floorsKept

/-! ### Ограниченные телескопы (≤, форма уровня) -/

/-- Телескоп падений, ограниченная форма: конечная цель ≤
начальная цель минус сумма объявленных падений. -/
theorem trajectory_telescope_gen_bounded (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStepGenBounded M obl deltaLevel (t j) (t (j + 1))) :
    M.objective (t n) ≤ M.objective (t 0)
      - ∑ j ∈ Finset.range n, (steps j).drop := by
  exact Hagi.Foundations.telescope_le_sub
    (f := fun k => M.objective (t k))
    (c := fun j => (steps j).drop)
    (fun j _ => (steps j).descent)

/-- Телескоп бюджета, ограниченная форма: конечный уровень бюджета ≤
начальный уровень минус сумма объявленных трат. -/
theorem budget_telescope_gen_bounded (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStepGenBounded M obl deltaLevel (t j) (t (j + 1))) :
    M.budget (t n) ≤ M.budget (t 0)
      - ∑ j ∈ Finset.range n, (steps j).budgetSpend := by
  exact Hagi.Foundations.telescope_le_sub
    (f := fun k => M.budget (t k))
    (c := fun j => (steps j).budgetSpend)
    (fun j _ => (steps j).budget_next_le)

/-- Телескоп риска, ограниченная форма: конечный уровень риска ≤
начальный уровень минус сумма объявленных трат риска. -/
theorem risk_telescope_gen_bounded (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStepGenBounded M obl deltaLevel (t j) (t (j + 1))) :
    M.risk (t n) ≤ M.risk (t 0)
      - ∑ j ∈ Finset.range n, (steps j).riskSpend := by
  exact Hagi.Foundations.telescope_le_sub
    (f := fun k => M.risk (t k))
    (c := fun j => (steps j).riskSpend)
    (fun j _ => (steps j).risk_next_le)

/-- Телескоп дельты, ограниченная форма: конечный уровень дельты ≤
начальный уровень минус сумма объявленных дельт. -/
theorem delta_telescope_gen_bounded (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStepGenBounded M obl deltaLevel (t j) (t (j + 1))) :
    deltaLevel (t n) ≤ deltaLevel (t 0)
      - ∑ j ∈ Finset.range n, (steps j).delta := by
  exact Hagi.Foundations.telescope_le_sub
    (f := fun k => deltaLevel (t k))
    (c := fun j => (steps j).delta)
    (fun j _ => (steps j).delta_next_le)

/-! ## Поднятие TransitionStep

`TransitionStep` (progress | hold) поднимается до ядра gen
через вложение `certStep_to_gen`.  Hold — это `none`: ядро
требует ПОЛОЖИТЕЛЬНОГО сертифицированного падения, а hold не делает
утверждения о прогрессе, поэтому мост принимает значения в Option (Option = «нет
сертифицированного шага отсюда»).  Лемма композиции траекторий связывает
траектории прогресса с телескопом gen `trajectory_telescope_gen`.
-/

/-- Мост, вкладывающий `TransitionStep` в ядро gen
на нулевом уровне дельты: progress попадает во вложение
`certStep_to_gen`, hold даёт `none`. -/
def transitionStep_to_gen {s s' : S}
    (h : TransitionStep M obl s s') :
    Option (CertStepGen M obl (fun _ => 0) s s') :=
  match h with
  | .progress c => some (certStep_to_gen M obl c)
  | .hold _ => none

/-- Случай прогресса моста компонируется с `certStep_to_gen`. -/
theorem transitionStep_to_gen_progress {s s' : S}
    (c : CertStep M obl s s') :
    transitionStep_to_gen M obl (TransitionStep.progress c)
      = some (certStep_to_gen M obl c) := rfl

/-- Форма извлечения для потребителей: `TransitionStep`, засвидетельствованный как progress, несёт
сертификат gen, полученный через существующее вложение. -/
theorem transitionStep_progress_to_gen {s s' : S}
    (h : TransitionStep M obl s s') (c : CertStep M obl s s')
    (hc : h = TransitionStep.progress c) :
    transitionStep_to_gen M obl h = some (certStep_to_gen M obl c) := by
  rw [hc]
  exact transitionStep_to_gen_progress M obl c

/-- Лемма композиции, связывающая траектории прогресса через мост
с телескопом ядра gen (`trajectory_telescope_gen`):
траектория из `TransitionStep`, в которой каждый шаг засвидетельствован
как progress, удовлетворяет оценке телескопа gen.  Посылка «весь прогресс»
нужна: hold не делает утверждения о падении. -/
theorem trajectory_telescope_progress_bridge
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, TransitionStep M obl (t j) (t (j + 1)))
    (hprog : ∀ j : ℕ, ∃ c : CertStep M obl (t j) (t (j + 1)),
      steps j = TransitionStep.progress c) :
    M.objective (t n) ≤ M.objective (t 0)
      - ∑ j ∈ Finset.range n,
        (certStep_to_gen M obl (Classical.choose (hprog j))).drop := by
  exact trajectory_telescope_gen M obl (fun _ => 0) n t
    (fun j => certStep_to_gen M obl (Classical.choose (hprog j)))

/-! ### Мост журнала: gen-ядро → StepRecord -/

/-- Журнальная запись gen-шага: drop-ядро + траты бюджет/риск
и δ-канал как телеметрия. Законы потребления остаются в `CertStepGen`. -/
def CertStepGen.toRecord {deltaLevel : S → ℝ} {s s' : S}
    (c : CertStepGen M obl deltaLevel s s') :
    StepRecord M.objective s s' where
  drop := c.drop
  drop_pos := c.drop_pos
  descent := c.descent
  budgetSpend := c.budgetSpend
  riskSpend := c.riskSpend
  delta := c.delta

end Hagi.Cert
