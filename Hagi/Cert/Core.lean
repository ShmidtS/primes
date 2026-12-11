/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Cert.Telescope
import Hagi.Cert.StepRecord

/-!
# Каноническое ядро сертификации

Тонкий интерфейс без зависимостей для сертифицированных шагов траектории.

`SystemMetrics` объединяет показания системы (целевая функция, риск,
бюджет, тег задачи) как функции абстрактного состояния; отдельно
введённая structure `StepObligations` несёт сертифицированные нижние
обязательства для целевой функции.  `CertStep` — сертифицированный
шаг прогресса: положительное сертифицированное снижение, реальный
спуск из исполнения, точные законы списания бюджета/риска с
неотрицательными остатками и пороги, выполненные в пост-состоянии.
`HoldStep` не заявляет прогресс, всегда доступен при выполненных порогах
(`HoldStep.id`).  `TransitionStep` — либо сертифицированный прогресс, либо удержание.

Композиция: `CertStep.trans` компонует два шага против ОДИНАКОВЫХ
обязательств; `CertStep.trans'` — усиление с двумя обязательствами:
второй шаг сертифицирован против поточечно более сильных порогов.
Законы телескопа ограничивают целевую функцию в конечном состоянии
начальной целевой функцией минус сумму сертифицированных снижений.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Cert

/-! ## Словарь перегрузок: `CertStep`
Канонический носитель структуры `CertStep` — этот файл
(`Hagi.Cert`); одноимённые объявления в
`Hagi.Unified.HonestTransition` — потребительский вариант поверх
того же ядра.
-/

/-! ## Метрики и обязательства -/

variable (S : Type*) (TaskId : Type*)

/-- Канонические показания системы: уровни целевой функции, риска и бюджета
как функции состояния, плюс тег задачи. -/
structure SystemMetrics where
  objective : S → ℝ
  risk : S → ℝ
  budget : S → ℝ
  task : S → TaskId

/-- Обязательства на шаг: отдельная structure.  `floor t` —
сертифицированное нижнее обязательство для целевой функции при теге задачи `t`. -/
structure StepObligations (T : Type*) where
  floor : T → ℝ

variable {S TaskId}

/-- Контракт порогов: целевая функция в `s` выполняет каждое обязательство. -/
def FloorsKept (M : SystemMetrics S TaskId) (obl : StepObligations TaskId)
    (s : S) : Prop :=
  ∀ t, obl.floor t ≤ M.objective s

/-! ## Ядро сертификации -/

variable (M : SystemMetrics S TaskId) (obl : StepObligations TaskId)

/-- Сертифицированный шаг прогресса: положительное снижение, реальный
спуск из исполнения, трата бюджета/риска списывается из текущих уровней
с неотрицательными остатками, пороги выполнены в пост-состоянии. -/
structure CertStep (s s' : S) where
  drop : ℝ
  drop_pos : 0 < drop
  descent : M.objective s' ≤ M.objective s - drop
  budgetSpend : ℝ
  budget_next : M.budget s' = M.budget s - budgetSpend
  budget_nonneg : 0 ≤ M.budget s'
  riskSpend : ℝ
  risk_next : M.risk s' = M.risk s - riskSpend
  risk_nonneg : 0 ≤ M.risk s'
  floorsKept : FloorsKept M obl s'

/-- Производная поточечная оценка: трата бюджета ограничена
доступным бюджетом. -/
theorem CertStep.budgetBound {s s' : S} (h : CertStep M obl s s') :
    h.budgetSpend ≤ M.budget s :=
  sub_nonneg.mp (by rw [← h.budget_next]; exact h.budget_nonneg)

/-- Производная поточечная оценка: трата риска ограничена доступным
уровнем риска. -/
theorem CertStep.riskBound {s s' : S} (h : CertStep M obl s s') :
    h.riskSpend ≤ M.risk s :=
  sub_nonneg.mp (by rw [← h.risk_next]; exact h.risk_nonneg)

/-- Шаг удержания: не заявляет прогресс, состояние прежнее, пороги выполнены. -/
structure HoldStep (s s' : S) where
  hold : s' = s
  floorsKept : FloorsKept M obl s'

/-- Шаг удержания всегда доступен в состоянии, где пороги выполнены. -/
theorem HoldStep.id (s : S) (h : FloorsKept M obl s) : HoldStep M obl s s where
  hold := rfl
  floorsKept := h

/-- Один шаг траектории: сертифицированный прогресс или удержание (удержание
не заявляет прогресс и ничего не тратит). -/
inductive TransitionStep (M : SystemMetrics S TaskId) (obl : StepObligations TaskId)
    (s s' : S) where
  | progress : CertStep M obl s s' → TransitionStep M obl s s'
  | hold : HoldStep M obl s s' → TransitionStep M obl s s'

/-! ## Композиция -/

/-- Композиция двух сертифицированных шагов против одних и тех же обязательств:
снижения складываются, траты складываются, пороги несёт второй шаг. -/
def CertStep.trans {S : Type*} {TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    {s₁ s₂ s₃ : S}
    (h₁ : CertStep M obl s₁ s₂)
    (h₂ : CertStep M obl s₂ s₃) :
    CertStep M obl s₁ s₃ where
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
  risk_next := by
    rw [h₂.risk_next, h₁.risk_next]
    ring
  risk_nonneg := h₂.risk_nonneg
  floorsKept := h₂.floorsKept

/-- Усиление `CertStep.trans` с двумя обязательствами: второй шаг
может быть сертифицирован против поточечно более сильных обязательств `obl₂`,
пока композиция сертифицирована против `obl₁`. -/
def CertStep.trans' {S : Type*} {TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl₁ obl₂ : StepObligations TaskId}
    {s₁ s₂ s₃ : S}
    (h₁ : CertStep M obl₁ s₁ s₂)
    (h₂ : CertStep M obl₂ s₂ s₃)
    (h_floor : ∀ t, obl₁.floor t ≤ obl₂.floor t) :
    CertStep M obl₁ s₁ s₃ where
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
  risk_next := by
    rw [h₂.risk_next, h₁.risk_next]
    ring
  risk_nonneg := h₂.risk_nonneg
  floorsKept := fun t => le_trans (h_floor t) (h₂.floorsKept t)

/-! ## Телескоп -/

/-! ### Инстансы AdditiveLedger: certified drop / δ-канал -/

/-- `CertStep` списывает certified drop из objective (≤-закон:
declared drop — нижняя граница, не точное списание). -/
instance certStep_objective :
    AdditiveLedger S M.objective (CertStep M obl) where
  spend c := c.drop
  step_descend c := c.descent

/-- Телескоп по траектории из `n` сертифицированных шагов: целевая функция в
конечном состоянии не превосходит целевой функции в начальном состоянии минус
сумму всех сертифицированных снижений. -/
theorem trajectory_telescope {S : Type*} {TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStep M obl (t j) (t (j + 1))) :
    M.objective (t n) ≤ M.objective (t 0)
      - ∑ j ∈ Finset.range n, (steps j).drop :=
  Hagi.Cert.additive_ledger_telescope (level := M.objective) n t steps

/-- Следствие `trajectory_telescope` с индексацией по `Fin n`: та же
оценка для набора шагов, индексированного `Fin n`. -/
theorem trajectory_telescope_fin {S : Type*} {TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    {n : ℕ} (t : ℕ → S)
    (steps : ∀ j : Fin n, CertStep M obl (t j) (t (j + 1))) :
    M.objective (t n) ≤ M.objective (t 0) - ∑ j : Fin n, (steps j).drop := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e2 : M.objective (t (n + 1)) ≤ M.objective (t n)
        - (steps (Fin.last n)).drop := (steps (Fin.last n)).descent
    have ihr := ih (fun j => steps j.castSucc)
    rw [Fin.sum_univ_castSucc]
    linarith

/-! ## Четвёртый ресурс: δ-бюджет

`CertStepDelta` — надстройка над `CertStep`: четвёртый ресурс
`delta` — пошаговый бюджет вероятности ложного коммита,
списываемый из явного носителя `deltaLevel : S → ℝ` равенством
`delta_next` с неотрицательным остатком (та же телескопируемая
форма, что у budget/risk). По траектории Σ δ_k ≤ δ — теорема
`delta_telescope`. -/

/-- Четвёртый ресурс: сертифицированный шаг + пошаговый бюджет
ложного коммита `delta`, списанный из носителя `deltaLevel`. -/
structure CertStepDelta (deltaLevel : S → ℝ) (s s' : S) where
  /-- Базовый сертифицированный шаг (ядро не меняется). -/
  step : CertStep M obl s s'
  /-- Пошаговый бюджет вероятности ложного коммита. -/
  delta : ℝ
  /-- Точное списание из носителя (как budget_next/risk_next). -/
  delta_next : deltaLevel s' = deltaLevel s - delta
  /-- Неотрицательный остаток носителя. -/
  delta_nonneg : 0 ≤ deltaLevel s'

/-- Производная поточечная оценка: пошаговый δ ограничен доступным
уровнем носителя (та же форма, что budgetBound/riskBound). -/
theorem CertStepDelta.deltaBound {deltaLevel : S → ℝ} {s s' : S}
    (h : CertStepDelta M obl deltaLevel s s') :
    h.delta ≤ deltaLevel s :=
  sub_nonneg.mp (by rw [← h.delta_next]; exact h.delta_nonneg)

/-- Композиция двух шагов с δ-ресурсом: спуски, траты и δ складываются. -/
def CertStepDelta.trans {deltaLevel : S → ℝ} {s₁ s₂ s₃ : S}
    (h₁ : CertStepDelta M obl deltaLevel s₁ s₂)
    (h₂ : CertStepDelta M obl deltaLevel s₂ s₃) :
    CertStepDelta M obl deltaLevel s₁ s₃ where
  step := h₁.step.trans h₂.step
  delta := h₁.delta + h₂.delta
  delta_next := by
    rw [h₂.delta_next, h₁.delta_next]
    ring
  delta_nonneg := h₂.delta_nonneg

/-- `CertStepDelta` списывает δ из носителя `deltaLevel` точно. -/
instance certStepDelta_delta {deltaLevel : S → ℝ} :
    ExactAdditiveLedger S deltaLevel (CertStepDelta M obl deltaLevel) where
  spend c := c.delta
  step_exact c := c.delta_next

/-- Телескоп по δ-ресурсу: сумма пошаговых бюджетов ложного коммита
не превосходит начального уровня носителя (Σ δ_k ≤ δ; носитель в
старте неотрицателен — явная посылка). -/
theorem delta_telescope {S : Type*} {TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    (n : ℕ) (t : ℕ → S) (deltaLevel : S → ℝ)
    (h0 : 0 ≤ deltaLevel (t 0))
    (steps : ∀ j : ℕ, CertStepDelta M obl deltaLevel (t j) (t (j + 1))) :
    ∑ j ∈ Finset.range n, (steps j).delta ≤ deltaLevel (t 0) := by
  have hnn : 0 ≤ deltaLevel (t n) := by
    match n with
    | 0 => exact h0
    | m + 1 => exact (steps m).delta_nonneg
  exact Hagi.Cert.additive_ledger_telescope_floor
    (level := deltaLevel) n t hnn steps


/-! ### Мосты в журнал: шаги ядра → StepRecord -/

/-- Журнальная запись шага: drop-ядро + точные траты
бюджета/риска как телеметрия (δ-канала в ядре нет — 0). Законы
остаются в `CertStep`; запись только фиксирует данные. -/
def CertStep.toRecord {s s' : S} (c : CertStep M obl s s') :
    StepRecord M.objective s s' where
  drop := c.drop
  drop_pos := c.drop_pos
  descent := c.descent
  budgetSpend := c.budgetSpend
  riskSpend := c.riskSpend
  delta := 0

/-- Журнальная запись шага с δ-каналом: как выше, δ-трата
из четвёртого ресурса. -/
def CertStepDelta.toRecord {deltaLevel : S → ℝ} {s s' : S}
    (c : CertStepDelta M obl deltaLevel s s') :
    StepRecord M.objective s s' where
  drop := c.step.drop
  drop_pos := c.step.drop_pos
  descent := c.step.descent
  budgetSpend := c.step.budgetSpend
  riskSpend := c.step.riskSpend
  delta := c.delta

/-! ## Носитель состояния оптимизатора: HoldStep покрывает (m, v, t)

Шаг удержания, который восстанавливает состояние весов, но НЕ буферы
оптимизатора, сохраняет устаревший момент.  Носитель сочетает
сертифицированное состояние ядра с буферами оптимизатора так, что
`HoldStep.hold : s' = s` покрывает буферы в точности.  Ядро из голых
`CertStep`/`HoldStep` не затронуто. -/

/-- Носитель, сочетающий сертифицированное состояние ядра с буферами
оптимизатора (момент `m`, второй момент `v`, счётчик шагов `t`).
`HoldStep` на этом носителе — удержание ВСЕГО состояния оптимизатора. -/
structure StateWithOptimizer (S : Type*) (O : Type*) where
  core : S
  opt : O

/-- Равенство парного состояния — это в точности равенство ОБЕИХ
компонент (инъективность конструктора как контракт удержания). -/
theorem StateWithOptimizer.ext_iff {S O : Type*}
    {p q : StateWithOptimizer S O} :
    p = q ↔ p.core = q.core ∧ p.opt = q.opt := by
  constructor
  · intro h
    exact ⟨by rw [h], by rw [h]⟩
  · rintro ⟨h1, h2⟩
    cases p
    cases q
    simp_all

/-- Шаг удержания на состоянии, спаренном с оптимизатором, оставляет буферы
оптимизатора в точности неизменными (устаревший момент — НЕ удержание). -/
theorem HoldStep.optimizer_state_fixed {S O : Type*}
    {M : SystemMetrics (StateWithOptimizer S O) TaskId}
    {obl : StepObligations TaskId}
    {p q : StateWithOptimizer S O} (h : HoldStep M obl p q) :
    q.opt = p.opt := by
  rw [← h.hold]


/-- Считывание метрик ядра состояния при опорном значении оптимизатора. -/
def SystemMetrics.onCore {S O : Type*}
    (M : SystemMetrics (StateWithOptimizer S O) TaskId) (o₀ : O) :
    SystemMetrics S TaskId where
  objective s := M.objective ⟨s, o₀⟩
  risk s := M.risk ⟨s, o₀⟩
  budget s := M.budget ⟨s, o₀⟩
  task s := M.task ⟨s, o₀⟩

/-- Поднятие: удержание на спаренном носителе проецируется в удержание на
метриках ядра, ПРИ УСЛОВИИ, что считывание целевой функции не зависит
от оптимизатора (явная посылка — целевая функция может правомерно
зависеть от состояния оптимизатора; никакой контрабанды). -/
theorem HoldStep.project_core {S O : Type*} (o₀ : O)
    {M : SystemMetrics (StateWithOptimizer S O) TaskId}
    {obl : StepObligations TaskId}
    (hobj : ∀ p q : StateWithOptimizer S O,
      p.core = q.core → M.objective p = M.objective q)
    {p q : StateWithOptimizer S O} (h : HoldStep M obl p q) :
    HoldStep (M.onCore o₀) obl p.core q.core where
  hold := by rw [← h.hold]
  floorsKept := fun t => by
    have hb := h.floorsKept t
    show obl.floor t ≤ M.objective ⟨q.core, o₀⟩
    rw [← hobj q ⟨q.core, o₀⟩ rfl]
    exact hb

end Hagi.Cert
