/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Cert.Core
import Mathlib.Tactic

set_option linter.style.header false
set_option relaxedAutoImplicit false

/-!
# Исполняемая проверка шага сертификата

Сертифицированный цикл живёт на `noncomputable ℝ`, поэтому у
сертифицированного слоя нет исполняемого аналога — тренер не может
передать сертификат никакому разрешимому валидатору. Этот модуль —
исполняемая проверка: данные шага как РАЦИОНАЛЬНЫЕ показания (`ℚ` —
разрешимый порядок, полнота решения, без чисел с плавающей точкой),
вычислимая `checkStep`, вычислимая свёртка траектории `checkTrajectory` и
мосты корректности к сертифицированному ядру. Мост строит `Hagi.Cert.CertStep`
из проверенных данных (`mkCertStep`), так что ОДНА телескопическая
сумма аддитивного реестра (`Hagi.Cert.trajectory_telescope`, т.е. экземпляр
`certStep_objective` структуры `Hagi.Cert.AdditiveLedger`) доказывает
`checkTrajectory_sound` — этот модуль НЕ добавляет новой телескопической
индукции по ℝ, только связующую логику на Bool/list.
-/

namespace Hagi.Runtime

open Hagi.Cert (SystemMetrics StepObligations FloorsKept CertStep)

/-! ## Данные шага и исполняемая проверка -/

/-- Один шаг предоставленных тренером данных сертификата: целевая
функция, заявленное падение, уровни бюджета и риска до/после шага, всё в
рациональных числах. Тренер отчитывается; `checkStep` решает. -/
structure CertStepData where
  /-- Показание целевой функции в состоянии до. -/
  obj : ℚ
  /-- Показание целевой функции в состоянии после. -/
  obj' : ℚ
  /-- Заявленное сертифицированное падение. -/
  drop : ℚ
  /-- Показание бюджета в состоянии до. -/
  budget : ℚ
  /-- Показание бюджета в состоянии после. -/
  budget' : ℚ
  /-- Показание риска в состоянии до. -/
  risk : ℚ
  /-- Показание риска в состоянии после. -/
  risk' : ℚ
deriving Repr

instance : Inhabited CertStepData := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Исполняемая проверка шага: положительное падение, реальный спуск
(`drop ≤ obj − obj'`), неотрицательные остатки бюджета и риска.
Каждый конъюнкт — разрешимое сравнение рациональных чисел; проверка
точная, не с плавающей точкой. -/
def checkStep (d : CertStepData) : Bool :=
  decide (0 < d.drop) && decide (d.drop ≤ d.obj - d.obj')
    && decide (0 ≤ d.budget') && decide (0 ≤ d.risk')

/-- Содержание решения успешной проверки шага в виде рациональных фактов. -/
theorem checkStep_spec {d : CertStepData} (h : checkStep d = true) :
    0 < d.drop ∧ d.drop ≤ d.obj - d.obj'
      ∧ 0 ≤ d.budget' ∧ 0 ≤ d.risk' := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

/-- Корректность проверки шага: успешная проверка даёт
положительность сертифицированного падения и неравенство спуска над ℝ. -/
theorem checkStep_sound {d : CertStepData} (h : checkStep d = true) :
    0 < (d.drop : ℝ) ∧ (d.obj' : ℝ) ≤ (d.obj : ℝ) - (d.drop : ℝ) := by
  obtain ⟨h1, h2, _, _⟩ := checkStep_spec h
  refine ⟨?_, ?_⟩
  · exact_mod_cast h1
  · have h2' : ((d.drop : ℚ) : ℝ) ≤ ((d.obj - d.obj' : ℚ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2'
    linarith

/-! ## Мост к сертифицированному ядру -/

/-- Контракт точности: данные `d` ОПИСЫВАЮТ реальный переход
`s → s'` системы с метриками `M` — каждое рациональное показание приводится
к истинному вещественному уровню. Это (непроверяемый, на стороне
доказательства) интерфейс между отчётом тренера и сертифицированным слоем. -/
def Describes {S TaskId : Type*} (M : SystemMetrics S TaskId)
    (s s' : S) (d : CertStepData) : Prop :=
  (d.obj : ℝ) = M.objective s ∧ (d.obj' : ℝ) = M.objective s'
    ∧ (d.budget : ℝ) = M.budget s ∧ (d.budget' : ℝ) = M.budget s'
    ∧ (d.risk : ℝ) = M.risk s ∧ (d.risk' : ℝ) = M.risk s'

/-- Мост: проверенные данные, описывающие реальный переход (плюс
удержанные в состоянии после нижние границы), дают `CertStep` — вход в
сертифицированное ядро и его экземпляр `Hagi.Cert.AdditiveLedger`. Расходы
бюджета/риска — разности показаний `budget − budget'`, `risk − risk'`. -/
def mkCertStep {S TaskId : Type*} {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId} {s s' : S} (d : CertStepData)
    (h : checkStep d = true) (hacc : Describes M s s' d)
    (hfl : FloorsKept M obl s') : CertStep M obl s s' where
  drop := (d.drop : ℝ)
  drop_pos := (checkStep_sound h).1
  descent := by
    have h2 := (checkStep_sound h).2
    rw [← hacc.2.1, ← hacc.1]
    exact h2
  budgetSpend := (d.budget : ℝ) - (d.budget' : ℝ)
  budget_next := by rw [hacc.2.2.1, hacc.2.2.2.1]; ring
  budget_nonneg := by
    rw [← hacc.2.2.2.1]
    have := (checkStep_spec h).2.2.1
    exact_mod_cast this
  riskSpend := (d.risk : ℝ) - (d.risk' : ℝ)
  risk_next := by rw [hacc.2.2.2.2.1, hacc.2.2.2.2.2]; ring
  risk_nonneg := by
    rw [← hacc.2.2.2.2.2]
    have := (checkStep_spec h).2.2.2
    exact_mod_cast this
  floorsKept := hfl

/-! ## Свёртка траектории -/

/-- Исполняемая проверка траектории: отчётные целевые функции должны
сцепляться (`obj` каждого шага равен `start` для первого и предыдущему
`obj'` далее — внутренняя согласованность, тренер не может
противоречить себе между шагами), и каждый шаг должен проходить
`checkStep`. Вычислимая левая свёртка по списку сертификатов. -/
def checkTrajectory (start : ℚ) : List CertStepData → Bool
  | [] => true
  | d :: ds => decide (d.obj = start) && checkStep d
    && checkTrajectory d.obj' ds

/-- Связующая логика: только Bool-индукция, без вещественной арифметики; прошедшая
проверка траектории проверяет каждый шаг списка (`getD`, в соответствии с
утверждением корректности). -/
theorem checkStep_of_checkTrajectory (start : ℚ) (ds : List CertStepData)
    (h : checkTrajectory start ds = true) :
    ∀ j, j < ds.length → checkStep (ds.getD j default) = true := by
  induction ds generalizing start with
  | nil => intro j hj; simp at hj
  | cons d rest ih =>
    rw [checkTrajectory] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using h.1.2
    · have hl : (d :: rest).length = rest.length + 1 := rfl
      have hstep : (d :: rest).getD j default = rest.getD (j - 1) default := by
        rw [← Nat.succ_pred_eq_of_pos hj0]; simp [List.getD]
      rw [hstep]
      exact ih (d.obj') h.2 (j - 1) (by omega)

/-- Корректность свёртки траектории: если каждый элемент успешного
списка сертификатов описывает реальные переходы `t j → t (j+1)`
системы (и нижние границы удержаны на всём пути), то применяется
ЕДИНСТВЕННЫЙ сертифицированный телескоп — конечная целевая функция
ограничена начальной целевой функцией минус сумма заявленных падений.
Доказательство строит поставку `CertStep` с помощью `mkCertStep` и
делегирует `Hagi.Cert.trajectory_telescope_fin` (форма телескопа экземпляра
`certStep_objective` с индексацией по `Fin`); никакой новой телескопической
индукции по ℝ не вводится. -/
theorem checkTrajectory_sound {S TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    (t : ℕ → S) (start : ℚ) (ds : List CertStepData)
    (hacc : ∀ j, Describes M (t j) (t (j + 1)) (ds.getD j default))
    (hfl : ∀ j : ℕ, FloorsKept M obl (t (j + 1)))
    (h : checkTrajectory start ds = true) :
    M.objective (t ds.length) ≤ M.objective (t 0)
      - ∑ j : Fin ds.length, ((ds.getD ↑j default).drop : ℝ) := by
  have key := Hagi.Cert.trajectory_telescope_fin (t := t)
    (fun j : Fin ds.length => mkCertStep (ds.getD ↑j default)
      (checkStep_of_checkTrajectory start ds h ↑j j.2) (hacc ↑j) (hfl ↑j))
  calc M.objective (t ds.length)
      ≤ M.objective (t 0) - ∑ j : Fin ds.length,
          (mkCertStep (ds.getD ↑j default)
            (checkStep_of_checkTrajectory start ds h ↑j j.2) (hacc ↑j) (hfl ↑j)).drop :=
        key
    _ = M.objective (t 0)
          - ∑ j : Fin ds.length, ((ds.getD ↑j default).drop : ℝ) := by
        congr 1

end Hagi.Runtime
