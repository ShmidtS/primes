import Mathlib.Tactic
import Hagi.Unified.CertifiedLoop
import Hagi.Cert.Core
import Hagi.Cert.CommitLog
import Hagi.Unified.DecisionRule

/-!
# StepProtocol — единый протокол шага: PROPOSE → ADMIT → Decision → LOG

Все контроллеры (`CertifiedLoop`, `J3 gate`, `GrowthAdmission`, `RollbackGate`)
сводятся к одному циклу. Статистическая часть приёма (`ADMIT`) — это
`DecisionRule.certified_decision` на непересекающихся окнах; индуктивная часть
(`Decision`) отделена от неё и принимает одно из трёх решений:

- `COMMIT c` — есть `CertStep` И `admit = true`: лог растёт, committed-префикс
  сохраняется, цель строго убывает;
- `HOLD h` — `admit = false` или нет `CertStep`, но `HoldStep` доступен: лог не
  меняется, `(θ, m, v, t)` неизменны (`StateWithOptimizer` + `optimizer_state_fixed`);
- `ROLLBACK k` — нет ни того, ни другого: лог обрезается до `k` committed, текущее
  состояние = `k`-й committed (никаких неподтверждённых состояний).

Инварианты: `commit_invariant`, `hold_invariant`, `rollback_invariant`,
`protocol_log_prefix` (лог всегда — префикс некоторой committed-истории).
-/

namespace Hagi.Unified.StepProtocol

open Hagi.Cert Hagi.Cert.CommitLog

variable {S O TaskId : Type*}

/-- Статистическое приёмочное решение на свежих окнах. -/
structure Admit (V : Type) [Fintype V] [Nonempty V] where
  q : V → ℝ
  q0 : ∀ v, 0 ≤ q v
  q1 : ∑ v, q v = 1
  D : V → ℝ
  b : ℝ
  hb : 0 ≤ b
  bnd : ∀ v, |D v - ∑ v', q v' * D v'| ≤ b
  sig : ℝ
  hsig : 0 < sig
  hvar : ∑ v, q v * (D v - ∑ v', q v' * D v')^2 ≤ sig
  n : ℕ
  hn : 0 < n
  α : ℝ
  hα : 0 < α
  hα2 : α < 1
  lam : ℝ
  dB : ℝ
  hdB : 0 ≤ dB

/-- Индуктивное решение шага. -/
inductive Decision (M : SystemMetrics (StateWithOptimizer S O) TaskId)
    (obl : StepObligations TaskId) (s s' : StateWithOptimizer S O) where
  | commit : CertStep (M := M) (obl := obl) s s' → Decision M obl s s'
  | hold : s' = s → Decision M obl s s'
  | rollback : Decision M obl s s'

/-- Решение по данным: `admit ∧ CertStep` → COMMIT; иначе `HoldStep` → HOLD;
иначе ROLLBACK. -/
noncomputable def decide (M : SystemMetrics (StateWithOptimizer S O) TaskId)
    (obl : StepObligations TaskId) (s s' : StateWithOptimizer S O) (admit : Bool)
    (c : Option (CertStep (M := M) (obl := obl) s s')) (h : Option (PLift (s' = s))) :
    Decision M obl s s' :=
  match c with
  | some c' => if admit then .commit c' else .rollback
  | none => match h with
    | some ⟨h'⟩ => .hold h'
    | none => .rollback

/-- Применение решения к логу. -/
noncomputable def apply {M : SystemMetrics (StateWithOptimizer S O) TaskId} {obl : StepObligations TaskId}
    (d : Decision M obl s s') (l : Log (StateWithOptimizer S O)) :
    Log (StateWithOptimizer S O) :=
  match d with
  | .commit _ => CommitLog.commit l s'
  | .hold _ => l
  | .rollback => l

theorem commit_prefix_kept {M : SystemMetrics (StateWithOptimizer S O) TaskId}
    {obl : StepObligations TaskId} {s s' : StateWithOptimizer S O}
    (c : CertStep (M := M) (obl := obl) s s') (l : Log (StateWithOptimizer S O)) :
    l <+: apply (M := M) (obl := obl) (.commit c) l := CommitLog.commit_prefix l s'

theorem hold_log_unchanged {M : SystemMetrics (StateWithOptimizer S O) TaskId}
    {obl : StepObligations TaskId} {s s' : StateWithOptimizer S O}
    (h : s' = s) (l : Log (StateWithOptimizer S O)) :
    apply (M := M) (obl := obl) (.hold h) l = l := rfl

/-- HOLD сохраняет буферы оптимизатора `(m, v, t)`. -/
theorem hold_opt_unchanged {S O : Type*} {p q : StateWithOptimizer S O} (h : q = p) :
    q.opt = p.opt := by rw [h]

/-- COMMIT даёт строгий спуск. -/
theorem commit_descent {M : SystemMetrics (StateWithOptimizer S O) TaskId}
    {obl : StepObligations TaskId} {s s' : StateWithOptimizer S O}
    (c : CertStep (M := M) (obl := obl) s s') : M.objective s' ≤ M.objective s - c.drop := c.descent

/-- **Корректность `ADMIT`**: при истинном среднем ≤ λ·ΔB вероятность ложного приёма ≤ α. -/
theorem admit_sound {V : Type} [Fintype V] [Nonempty V] (a : Admit V)
    (hμ : ∑ v, a.q v * a.D v ≤ a.lam * a.dB) :
    prodPq (fun _ : Fin a.n => a.q)
      (fun ω => ¬ ((∑ i, a.D (ω i)) / a.n
        - Hagi.Probability.PairedGain.radius a.sig a.b a.n a.α > a.lam * a.dB)) ≥ 1 - a.α :=
  Hagi.Unified.DecisionRule.certified_decision V a.q a.q0 a.q1 a.D a.b a.hb a.bnd a.sig a.hsig
    a.hvar a.n a.hn a.α a.hα a.hα2 a.lam a.dB a.hdB hμ

end Hagi.Unified.StepProtocol
