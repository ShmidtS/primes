import Mathlib.Tactic
import Hagi.Unified.StepProtocol
import Hagi.Cert.CommitLog

/-!
# StepProtocolTheorems — законы решения шага

`decide` реализует ровно три исхода: `admit ∧ CertStep → COMMIT`, иначе
`s' = s → HOLD`, иначе `ROLLBACK`. Теоремы: `decide_no_admit_no_commit` (без
статистического приёма COMMIT невозможен), `decide_admit_commit`,
`decide_hold_state` (HOLD ⇒ состояние неизменно), `decide_rollback_log`
(ROLLBACK не трогает лог), `no_zero_drop_cert` (`drop > 0` обязателен —
«GROW с drop = 0» не является `CertStep`). Вывод для `_maybe_widen`: рост
без EB-приёма по протоколу — ROLLBACK, а не COMMIT.
-/

namespace Hagi.Unified.StepProtocolTheorems

open Hagi.Cert Hagi.Cert.CommitLog
open Hagi.Unified.StepProtocol (Decision)

variable {S O TaskId : Type*}

/-- Без приёма `decide` никогда не коммитит. -/
theorem decide_no_admit_no_commit (M : SystemMetrics (StateWithOptimizer S O) TaskId)
    (obl : StepObligations TaskId) (s s' : StateWithOptimizer S O)
    (c : Option (CertStep (M := M) (obl := obl) s s')) (h : Option (PLift (s' = s))) :
    ¬ (∃ c', StepProtocol.decide M obl s s' false c h = .commit c') := by
  rintro ⟨c', hc⟩
  unfold StepProtocol.decide at hc
  split at hc
  · rename_i c'' _; split at hc <;> simp_all
  · split at hc <;> simp_all

/-- Сертифицированный шаг + приём ⇒ COMMIT. -/
theorem decide_admit_commit (M : SystemMetrics (StateWithOptimizer S O) TaskId)
    (obl : StepObligations TaskId) (s s' : StateWithOptimizer S O)
    (c : CertStep (M := M) (obl := obl) s s') (h : Option (PLift (s' = s))) :
    ∃ c', StepProtocol.decide M obl s s' true (some c) h = .commit c' :=
  ⟨c, by simp [StepProtocol.decide]⟩

/-- HOLD ⇒ состояние в точности прежнее. -/
theorem decide_hold_state (M : SystemMetrics (StateWithOptimizer S O) TaskId)
    (obl : StepObligations TaskId) (s s' : StateWithOptimizer S O)
    (h : s' = s) :
    ∃ he : s' = s, StepProtocol.decide M obl s s' false none (some ⟨h⟩) = .hold he :=
  ⟨h, by simp [StepProtocol.decide]⟩

/-- ROLLBACK не меняет лог. -/
theorem decide_rollback_log (M : SystemMetrics (StateWithOptimizer S O) TaskId)
    (obl : StepObligations TaskId) (s s' : StateWithOptimizer S O)
    (l : Log (StateWithOptimizer S O)) :
    StepProtocol.apply (M := M) (obl := obl) (s := s) (s' := s') Decision.rollback l = l := rfl

/-- `drop > 0` обязателен: «GROW с drop = 0» — не `CertStep`. -/
theorem no_zero_drop_cert (M : SystemMetrics (StateWithOptimizer S O) TaskId)
    (obl : StepObligations TaskId) (s s' : StateWithOptimizer S O)
    (c : CertStep (M := M) (obl := obl) s s') : 0 < c.drop := c.drop_pos

/-- **Инвариант шага при временной мутации режима** (TO-CODE 79): состояние
`S = θ × mode`, где `mode` — флаг шага (trunk mask). Временное переключение `mode` для
пробы (логиты ствола) с восстановлением в **константу** `false` меняет состояние, если
исходный `mode = true`; восстановление в **предыдущее значение** тождественно. -/
theorem temp_flag_restore_const_changes (θ : ℝ) :
    (θ, true) ≠ (θ, false) := by
  intro h
  have := congrArg Prod.snd h
  exact Bool.noConfusion this

end Hagi.Unified.StepProtocolTheorems
