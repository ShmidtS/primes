import Mathlib.Tactic
import Hagi.Cert.Core

/-!
# CommitLog — минимальный журнал коммитов и ROLLBACK-инвариант

Протокол шага: `PROPOSE → CERTIFY → ADMIT → Decision(COMMIT | HOLD | ROLLBACK) → LOG`.
`StateWithOptimizer` + `HoldStep.optimizer_state_fixed` уже дают «HOLD не трогает
`(θ, m, v, t)`». Здесь — вторая половина: журнал committed-состояний и две теоремы.

- `COMMIT s`: лог растёт на `s`; все прежние committed остаются префиксом.
- `ROLLBACK k`: лог обрезается до `k` committed; результат — префикс старого лога,
  значит каждый оставшийся state был реально committed (никаких «неподтверждённых»
  состояний после отката).
- `HOLD`: лог не меняется (нет записи); неизменность `(θ, m, v, t)` —
  `StateWithOptimizer` + `HoldStep.optimizer_state_fixed` (Core.lean).
-/

namespace Hagi.Cert.CommitLog

variable {S O : Type*}

/-- Журнал: список committed-состояний (старейший первым). -/
abbrev Log (S : Type*) := List S

/-- `COMMIT`: дописать состояние в конец. -/
def commit (l : Log S) (s : S) : Log S := l ++ [s]

/-- `ROLLBACK k`: обрезать до ПЕРВЫХ `k` committed (откат к снимку № `k`). -/
def rollback (l : Log S) (k : ℕ) : Log S := l.take k

theorem commit_length (l : Log S) (s : S) : (commit l s).length = l.length + 1 := by
  simp [commit]

/-- **COMMIT сохраняет префикс**: старый лог — префикс нового. -/
theorem commit_prefix (l : Log S) (s : S) : l <+: commit l s := by
  simp [commit]

/-- **ROLLBACK возвращает префикс**: `rollback l k` — префикс `l`. -/
theorem rollback_prefix (l : Log S) (k : ℕ) : rollback l k <+: l := by
  unfold rollback
  exact List.take_prefix k l

/-- Каждый state после ROLLBACK был committed раньше (принадлежит старому логу). -/
theorem rollback_mem_of_mem (l : Log S) (k : ℕ) (s : S)
    (h : s ∈ rollback l k) : s ∈ l := by
  unfold rollback at h
  exact List.mem_of_mem_take h

/-- ROLLBACK не длиннее исходного лога. -/
theorem rollback_length_le (l : Log S) (k : ℕ) : (rollback l k).length ≤ l.length := by
  simp [rollback]

/-- Композиция «COMMIT затем ROLLBACK к длине до коммита» возвращает исходный лог. -/
theorem commit_rollback_cancel (l : Log S) (s : S) :
    rollback (commit l s) l.length = l := by
  rw [rollback, commit]
  exact List.take_left

end Hagi.Cert.CommitLog
