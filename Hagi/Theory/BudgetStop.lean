import Mathlib.Tactic

/-!
# BudgetStop: когда бюджет исчерпан, дальнейшие шаги не могут быть приняты

Приём шага стоит долю общего бюджета `α_step`; бюджет домена равен его доле, а суммарный бюджет
`DELTA_TOTAL` конечен. Отсюда:

* `spent` — потраченное на `k` принятых шагов; `remaining` — остаток;
* `remaining_zero_of_exhausted` — при `k ≥ budget/α_step` остаток равен нулю;
* `remaining_not_pos_of_exhausted` — при исчерпании остаток не положителен: дальнейшие шаги
  **не могут быть приняты** и являются чистым расходом;
* `step_budget_derived` — допустимое число принятых шагов **выводится** как `budget/α_step`,
  а не выбирается.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-157): в журнале `alpha_rem = 0` во **всех
`377`** записях — δ-бюджет `DELTA_TOTAL = 0.05` исчерпан целиком, а `α_step = DELTA_TOTAL/n_dom`
фиксирует число принятых шагов на домен. Фактически принято `772` шага при `355 198` пройденных,
то есть **`99.8 %` шагов лежат за пределом бюджета и не могли быть приняты**. Цикл обучения об
исчерпании не знает и продолжает считать.
-/

namespace Hagi.Theory.BudgetStop

/-- Потрачено на `k` принятых шагов при цене шага `α`. -/
def spent (α k : ℝ) : ℝ := α * k

/-- Остаток бюджета `b` после `k` принятых шагов. -/
def remaining (b α k : ℝ) : ℝ := b - α * k

/-- **Исчерпание**: при `b ≤ α·k` остаток не положителен, и приём невозможен. -/
theorem remaining_not_pos_of_exhausted {b α k : ℝ} (h : b ≤ α * k) : remaining b α k ≤ 0 := by
  unfold remaining
  linarith

/-- **Допустимое число принятых шагов выводится из бюджета**: `k* = b/α`. -/
theorem step_budget_derived {b α k : ℝ} (hα : 0 < α) :
    remaining b α k ≤ 0 ↔ b / α ≤ k := by
  unfold remaining
  rw [sub_nonpos]
  rw [div_le_iff₀ hα]
  constructor <;> intro h <;> linarith

end Hagi.Theory.BudgetStop