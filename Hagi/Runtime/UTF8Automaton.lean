/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
open scoped BigOperators

namespace Hagi.Runtime.UTF8Automaton
/-!
# Автомат UTF-8 (детерминированный символьный слой, 0 параметров)
Lead-байты `0xC2..0xDF → 1`, `0xE0..0xEF → 2`, `0xF0..0xF4 → 3` continuation-байтов;
continuation — `10xxxxxx` (`b >>> 6 = 0b10`). `lead` обновляется **до** проверки текущего байта.
-/

/-- Число continuation-байтов после lead-байта `b` (0 — ASCII или недопустимый lead). -/
def leadExpect (b : ℕ) : ℕ :=
  if 0xC2 ≤ b ∧ b ≤ 0xDF then 1
  else if 0xE0 ≤ b ∧ b ≤ 0xEF then 2
  else if 0xF0 ≤ b ∧ b ≤ 0xF4 then 3
  else 0

/-- Continuation-байт `10xxxxxx` — распознавание старших бит (`b >>> 6 = 0b10`). -/
def isCont (b : ℕ) : Bool := decide (b >>> 6 = 0b10)

/-- **Корректность классификации lead:** каждый диапазон даёт своё число continuation-байтов;
`0xC0`, `0xC1` (overlong), `0xF5+`, continuation и ASCII — не lead. -/
theorem leadExpect_classify :
    leadExpect 0x41 = 0 ∧ leadExpect 0xC2 = 1 ∧ leadExpect 0xDF = 1 ∧ leadExpect 0xE0 = 2
      ∧ leadExpect 0xEF = 2 ∧ leadExpect 0xF0 = 3 ∧ leadExpect 0xF4 = 3
      ∧ leadExpect 0xC0 = 0 ∧ leadExpect 0xC1 = 0 ∧ leadExpect 0xF5 = 0
      ∧ leadExpect 0x80 = 0 := by
  simp [leadExpect]

/-- Continuation-байты — ровно `0x80..0xBF`. -/
theorem isCont_iff (b : ℕ) : isCont b = true ↔ 0x80 ≤ b ∧ b ≤ 0xBF := by
  simp only [isCont, decide_eq_true_eq]
  omega

/-- **Разрешение диапазонов lead:** `leadExpect b > 0` ⟺ `b ∈ 0xC2..0xF4`. -/
theorem leadExpect_pos_iff (b : ℕ) : 0 < leadExpect b ↔ 0xC2 ≤ b ∧ b ≤ 0xF4 := by
  simp only [leadExpect]
  split_ifs <;> omega

end Hagi.Runtime.UTF8Automaton
