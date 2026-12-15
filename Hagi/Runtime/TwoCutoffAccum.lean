/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false

namespace Hagi.Runtime.TwoCutoffAccum

/-! # TwoCutoffAccum — целочисленный суб-сеточный аккумулятор (двухмасштабное отсечение)

Вес хранится как целое `W` в квантах `u` (ULP); суб-сеточный остаток — целое `acc` в
масштабе `u / b`. Шаг добавляет `r` (целое в масштабе `u / b`) и сбрасывает в `W` целое число
квантов, оставляя `acc' = (acc + r) % b`. Инвариант `W · b + acc` растёт ровно на `r`:
малые шаги не теряются (округление BF16 теряло бы их все). -/

/-- Один шаг: `(W, acc) ↦ (W + (acc + r)/b, (acc + r) % b)`. -/
def step (b : ℤ) (r : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + (p.2 + r) / b, (p.2 + r) % b)

/-- **Сохранение суммы** (в масштабе `u/b`): `W·b + acc` растёт ровно на `r`. -/
theorem step_invariant (b : ℤ) (r : ℤ) (p : ℤ × ℤ) (_hb : b ≠ 0) :
    (step b r p).1 * b + (step b r p).2 = p.1 * b + p.2 + r := by
  unfold step
  have hk : b * ((p.2 + r) / b) + (p.2 + r) % b = p.2 + r := by
    rw [Int.emod_def]; ring
  linarith [hk]

/-- **Ограниченность**: при `0 < b` после шага `0 ≤ acc < b`. -/
theorem step_acc_bound (b : ℤ) (r : ℤ) (p : ℤ × ℤ) (hb : 0 < b) :
    0 ≤ (step b r p).2 ∧ (step b r p).2 < b := by
  unfold step
  exact ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩

/-- После `n` одинаковых малых шагов `r`: `W·b + acc = W₀·b + acc₀ + n·r` — ни один шаг не
  потерян (наивное округление теряло бы шаги меньше ULP). -/
theorem iterate_invariant (b : ℤ) (r : ℤ) (p : ℤ × ℤ) (n : ℕ) (hb : b ≠ 0) :
    ((step b r)^[n] p).1 * b + ((step b r)^[n] p).2 = p.1 * b + p.2 + n * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_invariant b r _ hb]
    have h := congrArg (fun x : ℤ => x + r) ih
    push_cast at h ⊢
    nlinarith

end Hagi.Runtime.TwoCutoffAccum
