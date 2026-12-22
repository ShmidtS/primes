/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
open scoped BigOperators

namespace Hagi.Information.WreathCapacity
/-!
# Ёмкость векторной памяти со сплетением
`K` слотов из группы `G` плюс перестановка слотов: `|G|^K · K!` состояний.
-/

/-- **Ёмкость сплетения `G ≀ S_K`:** `|G^K × Perm(K)| = |G|^K · K!`; в битах —
`K·log₂|G| + log₂(K!)`. Для группы E8 (`|G| = 696 729 600`), `K = 16`: `≈ 514` бит. -/
theorem wreath_card {G : Type} [Fintype G] [DecidableEq G] {K : ℕ} :
    Fintype.card ((Fin K → G) × Equiv.Perm (Fin K))
      = (Fintype.card G) ^ K * (Fintype.card (Equiv.Perm (Fin K))) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- Ёмкость в битах: `log₂ (|G|^K · K!) = K·log₂|G| + log₂(K!)`. -/
theorem wreath_bits {G : Type} [Fintype G] [DecidableEq G] {K : ℕ} (hG : 1 < Fintype.card G)
    :
    Real.logb 2 ((Fintype.card ((Fin K → G) × Equiv.Perm (Fin K)) : ℕ) : ℝ)
      = K * Real.logb 2 (Fintype.card G) + Real.logb 2 (Nat.factorial K) := by
  rw [wreath_card, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.cast_mul, Nat.cast_pow]
  have hG0 : ((Fintype.card G : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Real.logb_mul (pow_ne_zero _ hG0) (by positivity), Real.logb_pow]
end Hagi.Information.WreathCapacity
