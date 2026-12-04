/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# OrbitInvariant — O(n)-орбита промежуточного слоя даёт тождественную функцию

DAG-переиспользование эквивалентных состояний (схема 3): два набора весов `(W₂, W₁)` и
`(W₂ Qᵀ, Q W₁)` с ортогональной `Q` задают одну и ту же функцию — «калибровочная орбита»
O(n). Поиск/оценку на орбите достаточно выполнять один раз; поворот Адамара `H D_s` —
частный случай. Для произвольного числа слоёв — композицией.
-/

namespace Hagi.Model.OrbitInvariant

open Matrix

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]

omit [Fintype k] in
/-- Композициия двух слоёв инвариантна к вставке ортогональной пары `Qᵀ … Q` в разрез. -/
theorem two_layer_orbit (W₂ : Matrix k n ℝ) (W₁ : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (hQ : Qᵀ * Q = 1) (x : m → ℝ) :
    (W₂ * Qᵀ) *ᵥ ((Q * W₁) *ᵥ x) = W₂ *ᵥ (W₁ *ᵥ x) := by
  have hinv : Qᵀ * Q = 1 := hQ
  have h1 : (W₂ * Qᵀ) * (Q * W₁) = W₂ * W₁ := by
    calc (W₂ * Qᵀ) * (Q * W₁) = W₂ * (Qᵀ * (Q * W₁)) := Matrix.mul_assoc _ _ _
      _ = W₂ * ((Qᵀ * Q) * W₁) := by congr 1; exact (Matrix.mul_assoc Qᵀ Q W₁).symm
      _ = W₂ * W₁ := by rw [hinv, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1]

omit [Fintype k] in
/-- Двухслойная функция потерь на любой точке одинакова вдоль орбиты. -/
theorem loss_invariant (W₂ : Matrix k n ℝ) (W₁ : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (hQ : Qᵀ * Q = 1) (ℓ : (k → ℝ) → ℝ) (x : m → ℝ) :
    ℓ ((W₂ * Qᵀ) *ᵥ ((Q * W₁) *ᵥ x)) = ℓ (W₂ *ᵥ (W₁ *ᵥ x)) := by
  rw [two_layer_orbit W₂ W₁ Q hQ x]

end Hagi.Model.OrbitInvariant
