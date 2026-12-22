/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
open scoped BigOperators

namespace Hagi.Optimization.PolarGramOpt
/-!
# Gram-оптимальная факторизация и галуа-сопряжённые головы
-/

/-- **Сложность Gram-факторизации против `3mm`.** При `m ≤ n` (`0 < m`): `2m²n + m³ ≤ 3n²m` —
Gram (сначала `YYᵀ` или `YᵀY` на меньшей стороне, `2·min²·max + min³` MAC) не дороже
трёх матричных умножений `3mm` (`3mn²`); равенство при `m = n`. -/
theorem gram_cost_le_3mm (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (2 : ℕ) * m * m * n + m * m * m ≤ 3 * n * n * m := by
  have h : (2 : ℕ) * m * n + m * m ≤ 3 * n * n := by
    calc (2 : ℕ) * m * n + m * m ≤ 2 * n * n + n * n := by gcongr
      _ = 3 * n * n := by ring
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.zero_le m), Nat.mul_comm]

/-- **Галуа-сопряжённые золотые сечения:** `φ = (1+√5)/2`, `φ̄ = (1−√5)/2`:
`φ + φ̄ = 1`, `φ·φ̄ = −1` — оба корня `x² − x − 1`; две головы с `|k·j| = φ/2` и `1/(2φ)`
реализуют сопряжённые представления над `ℚ(√5)` (H3, H4). -/
theorem phi_galois_conjugates :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let φbar : ℝ := (1 - Real.sqrt 5) / 2
    φ + φbar = 1 ∧ φ * φbar = -1 := by
  intro φ φbar
  have hs : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> dsimp [φ, φbar] <;> ring_nf <;> rw [hs] <;> ring

end Hagi.Optimization.PolarGramOpt
