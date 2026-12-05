import Mathlib.Tactic
import Hagi.Unified.BypassBoost

/-!
# BypassBoostCalib — калибровка буста байпаса по Clopper–Pearson (аудит B.4)

Код фиксировал `eps = 1e-3` при счётчиках `n = 3..6` — сверхуверенный буст (KL-избыток
2–3.7 нат). Честный допуск — Clopper–Pearson при нуле отказов:
`ε_w(n) = 1 − δ^{1/(n+1)}` (`ZeroFailureCert.zero_failure_prob`, HAGI_v2 d6c8284).

* `cp_eps_pos`, `cp_eps_lt_one`: `ε_w(n) ∈ (0, 1)` для `δ ∈ (0,1)`.
* `cp_eps_antitone_n`: `ε_w` **убывает** по `n` (больше наблюдений — меньше допуск).
* `boostFor_antitone`: буст `β*(ε)` не возрастает по `ε` — при малых `n` (большой `ε_w`)
  буст автоматически меньше, чем при фиксированном `1e-3`.
* `cp_boost_le_fixed`: если `ε₀ ≤ ε_w(n)`, то `β*(ε_w(n)) ≤ β*(ε₀)` — фиксированный
  `1e-3` при малых `n` **завышает** буст относительно CP-допуска.
-/

namespace Hagi.Unified.BypassBoostCalib

open Hagi.Unified Hagi.Unified.BypassBoost

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Clopper–Pearson допуск при нуле отказов: `ε_w(n) = 1 − δ^{1/(n+1)}`. -/
noncomputable def cpEps (δ : ℝ) (n : ℕ) : ℝ := 1 - δ ^ (1 / ((n : ℝ) + 1))

theorem cp_eps_pos (δ : ℝ) (n : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < cpEps δ n := by
  unfold cpEps
  have h : δ ^ (1 / ((n : ℝ) + 1)) < δ ^ (0:ℝ) :=
    (Real.rpow_lt_rpow_left_iff_of_base_lt_one hδ0 hδ1).2 (by positivity)
  rw [Real.rpow_zero] at h
  linarith

theorem cp_eps_lt_one (δ : ℝ) (n : ℕ) (hδ0 : 0 < δ) : cpEps δ n < 1 := by
  unfold cpEps
  have h : 0 < δ ^ (1 / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hδ0 _

  linarith

/-- `ε_w` убывает по `n`: больше наблюдений без отказов — меньше допуск. -/
theorem cp_eps_antitone_n (δ : ℝ) (m n : ℕ) (hmn : m ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    cpEps δ n ≤ cpEps δ m := by
  unfold cpEps
  have hm' : ((m : ℝ) + 1) ≤ ((n : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hmn 1
  have hexp : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hm'
  have h : δ ^ (1 / ((m : ℝ) + 1)) ≤ δ ^ (1 / ((n : ℝ) + 1)) :=
    (Real.rpow_le_rpow_left_iff_of_base_lt_one hδ0 hδ1).2 hexp
  linarith

/-- **Буст не возрастает по допуску** (при положительных массах). -/
theorem boostFor_antitone (ℓ : V → ℝ) (S : Finset V) (ε₁ ε₂ : ℝ)
    (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h2 : ε₂ < 1)
    (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    boostFor ℓ S ε₂ ≤ boostFor ℓ S ε₁ := by
  unfold boostFor
  have h1' : 0 < ε₁ * mass ℓ S := mul_pos h1 hS
  have h2' : 0 < ε₂ * mass ℓ S := mul_pos (lt_of_lt_of_le h1 h12) hS
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ h2' h1']
  have key : (1 - ε₂) * mass ℓ Sᶜ * (ε₁ * mass ℓ S)
      = (mass ℓ Sᶜ * mass ℓ S) * ((1 - ε₂) * ε₁) := by ring
  have key2 : (1 - ε₁) * mass ℓ Sᶜ * (ε₂ * mass ℓ S)
      = (mass ℓ Sᶜ * mass ℓ S) * ((1 - ε₁) * ε₂) := by ring
  rw [key, key2]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le hS.le)
  nlinarith

/-- **Фиксированный ε₀ при малых n завышает буст**: если `ε₀ ≤ ε_w(n)`, то
`β*(ε_w(n)) ≤ β*(ε₀)`. -/
theorem cp_boost_le_fixed (ℓ : V → ℝ) (S : Finset V) (δ ε₀ : ℝ) (n : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε₀) (hε : ε₀ ≤ cpEps δ n)
    (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    boostFor ℓ S (cpEps δ n) ≤ boostFor ℓ S ε₀ :=
  boostFor_antitone ℓ S ε₀ (cpEps δ n) hε0 hε (cp_eps_lt_one δ n hδ0) hS hC

end Hagi.Unified.BypassBoostCalib
