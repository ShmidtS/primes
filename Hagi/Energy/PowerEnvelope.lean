/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# PowerEnvelope — energy-optimal clock frequency under `P ∝ f²` throttling

`Hagi.Energy.Landauer` prices a write in bits. At the die level a dynamic cost
appears: dynamic power `α C f²` plus static power `P_s` paid for `1/f` per op:

  E(f) = α C f + P_s / f,   f > 0

By AM-GM `E(f) ≥ 2 √ (α C P_s)`, with equality iff `f = √P_s / √(α C)`.
-/

namespace Hagi.Energy.PowerEnvelope

/-- Energy per op: dynamic `α C f` plus static `P_s / f`. -/
noncomputable def opEnergy (α C Ps f : ℝ) : ℝ := α * C * f + Ps / f

/-- Key identity: `E(f) = 2 √(αC P_s) + (√(αC) f − √P_s)² / f`. -/
theorem opEnergy_eq_add_sq_div (α C Ps f : ℝ) (hC : 0 < α * C) (hPs : 0 < Ps) (hf : 0 < f) :
    opEnergy α C Ps f =
      2 * Real.sqrt (α * C * Ps) + (Real.sqrt (α * C) * f - Real.sqrt Ps) ^ 2 / f := by
  have hs : Real.sqrt (α * C) * Real.sqrt Ps = Real.sqrt (α * C * Ps) :=
    (Real.sqrt_mul (le_of_lt hC) Ps).symm
  have hA2 : Real.sqrt (α * C) ^ 2 = α * C := Real.sq_sqrt (le_of_lt hC)
  have hB2 : Real.sqrt Ps ^ 2 = Ps := Real.sq_sqrt (le_of_lt hPs)
  rw [opEnergy, ← hs]
  field_simp
  nlinarith

/-- **Lower envelope (AM-GM)**: `E(f) ≥ 2 √ (αC P_s)` for all `f > 0`. -/
theorem opEnergy_ge_two_sqrt (α C Ps f : ℝ) (hC : 0 < α * C) (hPs : 0 < Ps) (hf : 0 < f) :
    2 * Real.sqrt (α * C * Ps) ≤ opEnergy α C Ps f := by
  rw [opEnergy_eq_add_sq_div α C Ps f hC hPs hf]
  have : 0 ≤ (Real.sqrt (α * C) * f - Real.sqrt Ps) ^ 2 / f := div_nonneg (sq_nonneg _) (le_of_lt hf)
  linarith

/-- **The optimum is attained** at `f* = √P_s / √(αC)`. -/
theorem opEnergy_eq_two_sqrt_at_opt (α C Ps : ℝ) (hC : 0 < α * C) (hPs : 0 < Ps) :
    opEnergy α C Ps (Real.sqrt Ps / Real.sqrt (α * C)) = 2 * Real.sqrt (α * C * Ps) := by
  have hf : 0 < Real.sqrt Ps / Real.sqrt (α * C) := by positivity
  rw [opEnergy_eq_add_sq_div α C Ps _ hC hPs hf]
  have hcancel : Real.sqrt (α * C) * (Real.sqrt Ps / Real.sqrt (α * C)) = Real.sqrt Ps := by
    field_simp
  rw [hcancel]
  simp

/-- **Uniqueness of the optimum**: equality iff `f = √P_s / √(αC)`. -/
theorem opEnergy_eq_two_sqrt_iff (α C Ps f : ℝ) (hC : 0 < α * C) (hPs : 0 < Ps) (hf : 0 < f) :
    opEnergy α C Ps f = 2 * Real.sqrt (α * C * Ps) ↔ f = Real.sqrt Ps / Real.sqrt (α * C) := by
  rw [opEnergy_eq_add_sq_div α C Ps f hC hPs hf]
  constructor
  · intro heq
    have h0 : (Real.sqrt (α * C) * f - Real.sqrt Ps) ^ 2 / f = 0 := by
      linear_combination heq
    have hs : (Real.sqrt (α * C) * f - Real.sqrt Ps) ^ 2 = 0 := by
      rw [div_eq_iff hf.ne'] at h0; simpa using h0
    have hz : Real.sqrt (α * C) * f = Real.sqrt Ps := by
      have hnn := sq_nonneg (Real.sqrt (α * C) * f - Real.sqrt Ps)
      have hd : Real.sqrt (α * C) * f - Real.sqrt Ps = 0 := by nlinarith [sq_nonneg (Real.sqrt (α * C) * f - Real.sqrt Ps)]
      linarith
    rw [eq_div_iff (by positivity)]
    rw [← hz]; ring
  · intro hfe
    have hcancel : Real.sqrt (α * C) * (Real.sqrt Ps / Real.sqrt (α * C)) = Real.sqrt Ps := by
      field_simp
    rw [hfe, hcancel]
    simp

end Hagi.Energy.PowerEnvelope
