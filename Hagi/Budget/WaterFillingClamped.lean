/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Budget.WaterFilling

/-!
# WaterFillingClamped — KV-водонапорение с clamp: полная теорема оптимальности

`WaterFilling.waterfilling_bound` требует `∀ i, c i · exp(−κ b* i) = λ` — это несовместимо с
`b* i = 0` для неактивных (`c i ≤ λ`). Здесь смешанный случай: для каждого `i` либо
`c i · exp(−κ b* i) = λ` (активный), либо `b* i = 0` и `c i ≤ λ` (неактивный); тогда для любого
`b ≥ 0` с той же суммой `kvResidual b* ≤ kvResidual b`. Для неактивных `d = b ≥ 0` и
`c i e^{−κb} ≥ c i (1 − κb) ≥ c i − λκb` (т.к. `c i ≤ λ`, `b ≥ 0`); суммирование с `∑ d = 0`
даёт `resid b ≥ N_act·λ + ∑_{inact} c i = resid b*`. -/

namespace Hagi.Budget

open Finset

variable {ι : Type*} [Fintype ι]

theorem waterfilling_bound_clamped (c : ι → ℝ) (kappa : ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hkappa : 0 < kappa)
    (bstar b : ι → ℝ)
    (hact : ∀ i, c i * Real.exp (-kappa * bstar i) = lam ∨ (bstar i = 0 ∧ c i ≤ lam))
    (hbudget : ∑ i, b i = ∑ i, bstar i)
    (hb : ∀ i, 0 ≤ b i) (hcnonneg : ∀ i, 0 ≤ c i) :
    kvResidual c kappa bstar ≤ kvResidual c kappa b := by
  set d : ι → ℝ := fun i => b i - bstar i with hd
  have hsumd : ∑ i, d i = 0 := by
    simp only [hd]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero_of_eq hbudget
  -- per-position: активные — λ(1 − κd) ≤ …; неактивные — c i − λκ·d ≤ …
  have hper_act : ∀ i, c i * Real.exp (-kappa * bstar i) = lam →
      lam * (1 - kappa * d i) ≤ c i * Real.exp (-kappa * b i) := by
    intro i h
    have hsplit : -kappa * b i = -kappa * bstar i + (-kappa * d i) := by
      simp only [hd]; ring
    have hterm : c i * Real.exp (-kappa * b i) = lam * Real.exp (-kappa * d i) := by
      rw [hsplit, Real.exp_add, ← h]; ring
    have htan : (1:ℝ) + (-kappa * d i) ≤ Real.exp (-kappa * d i) := by
      have := Real.add_one_le_exp (-kappa * d i); linarith
    have hstep : lam * (1 + (-kappa * d i)) ≤ lam * Real.exp (-kappa * d i) :=
      mul_le_mul_of_nonneg_left htan hlam.le
    have hconv : lam * (1 - kappa * d i) = lam * (1 + (-kappa * d i)) := by ring
    rw [hconv, hterm]; exact hstep
  have hper_in : ∀ i, bstar i = 0 → c i ≤ lam →
      c i - lam * kappa * d i ≤ c i * Real.exp (-kappa * b i) := by
    intro i h0 hc
    have hd0 : d i = b i := by simp only [hd, h0, sub_zero]
    rw [hd0]
    have htan : (1:ℝ) - kappa * b i ≤ Real.exp (-kappa * b i) := by
      have := Real.add_one_le_exp (-kappa * b i); linarith
    have hci : 0 ≤ c i := hcnonneg i
    have h1 : c i * (1 - kappa * b i) ≤ c i * Real.exp (-kappa * b i) :=
      mul_le_mul_of_nonneg_left htan hci
    have h2 : c i * (kappa * b i) ≤ lam * (kappa * b i) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hkappa.le (hb i))
    nlinarith
  have hterm : ∀ i, (if c i * Real.exp (-kappa * bstar i) = lam then lam else c i)
      - lam * kappa * d i ≤ c i * Real.exp (-kappa * b i) := by
    intro i
    have hlin : lam - lam * kappa * d i = lam * (1 - kappa * d i) := by ring
    by_cases h : c i * Real.exp (-kappa * bstar i) = lam
    · rw [if_pos h]
      have := hper_act i h
      rw [hlin]; exact this
    · rw [if_neg h]
      rcases hact i with h' | ⟨h0, hc⟩
      · exact absurd h' h
      · have := hper_in i h0 hc
        nlinarith
  have hstar : kvResidual c kappa bstar =
      ∑ i, (if c i * Real.exp (-kappa * bstar i) = lam then lam else c i) := by
    unfold kvResidual
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : c i * Real.exp (-kappa * bstar i) = lam
    · rw [if_pos h, h]
    · rw [if_neg h]
      rcases hact i with h' | ⟨h0, hc⟩
      · exact absurd h' h
      · rw [h0]; simp
  rw [hstar]
  unfold kvResidual
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hterm i)
  unfold kvResidual at hle
  rw [Finset.sum_sub_distrib] at hle
  have hsumd' : ∑ i, lam * kappa * d i = 0 := by
    have hcongr : ∑ i, lam * kappa * d i = ∑ i, (lam * kappa) * d i :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [hcongr, ← Finset.mul_sum, hsumd, mul_zero]
  rw [hsumd'] at hle
  convert hle using 1 <;> ring

end Hagi.Budget
