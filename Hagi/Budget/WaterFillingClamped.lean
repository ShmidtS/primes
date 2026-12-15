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
    · rw [ite_eq_left h]
      have := hper_act i h
      rw [hlin]; exact this
    · rw [ite_eq_right h]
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
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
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

/-- **Waterfill r* — минимакс-ремонт забывания (OmniHAGI v2 SafeQPRepairEngine).**
Забывание по домену `i` после ремонта `b_i`: `F_i(b) = f_i·e^{−κ b_i}` (убывает по `b_i`).
Минимакс `min_b max_i F_i(b)` при `Σ b = Σ b*`, `b ≥ 0` достигается waterfill'ом:
активные `f_i e^{−κ b*_i} = λ`, неактивные `b*_i = 0 ∧ f_i ≤ λ`. Тогда для любого `b`
с той же суммой `∃ i, λ ≤ f_i e^{−κ b_i}` — т.е. `max_i F_i(b) ≥ λ = max_i F_i(b*)`.
Для `[0.715, 0.285, 0, 0]` (4 домена): активны первые два, `f₃, f₄ ≤ λ`. -/
theorem waterfill_minimax_bound [Nonempty ι] (f : ι → ℝ) (kappa lam : ℝ) (hlam : 0 < lam)
    (hkappa : 0 < kappa) (bstar b : ι → ℝ)
    (hact : ∀ i, f i * Real.exp (-kappa * bstar i) = lam ∨ (bstar i = 0 ∧ f i ≤ lam))
    (hactive : ∃ i, f i * Real.exp (-kappa * bstar i) = lam)
    (hbudget : ∑ i, b i = ∑ i, bstar i)
    (hb : ∀ i, 0 ≤ b i) :
    ∃ i, lam ≤ f i * Real.exp (-kappa * b i) := by
  by_contra h
  push Not at h
  have hlt : ∀ i, f i * Real.exp (-kappa * b i) < lam := h
  have hstep : ∀ i, bstar i ≤ b i := by
    intro i
    rcases hact i with h | h
    · have hf : 0 < f i := by
        by_contra hf0
        have hfn : f i ≤ 0 := le_of_not_gt hf0
        have := mul_nonpos_of_nonpos_of_nonneg hfn (Real.exp_pos (-kappa * bstar i)).le
        rw [h] at this
        linarith
      have h1 : f i * Real.exp (-kappa * b i) < f i * Real.exp (-kappa * bstar i) := by
        rw [h]; exact hlt i
      have h2 : Real.exp (-kappa * b i) < Real.exp (-kappa * bstar i) := by
        by_contra h2n
        have h2le : Real.exp (-kappa * bstar i) ≤ Real.exp (-kappa * b i) := le_of_not_gt h2n
        have := mul_le_mul_of_nonneg_left h2le hf.le
        linarith
      have h3 : -kappa * b i < -kappa * bstar i := Real.exp_lt_exp.mp h2
      have hk' : kappa > 0 := hkappa
      nlinarith
    · rw [h.1]; exact hb i
  -- если все b i = bstar i — противоречие с hlt для активного или с бюджетом при b > 0
  have hstrict : ∃ i, bstar i < b i := by
    by_contra hno
    push Not at hno
    have heq : ∀ i, b i = bstar i := fun i => le_antisymm (hno i) (hstep i)
    have hall : ∀ i, f i * Real.exp (-kappa * bstar i) < lam := by
      intro i
      rw [← heq i]; exact hlt i
    obtain ⟨i1, h1⟩ := hactive
    have := hall i1
    rw [h1] at this
    linarith
  obtain ⟨i0, hi0⟩ := hstrict
  have hsum_lt : (∑ i, bstar i) < (∑ i, b i) :=
    Finset.sum_lt_sum (fun i _ => hstep i) ⟨i0, Finset.mem_univ i0, hi0⟩
  linarith

end Hagi.Budget
