/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/-!
# Центрированный зазор ансамбля

- `exp_jensen`: неравенство Йенсена для exp.
- `gap_N_nonneg`: для центрированных экспертов z_a = z̄ + δ_a, Σ_a δ_a = 0,
  Gap_N = (1/N)Σ_a log Σ_v p_v·e^{δ_av} ≥ 0 — общая основа закона зазора N.
-/
open Finset Real InnerProductSpace

namespace Hagi.Ensemble

/-- Неравенство Йенсена для exp над вероятностью с конечным носителем:
exp(Σ p δ) ≤ Σ p·exp(δ) при p ≥ 0 и Σ p = 1. -/
theorem exp_jensen {V : Type} [Fintype V] (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : ∑ v, p v = 1) (δ : V → ℝ) :
    Real.exp (∑ v, p v * δ v) ≤ ∑ v, p v * Real.exp (δ v) := by
  have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
  have h := hconv.map_sum_le (t := (Finset.univ : Finset V)) (w := p) (p := δ)
    (fun v _ => hp v) (by simpa using hsum) (fun v _ => Set.mem_univ _)
  simpa [smul_eq_mul, Finset.mul_sum, ← Finset.sum_mul] using h

/-- **Зазор ансамбля из N экспертов неотрицателен**: при логитах
z_a = z̄ + δ_a и центрированных отклонениях (Σ_a δ_a v = 0)
Gap_N = (1/N)Σ_a log Σ_v p_v e^{δ_av} ≥ 0: неравенство Йенсена для каждого эксперта,
затем центрирование даёт Σ_a Σ_v p_v δ_av = 0. Основа общего случая N для
`Hagi.Ensemble.GapLaw` (случай N=2 — это `twoGap_nonneg`);
эмпирический вход — только центрирование. -/
theorem gap_N_nonneg {A V : Type} [Fintype A] [Fintype V] [Nonempty A] [Nonempty V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (δ : A → V → ℝ) (hcenter : ∀ v, ∑ a, δ a v = 0) :
    0 ≤ ∑ a, Real.log (∑ v, p v * Real.exp (δ a v)) / (Fintype.card A) := by
  have hkey : ∀ a : A, ∑ v, p v * δ a v ≤ Real.log (∑ v, p v * Real.exp (δ a v)) := by
    intro a
    have hj := exp_jensen p hp hsum (δ a)
    have hnn : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ p v * Real.exp (δ a v) :=
      fun v _ => mul_nonneg (hp v) (le_of_lt (Real.exp_pos (δ a v)))
    have hpos : 0 < ∑ v, p v * Real.exp (δ a v) := by
      refine Finset.sum_pos' hnn ?_
      obtain ⟨v, hv⟩ : ∃ v : V, 0 < p v := by
        by_contra hcon
        push Not at hcon
        have hle : ∑ v, p v ≤ 0 := Finset.sum_nonpos (fun v _ => hcon v)
        rw [hsum] at hle
        norm_num at hle
      exact ⟨v, Finset.mem_univ v, mul_pos hv (Real.exp_pos _)⟩
    have hlog := Real.log_le_log (Real.exp_pos (∑ v, p v * δ a v)) hj
    rwa [Real.log_exp] at hlog
  have hsumkey : ∑ a, ∑ v, p v * δ a v ≤ ∑ a, Real.log (∑ v, p v * Real.exp (δ a v)) :=
    Finset.sum_le_sum (fun a _ => hkey a)
  have hzero : ∑ a, ∑ v, p v * δ a v = 0 := by
    have hswap : ∑ a, ∑ v, p v * δ a v = ∑ v, ∑ a, p v * δ a v :=
      Finset.sum_comm (f := fun a v => p v * δ a v)
    rw [hswap]
    have hinner : ∀ v ∈ (Finset.univ : Finset V), ∑ a, p v * δ a v = p v * ∑ a, δ a v := by
      intro v _
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner]
    have hzero2 : ∀ v : V, p v * ∑ a, δ a v = 0 := by
      intro v
      rw [hcenter v]
      simp
    rw [Finset.sum_congr rfl (fun v _ => hzero2 v)]
    simp
  have hcard : (0:ℝ) < Fintype.card A := by positivity
  have hsplit : ∑ a, Real.log (∑ v, p v * Real.exp (δ a v)) / (Fintype.card A)
      = (∑ a, Real.log (∑ v, p v * Real.exp (δ a v))) / (Fintype.card A) :=
    (Finset.sum_div (Finset.univ : Finset A)
      (fun a => Real.log (∑ v, p v * Real.exp (δ a v))) (Fintype.card A)).symm
  rw [hsplit, le_div_iff₀ hcard]
  linarith


end Hagi.Ensemble
