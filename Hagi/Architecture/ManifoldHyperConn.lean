/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic
import Hagi.Core.ErrorProp
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Manifold hyper-connectivity: doubly stochastic mixing is an L2 contraction

The mHC residual stream mixes tokens through doubly stochastic
matrices (Birkhoff-style convex mixing). This file certifies:

* `IsRowStochastic` / `IsDoublyStochastic` — the premise-form
  hypotheses (nonneg entries; row sums 1; column sums 1).
* `doublyStochastic_sq_le` — MAIN: `‖M x‖₂² ≤ ‖x‖₂²`, by the
  Jensen/Cauchy argument: each output coordinate is a convex
  combination (per-row weighted Cauchy–Schwarz, Mathlib canon
  `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`), and the column-sum
  property redistributes exactly `Σⱼ xⱼ²` back.
* `rowStochastic_opNorm_le_one` — the ℓ∞ operator norm of a
  row-stochastic matrix is ≤ 1 (row sums alone suffice); this is
  the same scoped operator-norm instance consumed by
  `Hagi.Core.propagate_bound_contractive`.
* `mhc_stack_no_growth` — a depth-L stack of doubly stochastic
  mixing layers with zero fresh residual propagates no error
  growth: `‖propagate L δ₀‖ ≤ ‖δ₀‖`, delegating to the EXISTING
  `Hagi.Core.propagate_bound_contractive` at ρ = 0.

Honest boundary: `M` is a HYPOTHESIS, not a construction — Sinkhorn
balancing (which produces doubly stochastic approximations) is not
needed and not claimed. The bound is tight: permutation matrices
are doubly stochastic and give equality. A row-stochastic-only
matrix can expand L2 (mass concentration), so the column-sum
premise is load-bearing.
-/

set_option linter.style.header false

open scoped Matrix Matrix.Norms.Operator NNReal

namespace Hagi.Architecture.ManifoldHyperConn

variable {n : Type*} [Fintype n]

/-- Row-stochastic: nonnegative entries, each row sums to 1. -/
def IsRowStochastic (M : Matrix n n ℝ) : Prop :=
  (∀ i j : n, 0 ≤ M i j) ∧ ∀ i : n, ∑ j, M i j = 1

/-- Doubly stochastic: row-stochastic AND each column sums to 1. -/
def IsDoublyStochastic (M : Matrix n n ℝ) : Prop :=
  IsRowStochastic M ∧ ∀ j : n, ∑ i, M i j = 1

/-- MAIN: a doubly stochastic matrix contracts L2 —
`Σᵢ (M x)ᵢ² ≤ Σⱼ xⱼ²`. Jensen/Cauchy per row (convex combination of
squares dominates the square of the convex combination), column
sums redistribute the mass exactly. -/
theorem doublyStochastic_sq_le (M : Matrix n n ℝ)
    (hM : IsDoublyStochastic M) (x : n → ℝ) :
    ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2 := by
  obtain ⟨⟨hnn, hrow⟩, hcol⟩ := hM
  have hrowle : ∀ i : n,
      (M *ᵥ x) i ^ 2 ≤ ∑ j, M i j * x j ^ 2 := by
    intro i
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset n)
      (f := fun j => M i j) (g := fun j => M i j * x j ^ 2)
      (r := fun j => M i j * x j)
      (fun j _ => hnn i j) (fun j _ => mul_nonneg (hnn i j) (sq_nonneg _))
      (fun j _ => le_of_eq (by ring))
    have hMx : (M *ᵥ x) i = ∑ j, M i j * x j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hMx]
    rw [hrow i] at h
    simpa using h
  calc ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ i, ∑ j, M i j * x j ^ 2 :=
        Finset.sum_le_sum (fun i _ => hrowle i)
    _ = ∑ j, ∑ i, M i j * x j ^ 2 := Finset.sum_comm
    _ = ∑ j, x j ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_mul, hcol j, one_mul]

/-- The ℓ∞ operator norm of a row-stochastic matrix is ≤ 1 (row
sums suffice; nonnegativity makes the absolute row sum equal the
row sum). Same scoped operator-norm instance as
`Hagi.Core.ErrorProp`. -/
theorem rowStochastic_opNorm_le_one (M : Matrix n n ℝ)
    (hM : IsRowStochastic M) :
    ‖M‖ ≤ 1 := by
  obtain ⟨hnn, hrow⟩ := hM
  rw [Matrix.linfty_opNorm_def]
  have hsumN : ∀ i : n, (∑ j, ‖M i j‖₊ : ℝ≥0) = 1 := by
    intro i
    have hcoe : ((∑ j, ‖M i j‖₊ : ℝ≥0) : ℝ) = 1 := by
      have h1 : ∀ j : n, ((‖M i j‖₊ : ℝ≥0) : ℝ) = |M i j| := fun j => by simp
      rw [NNReal.coe_sum, Finset.sum_congr rfl (fun j _ => h1 j),
        Finset.sum_congr rfl (fun j _ => abs_of_nonneg (hnn i j)), hrow i]
    exact Subtype.ext hcoe
  exact le_trans (by exact_mod_cast Finset.sup_le (fun i _ => le_of_eq (hsumN i)))
    (by norm_num)

/-- Corollary: a depth-L stack of doubly stochastic mixing layers
with zero fresh residual propagates NO error growth — the mHC stack
satisfies the existing contractive telescope bound
`Hagi.Core.propagate_bound_contractive` at ρ = 0:
`‖propagate L δ₀‖ ≤ ‖δ₀‖`. -/
theorem mhc_stack_no_growth {n : Type*} [Fintype n] [DecidableEq n]
    (L : List (Matrix n n ℝ × (n → ℝ))) (δ₀ : n → ℝ)
    (hM : ∀ p ∈ L, IsDoublyStochastic p.1)
    (hres : ∀ p ∈ L, p.2 = 0) :
    ‖Hagi.Core.propagate L δ₀‖ ≤ ‖δ₀‖ := by
  have h := Hagi.Core.propagate_bound_contractive (0:ℝ) L δ₀
    (fun p hp => rowStochastic_opNorm_le_one p.1 (hM p hp).1)
    (fun p hp => by rw [hres p hp]; exact norm_zero.le)
  simpa using h

section MHCLite

/-- **mHC-lite: смесь матриц перестановок (многогранник Биркгофа).**
`M(w) = Σ_p α_p(w)·P(σ_p)` с `α = softmax(w)` — выпуклая комбинация матриц перестановок.
Дважды стохастична ТОЧНО за один прямой проход: без Sinkhorn-итераций. -/
noncomputable def mhcLite {m : ℕ} (w : Fin m → ℝ) {n : Type} [Fintype n] [DecidableEq n]
    (σs : Fin m → Equiv.Perm n) : Matrix n n ℝ :=
  fun i j => (∑ p, (Real.exp (w p) / ∑ q, Real.exp (w q)) * (Equiv.Perm.permMatrix ℝ (σs p)) i j)

theorem mhcLite_nonneg {m : ℕ} (w : Fin m → ℝ) {n : Type} [Fintype n] [DecidableEq n]
    (σs : Fin m → Equiv.Perm n) (i j : n) : 0 ≤ mhcLite w σs i j := by
  unfold mhcLite
  exact Finset.sum_nonneg fun p _ => mul_nonneg (div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun q _ => Real.exp_nonneg _))
    (by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, ite_nonneg, zero_le_one])

theorem permMatrix_row_sum {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) (i : n) :
    ∑ j, (Equiv.Perm.permMatrix ℝ σ) i j = 1 := by
  unfold Equiv.Perm.permMatrix PEquiv.toMatrix
  simp

theorem permMatrix_col_sum {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) (j : n) :
    ∑ i, (Equiv.Perm.permMatrix ℝ σ) i j = 1 := by
  unfold Equiv.Perm.permMatrix PEquiv.toMatrix
  rw [Finset.sum_eq_single (Equiv.symm σ j)]
  · simp
  · intro b _ hb
    have : σ b ≠ j := fun h => hb ((Equiv.symm_apply_apply σ b).symm.trans (congrArg (Equiv.symm σ) h))
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **MAIN: mHC-lite дважды стохастична точно** (softmax-веса неотрицательны и суммируются в 1;
каждая `P(σ_p)` дважды стохастична; выпуклая комбинация сохраняет суммы строк/столбцов). -/
theorem mhcLite_doubly_stochastic {m : ℕ} (w : Fin m → ℝ) {n : Type} [Fintype n] [DecidableEq n]
    (σs : Fin m → Equiv.Perm n) (hm : 0 < m) : IsDoublyStochastic (mhcLite w σs) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hα : ∑ p, (Real.exp (w p) / ∑ q, Real.exp (w q)) = 1 := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun q _ => Real.exp_pos (w q)) hne).ne'
  have hswap : ∀ (i j : n), True := fun i j => trivial
  refine ⟨⟨fun i j => mhcLite_nonneg w σs i j, fun i => ?_⟩, fun j => ?_⟩
  · unfold mhcLite
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm]
    simp only [permMatrix_row_sum, mul_one]
    exact hα
  · unfold mhcLite
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm]
    simp only [permMatrix_col_sum, mul_one]
    exact hα

end MHCLite

end Hagi.Architecture.ManifoldHyperConn
