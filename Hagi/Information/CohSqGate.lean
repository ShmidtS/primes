/-
Copyright (c) 2026 HAGI_v2 authors.
-/
import Mathlib
open scoped BigOperators
namespace Hagi.Information.CohSqGate
/-- Когерентность (квадрат): `cohSq(x) = (Σ|x|)² / (n·Σ x²)`; по Коши `≤ 1`, равенство при
равных модулях; `1/n` при одном ненулевом элементе. -/
noncomputable def cohSq {n : Type} [Fintype n] (x : n → ℝ) : ℝ :=
  (∑ i, |x i|) ^ 2 / ((Fintype.card n : ℝ) * ∑ i, x i ^ 2)

theorem cohSq_le_one {n : Type} [Fintype n] [Nonempty n] (x : n → ℝ) : cohSq x ≤ 1 := by
  unfold cohSq
  have hkey : (∑ i, |x i|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i, x i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |x i|)
    simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, one_pow, sq_abs,
      mul_one] using h
  by_cases h : (∑ i, x i ^ 2) = 0
  · have h0 : ∀ i, x i = 0 := fun i => pow_eq_zero_iff two_ne_zero |>.mp
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i)) |>.mp h i (Finset.mem_univ i))
    simp [h0]
  · have hn : (0 : ℝ) < Fintype.card n * ∑ i, x i ^ 2 :=
      mul_pos (by exact_mod_cast Fintype.card_pos)
        (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) (fun e => h e.symm))
    exact (div_le_one hn).2 hkey

theorem cohSq_flat {n : Type} [Fintype n] [Nonempty n] (x : n → ℝ) (c : ℝ) (hx : ∀ i, x i = c)
    (hc : c ≠ 0) : cohSq x = 1 := by
  unfold cohSq
  have e1 : (∑ i, |x i|) = (Fintype.card n : ℝ) * |c| := by
    calc (∑ i, |x i|) = ∑ _i : n, |c| := Finset.sum_congr rfl fun i _ => by simp only [hx i]
      _ = (Fintype.card n : ℝ) * |c| := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have e2 : (∑ i, x i ^ 2) = (Fintype.card n : ℝ) * c ^ 2 := by
    calc (∑ i, x i ^ 2) = ∑ _i : n, c ^ 2 := Finset.sum_congr rfl fun i _ => by simp only [hx i]
      _ = (Fintype.card n : ℝ) * c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [e1, e2, mul_pow]
  have hcard : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt Fintype.card_pos
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp; rw [sq_abs]

end Hagi.Information.CohSqGate
