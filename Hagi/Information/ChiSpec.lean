/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Information.ErankKantorovich
open scoped BigOperators
namespace Hagi.Information.ChiSpec
/-!
# Спектральная концентрация χ = m·Σλ²/(Σλ)²
Клип в `chi_spec` (`optimal_lm.py`) математически избыточен: обе границы — теоремы.
-/

/-- Спектральная концентрация: `χ = m·Σλ²/(Σλ)²`. -/
noncomputable def chi (m : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ((m : ℝ) * ∑ i, lam i ^ 2) / (∑ i, lam i) ^ 2

/-- **Верхняя граница `χ ≤ m`**: для неотрицательного спектра `Σλ² ≤ (Σλ)²`. -/
theorem chi_le_m (m : ℕ) (hm : 0 < m) (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i) :
    chi m lam ≤ (m : ℝ) := by
  unfold chi
  have h2 : ∑ i, lam i ^ 2 ≤ (∑ i, lam i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hl i)
  have hs : 0 < (∑ i, lam i) ^ 2 := sq_pos_of_pos hpos
  calc ((m : ℝ) * ∑ i, lam i ^ 2) / (∑ i, lam i) ^ 2
      ≤ ((m : ℝ) * (∑ i, lam i) ^ 2) / (∑ i, lam i) ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))
          (le_of_lt hs)
    _ = (m : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt hs)

/-- Коши на носителе: если `λ = 0` вне `S`, то `(Σλ)² ≤ |S|·Σλ²`. -/
theorem sq_sum_le_card_mul_sq_sum (S : Finset (Fin n)) (lam : Fin n → ℝ)
    (hs : ∀ i ∉ S, lam i = 0) :
    (∑ i, lam i) ^ 2 ≤ (S.card : ℝ) * ∑ i, lam i ^ 2 := by
  have hsum1 : ∑ i, lam i = ∑ i ∈ S, lam i :=
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ h => hs i h)).symm
  have hsum2 : ∑ i, lam i ^ 2 = ∑ i ∈ S, lam i ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ h => by rw [hs i h]; ring)).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) lam
  rw [hsum1, hsum2]
  calc (∑ i ∈ S, lam i) ^ 2 ≤ ((∑ i ∈ S, ((1:ℝ) * lam i)) ^ 2) := by
        apply le_of_eq; congr 1; apply Finset.sum_congr rfl; intro i _; ring_nf
    _ ≤ (∑ i ∈ S, (1:ℝ) ^ 2) * ∑ i ∈ S, lam i ^ 2 := hcs
    _ = (S.card : ℝ) * ∑ i ∈ S, lam i ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Нижняя граница `1 ≤ χ`** при носителе размера `|S| ≤ m`: `χ ≥ m/|S| ≥ 1`. -/
theorem one_le_chi (m : ℕ) (S : Finset (Fin n)) (hS : S.card ≤ m)
    (lam : Fin n → ℝ) (hs : ∀ i ∉ S, lam i = 0) (hpos : 0 < ∑ i, lam i) :
    (1 : ℝ) ≤ chi m lam := by
  unfold chi
  have hs0 : 0 < (S.card : ℝ) := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · exfalso
      have : S = ∅ := Finset.card_eq_zero.mp h
      rw [Finset.sum_eq_zero (fun i _ => hs i (by rw [this]; simp))] at hpos
      simp at hpos
    · exact Nat.cast_pos.mpr h
  have hq : 0 < (∑ i, lam i) ^ 2 := sq_pos_of_pos hpos
  have hk := sq_sum_le_card_mul_sq_sum S lam hs
  have hm : (0:ℝ) < m := lt_of_lt_of_le hs0 (Nat.cast_le.mpr hS)
  have h1 : ((S.card : ℝ) * ∑ i, lam i ^ 2) / (∑ i, lam i) ^ 2 ≥ 1 := by
    rw [ge_iff_le, le_div_iff₀ hq, one_mul]
    calc (∑ i, lam i) ^ 2 ≤ (S.card : ℝ) * ∑ i, lam i ^ 2 := hk
      _ ≤ (S.card : ℝ) * ∑ i, lam i ^ 2 := le_rfl
  have h2 : (m : ℝ) * ∑ i, lam i ^ 2 ≥ (S.card : ℝ) * ∑ i, lam i ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  apply (le_div_iff₀ hq).mpr
  nlinarith [h2, hq]

end Hagi.Information.ChiSpec
