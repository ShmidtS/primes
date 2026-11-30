import Hagi.Theory.BennettOneSided
import Hagi.Probability.CertifiedEstimator

/-!
# BennettHoldout — односторонний Bennett для holdout-суммы

Произведение независимых координат (носитель `prodPq` башни `Hagi.Probability`).
Односторонняя посылка λ·(X_i − μ_i) ≤ M и дисперсионный бюджет σ² дают:
E[e^{λ·(ΣX − Σμ)}] ≤ exp(n·σ²/M²·(e^M − 1 − M)), и Chernoff-хвост
P(ΣX − Σμ ≥ t) ≤ exp(−λt + n·σ²/M²·(e^M − 1 − M)).
Это Bennett-версия `hoeffding_chernoff` (n·λ²/8): при σ² ≪ M² выигрыш по n
существен (Catoni n* в docs/TO-CODE-AGENT-constants.md).
-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.BennettHoldout

open Hagi.Probability Hagi.Theory.BennettOneSided

variable {V : Type} [Fintype V] [Nonempty V]

/-- Односторонний Bennett для координаты: X − μ ≤ M ⇒ E[e^{λ(X−μ)}] ≤ 1 + (σ²/M²)·(e^{M} − 1 − M). -/
theorem coord_mgf_bennett {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (lam M V2 : ℝ) (i : Fin n)
    (hM : 0 < M)
    (hX : ∀ v, lam * (X i v - coordMean p X i) ≤ M)
    (hV : ∑ v, p i v * (lam * (X i v - coordMean p X i)) ^ 2 ≤ V2) :
    ∑ v, p i v * Real.exp (lam * (X i v - coordMean p X i))
      ≤ 1 + (V2 / M ^ 2) * (Real.exp M - 1 - M) :=
  mgf_bennett_one_sided (p i) (fun v => lam * (X i v - coordMean p X i)) M V2
    (hp i).1 (hp i).2 (coord_center_zero p hp X lam i) hM hX hV

/-- Bennett для суммы: E[e^{λ·(ΣX − Σμ)}] ≤ ∏ᵢ (1 + σᵢ²/M²·(e^M−1−M)) ≤ (1 + σ²/M²·(e^M−1−M))ⁿ. -/
theorem sum_mgf_bennett {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (lam M σ2 : ℝ) (hM : 0 < M)
    (hX : ∀ i v, lam * (X i v - coordMean p X i) ≤ M)
    (hV : ∀ i, ∑ v, p i v * (lam * (X i v - coordMean p X i)) ^ 2 ≤ σ2) :
    prodE p (fun ω => Real.exp (lam * centeredSum p X ω))
      ≤ (1 + σ2 / M ^ 2 * (Real.exp M - 1 - M)) ^ n := by
  have hfactor := prodE_exp_sum p
    (fun i v => lam * (X i v - coordMean p X i))
  have hinside : (fun ω : Fin n → V => Real.exp (∑ i, lam *
        (X i (ω i) - coordMean p X i)))
      = fun ω => Real.exp (lam * centeredSum p X ω) := by
    funext ω
    unfold centeredSum
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  rw [hinside] at hfactor
  rw [hfactor]
  refine le_trans (Hagi.Probability.prod_le_prod_real
    (fun i => ∑ v, p i v * Real.exp (lam * (X i v - coordMean p X i)))
    (fun i => 1 + σ2 / M ^ 2 * (Real.exp M - 1 - M)) ?_ ?_) ?_
  · intro i; exact Finset.sum_nonneg fun v _ => mul_nonneg ((hp i).1 _) (Real.exp_pos _).le
  · intro i
    exact le_trans (coord_mgf_bennett p hp X lam M σ2 i hM (hX i) (hV i)) (by
      have hc : 0 ≤ Real.exp M - 1 - M := by have := Real.add_one_le_exp M; linarith
      have hmain : (∑ v, p i v * (lam * (X i v - coordMean p X i)) ^ 2) / M ^ 2
          * (Real.exp M - 1 - M) ≤ σ2 / M ^ 2 * (Real.exp M - 1 - M) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hV i) (sq_nonneg M)) hc
      linarith)
  · rw [Finset.prod_const]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [mul_comm]

/-- Экспоненциальная форма: E[e^{λΣ(X−μ)}] ≤ exp(n·σ²/M²·(e^M−1−λM)) по 1 + x ≤ e^x. -/
theorem sum_mgf_bennett_exp {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (lam M σ2 : ℝ) (hM : 0 < M) (hσ2 : 0 ≤ σ2)
    (hX : ∀ i v, lam * (X i v - coordMean p X i) ≤ M)
    (hV : ∀ i, ∑ v, p i v * (lam * (X i v - coordMean p X i)) ^ 2 ≤ σ2) :
    prodE p (fun ω => Real.exp (lam * centeredSum p X ω))
      ≤ Real.exp ((n : ℝ) * (σ2 / M ^ 2 * (Real.exp M - 1 - M))) := by
  have h1 := sum_mgf_bennett p hp X lam M σ2 hM hX hV
  have hnn : 0 ≤ σ2 / M ^ 2 * (Real.exp M - 1 - M) := by
    have h1 := Real.add_one_le_exp M
    exact mul_nonneg (div_nonneg hσ2 (sq_nonneg M)) (by linarith)
  have h2 : (1 + σ2 / M ^ 2 * (Real.exp M - 1 - M)) ^ n
      ≤ Real.exp ((n : ℝ) * (σ2 / M ^ 2 * (Real.exp M - 1 - M))) := by
    have hpos : 0 < 1 + σ2 / M ^ 2 * (Real.exp M - 1 - M) := by linarith
    rw [show (1 + σ2 / M ^ 2 * (Real.exp M - 1 - M))
        = Real.exp (Real.log (1 + σ2 / M ^ 2 * (Real.exp M - 1 - M))) from (Real.exp_log hpos).symm,
      ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have := Real.log_le_sub_one_of_pos (x := 1 + σ2 / M ^ 2 * (Real.exp M - 1 - M)) hpos
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast Nat.zero_le n)
    linarith
  exact le_trans h1 h2

/-- Bennett Chernoff для суммы: P(ΣX − Σμ ≥ t) ≤ exp(−λt + n·σ²/M²·(e^M−1−M)). -/
theorem bennett_chernoff {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (lam M σ2 t : ℝ) (hlam : 0 < lam) (hM : 0 < M) (hσ2 : 0 ≤ σ2)
    (hX : ∀ i v, lam * (X i v - coordMean p X i) ≤ M)
    (hV : ∀ i, ∑ v, p i v * (lam * (X i v - coordMean p X i)) ^ 2 ≤ σ2) :
    prodPq p (fun ω => t ≤ centeredSum p X ω)
      ≤ Real.exp (- lam * t + (n : ℝ) * (σ2 / M ^ 2 * (Real.exp M - 1 - M))) := by
  classical
  have hfexp : ∀ ω : Fin n → V, 0 ≤ Real.exp (lam * centeredSum p X ω) :=
    fun ω => (Real.exp_pos _).le
  have hmarkov := markov_ge p hp
    (fun ω => Real.exp (lam * centeredSum p X ω)) hfexp
    (Real.exp (lam * t)) (fun ω => t ≤ centeredSum p X ω)
    (fun ω hω => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hω hlam.le))
  have hmgf := sum_mgf_bennett_exp p hp X lam M σ2 hM hσ2 hX hV
  have hle : Real.exp (lam * t) * prodPq p (fun ω => t ≤ centeredSum p X ω)
      ≤ Real.exp ((n : ℝ) * (σ2 / M ^ 2 * (Real.exp M - 1 - M))) := le_trans hmarkov hmgf
  have hpos : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have h3 := mul_le_mul_of_nonneg_left hle hpos.le
  have hc : Real.exp (-lam * t) * (Real.exp (lam * t) * prodPq p (fun ω => t ≤ centeredSum p X ω))
      = prodPq p (fun ω => t ≤ centeredSum p X ω) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hc] at h3
  rw [← Real.exp_add] at h3
  exact h3

end Hagi.Theory.BennettHoldout
