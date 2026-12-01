import Mathlib.Analysis.Normed.Algebra.Exponential
import Hagi.Theory.BennettOneSided
import Hagi.Probability.CertifiedEstimator
import Hagi.Probability.DiscreteVille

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

open Hagi.Probability Hagi.Probability.DiscreteVille Hagi.Theory.BennettOneSided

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

/-! ### ψ-Бернстайна из ряда: e^M − 1 − M ≤ M²/(2(1 − M/3)), 0 ≤ M < 3 -/

/-- Факториал растёт быстрее 3^k: 2·3^k ≤ (k+2)! (равенство при k = 0, 1). -/
theorem two_mul_three_pow_le_factorial (k : ℕ) : 2 * 3 ^ k ≤ Nat.factorial (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h3 : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := by ring
      have hf : Nat.factorial (k + 3) = (k + 3) * Nat.factorial (k + 2) := by
        rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ]
      rw [show k + 1 + 2 = k + 3 by omega, h3, hf]
      calc 2 * (3 * 3 ^ k) = 3 * (2 * 3 ^ k) := by ring
        _ ≤ 3 * Nat.factorial (k + 2) := Nat.mul_le_mul_left 3 ih
        _ ≤ (k + 3) * Nat.factorial (k + 2) := Nat.mul_le_mul_right _ (by omega)

/-- Хвост ряда экспоненты суммируется к e^M − 1 − M. -/
theorem exp_tail_hasSum (M : ℝ) :
    HasSum (fun k : ℕ => M ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) (Real.exp M - 1 - M) := by
  have h := NormedSpace.expSeries_hasSum_exp_of_mem_ball' M
    ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _)
  rw [← Real.exp_eq_exp_ℝ] at h
  have h' : HasSum (fun n : ℕ => M ^ n / (Nat.factorial n : ℝ)) (Real.exp M) := by
    simpa [nsmul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using h
  have hr2 : ∑ i ∈ Finset.range 2, (fun n : ℕ => M ^ n / (Nat.factorial n : ℝ)) i = 1 + M := by
    simp [Finset.sum_range_succ]
  have := (hasSum_nat_add_iff (f := fun n : ℕ => M ^ n / (Nat.factorial n : ℝ)) 2).mpr
    (by
      have h'' : HasSum (fun n : ℕ => M ^ n / (Nat.factorial n : ℝ)) ((Real.exp M - 1 - M) + (1 + M)) := by
        convert h' using 1 <;> ring
      rw [hr2]; exact h'')
  simpa [add_comm, add_left_comm, add_assoc] using this

/-- ψ-Бернстайна: e^M − 1 − M ≤ M²/(2(1 − M/3)) при 0 ≤ M < 3. -/
theorem bennett_psi_le (M : ℝ) (hM0 : 0 ≤ M) (hM3 : M < 3) :
    Real.exp M - 1 - M ≤ M ^ 2 / (2 * (1 - M / 3)) := by
  have hr : M / 3 < 1 := by linarith
  have hr0 : 0 ≤ M / 3 := by positivity
  have htail := exp_tail_hasSum M
  have hb : HasSum (fun k : ℕ => (M ^ 2 / 2) * (M / 3) ^ k) ((M ^ 2 / 2) * (1 - M / 3)⁻¹) :=
    hasSum_geometric_of_lt_one hr0 hr |>.mul_left (M ^ 2 / 2)
  have hterm : ∀ k : ℕ, M ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) ≤ (M ^ 2 / 2) * (M / 3) ^ k := by
    intro k
    rcases eq_or_lt_of_le hM0 with h0 | hpos
    · subst h0; simp
    have hf := two_mul_three_pow_le_factorial k
    have hf' : ((2 * 3 ^ k : ℕ) : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by exact_mod_cast hf
    have hpow : ((M / 3) ^ k : ℝ) * (3 ^ k : ℝ) = M ^ k := by
      rw [← mul_pow]; ring
    have hM2 : 0 < M ^ 2 := by positivity
    have hMk : 0 ≤ M ^ k := by positivity
    have h1 : (M ^ 2 / 2) * (M / 3) ^ k * ((2 * 3 ^ k : ℕ) : ℝ) = M ^ (k + 2) := by
      have hp : ((M / 3) ^ k : ℝ) * (3 ^ k : ℝ) = M ^ k := by
        rw [← mul_pow]; congr 1; ring
      push_cast
      rw [show (M ^ 2 / 2) * (M / 3) ^ k * (2 * 3 ^ k) = (M ^ 2 / 2) * 2 * ((M / 3) ^ k * (3 ^ k : ℝ)) by ring,
        hp]
      have : M ^ 2 / 2 * 2 = M ^ 2 := by ring
      rw [this, pow_add]; ring
    rw [div_le_iff₀ (by positivity), ← h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast two_mul_three_pow_le_factorial k
  calc Real.exp M - 1 - M = ∑' k, M ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) := (htail.summable.hasSum.unique htail).symm
    _ ≤ ∑' k, (M ^ 2 / 2) * (M / 3) ^ k :=
      Summable.tsum_le_tsum hterm htail.summable hb.summable
    _ = (M ^ 2 / 2) * (1 - M / 3)⁻¹ := hb.summable.hasSum.unique hb
    _ = M ^ 2 / (2 * (1 - M / 3)) := by field_simp
/-- Anytime-стоп ПО ОКНАМ (13f): окно ω ∈ Fin n → V — одно наблюдение; окна iid с
q_w = ∏ p_i. Для Y(ω) = λ·Σ_i (X_i(ω_i) − μ_i) с λ(X_i − μ_i) ≤ M и бюджетом σ²:
E_q e^{Y} ≤ e^{κ_w}, κ_w = n·(σ²/M²)·(e^M − 1 − M) (Bennett), значит
P[∃ w ≤ W: Σ_{<w} Y ≥ w·κ_w + ln(1/δ)] ≤ δ. Элементы окна НЕ iid — суммировать
по элементам нельзя (нарушение посылки), только по окнам. -/
theorem anytime_stop_window {n : ℕ} (V : Type) [Fintype V] [Nonempty V] (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (lam M σ2 : ℝ) (hM : 0 < M) (hσ2 : 0 ≤ σ2)
    (hX : ∀ i v, lam * (X i v - coordMean p X i) ≤ M)
    (hV : ∀ i, ∑ v, p i v * (lam * (X i v - coordMean p X i)) ^ 2 ≤ σ2)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (W : ℕ) :
    prodPq (fun _ : Fin W => prodDens p)
      (fun Ω => ∃ w : ℕ, ∃ hw : w ≤ W,
        (w : ℝ) * ((n : ℝ) * (σ2 / M ^ 2 * (Real.exp M - 1 - M))) + Real.log (δ⁻¹)
          ≤ ∑ u, lam * centeredSum p X (pref Ω w hw u)) ≤ δ := by
  classical
  have hY : ∑ ω : Fin n → V, prodDens p ω * Real.exp (lam * centeredSum p X ω)
      ≤ Real.exp ((n : ℝ) * (σ2 / M ^ 2 * (Real.exp M - 1 - M))) := by
    have h := sum_mgf_bennett_exp p hp X lam M σ2 hM hσ2 hX hV
    unfold prodE at h
    have hnn : ∀ ω, 0 ≤ prodDens p ω := fun ω => prodDens_nonneg hp ω
    have hq1 : ∑ ω : Fin n → V, prodDens p ω = 1 := by
      simp only [prodDens]
      rw [sum_prod_factor]
      calc ∏ i, ∑ v, p i v = ∏ _i : Fin n, (1:ℝ) := Finset.prod_congr rfl fun i _ => (hp i).2
        _ = 1 := Finset.prod_const_one
    simpa only [prodE] using h
  have hq0 : ∀ ω : Fin n → V, 0 ≤ prodDens p ω := fun ω => prodDens_nonneg hp ω
  have hq1 : ∑ ω : Fin n → V, prodDens p ω = 1 := by
    simp only [prodDens]
    rw [sum_prod_factor]
    calc ∏ i, ∑ v, p i v = ∏ i : Fin n, (1:ℝ) := Finset.prod_congr rfl fun i _ => (hp i).2
      _ = 1 := Finset.prod_const_one
  exact anytime_stop_shifted (V := Fin n → V) (q := prodDens p) hq0 hq1
    (Y := fun ω => lam * centeredSum p X ω) ((n : ℝ) * (σ2 / M ^ 2 * (Real.exp M - 1 - M)))
    hY δ hδ hδ1 W
end Hagi.Theory.BennettHoldout
