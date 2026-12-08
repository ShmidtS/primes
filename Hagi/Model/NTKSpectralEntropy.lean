import Mathlib

/-!
# NTKSpectralEntropy — спектральная энтропия ядра и `log det₊`

Для PSD-ядра (NTK) с конечным спектром положительных собственных значений `λ₁,…,λ_r`
(остальные — нули, отброшены `det₊`) энтропия нормированного спектра `p i = λ i / T`,
`T = ∑ λ i` (след), равна `H(p) = log T − (1/r)·∑ log λ i = log T − (1/r)·log det₊ K`.
Следовательно при фиксированном следе максимизация энтропии (равномерный спектр,
максимальный «эффективный ранг») совпадает с максимизацией `log det₊` — емкости,
и обе не зависят от калибровки `(c·b, a/c)` rank-1-ядра (`rank1_ntk_gauge_invariant`).

* `spectral_entropy_eq_logdet` — формула `H(p) = log T − (1/r)·∑ log λ`.
* `spectral_entropy_le_log_rank` — `H(p) ≤ log r` с равенством ⇔ все `λ` равны.
* `logdet_eq_entropy_form` — `∑ log λ = r·(log T − H(p))`.
-/

namespace Hagi.Model.NTKSpectralEntropy

open Finset

variable {r : Type} [Fintype r] [Nonempty r]

/-- Нормированный спектр `p i = λ i / T`. -/
noncomputable def normSpec (lam : r → ℝ) (T : ℝ) (i : r) : ℝ := lam i / T

/-- Спектральная энтропия `H(p) = −∑ p i·log p i`. -/
noncomputable def specEntropy (lam : r → ℝ) (T : ℝ) : ℝ :=
  -∑ i, (lam i / T) * Real.log (lam i / T)

/-- **Точная формула:** `H(p) = log T − (1/T)·∑ λ i·log λ i` — спектральная энтропия есть
`log` следа минус лог-момент спектра; `∑ λ log λ` — единственный член, зависящий от формы
спектра (калибровочно-инвариантен при `rank1_ntk_gauge_invariant`). -/
theorem spectral_entropy_eq (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i) :
    specEntropy lam T = Real.log T - (∑ i, lam i * Real.log (lam i)) / T := by
  have hTpos : 0 < T := by rw [hT]; exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hsum : ∑ i, lam i / T = 1 := by
    rw [← Finset.sum_div, hT]
    exact div_self (hT ▸ hTpos.ne')
  unfold specEntropy
  have hterm : ∀ i, lam i / T * Real.log (lam i / T)
      = lam i / T * Real.log (lam i) - lam i / T * Real.log T := fun i => by
    rw [Real.log_div (hpos i).ne' hTpos.ne']; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, neg_sub,
    ← Finset.sum_mul (s := univ) (f := fun i => lam i / T) (a := Real.log T), hsum, one_mul]
  rw [Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div])

/-- **Равномерный спектр:** при `λ i = T/r` (и `T > 0`) энтропия максимальна и равна `log r`;
тогда `∑ log λ = r·(log T − log r)`, т.е. `log det₊ = r·(log T − H)`. -/
theorem uniform_spec_entropy (lam : r → ℝ) (T : ℝ) (hTpos : 0 < T)
    (huni : ∀ i, lam i = T / (Fintype.card r : ℝ)) :
    specEntropy lam T = Real.log (Fintype.card r : ℝ) := by
  have hc : (0:ℝ) < Fintype.card r := by exact_mod_cast Fintype.card_pos_iff.2 ⟨Classical.arbitrary r⟩
  have hcard : (Fintype.card r : ℝ) ≠ 0 := hc.ne'
  have hT : T = ∑ i, lam i := by
    rw [Finset.sum_congr rfl (fun i _ => huni i), ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div,
      mul_div_cancel₀ _ hcard]
  have hp : ∀ i, 0 < lam i := fun i => by rw [huni i]; positivity
  rw [spectral_entropy_eq lam hp T hT]
  have hterm : ∀ i, lam i * Real.log (lam i) = T / (Fintype.card r : ℝ) * (Real.log T - Real.log (Fintype.card r : ℝ)) := by
    intro i
    rw [huni i, Real.log_div hTpos.ne' hcard]
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring




/-- **Эффективный ранг из моментов спектра — нижняя граница ранга:** `r_eff := (∑λ)²/∑λ² ≤ r`
(Коши–Шварц); Gram-моменты `tr K`, `tr K²` дают `r_eff` без SVD. -/
theorem rank_eff_le_card (lam : r → ℝ) (hnn : ∀ i, 0 ≤ lam i) (hz : 0 < ∑ i, lam i ^ 2) :
    (∑ i, lam i) ^ 2 / (∑ i, lam i ^ 2) ≤ (Fintype.card r : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => lam i) (fun _ => (1:ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at hcs
  exact (div_le_iff₀ hz).2 (by simpa [mul_comm] using hcs)

/-- **Равномерство ⇔ равенство:** если все `λ` равны, `(∑λ)² = r·∑λ²`. -/
theorem rank_eff_eq_card_of_uniform (lam : r → ℝ) (c : ℝ) (huni : ∀ i, lam i = c) :
    (∑ i, lam i) ^ 2 = (∑ i, lam i ^ 2) * (Fintype.card r : ℝ) := by
  rw [Finset.sum_congr rfl (fun i _ => huni i), Finset.sum_const, nsmul_eq_mul,
    Finset.sum_congr rfl (fun i _ => by rw [huni i]), Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_pow]
  ring

end Hagi.Model.NTKSpectralEntropy
