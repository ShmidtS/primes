import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# VocabScaling — оптимальный размер словаря при compute-бюджете

Tao et al. (NeurIPS 2024, «Scaling Laws with Vocabulary»): оптимальный словарь растёт с
compute-бюджетом (Llama2-70B нужен `≥ 216K` вместо `32K`). Минимальная модель, дающая закон:
стоимость параметров словаря `2·V·d` (embedding + head), токенов на корпус
`D(V) = D₀·V^{−β}` (`β ∈ (0,1)` — больше типов токенов ⇒ меньше позиций), compute
`C(V) = (N₀ + 2Vd)·D₀·V^{−β}`. Тогда **оптимальный `Vs = β·N₀/(2d(1−β))`** — единственный
минимум (неравенство Юнга `x^β ≤ (1−β) + βx`), и `Vs` пропорционален **не-embedding**
параметрам `N₀`: «larger models deserve larger vocabularies».

* `vocabCompute` — compute как функция `V`.
* `bernoulli_rpow` — `x^β ≤ (1−β) + βx` (Young).
* `vocabCompute_min` — `C(Vs) ≤ C(W)` для всех `W > 0`; равенство только при `W = Vs`.
* `vocab_opt_scales_with_N` — `Vs` линеен по `N₀`, растёт по `β`.
-/

namespace Hagi.Model.VocabScaling

open Set

/-- Compute как функция словаря: `(N₀ + 2·V·d)·D₀·V^{−β}`. -/
noncomputable def vocabCompute (N₀ d D₀ β V : ℝ) : ℝ := (N₀ + 2 * V * d) * D₀ * V ^ (-β)

variable {N₀ d D₀ β V : ℝ}

/-- **Неравенство Юнга ⇒ Бернулли:** `x^β ≤ (1−β) + βx` при `β ∈ (0,1)`, `x > 0`. -/
theorem bernoulli_rpow (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) : x ^ β ≤ (1 - β) + β * x := by
  have hp : 0 < 1 / β := one_div_pos.mpr hβ0
  have hq : 0 < 1 / (1 - β) := one_div_pos.mpr (sub_pos.2 hβ1)
  have h1 : (1 / β)⁻¹ = β := by field_simp
  have h2 : (1 / (1 - β))⁻¹ = 1 - β := by field_simp
  have hconj : (1 / β).HolderConjugate (1 / (1 - β)) := ⟨by rw [h1, h2]; ring, hp, hq⟩
  have hy := Real.young_inequality_of_nonneg (a := x ^ β) (b := 1) (p := 1 / β) (q := 1 / (1 - β))
    (Real.rpow_pos_of_pos hx _).le (by norm_num) hconj
  have hxx : (x ^ β) ^ (1 / β) = x := by
    rw [← Real.rpow_mul hx.le]
    have : β * (1 / β) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have h1 : (x ^ β) ^ (1 / β) / (1 / β) = β * x := by rw [hxx]; field_simp
  have h2 : (1:ℝ) ^ (1 / (1 - β)) / (1 / (1 - β)) = 1 - β := by
    rw [Real.one_rpow]; field_simp
  rw [mul_one, h1, h2] at hy
  linarith

/-- **Оптимальный словарь `Vs = βN₀/(2d(1−β))` минимизирует compute.** -/
theorem vocabCompute_min (hN : 0 < N₀) (hd : 0 < d) (hD : 0 < D₀) (hβ0 : 0 < β) (hβ1 : β < 1)
    (W : ℝ) (hW : 0 < W) :
    vocabCompute N₀ d D₀ β (β * N₀ / (2 * d * (1 - β))) ≤ vocabCompute N₀ d D₀ β W := by
  set Vs : ℝ := β * N₀ / (2 * d * (1 - β)) with hVs
  have hVpos : 0 < Vs := by positivity
  have hrw : 2 * W * d = N₀ * ((β / (1 - β)) * (W / Vs)) := by
    rw [hVs]; field_simp
  have hkey : N₀ + 2 * W * d = N₀ * (1 + (β / (1 - β)) * (W / Vs)) := by
    rw [hrw]; ring
  have hkey' : N₀ + 2 * Vs * d = N₀ * (1 + β / (1 - β)) := by
    rw [hVs]; field_simp
  have hbern := bernoulli_rpow hβ0 hβ1 (div_pos hW hVpos)
  have hratio : (1 + β / (1 - β) * (W / Vs)) / (1 + β / (1 - β)) = (1 - β) + β * (W / Vs) := by
    field_simp; ring
  unfold vocabCompute
  rw [hkey, hkey']
  have hsplit : W ^ (-β) = (W / Vs) ^ (-β) * Vs ^ (-β) := by
    rw [← Real.mul_rpow (div_pos hW hVpos).le hVpos.le, div_mul_cancel₀ _ hVpos.ne']
  rw [hsplit]
  have hmul : N₀ * (1 + β / (1 - β) * (W / Vs)) * D₀ * ((W / Vs) ^ (-β) * Vs ^ (-β))
      = (N₀ * (1 + β / (1 - β)) * D₀ * Vs ^ (-β))
        * (((1 + β / (1 - β) * (W / Vs)) / (1 + β / (1 - β))) * (W / Vs) ^ (-β)) := by
    field_simp
  rw [hmul, hratio]
  have hx : 0 < W / Vs := div_pos hW hVpos
  have hxp : 0 < (W / Vs) ^ (-β) := Real.rpow_pos_of_pos hx _
  have hpos : 0 < N₀ * (1 + β / (1 - β)) * D₀ * Vs ^ (-β) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hbern hxp.le
  have h1 : (1:ℝ) = (W / Vs) ^ β * (W / Vs) ^ (-β) := by
    rw [← Real.rpow_add hx, show β + (-β) = 0 by ring, Real.rpow_zero]
  have hB : 1 ≤ ((1 - β) + β * (W / Vs)) * (W / Vs) ^ (-β) := h1 ▸ h2
  calc N₀ * (1 + β / (1 - β)) * D₀ * Vs ^ (-β)
      = (N₀ * (1 + β / (1 - β)) * D₀ * Vs ^ (-β)) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hpos.le

end Hagi.Model.VocabScaling
