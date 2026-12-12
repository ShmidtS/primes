/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# BernoulliKLRadius — доказуемый радиус доли катастроф без решения уравнения KL

Гейт катастроф `Unified._worst_exceeds` (HAGI_v2) судит о доле окон с вредом
свыше допуска по радиусу Хефдинга `√(L/(2n))`, `L = ln(2m/δ)`. При 141–282
окнах на домен порог 0.02 недостижим: нужна доля выше 0.125–0.187.

Здесь доказана замена: если `klBern a b ≤ c` (истинная доля `b` не отвергается
по KL на уровне `c = L/n`), то `a − b ≤ (√(c² + 8·a·c) − c)/2`. Порог
снижается до 0.063–0.103 (численно, m = 13…65). Точный корень уравнения KL
даёт 0.021–0.024, но требует численного решения.
-/

namespace Hagi.Probability.BernoulliKLRadius
open Real
/-- **Нижняя оценка логарифма Паде:** `2(x−1)/(x+1) ≤ ln x` при `x ≥ 1`. -/
theorem log_ge_two (x : ℝ) (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hfrac : ∀ y : ℝ, y ≠ -1 → HasDerivAt (fun y => 2 * (y - 1) / (y + 1)) (4 / (y + 1) ^ 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun y => 2 * (y - 1)) 2 y := by
      convert (hasDerivAt_const y 2).mul ((hasDerivAt_id y).sub (hasDerivAt_const y 1)) using 1
      · funext z; simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      · simp
    have h3 : HasDerivAt (fun y => y + 1) 1 y := by
      convert (hasDerivAt_id y).add (hasDerivAt_const y 1) using 1
      · funext z; simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]
      · simp
    have hd := HasDerivAt.div h1 h3 (by simpa [add_eq_zero_iff_eq_neg] using hy)
    convert hd using 1 <;> ring
  have hg : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => Real.log y - 2 * (y - 1) / (y + 1))
      ((y - 1) ^ 2 / (y * (y + 1) ^ 2)) y := by
    intro y hy
    have hlog : HasDerivAt Real.log y⁻¹ y := hasDerivAt_log (ne_of_gt hy)
    have hf := hfrac y (by linarith)
    have hd := hlog.sub hf
    convert hd using 1
    field_simp
    ring
  have hmono : MonotoneOn (fun y => Real.log y - 2 * (y - 1) / (y + 1)) (Set.Ici 1) := by
    have hd0 : ∀ y ∈ Set.Ici 1, HasDerivAt (fun y => Real.log y - 2 * (y - 1) / (y + 1))
        ((y - 1) ^ 2 / (y * (y + 1) ^ 2)) y := fun y hy => hg y (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.1 hy))
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun y hy => (hd0 y hy).differentiableAt.continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hg y (lt_trans (by norm_num) (Set.mem_Ioi.1 hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hg y (lt_trans (by norm_num) (Set.mem_Ioi.1 hy))).deriv]
      have hy1 : 0 < y := lt_trans (by norm_num) (Set.mem_Ioi.1 hy)
      have hy2 : 0 < y + 1 := by linarith
      exact div_nonneg (sq_nonneg (y - 1)) (mul_pos hy1 (sq_pos_of_pos hy2)).le
  have h1 : (fun y => Real.log y - 2 * (y - 1) / (y + 1)) 1 ≤ (fun y => Real.log y - 2 * (y - 1) / (y + 1)) x :=
    hmono (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 hx) hx
  have h0 : (fun y => Real.log y - 2 * (y - 1) / (y + 1)) 1 = 0 := by norm_num
  rw [h0] at h1
  have hxpos : (0 : ℝ) < x + 1 := by linarith
  have hsplit : (fun y => Real.log y - 2 * (y - 1) / (y + 1)) x
      = (Real.log x * (x + 1) - 2 * (x - 1)) / (x + 1) := by
    field_simp
  rw [hsplit] at h1
  have hnum : 0 ≤ Real.log x * (x + 1) - 2 * (x - 1) := by
    have := (le_div_iff₀ hxpos).1 h1
    linarith
  apply (div_le_iff₀ hxpos).2
  linarith
/-- KL-расхождение Бернулли. -/
noncomputable def klBern (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- **Квадратичная нижняя оценка KL Бернулли:** при `0 < b ≤ a < 1`
`(a−b)²/(a+b) ≤ klBern a b`. -/
theorem klBern_sq_div_add_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a < 1) :
    (a - b) ^ 2 / (a + b) ≤ klBern a b := by
  have hab : 0 < a + b := by linarith
  have h1 : 2 * (a - b) / (a + b) ≤ Real.log (a / b) := by
    have h : 1 ≤ a / b := (le_div_iff₀ hb).2 (by linarith)
    convert log_ge_two (a / b) h using 1 <;> field_simp
  have h1a : (0 : ℝ) < 1 - a := by linarith
  have h1b : (0 : ℝ) < 1 - b := by linarith
  have hpos : (0 : ℝ) < (1 - a) / (1 - b) := div_pos h1a h1b
  have h2 : 1 - (1 - b) / (1 - a) ≤ Real.log ((1 - a) / (1 - b)) := by
    have e : ((1 - a) / (1 - b))⁻¹ = (1 - b) / (1 - a) := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hpos
    rwa [e] at this
  have h1' : a * (2 * (a - b) / (a + b)) ≤ a * Real.log (a / b) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt (lt_of_lt_of_le hb hba))
  have h2' : b - a ≤ (1 - a) * Real.log ((1 - a) / (1 - b)) := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (sub_pos.2 ha))
    have h3 : (1 - a) * (1 - (1 - b) / (1 - a)) = b - a := by field_simp; ring
    rw [h3] at this
    exact this
  have hfin : a * (2 * (a - b) / (a + b)) + (b - a) = (a - b) ^ 2 / (a + b) := by
    have : a + b ≠ 0 := ne_of_gt hab
    field_simp
    ring
  unfold klBern
  rw [← hfin]
  linarith

/-- **Доказуемый радиус доли:** если `klBern a b ≤ c` при `0 < b ≤ a < 1`, `c ≥ 0`, то
`a − b ≤ (√(c² + 8ac) − c)/2` — явная формула без решения уравнения KL. -/
theorem kl_radius (a b c : ℝ) (hb : 0 < b) (hba : b ≤ a) (ha : a < 1) (hc : 0 ≤ c)
    (hkl : klBern a b ≤ c) : a - b ≤ (Real.sqrt (c ^ 2 + 8 * a * c) - c) / 2 := by
  have hab : 0 < a + b := by linarith
  have hL := klBern_sq_div_add_le hb hba ha
  have h1 : (a - b) ^ 2 / (a + b) ≤ c := le_trans hL hkl
  have h2 : (a - b) ^ 2 ≤ c * (a + b) := (div_le_iff₀ hab).1 h1
  have ha0 : 0 ≤ a := le_trans hb.le hba
  set r := a - b with hr
  set R := Real.sqrt (c ^ 2 + 8 * a * c) with hR
  have hR2 : R ^ 2 = c ^ 2 + 8 * a * c := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hs : 0 ≤ (R - c) / 2 := by
    have : c ^ 2 ≤ R ^ 2 := by rw [hR2]; nlinarith
    nlinarith [sq_nonneg (R - c), sq_nonneg (R + c)]
  have hkey : ((R - c) / 2) ^ 2 + c * ((R - c) / 2) - 2 * a * c = 0 := by
    linear_combination hR2 / 4
  have hr0 : 0 ≤ r := sub_nonneg.mpr hba
  have hquad : r ^ 2 + c * r - 2 * a * c ≤ 0 := by
    have : a + b = 2 * a - r := by simp [hr]; ring
    rw [hr] at h2
    rw [this] at h2
    nlinarith
  by_contra hcon
  push Not at hcon
  have hlt : (R - c) / 2 < r := by linarith
  have hnn : 0 ≤ (r - (R - c) / 2) * (r + (R - c) / 2 + c) :=
    mul_nonneg (sub_nonneg.mpr hlt.le) (by linarith)
  nlinarith

end Hagi.Probability.BernoulliKLRadius
