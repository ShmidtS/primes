/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.DiscreteVilleConditional
import Mathlib.Tactic

/-!
# Мажоранта экспоненты среднего по окну — точный сдвиг `ln cosh`

Для приращений `d ∈ [−c, c]` с неположительным средним выполняется
`E[e^{λd}] ≤ (e^{λc} + e^{−λc})/2 = cosh(λc)`: сдвиг `κ = ln cosh(λc)` точный
(без множителя `e^{λ²c²/2}` из Hoeffding), поскольку экспонента на отрезке
мажорируется своей хордой. Отсюда условная посылка `DiscreteVilleConditional`
выполняется для `X = λ·d − ln((e^{λc} + e^{−λc})/2)` при любом распределении
с `E[d] ≤ 0`. Величина `(e^{λc} + e^{−λc})/2` — это `cosh(λc)` по определению.
-/

set_option linter.style.header false

namespace Hagi.Probability.WindowMajorant

open Finset

/-- **Хорда экспоненты на `[−A, A]`.** При `A > 0` и `|t| ≤ A`:
`e^t ≤ ((A−t)·e^{−A} + (A+t)·e^{A})/(2A)`. -/
theorem exp_le_chord (A t : ℝ) (hA : 0 < A) (ht : |t| ≤ A) :
    Real.exp t ≤ ((A - t) * Real.exp (-A) + (A + t) * Real.exp A) / (2 * A) := by
  have hta := abs_le.mp ht
  set x := (A - t) / (2 * A) with hx
  set y := (A + t) / (2 * A) with hy
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) (by linarith)
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith) (by linarith)
  have hxy : x + y = 1 := by rw [hx, hy]; field_simp; ring
  have hcomb : x * (-A) + y * A = t := by rw [hx, hy]; field_simp; ring
  have h := strictConvexOn_exp.convexOn.2 (Set.mem_univ (-A)) (Set.mem_univ A) hx0 hy0 hxy
  rw [smul_eq_mul, smul_eq_mul, hcomb] at h
  have hcosh : ((A - t) * Real.exp (-A) + (A + t) * Real.exp A) / (2 * A)
      = x * Real.exp (-A) + y * Real.exp A := by rw [hx, hy]; field_simp
  rw [hcosh]
  exact h

/-- **Мажоранта экспоненты среднего по окну.** Если `d ∈ [−c, c]` и среднее `d`
неположительно, то для любого `lam ≥ 0`: `E[e^{lam·d}] ≤ (e^{lam·c} + e^{−lam·c})/2`,
то есть `cosh(lam·c)`. -/
theorem mgf_le_cosh_window (V : Type) [Fintype V] (q d : V → ℝ) (lam c : ℝ)
    (hq : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hc : 0 < c) (hlam : 0 ≤ lam)
    (hd : ∀ v, |d v| ≤ c) (hmean : ∑ v, q v * d v ≤ 0) :
    ∑ v, q v * Real.exp (lam * d v)
      ≤ (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 := by
  by_cases hA : 0 < lam * c
  · have hA0 : lam * c ≠ 0 := ne_of_gt hA
    have hpt : ∀ v, Real.exp (lam * d v)
        ≤ ((lam * c - lam * d v) * Real.exp (-(lam * c))
            + (lam * c + lam * d v) * Real.exp (lam * c)) / (2 * (lam * c)) := by
      intro v
      have habs : |lam * d v| ≤ lam * c := by
        rw [abs_mul, abs_of_nonneg hlam]
        exact mul_le_mul_of_nonneg_left (hd v) hlam
      exact exp_le_chord (lam * c) (lam * d v) hA habs
    have hdiff : 0 ≤ Real.exp (lam * c) - Real.exp (-(lam * c)) := by
      apply sub_nonneg.mpr
      exact Real.exp_le_exp.mpr (by linarith)
    have hS : ∑ v, q v * (lam * d v) ≤ 0 := by
      have hr : ∀ v, q v * (lam * d v) = lam * (q v * d v) := fun v => by ring
      simp_rw [hr, ← Finset.mul_sum]
      have h := mul_nonneg hlam (neg_nonneg.mpr hmean)
      nlinarith
    have h2 : (Real.exp (lam * c) - Real.exp (-(lam * c)))
        * (∑ v, q v * (lam * d v)) ≤ 0 := by
      have h := mul_nonneg hdiff (neg_nonneg.mpr hS)
      rw [mul_neg] at h
      exact neg_nonneg.mp h
    have hterm : ∀ v ∈ Finset.univ,
        q v * ((lam * c - lam * d v) * Real.exp (-(lam * c))
          + (lam * c + lam * d v) * Real.exp (lam * c))
        = (lam * c) * ((Real.exp (-(lam * c)) + Real.exp (lam * c)) * q v)
          + (Real.exp (lam * c) - Real.exp (-(lam * c))) * (q v * (lam * d v)) := by
      intro v _
      ring
    calc ∑ v, q v * Real.exp (lam * d v)
        ≤ (∑ v, q v * ((lam * c - lam * d v) * Real.exp (-(lam * c))
            + (lam * c + lam * d v) * Real.exp (lam * c))) / (2 * (lam * c)) := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun v _ => ?_
          refine (mul_le_mul_of_nonneg_left (hpt v) (hq v)).trans_eq ?_
          rw [mul_div_assoc]
      _ = ((lam * c) * ((Real.exp (-(lam * c)) + Real.exp (lam * c)) * (∑ v, q v))
            + (Real.exp (lam * c) - Real.exp (-(lam * c)))
                * (∑ v, q v * (lam * d v))) / (2 * (lam * c)) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
            ← Finset.mul_sum Finset.univ
              (fun v => (Real.exp (-(lam * c)) + Real.exp (lam * c)) * q v) (lam * c),
            ← Finset.mul_sum Finset.univ (fun v => q v * (lam * d v))
              (Real.exp (lam * c) - Real.exp (-(lam * c))),
            Finset.mul_sum Finset.univ
              (fun v => (Real.exp (-(lam * c)) + Real.exp (lam * c)) * q v)
              (lam * c),
            Finset.mul_sum Finset.univ (fun v => q v)
              (Real.exp (-(lam * c)) + Real.exp (lam * c)),
            Finset.mul_sum Finset.univ
              (fun v => (Real.exp (-(lam * c)) + Real.exp (lam * c)) * q v) (lam * c)]
      _ ≤ ((lam * c) * ((Real.exp (-(lam * c)) + Real.exp (lam * c))) + 0) / (2 * (lam * c)) := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          rw [hq1, mul_one]
          linarith
      _ = (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 := by
          rw [add_zero, mul_comm 2 (lam * c), mul_div_mul_left _ _ hA0, add_comm]
  · have hA' : lam * c ≤ 0 := not_lt.1 hA
    have hlam0 : lam = 0 := by
      rcases eq_or_lt_of_le hA' with h | h
      · exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hc)
      · exact absurd (mul_nonneg hlam hc.le) (not_le.2 h)
    rw [hlam0]
    simp only [zero_mul, Real.exp_zero, mul_one, hq1]
    norm_num

/-- **Условная посылка anytime-стопа выполнена для окна.** Для приращения
`X(v) = lam·d(v) − ln((e^{lam·c} + e^{−lam·c})/2)` с `d ∈ [−c, c]` и неположительным
средним: `Σ q(v)·e^{X(v)} ≤ 1`. Это посылка `ville_conditional`, то есть сдвиг
`κ = ln cosh(lam·c)` делает процесс супермартингалом без знания распределения. -/
theorem window_supermartingale_premise (V : Type) [Fintype V] (q d : V → ℝ) (lam c : ℝ)
    (hq : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hc : 0 < c) (hlam : 0 ≤ lam)
    (hd : ∀ v, |d v| ≤ c) (hmean : ∑ v, q v * d v ≤ 0) :
    ∑ v, q v * Real.exp (lam * d v - Real.log ((Real.exp (lam * c)
        + Real.exp (-(lam * c))) / 2)) ≤ 1 := by
  have hC : (0 : ℝ) < (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 := by positivity
  have hsum := mgf_le_cosh_window V q d lam c hq hq1 hc hlam hd hmean
  have hexp : ∀ v, Real.exp (lam * d v - Real.log ((Real.exp (lam * c)
      + Real.exp (-(lam * c))) / 2))
      = Real.exp (lam * d v) / ((Real.exp (lam * c) + Real.exp (-(lam * c))) / 2) := by
    intro v
    rw [Real.exp_sub, Real.exp_log hC]
  have hterm : ∀ v ∈ Finset.univ,
      q v * Real.exp (lam * d v - Real.log ((Real.exp (lam * c) + Real.exp (-(lam * c))) / 2))
        = (q v * Real.exp (lam * d v)) / ((Real.exp (lam * c) + Real.exp (-(lam * c))) / 2) := by
    intro v _
    rw [hexp v, mul_div_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact (div_le_one hC).2 hsum

end Hagi.Probability.WindowMajorant
