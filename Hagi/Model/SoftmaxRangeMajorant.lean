/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Model.LogitBennettBatch

/-!
# Softmax: мажоранта CE через диапазон сдвига логитов

Доказательство того, что квадратичная ветвь мажоранты кода
(`η·a + η²R²/8`, `optimal_lm.py` `certified_step`) мажорирует
многокомпонентную кросс-энтропию. Здесь алгебраическая и общая аналитическая
части; связка с самой CE — следующий шаг.

* `finite_var_le_range` — Поповицу для конечного распределения: если `w`
  принимает значения в `[lo, hi]` с вероятностями `p` (`∑ p = 1`), то
  `E[w²] − E[w]² ≤ (hi − lo)²/4`.
* `second_deriv_majorant` — мост Тейлора: если `f'' ≤ c` всюду, то
  `f 1 − f 0 − f' 0 ≤ c/2` (через монотонность `f' 0 + cη − f' η`).
-/

namespace Hagi.Model

/-- **Поповицу для конечного распределения.** Если случайная величина `w`
принимает значения в `[lo, hi]` относительно вероятностей `p` (сумма 1), то
её дисперсия `E[w²] − E[w]²` не превосходит `(hi − lo)²/4`. -/
theorem finite_var_le_range {V : Type*} [Fintype V] (p w : V → ℝ) (lo hi : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hpsum : ∑ v, p v = 1)
    (hw : ∀ v, lo ≤ w v ∧ w v ≤ hi) :
    (∑ v, p v * w v ^ 2) - (∑ v, p v * w v) ^ 2 ≤ (hi - lo) ^ 2 / 4 := by
  -- ключ: (w − lo)(hi − w) ≥ 0 для каждого v ⇒ в среднем
  have hprod : ∀ v, 0 ≤ p v * ((w v - lo) * (hi - w v)) := by
    intro v
    exact mul_nonneg (hp v) (mul_nonneg (sub_nonneg.mpr (hw v).1) (sub_nonneg.mpr (hw v).2))
  have hsum : 0 ≤ ∑ v, p v * ((w v - lo) * (hi - w v)) := Finset.sum_nonneg (fun v _ => hprod v)
  -- раскрытие: p·((w−lo)(hi−w)) = p·(w·hi − w² − lo·hi + lo·w)
  have hexpand : ∀ v, p v * ((w v - lo) * (hi - w v))
      = p v * (w v * hi) - p v * w v ^ 2 - p v * (lo * hi) + p v * (lo * w v) := by
    intro v; ring
  simp only [hexpand] at hsum
  -- суммы линейны
  have e1 : ∑ v, (p v * (w v * hi)) = (∑ v, p v * w v) * hi := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
  have e3 : ∑ v, (p v * (lo * hi)) = lo * hi := by
    rw [← Finset.sum_mul, hpsum, one_mul]
  have e4 : ∑ v, (p v * (lo * w v)) = (∑ v, p v * w v) * lo := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
  -- перегруппировка суммы из hsum
  have hsum2 : (∑ v, p v * (w v * hi)) - (∑ v, p v * w v ^ 2) - (∑ v, p v * (lo * hi))
      + (∑ v, p v * (lo * w v)) ≥ 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    exact hsum
  rw [e1, e3, e4] at hsum2
  set m : ℝ := ∑ v, p v * w v with hm
  -- Var = E[w²] − m² ≤ (lo+hi)·m − lo·hi − m² = (m − lo)(hi − m) ≤ (hi−lo)²/4
  have hvar : (∑ v, p v * w v ^ 2) ≤ hi * m + lo * m - lo * hi := by linarith
  have hquad : (∑ v, p v * w v ^ 2) - m ^ 2 ≤ (m - lo) * (hi - m) := by linarith
  have hamgm : (m - lo) * (hi - m) ≤ ((m - lo) + (hi - m)) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((m - lo) - (hi - m))]
  have hspan : ((m - lo) + (hi - m)) = hi - lo := by ring
  rw [hspan] at hamgm
  linarith

/-- **Мост Тейлора с ограниченной второй производной.** Если `f`, `f'`
непрерывны, `f` дифференцируема с производной `f'`, `f'` — с производной `f''`,
и `f'' ≤ c` всюду, то `f 1 − f 0 − f' 0 ≤ c / 2`. Доказательство:
`k η = f' 0 + cη − f' η` имеет `k' = c − f'' ≥ 0`, `k 0 = 0`, так что `k ≥ 0`
на `[0,1]`; тогда `h η = f η − f 0 − η f' 0 − cη²/2` имеет `h' = −k ≤ 0`,
`h 0 = 0`, откуда `h 1 ≤ 0`. -/
theorem second_deriv_majorant (f f' f'' : ℝ → ℝ) (c : ℝ)
    (hf : Continuous f) (hf' : Continuous f')
    (hfd : ∀ x, HasDerivAt f (f' x) x)
    (hf'd : ∀ x, HasDerivAt f' (f'' x) x) (hbdd : ∀ x, f'' x ≤ c) :
    f 1 - f 0 - f' 0 ≤ c / 2 := by
  have hk' : ∀ x, HasDerivAt (fun η => f' 0 + c * η - f' η) (c - f'' x) x := by
    intro x
    exact (((hasDerivAt_const x (f' 0)).add (hasDerivAt_const_mul c)).sub (hf'd x))
      |>.congr_deriv (by ring)
  have kcont : Continuous (fun η => f' 0 + c * η - f' η) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sub hf'
  have kmono : MonotoneOn (fun η => f' 0 + c * η - f' η) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) kcont.continuousOn
    · intro x _
      exact (hk' x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hk' x).deriv]
      have hx' : x ∈ Set.Icc 0 1 := by
        rw [interior_Icc] at hx
        exact ⟨(Set.mem_Ioo.1 hx).1.le, (Set.mem_Ioo.1 hx).2.le⟩
      linarith [hbdd x]
  have hk0 : (fun η => f' 0 + c * η - f' η) 0 = 0 := by simp
  have hknonneg : ∀ η ∈ Set.Icc 0 1, 0 ≤ f' 0 + c * η - f' η := by
    intro η hη
    have h := kmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) hη hη.1
    rw [hk0] at h
    exact h
  have hh' : ∀ x, HasDerivAt (fun η => f η - f 0 - η * f' 0 - c * η ^ 2 / 2)
      (f' x - f' 0 - c * x) x := by
    intro x
    have h1 : HasDerivAt (fun η => f η - f 0 - η * f' 0) (f' x - f' 0) x := by
      have ha : HasDerivAt (fun η => f η - f 0) (f' x) x :=
        ((hfd x).sub (hasDerivAt_const x (f 0))).congr_deriv (by ring)
      have hb : HasDerivAt (fun η => η * f' 0) (f' 0) x :=
        ((hasDerivAt_id x).mul_const (f' 0)).congr_deriv (by ring)
      exact (ha.sub hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun η => c * η ^ 2 / 2) (c * x) x := by
      have h3 : HasDerivAt (fun η => c * η ^ 2) (c * (2 * x)) x :=
        ((hasDerivAt_const x c).mul (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      exact (h3.div_const 2).congr_deriv (by ring)
    exact (h1.sub h2)
  have hcont : Continuous (fun η => f η - f 0 - η * f' 0 - c * η ^ 2 / 2) :=
    ((hf.sub continuous_const).sub (continuous_id.mul continuous_const)).sub
      ((continuous_const.mul (continuous_pow 2)).div_const 2)
  have hanti : ∀ η ∈ Set.Icc 0 1, f η - f 0 - η * f' 0 - c * η ^ 2 / 2 ≤ 0 := by
    have hmono : MonotoneOn (fun η => -(f η - f 0 - η * f' 0 - c * η ^ 2 / 2)) (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact hcont.neg.continuousOn
      · intro x _
        exact (((hh' x).neg).differentiableAt).differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc 0 1 := by
          rw [interior_Icc] at hx
          exact ⟨(Set.mem_Ioo.1 hx).1.le, (Set.mem_Ioo.1 hx).2.le⟩
        have hdn : HasDerivAt (fun η => -(f η - f 0 - η * f' 0 - c * η ^ 2 / 2))
            (-(f' x - f' 0 - c * x)) x := (hh' x).neg
        rw [hdn.deriv]
        have := hknonneg x hx'
        linarith
    intro η hη
    have h := hmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) hη hη.1
    have h0 : -(f 0 - f 0 - 0 * f' 0 - c * 0 ^ 2 / 2) = 0 := by ring
    have h' := h
    simp only [neg_sub] at h'
    linarith
  have h1 : f 1 - f 0 - 1 * f' 0 -
      c * 1 ^ 2 / 2 ≤ 0 := hanti 1 (Set.mem_Icc.2 ⟨by norm_num, le_rfl⟩)
  linarith

end Hagi.Model

