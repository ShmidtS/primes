/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Ensemble.Hoeffding


/-!
# Uniform-certification block: the probabilistic method

Хорошие точки, двусторонние массы, нижняя граница класса, калибровка
допуска — на ядре `hoeffding_union_tail`; внешний потребитель —
`Hagi.Growth.Thermostat` (`calibrated_good_point`).
-/

open Finset Real
open scoped ENNReal NNReal

namespace Hagi.Ensemble

/-! ### Probabilistic method: если |K|·e^{−2ε²/(b−a)²} < 1,
то существует "хорошая точка" v: ∀ k, d k v < ε.
От противного: если каждая точка проигрывает какому-то k,
плохое множество покрывает всю вероятностную массу (1), но
union bound даёт ≤ |K|·c < 1. -/
variable {K : Type*} [Fintype K]

theorem uniform_good_point {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (Fintype.card K : ℝ) * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)
      < 1) :
    ∃ v : V, ∀ k : K, d k v < ε := by
  by_contra hcon
  push Not at hcon
  -- плохой фильтр — это всё множество
  have hsub : (Finset.univ : Finset V)
      ⊆ Finset.univ.filter (fun v => ∃ k, ε ≤ d k v) :=
    fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcon v⟩
  -- масса плохого множества = 1 (веса неотрицательны, univ покрыт)
  have h1le : (1:ℝ) ≤ ∑ v ∈ Finset.univ.filter
      (fun v => ∃ k, ε ≤ d k v), w v := by
    rw [← hw1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => le_of_lt (hw v))
  -- `hoeffding_union_tail`: масса плохого множества
  have hunion := hoeffding_union_tail w d a b (fun v => (hw v).le) hw1 hlt hbd hc hε
  linarith

/-! ### Масса хороших точек: ≥ 1 − |K|·e^{−2ε²/(b−a)²} — почти вся
масса сосредоточена на точках, хороших для всего класса сразу. -/
theorem uniform_good_mass {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - (Fintype.card K : ℝ) * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)
      ≤ ∑ v ∈ Finset.univ.filter (fun v => ∀ k, d k v < ε), w v := by
  have hunion := hoeffding_union_tail w d a b (fun v => (hw v).le) hw1 hlt hbd hc hε
  -- плохое множество = filter (exists k) совпадает с filter (not good)
  classical
  have hsplit : ∑ v ∈ Finset.univ.filter (fun v => ∀ k, d k v < ε), w v
      + ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ d k v), w v
      = ∑ v, w v := by
    have hbad : (Finset.univ.filter (fun v => ∃ k, ε ≤ d k v) : Finset V)
        = Finset.univ.filter (fun v => ¬(∀ k, d k v < ε)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩ h
        exact absurd (h k) (not_lt.2 hk)
      · intro h
        by_contra hcon
        push Not at hcon
        exact h hcon
    rw [hbad]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v => ∀ k, d k v < ε) w
  rw [hw1] at hsplit
  linarith

/-! ### Двусторонняя граница: масса {∃k |d k v| ≥ ε}
≤ 2|K|e^{−2ε²/(b−a)²} (union bound к d и −d). -/
theorem two_sided_union_tail {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ |d k v|), w v
      ≤ 2 * (Fintype.card K : ℝ)
        * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by
  -- indicator sums
  have hE : ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ |d k v|), w v
      = ∑ v : V, (if ∃ k, ε ≤ |d k v| then w v else 0) :=
    (Finset.sum_filter (fun v => ∃ k, ε ≤ |d k v|) w)
  have hA : ∑ v : V, (if ∃ k, ε ≤ |d k v| then w v else 0)
      ≤ ∑ v : V, ((if ∃ k, ε ≤ d k v then w v else 0)
        + (if ∃ k, ε ≤ -(d k v) then w v else 0)) := by
    refine Finset.sum_le_sum ?_
    intro v _
    rcases Classical.em (∃ k, ε ≤ |d k v|) with ⟨k, hk⟩ | hE'
    · by_cases hd : (0:ℝ) ≤ d k v
      · have h1 : ε ≤ d k v := by rwa [abs_of_nonneg hd] at hk
        have h2 : (if ∃ k, ε ≤ d k v then w v else 0) = w v := by
          rw [ite_eq_left ⟨k, h1⟩]
        have h3 : (0:ℝ) ≤ (if ∃ k, ε ≤ -(d k v) then w v else 0) := by
          rcases Classical.em (∃ k', ε ≤ -(d k' v)) with h | h'
          · rw [ite_eq_left h]; exact le_of_lt (hw v)
          · rw [ite_eq_right h']
        have hstart : (if ∃ k, ε ≤ |d k v| then w v else 0) = w v := by
          rw [ite_eq_left ⟨k, hk⟩]
        rw [hstart, h2]
        linarith
      · have h1 : ε ≤ -(d k v) := by
          rwa [abs_of_neg (by linarith : d k v < 0)] at hk
        have h2 : (if ∃ k, ε ≤ -(d k v) then w v else 0) = w v := by
          rw [ite_eq_left ⟨k, h1⟩]
        have h3 : (0:ℝ) ≤ (if ∃ k, ε ≤ d k v then w v else 0) := by
          rcases Classical.em (∃ k', ε ≤ d k' v) with h | h'
          · rw [ite_eq_left h]; exact le_of_lt (hw v)
          · rw [ite_eq_right h']
        have hstart : (if ∃ k, ε ≤ |d k v| then w v else 0) = w v := by
          rw [ite_eq_left ⟨k, hk⟩]
        rw [hstart, h2]
        linarith
    · have hstart : (if ∃ k, ε ≤ |d k v| then w v else 0) = 0 := by
        rw [ite_eq_right hE']
      have hnn : ∀ v : V, (0:ℝ) ≤ (if ∃ k, ε ≤ d k v then w v else 0)
          + (if ∃ k, ε ≤ -(d k v) then w v else 0) := by
        intro v
        rcases Classical.em (∃ k, ε ≤ d k v) with h | h'
        · rw [ite_eq_left h]
          rcases Classical.em (∃ k, ε ≤ -(d k v)) with h2 | h2'
          · rw [ite_eq_left h2]; linarith [hw v]
          · rw [ite_eq_right h2']; linarith [hw v]
        · rw [ite_eq_right h']
          rcases Classical.em (∃ k, ε ≤ -(d k v)) with h2 | h2'
          · rw [ite_eq_left h2]; linarith [hw v]
          · rw [ite_eq_right h2']
            linarith
      rw [hstart]
      exact hnn v
  -- теперь сумма индикаторов разбивается на суммы A + B
  have hsplit : ∑ v : V, ((if ∃ k, ε ≤ d k v then w v else 0)
        + (if ∃ k, ε ≤ -(d k v) then w v else 0))
      = ∑ v : V, (if ∃ k, ε ≤ d k v then w v else 0)
        + ∑ v : V, (if ∃ k, ε ≤ -(d k v) then w v else 0) :=
    Finset.sum_add_distrib
  -- переписываем каждую как сумму по фильтру и применяем `hoeffding_union_tail`
  have hup : ∑ v : V, (if ∃ k, ε ≤ d k v then w v else 0)
      = ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ d k v), w v :=
    (Finset.sum_filter (fun v => ∃ k, ε ≤ d k v) w).symm
  have hdown : ∑ v : V, (if ∃ k, ε ≤ -(d k v) then w v else 0)
      = ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ -(d k v)), w v :=
    (Finset.sum_filter (fun v => ∃ k, ε ≤ -(d k v)) w).symm
  -- `hoeffding_union_tail` вверх (прямо) и вниз (применяем к -d)
  have hRup := hoeffding_union_tail w d a b (fun v => (hw v).le) hw1 hlt hbd hc hε
  -- для -d: границы меняют знак, среднее меняет знак
  have hneg_bd : ∀ k v, -(d k v) ∈ Set.Icc (-b) (-a) := by
    intro k v
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hbd k v)
    constructor
    · linarith
    · linarith
  have hneg_c : ∀ k, ∑ v, w v * -(d k v) = 0 := by
    intro k
    have heq : ∑ v, w v * -(d k v) = -∑ v, w v * d k v := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun v _ => mul_neg (w v) (d k v))
    rw [heq, hc k]
    ring
  have hneg_lt : (-b:ℝ) < -a := by linarith
  have hRdown := hoeffding_union_tail w (fun k v => -(d k v)) (-b) (-a)
    (fun v => (hw v).le) hw1 hneg_lt hneg_bd hneg_c hε
  -- exponent match: (b-a)^2 = (-a-(-b))^2
  have hexp : (-a - (-b))^2 = (b - a)^2 := by ring
  rw [hexp] at hRdown
  -- combine
  rw [hE]
  calc ∑ v : V, (if ∃ k, ε ≤ |d k v| then w v else 0)
      ≤ ∑ v : V, ((if ∃ k, ε ≤ d k v then w v else 0)
        + (if ∃ k, ε ≤ -(d k v) then w v else 0)) := hA
    _ = ∑ v : V, (if ∃ k, ε ≤ d k v then w v else 0)
        + ∑ v : V, (if ∃ k, ε ≤ -(d k v) then w v else 0) := hsplit
    _ = ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ d k v), w v
        + ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ -(d k v)), w v :=
          by rw [hup, hdown]
    _ ≤ (Fintype.card K : ℝ) * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)
        + (Fintype.card K : ℝ) * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) :=
          add_le_add hRup hRdown
    _ = 2 * (Fintype.card K : ℝ)
        * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by ring

/-! ### Двусторонняя масса хороших точек: ≥
1 − 2|K|e^{−2ε²/(b−a)²}. -/
theorem two_sided_good_mass {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * (Fintype.card K : ℝ)
        * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)
      ≤ ∑ v ∈ Finset.univ.filter (fun v => ∀ k, |d k v| < ε), w v := by
  have htwo := two_sided_union_tail w d a b hw hw1 hlt hbd hc hε
  classical
  have hsplit : ∑ v ∈ Finset.univ.filter (fun v => ∀ k, |d k v| < ε), w v
      + ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ |d k v|), w v
      = ∑ v, w v := by
    have hbad : (Finset.univ.filter (fun v => ∃ k, ε ≤ |d k v|) : Finset V)
        = Finset.univ.filter (fun v => ¬(∀ k, |d k v| < ε)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩ h
        exact absurd (h k) (not_lt.2 hk)
      · intro h
        by_contra hcon
        push Not at hcon
        exact h hcon
    rw [hbad]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v => ∀ k, |d k v| < ε) w
  rw [hw1] at hsplit
  linarith

/-! ### Нижняя граница класса : если каждая точка
проигрывает какому-то k (нет ε-хорошей точки), то
|K| ≥ e^{2ε²/(b−a)²} — контрапозиция вероятностного метода
(covering-number bound). -/
theorem class_size_lower {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hcover : ∀ v : V, ∃ k : K, ε ≤ d k v) :
    Real.exp (2 * ε ^ 2 / (b - a) ^ 2)
      ≤ (Fintype.card K : ℝ) := by
  -- `hoeffding_union_tail` gives |K| * c >= 1
  have hunion := hoeffding_union_tail w d a b (fun v => (hw v).le) hw1 hlt hbd hc hε
  -- плохой фильтр покрывает всё: масса = 1
  have hsub : (Finset.univ : Finset V)
      ⊆ Finset.univ.filter (fun v => ∃ k, ε ≤ d k v) :=
    fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcover v⟩
  have h1le : (1:ℝ) ≤ ∑ v ∈ Finset.univ.filter
      (fun v => ∃ k, ε ≤ d k v), w v := by
    rw [← hw1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => le_of_lt (hw v))
  have hkey : (1:ℝ) ≤ (Fintype.card K : ℝ)
      * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := h1le.trans hunion
  -- divide: exp(2..) <= |K|
  have hcpos : (0:ℝ) < Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) :=
    exp_pos _
  have : (1:ℝ) / Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)
      ≤ (Fintype.card K : ℝ) := by
    rw [div_le_iff₀ hcpos]
    exact hkey
  -- 1/e^{-t} = e^{t}
  have hinv : (1:ℝ) / Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)
      = Real.exp (2 * ε ^ 2 / (b - a) ^ 2) := by
    rw [one_div]
    field_simp
    rw [← Real.exp_add]
    have hz : -(2 * ε ^ 2 / (b - a) ^ 2) + 2 * ε ^ 2 / (b - a) ^ 2 = 0 := by ring
    rw [hz, Real.exp_zero]
  rwa [hinv] at this

/-! ### Калибровка допуска: ε := (b−a)·√(ln(1/θ)/2)
даёт ровно e^{−2ε²/(b−a)²} = θ: хвост класса при
калиброванном ε есть |K|·θ. -/
theorem tolerance_calibration (b θ : ℝ) (hb : 0 < b) (hθ1 : 0 < θ)
    (hθ2 : θ < 1) :
    Real.exp (-2 * ((b * Real.sqrt (Real.log (1/θ)/2)) ^ 2) / b ^ 2)
      = θ := by
  have hRpos : (0:ℝ) < b ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hlogpos : (0:ℝ) < Real.log (1/θ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hθ1]
    linarith
  -- раскрываем квадрат: (b * sqrt(L/2))^2 = b^2 * L/2
  have hsq : (b * Real.sqrt (Real.log (1/θ)/2)) ^ 2
      = b ^ 2 * (Real.log (1/θ)/2) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  rw [hsq]
  -- exponent: -2 * (b^2 * L/2) / b^2 = -L
  have hexp : -2 * (b ^ 2 * (Real.log (1/θ)/2)) / b ^ 2
      = -Real.log (1/θ) := by
    field_simp
  rw [hexp, Real.exp_neg (Real.log (1/θ)), Real.exp_log (by
    rw [lt_div_iff₀ hθ1]; linarith), one_div, inv_inv]

/-! ### Калиброванная двусторонняя масса: при
ε = (b−a)√(ln(1/θ)/2) масса точек,
хороших для всего класса, ≥ 1 − 2|K|θ. -/
theorem calibrated_two_sided_mass {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0)
    (θ : ℝ) (hθ1 : 0 < θ) (hθ2 : θ < 1) :
    1 - 2 * (Fintype.card K : ℝ) * θ
      ≤ ∑ v ∈ Finset.univ.filter
          (fun v => ∀ k, |d k v| < (b - a) * Real.sqrt (Real.log (1/θ)/2)),
          w v := by
  -- `two_sided_good_mass` at calibrated eps
  set ε : ℝ := (b - a) * Real.sqrt (Real.log (1/θ)/2) with hε
  have hεpos : (0:ℝ) ≤ ε := by
    have hR : (0:ℝ) ≤ b - a := by linarith
    have hone : (1:ℝ) < 1/θ := by
      rw [lt_div_iff₀ hθ1]
      linarith
    have hlog : (0:ℝ) ≤ Real.log (1/θ) :=
      le_of_lt (Real.log_pos hone)
    apply mul_nonneg
    · exact hR
    · exact Real.sqrt_nonneg _
  have hmass := two_sided_good_mass w d a b hw hw1 hlt hbd hc hεpos
  -- переписываем множитель exp через `tolerance_calibration`
  have hcal := tolerance_calibration (b - a) θ (by linarith) hθ1 hθ2
  rw [hcal] at hmass
  exact hmass

/-! ### Двусторонняя хорошая точка: при
2|K|e^{−2ε²/(b−a)²} < 1 существует v: ∀k |d k v| < ε
(вероятностный метод на двусторонней границе). -/
theorem two_sided_good_point {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : 2 * (Fintype.card K : ℝ)
      * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) < 1) :
    ∃ v : V, ∀ k : K, |d k v| < ε := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset V)
      ⊆ Finset.univ.filter (fun v => ∃ k, ε ≤ |d k v|) :=
    fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcon v⟩
  have h1le : (1:ℝ) ≤ ∑ v ∈ Finset.univ.filter
      (fun v => ∃ k, ε ≤ |d k v|), w v := by
    rw [← hw1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => le_of_lt (hw v))
  have htwo := two_sided_union_tail w d a b hw hw1 hlt hbd hc hε
  linarith


/-! ### Калиброванная хорошая точка: при 2|K|θ < 1
существует v, равномерно ε_θ-хорошая для всего класса,
ε_θ = (b−a)√(ln(1/θ)/2). -/
theorem calibrated_good_point {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0)
    (θ : ℝ) (hθ1 : 0 < θ) (hθ2 : θ < 1)
    (hsmall : 2 * (Fintype.card K : ℝ) * θ < 1) :
    ∃ v : V, ∀ k : K,
      |d k v| < (b - a) * Real.sqrt (Real.log (1/θ)/2) := by
  -- `uniform_good_point` с калиброванным eps
  have hεpos : (0:ℝ) ≤ (b - a) * Real.sqrt (Real.log (1/θ)/2) := by
    have hR : (0:ℝ) ≤ b - a := by linarith
    have hone : (1:ℝ) < 1/θ := by
      rw [lt_div_iff₀ hθ1]
      linarith
    apply mul_nonneg hR _
    exact Real.sqrt_nonneg _
  have hcal := tolerance_calibration (b - a) θ (by linarith) hθ1 hθ2
  have hcond : 2 * (Fintype.card K : ℝ)
      * Real.exp (-2 * ((b - a) * Real.sqrt (Real.log (1/θ)/2)) ^ 2
        / (b - a) ^ 2) < 1 := by
    rw [hcal]
    linarith
  exact two_sided_good_point w d a b hw hw1 hlt hbd hc hεpos hcond


/-- **Калиброванная масса по мощности класса**: при `θ = δ/(2|K|)` масса точек,
равномерно ε-хороших для всего класса, `≥ 1 − δ` при
`ε = (b−a)·√(ln(2|K|/δ)/2)`. -/
theorem class_calibrated_mass {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] [Nonempty K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ∑ v ∈ Finset.univ.filter
      (fun v => ∀ k, |d k v|
        < (b - a) * Real.sqrt (Real.log (2 * (Fintype.card K : ℝ) / δ) / 2)),
      w v := by
  have hMpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set θ : ℝ := δ / (2 * (Fintype.card K : ℝ)) with hθ
  have hθ1 : 0 < θ := by rw [hθ]; positivity
  have hcard1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    have h := Fintype.card_pos (α := K)
    exact_mod_cast h
  have hθ2 : θ < 1 := by
    rw [hθ]
    rw [div_lt_one (by positivity : (0:ℝ) < 2 * (Fintype.card K : ℝ))]
    nlinarith [hδ1, hcard1]
  have hmass := calibrated_two_sided_mass w d a b hw hw1 hlt hbd hc θ hθ1 hθ2
  have h2Mθ : 2 * (Fintype.card K : ℝ) * θ = δ := by
    rw [hθ]; field_simp
  rw [h2Mθ] at hmass
  -- 1/θ = 2|K|/δ
  have hinv : 1 / θ = 2 * (Fintype.card K : ℝ) / δ := by
    rw [hθ]; field_simp
  rw [hinv] at hmass
  exact hmass

/-- **MDL-форма (III.2, часть PAC-Bayes)**: если `|K| ≤ 2^H`, порог `ε` можно взять
`(b−a)·√((H·ln2 + ln(1/δ) + ln2)/2)`; сложность класса входит как `H·ln 2` бит. -/
theorem class_calibrated_mass_bits {V K : Type*} [Fintype V]
    [Nonempty V] [Fintype K] [Nonempty K] (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0)
    (H : ℝ) (hcard : (Fintype.card K : ℝ) ≤ 2 ^ H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ∑ v ∈ Finset.univ.filter
      (fun v => ∀ k, |d k v|
        < (b - a) * Real.sqrt (((H + 1) * Real.log 2 + Real.log (1 / δ)) / 2)),
      w v := by
  have hMpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hbase := class_calibrated_mass w d a b hw hw1 hlt hbd hc hδ0 hδ1
  -- сравнение порогов
  have hlog2 : Real.log 2 = Real.log 2 := rfl
  have h2Hpos : (0 : ℝ) < 2 ^ H := by positivity
  have hlogM : Real.log (Fintype.card K : ℝ) ≤ H * Real.log 2 := by
    have h := Real.log_le_log hMpos hcard
    rwa [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h
  have h2Mδ : (0 : ℝ) < 2 * (Fintype.card K : ℝ) / δ := by positivity
  have hcmp : Real.log (2 * (Fintype.card K : ℝ) / δ)
      ≤ (H + 1) * Real.log 2 + Real.log (1 / δ) := by
    rw [Real.log_div (by positivity) hδ0.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (Fintype.card K : ℝ) ≠ 0),
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) hδ0.ne', Real.log_one]
    linarith [hlogM]
  have hsqrtle : Real.sqrt (Real.log (2 * (Fintype.card K : ℝ) / δ) / 2)
      ≤ Real.sqrt (((H + 1) * Real.log 2 + Real.log (1 / δ)) / 2) := by
    apply Real.sqrt_le_sqrt
    linarith
  have hbpos : 0 ≤ b - a := by linarith
  have hle : (b - a) * Real.sqrt (Real.log (2 * (Fintype.card K : ℝ) / δ) / 2)
      ≤ (b - a) * Real.sqrt (((H + 1) * Real.log 2 + Real.log (1 / δ)) / 2) :=
    mul_le_mul_of_nonneg_left hsqrtle hbpos
  have hsub : Finset.univ.filter
      (fun v : V => ∀ k : K, |d k v|
        < (b - a) * Real.sqrt (Real.log (2 * (Fintype.card K : ℝ) / δ) / 2))
      ⊆ Finset.univ.filter
      (fun v : V => ∀ k : K, |d k v|
        < (b - a) * Real.sqrt (((H + 1) * Real.log 2 + Real.log (1 / δ)) / 2)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro k
    exact lt_of_lt_of_le (hv k) hle
  exact le_trans hbase (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun v _ _ => le_of_lt (hw v)))

end Hagi.Ensemble
