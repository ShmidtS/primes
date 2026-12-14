/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Распределение бюджета ремонта забывания

При экспоненциальном убывании забывания (`c_i·e^{−n_i/τ}` после `n_i` байтов
ремонта домена `i`) минимум по минимаксу остаточного вреда даёт
водоналивание в логарифмах, а не правило `n_i ∝ √c_i`.
Доказана нижняя граница минимакса (`repair_minimax_lower`), существование
порога (`budget_threshold_exists`) и выполнимость (`waterfilling_feasible`):
водоналивание в логарифмах `n_i = τ·max(0, ln c_i − ln r*)` оптимально по минимаксу.
-/

open Finset

namespace Hagi.Learning.RepairAllocation

/-- **Один домен:** если остаточный вред `c·e^{−n/τ}` не выше `r`, то
`n ≥ τ·max(0, ln c − ln r)`. -/
theorem repair_one_domain (n c τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) (hc : 0 < c) (hn : 0 ≤ n)
    (h : c * Real.exp (-(n / τ)) ≤ r) : τ * max 0 (Real.log c - Real.log r) ≤ n := by
  rcases le_or_gt (Real.log r) (Real.log c) with hle | hlt
  · have hm : max 0 (Real.log c - Real.log r) = Real.log c - Real.log r :=
      max_eq_right (sub_nonneg.2 hle)
    rw [hm]
    have hpos : 0 < r / c := div_pos hr hc
    have h1 : Real.exp (-(n / τ)) ≤ r / c := (le_div_iff₀' hc).2 h
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    rw [Real.log_div (ne_of_gt hr) (ne_of_gt hc)] at h2
    have h3 : τ * -(n / τ) ≤ τ * (Real.log r - Real.log c) := mul_le_mul_of_nonneg_left h2 hτ.le
    have h4 : τ * -(n / τ) = -n := by field_simp
    rw [h4] at h3
    linarith
  · have hm : max 0 (Real.log c - Real.log r) = 0 := max_eq_left (sub_nonpos.2 hlt.le)
    rw [hm, mul_zero]; exact hn

/-- **Нижняя граница минимакса при экспоненциальном убывании забывания.** Если после
`n_i` байтов ремонта остаточный вред домена `i` равен `c_i·e^{−n_i/τ}` и все остаточные
вреды не выше `r`, то `τ·Σ max(0, ln c_i − ln r) ≤ Σ n_i`. Контрапозиция: при бюджете
`Σ n_i ≤ N` и `N < τ·Σ max(0, ln c_i − ln r)` хотя бы один домен остаётся с вредом больше `r`.
Следствие (внешнее): минимаксное распределение — водоналивание в логарифмах,
`n_i = τ·(ln c_i − ln r*)₊`; правило `n_i ∝ √c_i` из этой модели не следует. -/
theorem repair_minimax_lower {ι : Type*} [Fintype ι] (n c : ι → ℝ) (τ r : ℝ)
    (hτ : 0 < τ) (hr : 0 < r) (hc : ∀ i, 0 < c i) (hn : ∀ i, 0 ≤ n i)
    (h : ∀ i, c i * Real.exp (-(n i / τ)) ≤ r) :
    τ * ∑ i, max 0 (Real.log (c i) - Real.log r) ≤ ∑ i, n i := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun i => τ * max 0 (Real.log (c i) - Real.log r))
    (g := fun i => n i) (fun i _ => repair_one_domain (n i) (c i) τ r hτ hr (hc i) (hn i) (h i))
  rw [← Finset.mul_sum] at hsum
  exact hsum

/-- Функция бюджета: `g r = τ·Σ max(0, ln c_i − ln r)` — сколько байтов нужно, чтобы
довести все остаточные вреды до `r` (при остаточном вреде `c_i·e^{−n_i/τ}`). -/
noncomputable def budgetFn {ι : Type*} [Fintype ι] (c : ι → ℝ) (τ : ℝ) (r : ℝ) : ℝ :=
  τ * ∑ i, max 0 (Real.log (c i) - Real.log r)
theorem budgetFn_contOn {ι : Type*} [Fintype ι] (c : ι → ℝ) (τ : ℝ) : ContinuousOn (budgetFn c τ) (Set.Ioi 0) := by
  unfold budgetFn
  refine ContinuousOn.const_mul ?_ τ
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  exact (Continuous.max continuous_const continuous_id).comp_continuousOn
    ((continuousOn_const).sub (Real.continuousOn_log.mono fun r hr => (Set.mem_Ioi.1 hr).ne'))
theorem budgetFn_antitoneOn {ι : Type*} [Fintype ι] (c : ι → ℝ) (hτ : 0 ≤ τ) :
    AntitoneOn (budgetFn c τ) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ h
  unfold budgetFn
  apply mul_le_mul_of_nonneg_left _ hτ
  apply Finset.sum_le_sum
  intro i _
  exact max_le_max (le_refl 0) (sub_le_sub_left (Real.log_le_log (Set.mem_Ioi.1 hr₁) h) _)
theorem budgetFn_eq_zero_of_ge {ι : Type*} [Fintype ι] (c : ι → ℝ) (τ : ℝ) {r : ℝ} (hc : ∀ i, 0 < c i)
    (hr : ∀ i, c i ≤ r) : budgetFn c τ r = 0 := by
  unfold budgetFn
  rw [Finset.mul_sum, Finset.sum_eq_zero]
  intro i _
  exact mul_eq_zero_of_right _ (max_eq_left (sub_nonpos.2 (Real.log_le_log (hc i) (hr i))))
theorem budgetFn_ge_single {ι : Type*} [Fintype ι] (c : ι → ℝ) (hτ : 0 ≤ τ) (j : ι) (r : ℝ) :
    τ * (Real.log (c j) - Real.log r) ≤ budgetFn c τ r := by
  unfold budgetFn
  rw [Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log (c j) - Real.log r)) hτ) ?_
  exact single_le_sum (f := fun i => τ * max 0 (Real.log (c i) - Real.log r))
    (fun i _ => mul_nonneg hτ (le_max_left _ _)) (mem_univ j)
/-- **Существование порога водоналивания:** при `c_i > 0`, `τ > 0`, `N > 0` найдётся
`r* > 0` с `τ·Σ max(0, ln c_i − ln r*) = N` — бюджет `N` расходуется ровно. -/
theorem budget_threshold_exists {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) (τ N : ℝ) (hc : ∀ i, 0 < c i) (hτ : 0 < τ)
    (hN : 0 < N) : ∃ r, 0 < r ∧ budgetFn c τ r = N := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  set r₀ : ℝ := c m * Real.exp (-(N / τ)) with hr₀def
  have hcm : 0 < c m := hc m
  have hr₀pos : 0 < r₀ := mul_pos hcm (Real.exp_pos _)
  have hle : r₀ ≤ c m := by
    have hdiv : 0 < N / τ := div_pos hN hτ
    have he : Real.exp (-(N / τ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := mul_le_mul_of_nonneg_left he hcm.le
    nlinarith [this]
  have hlog : Real.log (c m) - Real.log r₀ = N / τ := by
    rw [hr₀def, Real.log_mul (ne_of_gt hcm) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hzero : budgetFn c τ (c m) = 0 := budgetFn_eq_zero_of_ge c τ hc (fun i => hm i (mem_univ i))
  have hge : N ≤ budgetFn c τ r₀ := by
    have h := budgetFn_ge_single c hτ.le m r₀
    rw [hlog] at h
    field_simp at h
    exact h
  have hlo : budgetFn c τ (c m) ≤ N := by rw [hzero]; exact hN.le
  have hmem : N ∈ Set.Icc (budgetFn c τ (c m)) (budgetFn c τ r₀) := Set.mem_Icc.mpr ⟨hlo, hge⟩
  have hcont : ContinuousOn (budgetFn c τ) (Set.Icc r₀ (c m)) :=
    (budgetFn_contOn c τ).mono fun r hr => Set.mem_Ioi.mpr (lt_of_lt_of_le hr₀pos hr.1)
  have hiv := intermediate_value_Icc' hle hcont hmem
  simp only [Set.mem_image] at hiv
  obtain ⟨r, hrmem, hrval⟩ := hiv
  exact ⟨r, lt_of_lt_of_le hr₀pos hrmem.1, hrval⟩

/-- Скалярная лемма водоналивания: `c·e^{−(ln c − ln r)} = r` при `c, r > 0`. -/
theorem waterfill_residual_eq (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    c * Real.exp (-(Real.log c - Real.log r)) = r := by
  have h : Real.log c - Real.log r = Real.log (c / r) := (Real.log_div (ne_of_gt hc) (ne_of_gt hr)).symm
  have hexp : Real.exp (Real.log (c / r)) = c / r := Real.exp_log (div_pos hc hr)
  rw [h, Real.exp_neg, hexp]
  field_simp
/-- **Водоналивание выполнимо:** при `c_i > 0`, `τ > 0` и пороге `r` с
`budgetFn c τ r = N` распределение `n_i = τ·max(0, ln c_i − ln r)` тратит ровно `N`
и оставляет каждый домен с остаточным вредом не выше `r`. Вместе с `repair_minimax_lower`
(никакое распределение бюджета `N` не даёт всех остатков ниже `r`) это доказывает
оптимальность водоналивания в логарифмах по минимаксу. -/
theorem waterfilling_feasible {ι : Type*} [Fintype ι] (c : ι → ℝ) (τ N r : ℝ)
    (hc : ∀ i, 0 < c i) (hτ : 0 < τ) (hr : 0 < r) (hb : budgetFn c τ r = N) :
    (∑ i, τ * max 0 (Real.log (c i) - Real.log r) = N) ∧
    (∀ i, c i * Real.exp (-((τ * max 0 (Real.log (c i) - Real.log r)) / τ)) ≤ r) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.mul_sum]; exact hb
  · intro i
    rcases le_or_gt (Real.log r) (Real.log (c i)) with hle | hlt
    · have hm : max 0 (Real.log (c i) - Real.log r) = Real.log (c i) - Real.log r :=
        max_eq_right (sub_nonneg.2 hle)
      rw [hm, mul_div_cancel_left₀ _ (ne_of_gt hτ)]
      exact (waterfill_residual_eq (c i) r (hc i) hr).le
    · have hm : max 0 (Real.log (c i) - Real.log r) = 0 := max_eq_left (sub_nonpos.2 hlt.le)
      rw [hm, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      have hle : c i ≤ r := by
        by_contra hnot
        have hclt : r < c i := lt_of_not_ge hnot
        have := Real.log_lt_log hr hclt
        linarith
      exact hle

/-- **Нижняя граница минимакса при «температурах» доменов:** если остаточный вред домена `i`
равен `c_i·e^{−n_i/τ_i}` (`τ_i > 0` — сколько байтов ремонта нужно данному домену, чтобы
снять вред в `e` раз) и все остаточные вреды ≤ `r`, то `Σ τ_i·max(0, ln c_i − ln r) ≤ Σ n_i`.
Тёплый домен (большое `τ_i`) требует больше байтов на ту же долю вреда. -/
theorem repair_minimax_lower_tau {ι : Type*} [Fintype ι] (n c τ : ι → ℝ) (r : ℝ)
    (hτ : ∀ i, 0 < τ i) (hr : 0 < r) (hc : ∀ i, 0 < c i) (hn : ∀ i, 0 ≤ n i)
    (h : ∀ i, c i * Real.exp (-(n i / τ i)) ≤ r) :
    ∑ i, τ i * max 0 (Real.log (c i) - Real.log r) ≤ ∑ i, n i :=
  Finset.sum_le_sum (fun i _ => repair_one_domain (n i) (c i) (τ i) r (hτ i) hr (hc i) (hn i) (h i))

/-- Функция бюджета с «температурами»: `g r = Σ τ_i·max(0, ln c_i − ln r)`. -/
noncomputable def budgetFnTau {ι : Type*} [Fintype ι] (c τ : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, τ i * max 0 (Real.log (c i) - Real.log r)
theorem budgetFnTau_contOn {ι : Type*} [Fintype ι] (c τ : ι → ℝ) :
    ContinuousOn (budgetFnTau c τ) (Set.Ioi 0) := by
  unfold budgetFnTau
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  exact ContinuousOn.const_mul ((Continuous.max continuous_const continuous_id).comp_continuousOn
    ((continuousOn_const).sub (Real.continuousOn_log.mono fun r hr => (Set.mem_Ioi.1 hr).ne'))) _
theorem budgetFnTau_antitoneOn {ι : Type*} [Fintype ι] (c τ : ι → ℝ) (hτ : ∀ i, 0 ≤ τ i) :
    AntitoneOn (budgetFnTau c τ) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ h
  unfold budgetFnTau
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (max_le_max (le_refl 0) (sub_le_sub_left (Real.log_le_log (Set.mem_Ioi.1 hr₁) h) _)) (hτ i)
theorem budgetFnTau_eq_zero_of_ge {ι : Type*} [Fintype ι] (c τ : ι → ℝ) {r : ℝ}
    (hc : ∀ i, 0 < c i) (hr : ∀ i, c i ≤ r) : budgetFnTau c τ r = 0 := by
  unfold budgetFnTau
  rw [Finset.sum_eq_zero]
  intro i _
  exact mul_eq_zero_of_right _ (max_eq_left (sub_nonpos.2 (Real.log_le_log (hc i) (hr i))))
theorem budgetFnTau_ge_single {ι : Type*} [Fintype ι] (c τ : ι → ℝ) (j : ι) (r : ℝ)
    (hτ : ∀ i, 0 ≤ τ i) : τ j * (Real.log (c j) - Real.log r) ≤ budgetFnTau c τ r := by
  unfold budgetFnTau
  refine le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log (c j) - Real.log r)) (hτ j)) ?_
  exact single_le_sum (f := fun i => τ i * max 0 (Real.log (c i) - Real.log r))
    (fun i _ => mul_nonneg (hτ i) (le_max_left _ _)) (mem_univ j)
/-- **Термостат существует:** при `c_i > 0`, `τ_i > 0`, `N > 0` найдётся общий порог `r* > 0`
с `Σ τ_i·max(0, ln c_i − ln r*) = N` — «температура», при которой суммарная потребность в ремонте
равна бюджету. -/
theorem budget_threshold_tau_exists {ι : Type*} [Fintype ι] [Nonempty ι] (c τ : ι → ℝ) (N : ℝ)
    (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 < τ i) (hN : 0 < N) :
    ∃ r, 0 < r ∧ budgetFnTau c τ r = N := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  set r₀ : ℝ := c m * Real.exp (-(N / τ m)) with hr₀def
  have hcm : 0 < c m := hc m
  have hτm : 0 < τ m := hτ m
  have hr₀pos : 0 < r₀ := mul_pos hcm (Real.exp_pos _)
  have hle : r₀ ≤ c m := by
    have he : Real.exp (-(N / τ m)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := div_pos hN hτm; linarith)
    have := mul_le_mul_of_nonneg_left he hcm.le
    nlinarith [this]
  have hlog : Real.log (c m) - Real.log r₀ = N / τ m := by
    rw [hr₀def, Real.log_mul (ne_of_gt hcm) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hzero : budgetFnTau c τ (c m) = 0 := budgetFnTau_eq_zero_of_ge c τ hc (fun i => hm i (mem_univ i))
  have hge : N ≤ budgetFnTau c τ r₀ := by
    have h := budgetFnTau_ge_single c τ m r₀ (fun i => (hτ i).le)
    rw [hlog] at h
    field_simp at h
    exact h
  have hlo : budgetFnTau c τ (c m) ≤ N := by rw [hzero]; exact hN.le
  have hmem : N ∈ Set.Icc (budgetFnTau c τ (c m)) (budgetFnTau c τ r₀) := Set.mem_Icc.mpr ⟨hlo, hge⟩
  have hcont : ContinuousOn (budgetFnTau c τ) (Set.Icc r₀ (c m)) :=
    (budgetFnTau_contOn c τ).mono fun r hr => Set.mem_Ioi.mpr (lt_of_lt_of_le hr₀pos hr.1)
  have hiv := intermediate_value_Icc' hle hcont hmem
  simp only [Set.mem_image] at hiv
  obtain ⟨r, hrmem, hrval⟩ := hiv
  exact ⟨r, lt_of_lt_of_le hr₀pos hrmem.1, hrval⟩
/-- **Термостат выполним:** при температурах `τ_i` распределение `n_i = τ_i·max(0, ln c_i − ln r)`
тратит ровно `N` и оставляет каждому домену вред не выше `r`. С `repair_minimax_lower_tau`
это доказывает оптимальность взвешенного водоналивания по минимаксу: тёплым доменам
(большое `τ_i`) достаётся больше байтов на тот же логарифм вреда. -/
theorem waterfilling_tau_feasible {ι : Type*} [Fintype ι] (c τ : ι → ℝ) (N r : ℝ)
    (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 < τ i) (hr : 0 < r) (hb : budgetFnTau c τ r = N) :
    (∑ i, τ i * max 0 (Real.log (c i) - Real.log r) = N) ∧
    (∀ i, c i * Real.exp (-((τ i * max 0 (Real.log (c i) - Real.log r)) / τ i)) ≤ r) := by
  refine ⟨hb, ?_⟩
  intro i
  rcases le_or_gt (Real.log r) (Real.log (c i)) with hle | hlt
  · have hmx : max 0 (Real.log (c i) - Real.log r) = Real.log (c i) - Real.log r :=
      max_eq_right (sub_nonneg.2 hle)
    rw [hmx, mul_div_cancel_left₀ _ (ne_of_gt (hτ i))]
    exact (waterfill_residual_eq (c i) r (hc i) hr).le
  · have hmx : max 0 (Real.log (c i) - Real.log r) = 0 := max_eq_left (sub_nonpos.2 hlt.le)
    rw [hmx, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have hle : c i ≤ r := by
      by_contra hnot
      have hclt : r < c i := lt_of_not_ge hnot
      have := Real.log_lt_log hr hclt
      linarith
    exact hle

/-- **Бюджет приёмов: источник с наибольшей ожидаемой отдачей забирает весь бюджет**
(TO-CODE 21zz, доп. 5: повторы против новых доменов). Источник `i` даёт выигрыш `g i` с
вероятностью `p i` (независимо от истории); цена одного приёма одинакова. Тогда при бюджете
`N = a + b` приёмов ожидаемый выигрыш `a·r₁ + b·r₂` (где `r i = p i·g i`) не превосходит
`N·max r₁ r₂`, и всякий приём, отданный источнику с меньшей отдачей, уменьшает выигрыш
пропорционально разности отдач. Следствие для кода: пока `p_retry·g_retry > p_new·g_new`,
каждый новый домен на место повтора стоит `(r_retry − r_new)` нат/байт ожидаемого проигрыша. -/
theorem budget_rate_split (a b r₁ r₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * r₁ + b * r₂ ≤ (a + b) * max r₁ r₂ := by
  rcases le_total r₁ r₂ with h | h
  · rw [max_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  · rw [max_eq_left h]
    have : b * r₁ ≥ b * r₂ := mul_le_mul_of_nonneg_left h hb
    nlinarith

/-- Цена перекоса: отдать `b` приёмов источнику с меньшей отдачей `r₂ ≤ r₁` — потерять ровно
`b·(r₁ − r₂)` относительно всех приёмов у лучшего источника. -/
theorem budget_rate_cost (a b r₁ r₂ : ℝ) :
    (a + b) * r₁ - (a * r₁ + b * r₂) = b * (r₁ - r₂) := by ring

end Hagi.Learning.RepairAllocation
