/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# MixtureCoding — сжатие смесью экспертов: регрет-форма

`archiver.py` (HAGI_v2) кодирует только предсказанием модели и проигрывает
`zlib -9` ~25% на типичных потоках. Альтернатива: арифметический кодер на
смеси `p_mix = Σ w_k p_k` экспертов (модель, PPM-3, zlib как эксперт), веса —
Hedge (`MirrorHedge`, `mwu_sqrt_bound`).

* `mixCE w p = -log Σ w_k p_k` — CE смеси на символе;
* `mixCE_le_best_regret` — `mixCE ≤ CE_j − log w_j`: смесь не хуже любого
  эксперта с положительным весом на `log(1/w_j)`;
* `hedge_negLogW_le` — для Hedge-весов `w_k = e^{-L_k}/Z`:
  `-log w_j ≤ (L_j − m) + log K` (`m ≤ L_k`), т.е. bpb смеси ≤ bpb лучшего
  эксперта + `log₂K + regret` нат/символ.
-/

open scoped BigOperators

namespace Hagi.Information.MixtureCoding

/-- CE смеси предикторов на символе: `-log Σ w_k p_k`. -/
noncomputable def mixCE {K : Type*} [Fintype K] (w : K → ℝ) (p : K → ℝ) : ℝ :=
  -Real.log (∑ k, w k * p k)
theorem mixCE_le_best_regret {K : Type*} [Fintype K] (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (j : K) (hwj : 0 < w j) (p : K → ℝ) (hp : ∀ k, 0 < p k) :
    mixCE w p ≤ -Real.log (p j) - Real.log (w j) := by
  have hle : w j * p j ≤ ∑ k, w k * p k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (hw0 k) (hp k).le) (Finset.mem_univ j)
  have h1 : Real.log (w j * p j) ≤ Real.log (∑ k, w k * p k) :=
    Real.log_le_log (mul_pos hwj (hp j)) hle
  rw [Real.log_mul hwj.ne' (hp j).ne'] at h1
  unfold mixCE
  linarith
theorem hedge_negLogW_le {K : Type*} [Fintype K] [Nonempty K] (L : K → ℝ) (m : ℝ)
    (hmin : ∀ k, m ≤ L k) (j : K) :
    -Real.log (Real.exp (-L j) / ∑ k, Real.exp (-L k))
      ≤ (L j - m) + Real.log (Fintype.card K : ℝ) := by
  have hZpos : 0 < ∑ k, Real.exp (-L k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hZle : ∑ k, Real.exp (-L k) ≤ (Fintype.card K : ℝ) * Real.exp (-m) := by
    calc ∑ k, Real.exp (-L k) ≤ ∑ k, Real.exp (-m) := Finset.sum_le_sum (fun k _ =>
        Real.exp_monotone (by linarith [hmin k]))
      _ = (Fintype.card K : ℝ) * Real.exp (-m) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hexpm : Real.exp m * Real.exp (-m) = 1 := by rw [← Real.exp_add]; simp
  have hZm : Real.exp m * ∑ k, Real.exp (-L k) ≤ (Fintype.card K : ℝ) := by
    calc Real.exp m * ∑ k, Real.exp (-L k)
        ≤ Real.exp m * ((Fintype.card K : ℝ) * Real.exp (-m)) :=
          mul_le_mul_of_nonneg_left hZle (Real.exp_pos _).le
      _ = (Fintype.card K : ℝ) := by
        rw [← mul_assoc, mul_comm (Real.exp m) (Fintype.card K : ℝ), mul_assoc, hexpm, mul_one]
  have hw : Real.exp (-(L j - m)) / (Fintype.card K : ℝ)
      ≤ Real.exp (-L j) / ∑ k, Real.exp (-L k) := by
    rw [div_le_div_iff₀ hK hZpos]
    have hmul : Real.exp (-(L j - m)) = Real.exp (-L j) * Real.exp m := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    have hcancel : (0:ℝ) < Real.exp (-L j) := Real.exp_pos _
    calc Real.exp (-L j) * Real.exp m * ∑ k, Real.exp (-L k)
        = Real.exp (-L j) * (Real.exp m * ∑ k, Real.exp (-L k)) := by ring
      _ ≤ Real.exp (-L j) * (Fintype.card K : ℝ) := mul_le_mul_of_nonneg_left hZm hcancel.le
  have h1 := Real.log_le_log (div_pos (Real.exp_pos _) hK) hw
  rw [Real.log_div (Real.exp_ne_zero _) hK.ne', Real.log_exp,
    Real.log_div (Real.exp_ne_zero _) hZpos.ne', Real.log_exp] at h1
  have h2 : -Real.log (Real.exp (-L j) / ∑ k, Real.exp (-L k))
      = L j + Real.log (∑ k, Real.exp (-L k)) := by
    rw [Real.log_div (Real.exp_ne_zero _) hZpos.ne', Real.log_exp]; ring
  have h3 : Real.log (∑ k, Real.exp (-L k)) ≤ Real.log (Fintype.card K : ℝ) - m := by linarith
  rw [h2]
  linarith
section SumVsMix

/-- **Сумма CE ≥ CE смеси (анти-теорема §4.3.2 «double CE bias»).** Потеря
«`CE_нейро + CE_симв`» (двойной учёт) не меньше потери смеси `−ln(W·p₁ + (1−W)·p₂)`,
если `p₁, p₂ ≤ 1` (вероятности). Равенство — только в вырожденных случаях. -/
theorem sum_ce_ge_mix (w p₁ p₂ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ ≤ 1) :
    (-Real.log p₁) + (-Real.log p₂) ≥ -Real.log (w * p₁ + (1 - w) * p₂) := by
  have hpos : 0 < w * p₁ + (1 - w) * p₂ := by
    by_cases hw0' : w = 0
    · simpa [hw0', zero_mul, zero_add] using hp₂0
    by_cases hw1' : w = 1
    · simpa [hw1', sub_self, zero_mul, add_zero] using hp₁0
    exact add_pos (mul_pos (lt_of_le_of_ne hw0 (Ne.symm hw0')) hp₁0)
      (mul_pos (sub_pos.2 (lt_of_le_of_ne hw1 hw1')) hp₂0)
  have hlog : -Real.log p₁ + -Real.log p₂ = -Real.log (p₁ * p₂) := by
    have : Real.log (p₁ * p₂) = Real.log p₁ + Real.log p₂ := Real.log_mul (ne_of_gt hp₁0) (ne_of_gt hp₂0)
    rw [this]; ring
  have hle : Real.log (p₁ * p₂) ≤ Real.log (w * p₁ + (1 - w) * p₂) :=
    Real.log_le_log (mul_pos hp₁0 hp₂0) (by
      have hid : w * p₁ + (1 - w) * p₂ - p₁ * p₂ = w * p₁ * (1 - p₂) + (1 - w) * p₂ * (1 - p₁) := by ring
      have hnn : 0 ≤ w * p₁ * (1 - p₂) + (1 - w) * p₂ * (1 - p₁) :=
        add_nonneg (mul_nonneg (mul_nonneg hw0 hp₁0.le) (sub_nonneg.2 hp₂1))
          (mul_nonneg (mul_nonneg (sub_nonneg.2 hw1) hp₂0.le) (sub_nonneg.2 hp₁1))
      have h0 : 0 ≤ w * p₁ + (1 - w) * p₂ - p₁ * p₂ := by rw [hid]; exact hnn
      linarith)
  rw [hlog]
  exact neg_le_neg hle

/-- **Двойной учёт удваивает градиент.** Если обе модели дают одинаковую вероятность
`p(y)` на верном байте, то `CE_mix(y) = −ln p(y)` (смесь не зависит от весов), а
`CE_sum(y) = −2·ln p(y)`; производная `CE_sum` ровно вдвое больше производной `CE_mix`.
Следовательно эффективный шаг optimizations удваивается и константа η* теоремы
спуска (Bennett) перестаёт быть безопасной. -/
theorem sum_ce_grad_double_at_equal (p : ℝ → ℝ) (x v : ℝ)
    (hp : ∀ y, 0 < p y) (hp' : HasDerivAt p v x) :
    HasDerivAt (fun y => (-Real.log (p y)) + (-Real.log (p y))) (2 * (-v / p x)) x := by
  have h1 : HasDerivAt (fun y => -Real.log (p y)) (-(v / p x)) x := by
    have h2 : HasDerivAt (fun y => Real.log (p y)) (v / p x) x := by
      have h3 : HasDerivAt (fun y => Real.log (p y)) ((p x)⁻¹ * v) x :=
        (Real.hasDerivAt_log (ne_of_gt (hp x))).comp x hp'
      simpa [inv_mul_eq_div] using h3
    have := h2.neg
    convert this using 1 <;> simp [neg_div]
  have := h1.add h1
  convert this using 1 <;> ring

/-- **Шаг, сертифицированный по CE нейрона, безопасен для смеси.** Если символьная
часть не зависит от параметров (`p₂` константа), градиент смеси по `p₁` равен
`−W/p_mix`, и `W/p_mix ≤ 1/p₁` (т.к. `p_mix ≥ W·p₁`): модуль градиента смеси не
превосходит модуля градиента чистой CE нейрона. Поэтому certified_step по
logits (Bennett/MUON η*) остаётся валидным и при `HAGI_MIX_W < 1`. -/
theorem mix_grad_scale_le_pure (w p₁ p₂ : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) : w / (w * p₁ + (1 - w) * p₂) ≤ 1 / p₁ := by
  have hpos : 0 < w * p₁ + (1 - w) * p₂ := by
    calc (0:ℝ) < w * p₁ := mul_pos hw0 hp₁
      _ = w * p₁ + 0 := by ring
      _ ≤ w * p₁ + (1 - w) * p₂ := add_le_add (le_refl _) (mul_nonneg (sub_nonneg.2 hw1) hp₂.le)
  rw [div_le_div_iff₀ hpos hp₁]
  nlinarith [mul_pos hw0 hp₁, mul_nonneg (sub_nonneg.2 hw1) hp₂.le]

/-- **Парализация ствола через Bypass (OmniHAGI v2 §А.5).** Градиент смеси
`−ln((1−α)p₁ + αp₂)` по `p₁` равен `(1−α)/p_mix`. Если байпас лучше нейрона в
`η⁻¹` раз (`p₂ = p₁/η`, `η < 1`), то множитель относительно чистого градиента `1/p₁`
не превосходит `(1−α)·η/α` — при `α → 1` затухает линейно по `(1−α)`, т.е. ствол
перестаёт учить нелинейные остатки. Поэтому нужны раздельные контуры: ствол — на чистом
CE, байпас — на Clopper–Pearson калибровке, смешение — золотым сечением на валидации. -/
theorem bypass_paralysis_factor (α p₁ p₂ : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) :
    (1 - α) / ((1 - α) * p₁ + α * p₂) ≤ ((1 - α) / α) * (p₁ / p₂) * (1 / p₁) := by
  have hmix : 0 < (1 - α) * p₁ + α * p₂ :=
    add_pos (mul_pos (sub_pos.2 hα1) hp₁) (mul_pos hα0 hp₂)
  rw [div_le_iff₀ hmix]
  have hlow : α * p₂ ≤ (1 - α) * p₁ + α * p₂ := by linarith [mul_pos (sub_pos.2 hα1) hp₁]
  have hstep : (1 - α) ≤ ((1 - α) / α) * (p₁ / p₂) * (1 / p₁) * (α * p₂) := by
    field_simp [ne_of_gt hα0, ne_of_gt hp₁, ne_of_gt hp₂, ne_of_gt (sub_pos.2 hα1)] <;> simp
  have hK : 0 ≤ ((1 - α) / α) * (p₁ / p₂) * (1 / p₁) :=
    mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.2 (le_of_lt hα1)) hα0.le) (div_nonneg hp₁.le hp₂.le))
      (by positivity)
  exact le_trans hstep (mul_le_mul_of_nonneg_left hlow hK)

/-- **Следствие: при фиксированном превосходстве байпаса `η = p₁/p₂` градиент ствола
затухает как `(1−α)/α` при `α → 1`.** Формально: `(1−α)/p_mix ≤ ((1−α)/α)·η·(1/p₁)`. -/
theorem bypass_paralysis_eta (α p₁ η : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp₁ : 0 < p₁)
    (hη : 0 < η) :
    (1 - α) / ((1 - α) * p₁ + α * (p₁ / η)) ≤ ((1 - α) / α) * η * (1 / p₁) := by
  have hp₂ : 0 < p₁ / η := div_pos hp₁ hη
  have h := bypass_paralysis_factor α p₁ (p₁ / η) hα0 hα1 hp₁ hp₂
  have hid : p₁ / (p₁ / η) = η := by field_simp [ne_of_gt hp₁, ne_of_gt hη]
  rw [hid] at h
  exact h

end SumVsMix

/-- **Строгая Йенсен для двух точек**: `log((p+q)/2) > (log p + log q)/2` при `p≠q>0`
(AM-GM строго: `(p+q)/2 > √(pq)`). -/
theorem log_two_point_strict (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    (Real.log p + Real.log q) / 2 < Real.log ((p + q) / 2) := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hrpos : 0 < Real.sqrt (p * q) := Real.sqrt_pos.2 hpq
  have hsq : Real.sqrt (p * q) ^ 2 = p * q := Real.sq_sqrt hpq.le
  have hdiff : p - q ≠ 0 := sub_ne_zero.2 hne
  have hsqpos : 0 < (p - q) ^ 2 := by positivity
  have hsq2 : p * q < ((p + q) / 2) ^ 2 := by nlinarith [hsq, hsqpos]
  have hsumpos : 0 < (p + q) / 2 := by linarith
  have hgt : Real.sqrt (p * q) < (p + q) / 2 := by
    nlinarith [hsq2, hsq, hrpos, hsumpos]
  have h1 : Real.log (Real.sqrt (p * q)) < Real.log ((p + q) / 2) :=
    Real.log_lt_log hrpos hgt
  have h2 : (Real.log p + Real.log q) / 2 = Real.log (Real.sqrt (p * q)) := by
    have hlogmul : Real.log (p * q) = Real.log p + Real.log q := Real.log_mul hp.ne' hq.ne'
    have hlogsq : Real.log (p * q) = 2 * Real.log (Real.sqrt (p * q)) := by
      rw [← hsq, Real.log_pow]
      norm_num
    linarith
  linarith

/-- **Строгий разрыв Йенсена для смеси двух экспертов**: при `p≠q>0` смесь `(p+q)/2`
строго лучше среднего логарифмических потерь (посимвольная комплементарность). -/
theorem mixCE_pair_lt_avg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    mixCE (fun _ : Fin 2 => (1 : ℝ) / 2) (fun i : Fin 2 => if i = 0 then p else q)
      < ((-Real.log p) + (-Real.log q)) / 2 := by
  unfold mixCE
  have hsum : ∑ i : Fin 2, (1 : ℝ) / 2 * (if i = 0 then p else q) = (p + q) / 2 := by
    rw [Fin.sum_univ_two]
    simp
    ring
  rw [hsum]
  have h := log_two_point_strict p q hp hq hne
  linarith

/-- **Свидетельство синергии (комплементарность)**: два эксперта на двух символах
`(9/10, 1/10)` и `(1/10, 9/10)`: каждый одиночный эксперт суммарно платит
`log(10/9) + log 10 ≈ 2.408`, смесь — `2·log 2 ≈ 1.386`. -/
theorem synergy_witness :
    2 * Real.log 2 < Real.log (10 / 9) + Real.log 10 := by
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [← h2, ← Real.log_mul (by norm_num) (by norm_num)]
  apply Real.log_lt_log (by norm_num)
  norm_num

variable {K : Type*} [Fintype K]

/-- Ненормированный вес Fixed-Share перед наблюдением `t`:
`v₀ = 1/K`, `v_{t+1}(k) = p_{t,k}·((1−α)·v_t(k) + (α/K)·Σ_j v_t(j))`. -/
noncomputable def fsV (p : ℕ → K → ℝ) (α : ℝ) : ℕ → K → ℝ
  | 0 => fun _ => (1 : ℝ) / (Fintype.card K : ℝ)
  | t + 1 => fun k =>
      p t k * ((1 - α) * fsV p α t k + α / (Fintype.card K : ℝ) * ∑ j, fsV p α t j)

/-- Сумма ненормированных весов (предсказательная масса смеси). -/
noncomputable def fsL (p : ℕ → K → ℝ) (α : ℝ) (t : ℕ) : ℝ := ∑ k, fsV p α t k

theorem fsV_zero (p : ℕ → K → ℝ) (α : ℝ) : fsV p α 0 = fun _ => (1 : ℝ) / (Fintype.card K : ℝ) := by
  rfl

theorem fsV_succ (p : ℕ → K → ℝ) (α : ℝ) (t : ℕ) (k : K) :
    fsV p α (t + 1) k
      = p t k * ((1 - α) * fsV p α t k + α / (Fintype.card K : ℝ) * fsL p α t) := by
  rfl

theorem fsV_nonneg (p : ℕ → K → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp : ∀ t k, 0 ≤ p t k) (hK : 0 < Fintype.card K) :
    ∀ t k, 0 ≤ fsV p α t k := by
  intro t
  induction t with
  | zero =>
    intro k
    rw [fsV_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  | succ t ih =>
    intro k
    rw [fsV_succ]
    have hsum : 0 ≤ fsL p α t := Finset.sum_nonneg (fun j _ => ih j)
    have hcard : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
    have h1 : 0 ≤ (1 - α) * fsV p α t k := mul_nonneg (by linarith) (ih k)
    have h2 : 0 ≤ α / (Fintype.card K : ℝ) * fsL p α t :=
      mul_nonneg (div_nonneg hα0 hcard.le) hsum
    exact mul_nonneg (hp t k) (add_nonneg h1 h2)

theorem fsV_le_fsL (p : ℕ → K → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp : ∀ t k, 0 ≤ p t k) (hK : 0 < Fintype.card K) (t : ℕ) (k : K) :
    fsV p α t k ≤ fsL p α t := by
  unfold fsL
  exact Finset.single_le_sum (fun j _ => fsV_nonneg p α hα0 hα1 hp hK t j) (Finset.mem_univ k)

/-- Теневой вес пути компаратора `σ`: `s₀ = 1/K`,
`s_{t+1} = s_t · p_t(σ t) · [1 (t=0); (1−α) (σ t = σ(t−1)); α/K (переключение)]`. -/
noncomputable def fsShadow [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K) : ℕ → ℝ
  | 0 => (1 : ℝ) / (Fintype.card K : ℝ)
  | t + 1 => fsShadow p α σ t * p t (σ t) *
      (if t = 0 then 1 else if σ t = σ (t - 1) then (1 - α) else α / (Fintype.card K : ℝ))

theorem fsL_zero (p : ℕ → K → ℝ) (α : ℝ) (hK : 0 < Fintype.card K) : fsL p α 0 = 1 := by
  unfold fsL
  rw [show (fun _ : K => fsV p α 0 _) = (fun _ : K => (1 : ℝ) / (Fintype.card K : ℝ)) from by
    funext k; rw [fsV_zero]]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
  field_simp

/-- **Теневой вес ≤ вес компаратора**: `s_{t+1} ≤ v_{t+1}(σ t)` (неотрицательность `p ≥ 0`). -/
theorem fsShadow_le_fsV [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ t k, 0 ≤ p t k) (hK : 0 < Fintype.card K) :
    ∀ t, fsShadow p α σ (t + 1) ≤ fsV p α (t + 1) (σ t) := by
  intro t
  induction t with
  | zero =>
    rw [fsShadow, fsV_succ, fsL_zero p α hK]
    simp only [↓reduceIte, mul_one]
    have h1 : fsShadow p α σ 0 = (1 : ℝ) / (Fintype.card K : ℝ) := rfl
    have h2 : fsV p α 0 (σ 0) = (1 : ℝ) / (Fintype.card K : ℝ) := rfl
    rw [h1, h2]
    have hK' : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
    have hcomb : (1 - α) * (1 / (Fintype.card K : ℝ)) + α / (Fintype.card K : ℝ)
        = 1 / (Fintype.card K : ℝ) := by field_simp; ring
    rw [hcomb]
    exact le_of_eq (by ring)
  | succ t ih =>
    rw [fsV_succ, fsShadow]
    simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
    have hcard : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
    have hL : fsV p α (t + 1) (σ t) ≤ fsL p α (t + 1) :=
      fsV_le_fsL p α hα0 hα1 hp hK (t + 1) (σ t)
    by_cases hs : σ (t + 1) = σ t
    · rw [hs]
      simp only [↓reduceIte]
      have hv : (1 - α) * fsShadow p α σ (t + 1)
          ≤ (1 - α) * fsV p α (t + 1) (σ t) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hsum : 0 ≤ α / (Fintype.card K : ℝ) * fsL p α (t + 1) :=
        mul_nonneg (div_nonneg hα0 hcard.le)
          (Finset.sum_nonneg (fun j _ => fsV_nonneg p α hα0 hα1 hp hK (t + 1) j))
      calc fsShadow p α σ (t + 1) * p (t + 1) (σ t) * (1 - α)
          = p (t + 1) (σ t) * ((1 - α) * fsShadow p α σ (t + 1)) := by ring
        _ ≤ p (t + 1) (σ t)
              * ((1 - α) * fsV p α (t + 1) (σ t)
                  + α / (Fintype.card K : ℝ) * fsL p α (t + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (hp _ _)
            linarith
    · simp only [hs, ↓reduceIte]
      have hle : α / (Fintype.card K : ℝ) * fsShadow p α σ (t + 1)
          ≤ α / (Fintype.card K : ℝ) * fsL p α (t + 1) :=
        mul_le_mul_of_nonneg_left (le_trans ih hL) (div_nonneg hα0 hcard.le)
      have hv' : 0 ≤ (1 - α) * fsV p α (t + 1) (σ (t + 1)) :=
        mul_nonneg (by linarith) (fsV_nonneg p α hα0 hα1 hp hK (t + 1) (σ (t + 1)))
      calc fsShadow p α σ (t + 1) * p (t + 1) (σ (t + 1))
              * (α / (Fintype.card K : ℝ))
          = p (t + 1) (σ (t + 1))
              * (α / (Fintype.card K : ℝ) * fsShadow p α σ (t + 1)) := by ring
        _ ≤ p (t + 1) (σ (t + 1))
              * ((1 - α) * fsV p α (t + 1) (σ (t + 1))
                  + α / (Fintype.card K : ℝ) * fsL p α (t + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (hp _ _)
            linarith

/-- **Fixed-Share: теневой вес ≤ масса смеси** — для горизонта `N ≥ 1`
`s_N ≤ Σ_k v_N(k)` (отсюда `−log fsL N ≤ −log s_N` — регрет-форма). -/
theorem fsShadow_le_fsL [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ t k, 0 ≤ p t k) (hK : 0 < Fintype.card K) :
    ∀ N, 1 ≤ N → fsShadow p α σ N ≤ fsL p α N := by
  intro N hN
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact le_trans (fsShadow_le_fsV p α σ hα0 hα1 hp hK t)
    (fsV_le_fsL p α hα0 hα1 hp hK (t + 1) (σ t))

/-- Множитель тени на шаге `t`: `1` при `t = 0`, `1−α` при продолжении, `α/K` при переключении. -/
noncomputable def fsFactor [DecidableEq K] (α : ℝ) (σ : ℕ → K) (t : ℕ) : ℝ :=
  if t = 0 then 1 else if σ t = σ (t - 1) then (1 - α) else α / (Fintype.card K : ℝ)

theorem fsShadow_succ [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K) (t : ℕ) :
    fsShadow p α σ (t + 1) = fsShadow p α σ t * p t (σ t) * fsFactor α σ t := rfl

theorem fsFactor_pos [DecidableEq K] (α : ℝ) (σ : ℕ → K) (hα0 : 0 < α) (hα1 : α < 1)
    (hK : 0 < Fintype.card K) (t : ℕ) : 0 < fsFactor α σ t := by
  unfold fsFactor
  split_ifs with h0 hs
  · exact one_pos
  · linarith
  · have hK' : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
    exact div_pos hα0 hK'

theorem fsShadow_pos [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K)
    (hα0 : 0 < α) (hα1 : α < 1) (hp : ∀ t k, 0 < p t k) (hK : 0 < Fintype.card K) :
    ∀ t, 0 < fsShadow p α σ t := by
  intro t
  induction t with
  | zero =>
    simp only [fsShadow]
    exact div_pos one_pos (by exact_mod_cast hK)
  | succ t ih =>
    rw [fsShadow_succ]
    exact mul_pos (mul_pos ih (hp t (σ t))) (fsFactor_pos α σ hα0 hα1 hK t)

/-- **Телескоп логарифма теневого веса**:
`log s_N = log(1/K) + Σ_{t<N} log p_t(σ t) + Σ_{t<N} log f_t`. -/
theorem log_fsShadow [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K)
    (hα0 : 0 < α) (hα1 : α < 1) (hp : ∀ t k, 0 < p t k) (hK : 0 < Fintype.card K) :
    ∀ N, Real.log (fsShadow p α σ N)
      = Real.log (1 / (Fintype.card K : ℝ)) + (∑ t ∈ Finset.range N, Real.log (p t (σ t)))
        + (∑ t ∈ Finset.range N, Real.log (fsFactor α σ t)) := by
  intro N
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [fsShadow]
    ring
  | succ N ih =>
    rw [fsShadow_succ]
    have h1 : 0 < fsShadow p α σ N := fsShadow_pos p α σ hα0 hα1 hp hK N
    have h2 : 0 < p N (σ N) := hp N (σ N)
    have h3 : 0 < fsFactor α σ N := fsFactor_pos α σ hα0 hα1 hK N
    rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
    rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- **Regret-форма Fixed-Share**: для горизонта `N ≥ 1`
`−log (массы смеси) ≤ Σ −log p_t(σ t) + log K + Σ −log f_t`. -/
theorem fixed_share_regret [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K)
    (hα0 : 0 < α) (hα1 : α < 1) (hp : ∀ t k, 0 < p t k) (hK : 0 < Fintype.card K) :
    ∀ N, 1 ≤ N →
      -Real.log (fsL p α N)
        ≤ (∑ t ∈ Finset.range N, -Real.log (p t (σ t)))
          + Real.log (Fintype.card K : ℝ)
          + (∑ t ∈ Finset.range N, -Real.log (fsFactor α σ t)) := by
  intro N hN
  have hpos : 0 < fsShadow p α σ N := fsShadow_pos p α σ hα0 hα1 hp hK N
  have hle : fsShadow p α σ N ≤ fsL p α N :=
    fsShadow_le_fsL p α σ hα0.le (le_of_lt hα1) (fun t k => (hp t k).le) hK N hN
  have hlog : Real.log (fsShadow p α σ N) ≤ Real.log (fsL p α N) := Real.log_le_log hpos hle
  have h1 : -Real.log (fsL p α N) ≤ -Real.log (fsShadow p α σ N) := by linarith
  have hform := log_fsShadow p α σ hα0 hα1 hp hK N
  have h2 : -Real.log (fsShadow p α σ N)
      = (∑ t ∈ Finset.range N, -Real.log (p t (σ t)))
        + Real.log (Fintype.card K : ℝ)
        + (∑ t ∈ Finset.range N, -Real.log (fsFactor α σ t)) := by
    rw [hform]
    have hS1 : -(∑ t ∈ Finset.range N, Real.log (p t (σ t)))
        = ∑ t ∈ Finset.range N, -Real.log (p t (σ t)) := by
      rw [Finset.sum_neg_distrib]
    have hS2 : -(∑ t ∈ Finset.range N, Real.log (fsFactor α σ t))
        = ∑ t ∈ Finset.range N, -Real.log (fsFactor α σ t) := by
      rw [Finset.sum_neg_distrib]
    have hlogK : Real.log (1 / (Fintype.card K : ℝ)) = -Real.log (Fintype.card K : ℝ) := by
      rw [one_div, Real.log_inv]
    linarith [hS1, hS2, hlogK]
  exact le_trans h1 (le_of_eq h2)

/-- Число переключений компаратора среди шагов `1..t−1`. -/
noncomputable def fsSwitch [DecidableEq K] (σ : ℕ → K) : ℕ → ℕ
  | 0 => 0
  | t + 1 => fsSwitch σ t + (if t = 0 then 0 else if σ t = σ (t - 1) then 0 else 1)

/-- Число «продолжений» компаратора среди шагов `1..t−1`. -/
noncomputable def fsStay [DecidableEq K] (σ : ℕ → K) : ℕ → ℕ
  | 0 => 0
  | t + 1 => fsStay σ t + (if t = 0 then 0 else if σ t = σ (t - 1) then 1 else 0)

/-- Сумма логарифмов множителей тени в счётчиковой форме:
`Σ_{t<N} log f_t = stay·log(1−α) + sw·log(α/K)`. -/
theorem sum_log_fsFactor [DecidableEq K] (α : ℝ) (σ : ℕ → K) :
    ∀ N, (∑ t ∈ Finset.range N, Real.log (fsFactor α σ t))
      = (fsStay σ N : ℝ) * Real.log (1 - α)
        + (fsSwitch σ N : ℝ) * Real.log (α / (Fintype.card K : ℝ)) := by
  intro N
  induction N with
  | zero => simp [fsStay, fsSwitch]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases eq_or_ne N 0 with h0 | hne
    · subst h0
      simp [fsFactor, fsStay, fsSwitch]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      by_cases hs : σ (k + 1) = σ k
      · simp [fsFactor, fsStay, fsSwitch, hs]
        ring
      · simp [fsFactor, fsStay, fsSwitch, hs]
        ring

/-- **Regret-форма Fixed-Share в счётчиках переключений**:
`−log fsL N ≤ Σ −log p_t(σ t) + log K + stay·(−log(1−α)) + sw·log(K/α)`. -/
theorem fixed_share_regret_counts [DecidableEq K] (p : ℕ → K → ℝ) (α : ℝ) (σ : ℕ → K)
    (hα0 : 0 < α) (hα1 : α < 1) (hp : ∀ t k, 0 < p t k) (hK : 0 < Fintype.card K) :
    ∀ N, 1 ≤ N →
      -Real.log (fsL p α N)
        ≤ (∑ t ∈ Finset.range N, -Real.log (p t (σ t)))
          + Real.log (Fintype.card K : ℝ)
          + (fsStay σ N : ℝ) * (-Real.log (1 - α))
          + (fsSwitch σ N : ℝ) * Real.log ((Fintype.card K : ℝ) / α) := by
  intro N hN
  have h1 := fixed_share_regret p α σ hα0 hα1 hp hK N hN
  have hK' : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
  have hid : (∑ t ∈ Finset.range N, -Real.log (fsFactor α σ t))
      = (fsStay σ N : ℝ) * (-Real.log (1 - α))
        + (fsSwitch σ N : ℝ) * Real.log ((Fintype.card K : ℝ) / α) := by
    have hld : Real.log ((Fintype.card K : ℝ) / α)
        = -Real.log (α / (Fintype.card K : ℝ)) := by
      rw [Real.log_div hK'.ne' hα0.ne', Real.log_div hα0.ne' hK'.ne']
      ring
    rw [Finset.sum_neg_distrib, sum_log_fsFactor α σ N, hld]
    ring
  rw [hid] at h1
  simpa only [add_assoc] using h1

end Hagi.Information.MixtureCoding
