/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.LogitSelfConcord
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# LogitBennett — односторонняя мажоранта Беннета из 1-самосогласованности

Синтез V11 (п. А.2), вывод. Для `ℓ(t) = log(1 + eᵗ)` из `|ℓ'''| ≤ ℓ''`
(`LogitSelfConcord`) следует точная локальная мажоранта

`ℓ(t+h) − ℓ(t) − ℓ'(t)h ≤ ℓ''(t)·(e^{|h|} − 1 − |h|)`.

Доказательство: (A) рост второй производной `ℓ''(t+s) ≤ e^s ℓ''(t)` при
`s ≥ 0` (прямая алгебра сигмоиды, `sigmoid_sq_shift_right`); (B) абстрактная
лемма о вогнутой функции `concave_bound_right` (`ψ'' ≤ 0`, `ψ(0) = ψ'(0) = 0`
на `[0,h]` ⇒ `ψ(h) ≤ 0`, через `antitoneOn_of_deriv_nonpos` и
`monotoneOn_of_deriv_nonneg`); (C) невязка `bennettPsi` с `ψ'' = ℓ''(t+s) −
ℓ''(t)e^s ≤ 0`; отрицательный шаг — через симметрию `ℓ(−x) = ℓ(x) − x` и
`σ(−x) = 1 − σ(x)` (вторая производная при этом инвариантна).

Следствие для Newton–IRLS в `HAGI_v2`: локальный радиус безопасности шага
задаётся `ℓ''(t)` (а не глобальной `M₃ = 1/(6√3)`), а квадратичная модель
`(1/2)ℓ''(t)h²` занижает прирост не более чем на `ℓ''(t)(e^{|h|} − 1 − |h| − h²/2)`.
-/


open Set

namespace Hagi.Model.LogitBennett

open Hagi.Model.LogitSelfConcord

/-- Вогнутая мажоранта: если `ψ'' ≤ 0` на `[0,h]`, `ψ(0) = ψ'(0) = 0`, то `ψ(h) ≤ 0`. -/
theorem concave_bound_right {ψ : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hψ : Differentiable ℝ ψ) (hd : Differentiable ℝ (deriv ψ))
    (h2 : ∀ s ∈ Icc 0 h, deriv (deriv ψ) s ≤ 0)
    (h0 : ψ 0 = 0) (h0' : deriv ψ 0 = 0) : ψ h ≤ 0 := by
  have hanti : AntitoneOn (deriv ψ) (Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h) hd.continuous.continuousOn
      hd.differentiableOn (fun s hs => h2 s (interior_subset hs))
  have hle : ∀ s ∈ Icc 0 h, deriv ψ s ≤ 0 := fun s hs =>
    (hanti (left_mem_Icc.mpr hh) hs hs.1).trans (le_of_eq h0')
  have hmono : MonotoneOn (fun s => -ψ s) (Icc 0 h) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 h) hψ.continuous.continuousOn.neg
      hψ.differentiableOn.neg (by
        intro s hs
        have hdn : deriv (fun s => -ψ s) s = -deriv ψ s := by
          have := deriv.neg (f := ψ) (x := s)
          simpa [Pi.neg_def] using this
        rw [hdn, neg_nonneg]
        exact hle s (interior_subset hs))
  have hm := hmono (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  simp only [neg_le_neg_iff] at hm
  rwa [h0] at hm
/-- Рост второй производной вправо: `σ(t+h)(1−σ(t+h)) ≤ e^h·σ(t)(1−σ(t))` при `h ≥ 0`. -/
theorem sigmoid_sq_shift_right {t h : ℝ} (hh : 0 ≤ h) :
    Real.sigmoid (t + h) * (1 - Real.sigmoid (t + h)) ≤ Real.exp h * (Real.sigmoid t * (1 - Real.sigmoid t)) := by
  have hr : Real.sigmoid (t + h) ≤ Real.exp h * Real.sigmoid t := by
    have hn : -(t + h) = -t - h := by ring
    have hB : (0:ℝ) < 1 + Real.exp (-t - h) := by positivity
    have hA : (0:ℝ) < 1 + Real.exp (-t) := by positivity
    have hmul : Real.exp h * (1 + Real.exp (-t - h)) = Real.exp h + Real.exp (-t) := by
      rw [mul_add, ← Real.exp_add]; congr 1 <;> ring
    have hle : (1:ℝ) ≤ Real.exp h := by
      exact Real.one_le_exp hh
    have core : 1 / (1 + Real.exp (-t - h)) ≤ Real.exp h / (1 + Real.exp (-t)) := by
      rw [div_le_div_iff₀ hB hA, one_mul, hmul]
      linarith
    rw [Real.sigmoid_def, Real.sigmoid_def, hn]
    simpa [div_eq_mul_inv] using core
  have h1 : 1 - Real.sigmoid (t + h) ≤ 1 - Real.sigmoid t := by
    have := Real.sigmoid_le (by linarith : t ≤ t + h)
    linarith
  have hn : (0:ℝ) ≤ 1 - Real.sigmoid (t + h) := sub_nonneg.mpr (Real.sigmoid_le_one _)
  have hn' : (0:ℝ) ≤ 1 - Real.sigmoid t := sub_nonneg.mpr (Real.sigmoid_le_one _)
  have hs : (0:ℝ) ≤ Real.sigmoid t := Real.sigmoid_nonneg t
  have hexp : (0:ℝ) ≤ Real.exp h := (Real.exp_pos h).le
  calc Real.sigmoid (t + h) * (1 - Real.sigmoid (t + h))
      ≤ (Real.exp h * Real.sigmoid t) * (1 - Real.sigmoid (t + h)) :=
        mul_le_mul_of_nonneg_right hr hn
    _ ≤ (Real.exp h * Real.sigmoid t) * (1 - Real.sigmoid t) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hexp hs)
    _ = Real.exp h * (Real.sigmoid t * (1 - Real.sigmoid t)) := by ring
theorem hasDerivAt_logitLoss_shift (t : ℝ) (s : ℝ) :
    HasDerivAt (fun s => logitLoss (t + s)) (Real.sigmoid (t + s)) s := by
  have h := (hasDerivAt_logitLoss (t + s)).comp s ((hasDerivAt_const t (x := s)).add (hasDerivAt_id s))
  simpa [Function.comp_def] using h
/-- Функция-невязка мажоранты Беннета: `ψ(s) = ℓ(t+s) − ℓ(t) − ℓ'(t)s − ℓ''(t)(e^s − 1 − s)`. -/
noncomputable def bennettPsi (t : ℝ) (s : ℝ) : ℝ :=
  logitLoss (t + s) - logitLoss t - Real.sigmoid t * s
    - Real.sigmoid t * (1 - Real.sigmoid t) * (Real.exp s - 1 - s)
theorem hasDerivAt_bennettPsi (t : ℝ) (s : ℝ) :
    HasDerivAt (bennettPsi t) (Real.sigmoid (t + s) - Real.sigmoid t
      - Real.sigmoid t * (1 - Real.sigmoid t) * (Real.exp s - 1)) s := by
  have h := (((hasDerivAt_logitLoss_shift t s).sub (hasDerivAt_const (logitLoss t) (x := s))).sub
    ((hasDerivAt_const (Real.sigmoid t) (x := s)).mul (hasDerivAt_id s))).sub
    ((hasDerivAt_const (Real.sigmoid t * (1 - Real.sigmoid t)) (x := s)).mul
      (((Real.hasDerivAt_exp s).sub (hasDerivAt_const (1:ℝ) (x := s))).sub (hasDerivAt_id s)))
  unfold bennettPsi
  convert h using 1
  · funext x; simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring
theorem deriv_bennettPsi (t : ℝ) : deriv (bennettPsi t) = fun s => Real.sigmoid (t + s) - Real.sigmoid t
    - Real.sigmoid t * (1 - Real.sigmoid t) * (Real.exp s - 1) :=
  funext fun s => (hasDerivAt_bennettPsi t s).deriv
theorem hasDerivAt_bennettPsi_second (t : ℝ) (s : ℝ) :
    HasDerivAt (deriv (bennettPsi t)) (Real.sigmoid (t + s) * (1 - Real.sigmoid (t + s))
      - Real.sigmoid t * (1 - Real.sigmoid t) * Real.exp s) s := by
  rw [deriv_bennettPsi]
  have hshift : HasDerivAt (fun s => Real.sigmoid (t + s))
      (Real.sigmoid (t + s) * (1 - Real.sigmoid (t + s))) s := by
    simpa only [Function.comp_def, mul_one, zero_add] using
      (hasDerivAt_sigmoid_sq (t + s)).comp s ((hasDerivAt_const t (x := s)).add (hasDerivAt_id s))
  have h := (hshift.sub (hasDerivAt_const (Real.sigmoid t) (x := s))).sub
    ((hasDerivAt_const (Real.sigmoid t * (1 - Real.sigmoid t)) (x := s)).mul
      ((Real.hasDerivAt_exp s).sub (hasDerivAt_const (1:ℝ) (x := s))))
  convert h using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring
/-- **Односторонняя мажоранта Беннета (шаг вперёд):** при `h ≥ 0`
`ℓ(t+h) − ℓ(t) − ℓ'(t)h ≤ ℓ''(t)(e^h − 1 − h)`. -/
theorem bennett_right {t h : ℝ} (hh : 0 ≤ h) :
    logitLoss (t + h) - logitLoss t - Real.sigmoid t * h
      ≤ Real.sigmoid t * (1 - Real.sigmoid t) * (Real.exp h - 1 - h) := by
  have hdiff : Differentiable ℝ (bennettPsi t) := fun s => (hasDerivAt_bennettPsi t s).differentiableAt
  have hd : Differentiable ℝ (deriv (bennettPsi t)) := fun s => (hasDerivAt_bennettPsi_second t s).differentiableAt
  have h2 : ∀ s ∈ Icc 0 h, deriv (deriv (bennettPsi t)) s ≤ 0 := by
    intro s hs
    have hle := sigmoid_sq_shift_right (t := t) (h := s) hs.1
    have e : deriv (deriv (bennettPsi t)) s = Real.sigmoid (t + s) * (1 - Real.sigmoid (t + s))
        - Real.sigmoid t * (1 - Real.sigmoid t) * Real.exp s := (hasDerivAt_bennettPsi_second t s).deriv
    rw [e]; linarith
  have h0 : bennettPsi t 0 = 0 := by
    simp [bennettPsi]
  have h0' : deriv (bennettPsi t) 0 = 0 := by
    rw [deriv_bennettPsi]; simp
  have := concave_bound_right hh hdiff hd h2 h0 h0'
  unfold bennettPsi at this
  linarith
/-- Симметрия: `ℓ(−x) = ℓ(x) − x`. -/
theorem logitLoss_neg (x : ℝ) : logitLoss (-x) = logitLoss x - x := by
  unfold logitLoss
  have h : 1 + Real.exp (-x) = (1 + Real.exp x) * Real.exp (-x) := by
    rw [add_mul, Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero x)]
    ring
  rw [h, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  ring
/-- **Односторонняя мажоранта Беннета (произвольный шаг):**
`ℓ(t+h) − ℓ(t) − ℓ'(t)h ≤ ℓ''(t)(e^{|h|} − 1 − |h|)`. -/
theorem bennett_majorant (t h : ℝ) :
    logitLoss (t + h) - logitLoss t - Real.sigmoid t * h
      ≤ Real.sigmoid t * (1 - Real.sigmoid t) * (Real.exp |h| - 1 - |h|) := by
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]; exact bennett_right hh
  · have hH : |h| = -h := abs_of_neg hh
    rw [hH]
    have hb := bennett_right (t := -t) (h := -h) (neg_nonneg.mpr hh.le)
    have e1 := logitLoss_neg t
    have e2 := logitLoss_neg (t + h)
    rw [Real.sigmoid_neg] at hb
    have hn0 : -t + -h = -(t + h) := by ring
    rw [hn0, e1, e2] at hb
    have e3 : (1 - Real.sigmoid t) * (1 - (1 - Real.sigmoid t)) = Real.sigmoid t * (1 - Real.sigmoid t) := by ring
    rw [e3] at hb
    have hs : Real.sigmoid (-(t + h)) = 1 - Real.sigmoid (t + h) := Real.sigmoid_neg _
    nlinarith [hb]

/-- Масштабная инвариантность квадратичной (Popoviciu) мажоранты: `U_c(η) = c²·U(η)`,
поэтому оптимальный шаг `η* = 4V/R²` (`R ≠ 0`) не зависит от масштаба входа `c`.
(Для гибридной мажоранты с Bennett-членом `ψ(ηM)` такой инвариантности нет — проверено
численно: argmin меняется с `c`.) -/
theorem popov_majorant_scale_invariant (V R c η : ℝ) :
    -(η) * (c ^ 2 * V) + η ^ 2 * (c * R) ^ 2 / 8 = c ^ 2 * (-η * V + η ^ 2 * R ^ 2 / 8) := by
  ring
theorem popov_optimal_step_scale_invariant (V R c : ℝ) (hR : R ≠ 0) :
    ∀ η : ℝ, -((4 * V / R ^ 2)) * (c ^ 2 * V) + (4 * V / R ^ 2) ^ 2 * (c * R) ^ 2 / 8
      ≤ -η * (c ^ 2 * V) + η ^ 2 * (c * R) ^ 2 / 8 := by
  intro η
  rw [popov_majorant_scale_invariant, popov_majorant_scale_invariant]
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  refine mul_le_mul_of_nonneg_left ?_ hc2
  have key : (-η * V + η ^ 2 * R ^ 2 / 8)
      - (-(4 * V / R ^ 2) * V + (4 * V / R ^ 2) ^ 2 * R ^ 2 / 8)
      = (R ^ 2 / 8) * (η - 4 * V / R ^ 2) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ (R ^ 2 / 8) * (η - 4 * V / R ^ 2) ^ 2 := by positivity
  linarith


end Hagi.Model.LogitBennett
