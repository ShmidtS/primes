/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

namespace Hagi.Model.CertStepDoubling
/-!
# Удвоение сертифицированного шага
Мажоранта сертификата: `M(η) = η·a + (η·R)²/8` при `a ≤ 0`, `R > 0`
(`ceOneHot_alongNext_le_logitRange`: `a = dirAction`, `R = dirLogitRange`).
-/

/-- Мажоранта сертификата: линейный член `η·a` плюс квадратичный `(η·R)²/8`. -/
noncomputable def majorant (a R η : ℝ) : ℝ := η * a + (η * R) ^ 2 / 8

/-- **Сертифицированный шаг `η* = −4a/R²` — точка минимума мажоранты**, минимум
равен `−2a²/R²`. -/
theorem certified_step_min (a R : ℝ) (hR : 0 < R) :
    majorant a R (-4 * a / R ^ 2) = -2 * a ^ 2 / R ^ 2 ∧
    ∀ η, majorant a R (-4 * a / R ^ 2) ≤ majorant a R η := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hne : R ^ 2 ≠ 0 := ne_of_gt hR2
  have hid : ∀ η, majorant a R η - majorant a R (-4 * a / R ^ 2)
      = (R ^ 2 / 8) * (η + 4 * a / R ^ 2) ^ 2 := by
    intro η
    unfold majorant
    field_simp
    ring
  constructor
  · have h := hid (-4 * a / R ^ 2)
    have hz : (-4 * a / R ^ 2 + 4 * a / R ^ 2) ^ 2 = (0 : ℝ) := by ring
    rw [hz] at h
    simp only [mul_zero] at h
    unfold majorant at h ⊢
    field_simp at h ⊢
    linarith
  · intro η
    have h := hid η
    have hsq : 0 ≤ (R ^ 2 / 8) * (η + 4 * a / R ^ 2) ^ 2 := by positivity
    linarith

/-- **Удвоенный шаг не гарантирует ничего.** При `η = 2·η*` мажоранта равна мажоранте
в нуле: убывание может быть нулевым. -/
theorem doubled_step_zero_guarantee (a R : ℝ) (hR : 0 < R) :
    majorant a R (2 * (-4 * a / R ^ 2)) = majorant a R 0 := by
  unfold majorant
  field_simp
  ring

/-- **Гарантия по масштабу `s = η/η*` равна `s·(2 − s)·2a²/R²`:** максимальна при
`s = 1` (сертифицированный шаг), нулевая при `s = 0` и `s = 2`, отрицательна при
`s > 2`. При `s = 2.5` убыток `1.25·a²/R²`. -/
theorem guarantee_of_scale (a R s : ℝ) (hR : 0 < R) :
    majorant a R (s * (-4 * a / R ^ 2)) - majorant a R 0 = -(2 * s - s ^ 2) * (2 * a ^ 2 / R ^ 2) := by
  unfold majorant
  field_simp
  ring

/-- **При `s > 2` мажоранта выше стартовой**: сертификат предсказывает не убывание,
а рост (если `a ≠ 0`). -/
theorem guarantee_neg_of_gt_two (a R s : ℝ) (hR : 0 < R) (hs : 2 < s) (ha : a ≠ 0) :
    majorant a R 0 < majorant a R (s * (-4 * a / R ^ 2)) := by
  have h := guarantee_of_scale a R s hR
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hs2 : 0 < s - 2 := by linarith
  have hs0 : 0 < s := by linarith
  have hc : 0 < 2 * a ^ 2 / R ^ 2 := div_pos (by linarith) hR2
  have hfac : 0 < s * (s - 2) * (2 * a ^ 2 / R ^ 2) := mul_pos (mul_pos hs0 hs2) hc
  have hid : (2 * s - s ^ 2) * (2 * a ^ 2 / R ^ 2) = -(s * (s - 2) * (2 * a ^ 2 / R ^ 2)) := by ring
  linarith

end Hagi.Model.CertStepDoubling
