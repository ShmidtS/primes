/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic


set_option linter.style.header false

/-!
# StageCalculus — чистая арифметика стадий макро-цикла

Арифметические леммы без зависимостей от Hagi:
`compress_stage`, `adaptive_ns_exists`, `compound_budget`.
-/

namespace Hagi.Foundations

/-- Если `dnorm ≤ 1/2` и `E3 - E2pre ≤ kappa * s * dnorm`,
то `E3 - E2pre ≤ kappa * s / 2`. -/
theorem compress_stage (kappa s dnorm E3 E2pre : ℝ)
    (hkappa : 0 ≤ kappa) (hs : 0 ≤ s) (_hdn : 0 ≤ dnorm)
    (h_emp_dist : dnorm ≤ 1 / 2)
    (h_emp_lip : E3 - E2pre ≤ kappa * s * dnorm) :
    E3 - E2pre ≤ kappa * s / 2 := by
  have h1 : kappa * s * dnorm ≤ kappa * s * (1/2) :=
    mul_le_mul_of_nonneg_left h_emp_dist (by positivity)
  have h3 : kappa * s * (1/2) = kappa * s / 2 := by ring
  rw [h3] at h1
  linarith

/-- Если `e 100 = 0` и `0 ≤ eps`, то `∃ s, e s ≤ eps`. -/
theorem adaptive_ns_exists (e : ℕ → ℝ) (eps : ℝ)
    (heps : 0 ≤ eps) (he0 : e 100 = 0) :
    ∃ s : ℕ, e s ≤ eps := by
  refine ⟨100, ?_⟩
  rw [he0]
  exact heps

/-- Если `α * D + J ≤ ε_c` и `G_next ≤ D`, то
`α * G_next + J ≤ ε_c`. -/
theorem compound_budget (α D J ε_c : ℝ)
    (hα : 0 ≤ α) (hpos : α * D + J ≤ ε_c) :
    ∀ (G_next : ℝ), G_next ≤ D → α * G_next + J ≤ ε_c := by
  intro G_next hG
  calc α * G_next + J ≤ α * D + J := by
        refine add_le_add_left ?_ J
        exact mul_le_mul_of_nonneg_left hG hα
    _ ≤ ε_c := hpos

/-! ## Стадия 1: Merge — зазор Дженсена покупает энергию -/

/-- Если `Em ≤ Emean − G` (h_emp_merge) и `0 ≤ G`, то
`Em ≤ Emean`. -/
theorem merge_stage (Emean G Em : ℝ)
    (h_emp_merge : Em ≤ Emean - G) (hgap : 0 ≤ G) :
    Em ≤ Emean := by linarith

/-- Если `Em ≤ Emean − G` (h_emp_merge) и `0 < G`, то
`Em < Emean`. -/
theorem merge_stage_decrease (Emean G Em : ℝ)
    (h_emp_merge : Em ≤ Emean - G) (hgap : 0 < G) :
    Em < Emean := by linarith

/-! ## Стадия 2: Joint — шаг SafeQP есть сертифицированный спуск -/

/-- При `0 < L`, `0 ≤ eta ≤ 1/L`, сертифицированном спуске
`dnorm² ≤ inner` и посылке гладкости
`E2 ≤ E1 − eta * inner + L * eta² * dnorm² / 2` (h_emp_)
получаем `E2 ≤ E1 − eta * dnorm² / 2`. -/
theorem joint_stage (L eta dnorm inner E2 E1 : ℝ)
    (hL : 0 < L) (heta : eta ≤ 1 / L) (heta0 : 0 ≤ eta)
    (hdescent : dnorm ^ 2 ≤ inner)
    (h_emp_smooth : E2 ≤ E1 - eta * inner + L * eta ^ 2 * dnorm ^ 2 / 2) :
    E2 ≤ E1 - eta * dnorm ^ 2 / 2 := by
  have hd2 : 0 ≤ dnorm ^ 2 := by positivity
  have hLe : L * eta ≤ 1 := by
    have hmono : L * eta ≤ L * (1 / L) := mul_le_mul_of_nonneg_left heta (by linarith)
    have hdiv : L * (1 / L) = 1 := by field_simp
    rw [hdiv] at hmono
    exact hmono
  have hsecond : L * eta ^ 2 * dnorm ^ 2 / 2 ≤ eta * dnorm ^ 2 / 2 := by
    have hpos : 0 ≤ eta * dnorm ^ 2 := by nlinarith
    have hm : L * eta * (eta * dnorm ^ 2) ≤ 1 * (eta * dnorm ^ 2) :=
      mul_le_mul_of_nonneg_right hLe hpos
    have hp : L * eta ^ 2 * dnorm ^ 2 ≤ eta * dnorm ^ 2 := by
      rw [show L * eta ^ 2 * dnorm ^ 2 = L * eta * (eta * dnorm ^ 2) from by ring]
      simpa using hm
    nlinarith [hp]
  have hterm : eta * dnorm ^ 2 ≤ eta * inner := mul_le_mul_of_nonneg_left hdescent heta0
  linarith

/-! ## Анализ оптимального размера шага

При оценке гладкости `E2 ≤ E1 − η·inner + Lη²·dnorm²/2`
гарантированное убывание `η·dnorm²/2` (через `joint_stage`)
максимально на потолке `η = 1/L` и равно `dnorm²/(2L)`.
Безусловный максимум оценки, `η* = inner/(L·dnorm²)`,
нарушает потолок ровно тогда, когда выполнена посылка
сертифицированного спуска `dnorm² ≤ inner` — потолок активен
и стоит множителя `inner/dnorm² ≥ 1` потенциального убывания
(`inner²/(2L·dnorm²)`). -/

/-- Безусловный максимум убывания из оценки гладкости:
для `L > 0`, `dnorm > 0` и ЛЮБОГО `η` модельное убывание
`η·inner − Lη²·dnorm²/2` не превосходит `inner²/(2L·dnorm²)`
(выделение полного квадрата). -/
theorem quadratic_bound_max (L dnorm inner eta : ℝ)
    (hL : 0 < L) (hd : 0 < dnorm) :
    eta * inner - L * eta ^ 2 * dnorm ^ 2 / 2
      ≤ inner ^ 2 / (2 * L * dnorm ^ 2) := by
  have hpos : (0:ℝ) < L * dnorm ^ 2 / 2 := by positivity
  have hsq : eta * inner - L * eta ^ 2 * dnorm ^ 2 / 2
      - inner ^ 2 / (2 * L * dnorm ^ 2)
      = -(L * dnorm ^ 2 / 2) * (eta - inner / (L * dnorm ^ 2)) ^ 2 := by
    field_simp
    ring
  have hnn : (0:ℝ) ≤ (L * dnorm ^ 2 / 2)
      * (eta - inner / (L * dnorm ^ 2)) ^ 2 :=
    mul_nonneg hpos.le (sq_nonneg _)
  have : -(L * dnorm ^ 2 / 2) * (eta - inner / (L * dnorm ^ 2)) ^ 2 ≤ 0 := by
    nlinarith
  nlinarith [hsq, this]

/-- Безусловный максимум `η* = inner/(L·dnorm²)` превосходит
потолок устойчивости `1/L` ровно тогда, когда `dnorm² < inner`
(строгий сертифицированный спуск делает потолок активным). -/
theorem eta_star_exceeds_cap (L dnorm inner : ℝ)
    (hL : 0 < L) (hd : 0 < dnorm) (hlt : dnorm ^ 2 < inner) :
    1 / L < inner / (L * dnorm ^ 2) := by
  have h0 : (0:ℝ) < L * dnorm ^ 2 := by positivity
  have hc : 1 * (L * dnorm ^ 2) < inner * L := by nlinarith
  exact (div_lt_div_iff₀ hL h0).2 hc

/-- На потолке `η = 1/L` совместная стадия даёт наилучшее
гарантированное убывание на допустимом интервале `η ≤ 1/L`:
`E2 ≤ E1 − dnorm²/(2L)`. -/
theorem joint_stage_cap_optimal (L dnorm inner E2 E1 : ℝ)
    (hL : 0 < L) (hdescent : dnorm ^ 2 ≤ inner)
    (h_emp_smooth : E2 ≤ E1 - (1 / L) * inner
      + L * (1 / L) ^ 2 * dnorm ^ 2 / 2) :
    E2 ≤ E1 - dnorm ^ 2 / (2 * L) := by
  have h2 := joint_stage L (1 / L) dnorm inner E2 E1 hL
    (le_refl _) (by positivity) hdescent
    (by simpa using h_emp_smooth)
  field_simp at h2 ⊢
  linarith

/-- Цена потолка: при строгом сертифицированном спуске
`dnorm² < inner` безусловный потенциал `inner²/(2L·dnorm²)`
строго превосходит достижимое `dnorm²/(2L)`
в `inner/dnorm² > 1` раз. -/
theorem cap_cost_factor (L dnorm inner : ℝ)
    (hL : 0 < L) (hd : 0 < dnorm) (hlt : dnorm ^ 2 < inner) :
    dnorm ^ 2 / (2 * L) < inner ^ 2 / (2 * L * dnorm ^ 2) := by
  have hd2 : (0:ℝ) < dnorm ^ 2 := by nlinarith
  have h2L : (0:ℝ) < 2 * L := by nlinarith
  have h2Ld : (0:ℝ) < 2 * L * dnorm ^ 2 := by nlinarith
  have hsum : (0:ℝ) < inner + dnorm ^ 2 := by nlinarith
  have hdiff : (0:ℝ) < (inner - dnorm ^ 2) * (inner + dnorm ^ 2) :=
    mul_pos (by nlinarith) hsum
  have hc : dnorm ^ 2 * (2 * L * dnorm ^ 2) < inner ^ 2 * (2 * L) := by
    nlinarith [hdiff]
  exact (div_lt_div_iff₀ h2L h2Ld).2 hc

end Hagi.Foundations

namespace Hagi
export Hagi.Foundations (merge_stage joint_stage)
end Hagi
