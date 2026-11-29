/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

/-!
# Catoni — устойчивая оценка среднего для гейтов с тяжёлым хвостом

Wang, Ramdas, «Catoni-style confidence sequences for heavy-tailed mean
estimation», Stochastic Processes and their Applications 163 (2023); Catoni
(2012). При известной границе дисперсии `σ²` оценка Катони даёт доверительную
границу `σ√(2 ln(1/α)/n)` без члена `max|d|` — в отличие от эмпирического
Бернштейна (`PairedGain.radius`), чей член `2bL/n` с `b = max|d|` раздувает
радиус на тяжёлом хвосте книги HAGI (до 24.5 nat). Здесь — функция влияния и её
свойства (нечётность, знак), число окон `n*` для допуска `tol` и сама граница
как внешняя теорема (не формализована). Измерено (`scripts/audit_constants.py`,
σ = 1.6, Bonferroni 201, 1405 окон): 0.174 nat против 0.308 (клипнутый EB, 43) и
0.67 (EB с тяжёлым хвостом); нужна верхняя оценка дисперсии окна.
-/

namespace Hagi.Probability.Catoni
/-- Влияющая функция Катони (симметричная): нечётная, знак совпадает с `x`. -/
noncomputable def psi (x : ℝ) : ℝ :=
  if x < 0 then -Real.log (1 - x + x ^ 2 / 2) else Real.log (1 + x + x ^ 2 / 2)
theorem psi_odd (x : ℝ) : psi (-x) = -psi x := by
  unfold psi; by_cases h1 : x < 0 <;> by_cases h2 : -x < 0
  · linarith
  · simp only [h1, h2, if_true, if_false, neg_neg, neg_inj]; ring_nf
  · simp only [h1, h2, if_true, if_false, neg_neg, neg_inj]; ring_nf
  · have e0 : x = 0 := le_antisymm (by linarith) (by linarith)
    subst e0; simp
theorem psi_pos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ psi x := by
  unfold psi; by_cases h : x < 0
  · linarith
  · simp only [h, if_false]; exact Real.log_nonneg (by nlinarith [sq_nonneg x])
theorem psi_neg (x : ℝ) (hx : x < 0) : psi x ≤ 0 := by
  have := psi_pos (-x) (by linarith); rw [psi_odd] at this; linarith
/-- Число окон, чтобы радиус Катони `σ√(2 ln(1/α)/n)` стал `≤ tol`:
`n* = ⌈2σ² ln(1/α)/tol²⌉` — без члена `max|d|`, поэтому в отличие от EB (`n*` растёт
линейно по `b`) здесь `n*` зависит только от дисперсии. -/
theorem catoni_n_star (sig2 alpha tol : ℝ) (h1 : 0 < sig2) (ha : 0 < alpha) (ha1 : alpha < 1)
    (ht : 0 < tol) :
    ∀ n : ℕ, 2 * sig2 * Real.log (1 / alpha) / tol ^ 2 ≤ n →
      Real.sqrt (sig2 * 2 * Real.log (1 / alpha) / n) ≤ tol := by
  intro n hn
  have hl : 0 < Real.log (1 / alpha) := by
    apply Real.log_pos; rw [one_div]; exact (one_lt_inv₀ ha).mpr ha1
  have hn0 : (0:ℝ) < n := by
    have : (0:ℝ) < 2 * sig2 * Real.log (1 / alpha) / tol ^ 2 := by positivity
    exact lt_of_lt_of_le this hn
  apply Real.sqrt_le_iff.mpr; refine ⟨ht.le, ?_⟩
  rw [show sig2 * 2 * Real.log (1 / alpha) / (n:ℝ) = (sig2 * (2 * Real.log (1 / alpha))) / n by ring]
  rw [div_le_iff₀ hn0]
  rw [div_le_iff₀ (sq_pos_of_pos ht)] at hn
  nlinarith [hn]

/-- ψ сжимает к нулю: `ψ(x) ≤ x` при `x ≥ 0`, `ψ(x) ≥ x` при `x ≤ 0` (влияние выброса ограничено
логарифмом, а не `x`). -/
theorem psi_squeeze (x : ℝ) : (0 ≤ x → psi x ≤ x) ∧ (x ≤ 0 → x ≤ psi x) := by
  constructor
  · intro hx
    have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg (x := x) hx
    have h2 : 0 < 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg x]
    have h3 : Real.log (1 + x + x ^ 2 / 2) ≤ x := (Real.log_le_iff_le_exp h2).mpr h1
    rw [psi, if_neg (not_lt.mpr hx)]
    exact h3
  · intro hx
    have h1 : 1 + (-x) + (-x) ^ 2 / 2 ≤ Real.exp (-x) := Real.quadratic_le_exp_of_nonneg (x := -x) (by linarith)
    have h2 : 0 < 1 + (-x) + (-x) ^ 2 / 2 := by nlinarith [sq_nonneg x]
    have h3 : Real.log (1 + (-x) + (-x) ^ 2 / 2) ≤ -x := (Real.log_le_iff_le_exp h2).mpr h1
    rw [psi]
    have hx' : ¬ x < 0 → x = 0 := by intro h; linarith
    by_cases hz : x < 0
    · have h3 : -Real.log (1 - x + x ^ 2 / 2) = -Real.log (1 + (-x) + (-x) ^ 2 / 2) := by congr 2; ring
      rw [if_pos hz, h3]
      linarith
    · rw [if_neg hz]
      have : x = 0 := le_antisymm hx (not_lt.mp hz)
      subst this; simp
end Hagi.Probability.Catoni
