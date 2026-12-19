import Mathlib.Tactic

/-!
# Размер выборки, чтобы увидеть хвостовой вред

Живой приём HAGI_v2 (5ee938c): Δ CE по 1784 старым доменам — median −0.000, но
положительных 798, `> 0.3 nat`: 117 (доля ≈ 0.066), `> 0.5`: 46 (доля ≈ 0.026),
worst +1.046. Разбор по девятке trunk-доменов и A/B на чистом домене этого не видели.
Причина арифметическая: при независимой выборке `n` доменов вероятность встретить
хотя бы один с долей `p` равна `1 − (1−p)^n`; при `n = 9`, `p = 0.066` это ≈ 0.457,
то есть «монетка». Чтобы с уверенностью 95% увидеть хотя бы один такой домен,
нужно `n ≥ 45`; для доли `0.026` — `n ≥ 115`.

Формализовано арифметическое ядро: при `0 < p < 1`, `0 < δ < 1`
`ln δ / ln (1−p) ≤ n ↔ (1−p)^n ≤ δ` — вероятность «не увидеть ни одного» не выше `δ`.
-/

namespace Hagi.Probability.TailSampleSize

/-- `q^n = exp(n·ln q)` при `q > 0`. -/
theorem pow_eq_exp (q : ℝ) (hq0 : 0 < q) (n : ℕ) : q ^ n = Real.exp (n * Real.log q) := by
  conv_rhs => rw [← Real.log_pow]
  exact (Real.exp_log (pow_pos hq0 n)).symm

/-- `exp a ≤ δ ↔ a ≤ ln δ` при `δ > 0`. -/
theorem exp_le_log_iff (a δ : ℝ) (hδ0 : 0 < δ) : Real.exp a ≤ δ ↔ a ≤ Real.log δ := by
  have e : Real.exp (Real.log δ) = δ := Real.exp_log hδ0
  rw [← e, Real.exp_le_exp, Real.log_exp]

/-- **Порог размера выборки**: `ln δ / ln (1−p) ≤ n` (обе части отрицательны)
равносильно `(1−p)^n ≤ δ`. -/
theorem one_sub_pow_le_iff (p δ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (n : ℕ) :
    Real.log δ / Real.log (1 - p) ≤ n ↔ (1 - p) ^ n ≤ δ := by
  have hbase : 0 < 1 - p := by linarith
  have hln : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [pow_eq_exp (1 - p) hbase n, exp_le_log_iff (n * Real.log (1 - p)) δ hδ0]
  rw [div_le_iff_of_neg hln]

/-- Девятка доменов («монетка»): при доле `p = 117/1784 ≈ 0.066` вероятность не увидеть
ни одного домена с вредом `> 0.3` равна `(1−p)^9 ≈ 0.54`, то есть увидеть — `≈ 0.46`. -/
theorem nine_domains_coin_flip :
    (0.45 : ℝ) < (1 - 117 / 1784 : ℝ) ^ 9 ∧ (1 - 117 / 1784 : ℝ) ^ 9 < 0.55 := by
  norm_num

/-- Порог `n = 45` достаточен: при `p = 117/1784` вероятность не увидеть ни одного
не превышает `0.05` ( уверенность 95%). -/
theorem forty_five_sees_tail_95 : (1 - 117 / 1784 : ℝ) ^ 45 ≤ 0.05 := by
  norm_num

end Hagi.Probability.TailSampleSize
