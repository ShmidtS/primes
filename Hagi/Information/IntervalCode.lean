import Mathlib.Tactic

/-!
# IntervalCode — двоичная точка в интервале арифметического кода (range coder, v3.3)

Кодер сужает интервал `[lo, lo+w)` до ширины `w`; чтобы выдать кодовое слово из `n` бит,
нужно найти двоичную точку `k/2^n` внутри.

* `exists_dyadic_in_interval` — если `w ≥ 2^{-n}`, в `[lo, lo+w)` есть dyadic `k/2^n`
  (`k < 2^n`) — интервал сужается до кодового слова;
* `interval_code_bits` — символ вероятности `p`: `n = ⌈−log p / log 2⌉` бит достаточно
  (интервал ширины `p` содержит dyadic уровня `n`).
-/

namespace Hagi.Information.IntervalCode

/-- **Двоичная точка в интервале**: при `w ≥ 2^{-n}` существует `k < 2^n`
    с `lo ≤ k/2^n < lo + w`. -/
theorem exists_dyadic_in_interval (lo w : ℝ) (hlo : 0 ≤ lo) (_hw : 0 < w)
    (hle : lo + w ≤ 1) (n : ℕ) (hn : 1 / (2 : ℝ) ^ n ≤ w) :
    ∃ k : ℕ, k < 2 ^ n ∧ lo ≤ k / (2 : ℝ) ^ n ∧ k / (2 : ℝ) ^ n < lo + w := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set k : ℕ := Nat.ceil (lo * (2 : ℝ) ^ n) with hk
  have h1 : lo * (2 : ℝ) ^ n ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) < lo * (2 : ℝ) ^ n + 1 := by
    have hnn : 0 ≤ lo * (2 : ℝ) ^ n := by positivity
    simpa using Nat.ceil_lt_add_one hnn
  have hA : lo ≤ (k : ℝ) / (2 : ℝ) ^ n := by
    rw [le_div_iff₀ h2n]; linarith
  have hB : (k : ℝ) / (2 : ℝ) ^ n < lo + w := by
    rw [div_lt_iff₀ h2n]
    have hstep : 1 ≤ w * (2 : ℝ) ^ n := by
      have hm := mul_le_mul_of_nonneg_right hn h2n.le
      have h1 : (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := by field_simp
      linarith [hm]
    linarith
  have hlt : k < 2 ^ n := by
    have hcast : (k : ℝ) < (2 : ℝ) ^ n := by
      calc (k : ℝ) = (k / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by field_simp
        _ < (lo + w) * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hB h2n
        _ ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℝ) ^ n := one_mul _
    exact_mod_cast hcast
  exact ⟨k, hlt, hA, hB⟩


/-- **Число бит символа вероятности `p`**: `n = ⌈−log p / log 2⌉` бит достаточно:
    интервал ширины `p` (в `[0,1)`) содержит dyadic уровня `n` — кодовое слово длины `n`. -/
theorem interval_code_bits (lo p : ℝ) (hlo : 0 ≤ lo) (hp : 0 < p) (hple : lo + p ≤ 1) :
    ∃ n : ℕ, ∃ k : ℕ, k < 2 ^ n ∧ lo ≤ k / (2 : ℝ) ^ n ∧ k / (2 : ℝ) ^ n < lo + p := by
  set n : ℕ := Nat.ceil (-Real.log p / Real.log 2) with hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hge : -Real.log p / Real.log 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hmul : -Real.log p ≤ (n : ℝ) * Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right hge hlog2.le
    have h1 : (-Real.log p / Real.log 2) * Real.log 2 = -Real.log p := by field_simp
    linarith [hm, h1]
  have hPow : (2 : ℝ) ^ n = Real.exp (Real.log 2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_def_of_pos (by norm_num) _
  have hcmp : Real.exp (-Real.log p) ≤ (2 : ℝ) ^ n := by
    rw [hPow]
    apply Real.exp_le_exp.mpr
    linarith [hmul, mul_comm (Real.log 2) (n : ℝ)]
  have hpinv : Real.exp (-Real.log p) = 1 / p := by
    rw [Real.exp_neg, Real.exp_log hp, one_div]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnle : 1 / (2 : ℝ) ^ n ≤ p := by
    rw [hpinv] at hcmp
    have h1 : 1 ≤ p * (2 : ℝ) ^ n := by
      have := mul_le_mul_of_nonneg_right hcmp hp.le  -- (1/p)*p ≤ 2^n * p
      have h2 : (1 / p) * p = 1 := by field_simp
      linarith [this, h2]
    rw [div_le_iff₀ h2n]
    linarith [show 1 ≤ p * (2 : ℝ) ^ n from h1]
  refine ⟨n, ?_⟩
  exact exists_dyadic_in_interval lo p hlo hp hple n hnle

end Hagi.Information.IntervalCode
