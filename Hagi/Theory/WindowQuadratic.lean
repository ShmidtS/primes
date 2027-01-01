/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Theory.CoverageReading

/-!
# WindowQuadratic — квадратичное окно и двухмерное AM-GM

`CoverageReading.WindowTradeoff` имел режимы фиксированной (`c(w) = c`) и линейной
(`c(w) = c·w`) стоимости окна. Здесь режим (c): `c(w) = a + c·w²`, вещественная релаксация
`totalCost(w) = (n/w)·(a + c·w²) = a·n/w + c·n·w`. По AM-GM минимум равен `2·n·√(a·c)` и
достигается ровно при `w* = √(a/c)`. Для целого `w` — дискретный шаг (`g_step`, `g_step_le_iff`: знак
прироста `g(k)−g(k+1) = a/(k(k+1)) − c`) и необходимое условие минимума
(`opt_necessary`): `c·(k−1)·k ≤ a ≤ c·k·(k+1)`, т.е. минимум — целое рядом с `w*`.
-/

namespace Hagi.Theory.WindowQuadratic

theorem amgm_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y ∧ (x + y = 2 * Real.sqrt (x * y) ↔ x = y) := by
  have hkey : x + y - 2 * Real.sqrt (x * y) = (Real.sqrt x - Real.sqrt y) ^ 2 := by
    rw [Real.sqrt_mul hx]
    have hs : (Real.sqrt x - Real.sqrt y) ^ 2 = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 - 2 * Real.sqrt x * Real.sqrt y := by
      ring
    rw [hs, Real.sq_sqrt hx, Real.sq_sqrt hy]
    ring
  constructor
  · nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  · constructor
    · intro h
      have : (Real.sqrt x - Real.sqrt y) ^ 2 = 0 := by nlinarith
      have : Real.sqrt x = Real.sqrt y := by nlinarith [sq_eq_zero_iff.mp this]
      exact (Real.sqrt_inj hx hy).mp this
    · intro h; subst h
      rw [Real.sqrt_mul hx, ← sq, Real.sq_sqrt hx]
      ring

theorem windowCost_quadratic_opt (n a c w : ℝ) (hn : 0 < n) (ha : 0 < a) (hc : 0 < c)
    (hw : 0 < w) :
    2 * n * Real.sqrt (a * c) ≤ a * n / w + c * n * w ∧
      (a * n / w + c * n * w = 2 * n * Real.sqrt (a * c) ↔ w = Real.sqrt (a / c)) := by
  have hsplit : a * n / w + c * n * w = n * (a / w + c * w) := by ring
  have hprod : a / w * (c * w) = a * c := by field_simp
  have ham := amgm_two (a / w) (c * w) (div_nonneg ha.le hw.le) (mul_nonneg hc.le hw.le)
  rw [hprod] at ham
  have hamgm : 2 * n * Real.sqrt (a * c) ≤ a * n / w + c * n * w := by
    calc 2 * n * Real.sqrt (a * c) = n * (2 * Real.sqrt (a * c)) := by ring
      _ ≤ n * (a / w + c * w) := mul_le_mul_of_nonneg_left ham.1 hn.le
      _ = a * n / w + c * n * w := hsplit.symm
  refine ⟨hamgm, ?_⟩
  rw [hsplit, show 2 * n * Real.sqrt (a * c) = n * (2 * Real.sqrt (a * c)) from by ring,
    mul_right_inj' hn.ne']
  rw [ham.2]
  have hstarp : 0 < Real.sqrt (a / c) := Real.sqrt_pos.2 (div_pos ha hc)
  have hstarr : Real.sqrt (a / c) ^ 2 = a / c := Real.sq_sqrt (div_nonneg ha.le hc.le)
  constructor
  · intro h
    have hw2 : w ^ 2 = a / c := by
      rw [eq_div_iff hc.ne']
      have h' := congrArg (fun t : ℝ => t * w) h
      rw [div_mul_cancel₀ _ hw.ne'] at h'
      nlinarith
    rw [← Real.sqrt_sq hw.le, ← hw2]
  · intro h; subst h
    rw [div_eq_iff hstarp.ne', mul_assoc, ← sq, hstarr]
    field_simp


/-- Дискретный шаг стоимости окна режима (c): `g(k) − g(k+1) = a/(k(k+1)) − c`,
    где `g(w) = a/w + c·w` (множитель `n` отброшен). -/
lemma g_step (a c : ℝ) (_ha : 0 < a) (_hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) :
    (a / (k : ℝ) + c * k) - (a / ((k + 1 : ℕ) : ℝ) + c * ((k + 1 : ℕ) : ℝ))
      = a / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) - c := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1 : (((k + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Знак дискретного шага**: `g(k+1) ≤ g(k) ↔ c·k·(k+1) ≤ a`
    (при `k ≥ 1`, `a, c > 0`). -/
lemma g_step_le_iff (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) :
    a / ((k + 1 : ℕ) : ℝ) + c * ((k + 1 : ℕ) : ℝ) ≤ a / (k : ℝ) + c * k
      ↔ c * (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ a := by
  have hstep := g_step a c ha hc k hk
  have hkpos : (0 : ℝ) < (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    positivity
  constructor
  · intro h
    have h0 : c ≤ a / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by linarith
    have h1 := (le_div_iff₀ hkpos).mp h0
    nlinarith [h1]
  · intro h
    have hle : c ≤ a / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ hkpos]
      nlinarith [h]
    linarith

/-- **Необходимое условие целочисленного минимума**: если `k ≥ 1` минимизирует
    `g(j) = a/j + c·j` по всем натуральным `j ≥ 1`, то
    `c·(k−1)·k ≤ a ≤ c·k·(k+1)` — то есть `a/c` лежит в «скобках» `[k(k−1), k(k+1)]`
    вокруг `w*² = a/c`: целочисленный минимум — один из двух целых у `w* = √(a/c)`. -/
theorem opt_necessary (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k)
    (hmin : ∀ j : ℕ, 1 ≤ j → a / (k : ℝ) + c * k ≤ a / (j : ℝ) + c * j) :
    c * ((k : ℝ) - 1) * k ≤ a ∧ a ≤ c * (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  constructor
  · rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk1 : k = 1 := by omega
      subst hk1
      push_cast
      nlinarith [ha]
    · have hj : 1 ≤ k - 1 := by omega
      have h := hmin (k - 1) hj
      have hcast : ((k - 1 : ℕ) + 1 : ℕ) = k := by omega
      have hb : a / (((k - 1 : ℕ) + 1 : ℕ) : ℝ) + c * ((((k - 1 : ℕ) + 1 : ℕ)) : ℝ)
          ≤ a / ((k - 1 : ℕ) : ℝ) + c * ((k - 1 : ℕ) : ℝ) := by
        rw [show (((k - 1 : ℕ) + 1 : ℕ)) = k from hcast]
        exact h
      have hcond := (g_step_le_iff a c ha hc (k - 1) hj).mp hb
      have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hcast' : (((k - 1 : ℕ) : ℝ)) * ((((k - 1 : ℕ) + 1 : ℕ)) : ℝ)
          = ((k : ℝ) - 1) * k := by
        rw [hsub1, hcast]
      have hmul : c * ((k : ℝ) - 1) * k
          = c * ((((k - 1 : ℕ) : ℝ)) * ((((k - 1 : ℕ) + 1 : ℕ)) : ℝ)) := by
        rw [hcast']; ring
      rw [hmul]
      simpa [mul_assoc] using hcond
  · have h := hmin (k + 1) (by omega)
    have hstep := g_step a c ha hc k hk
    have h0 : a / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) - c ≤ 0 := by linarith
    have h1 : a / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ c := by linarith
    have hkpos : (0 : ℝ) < (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      positivity
    have h2 := (div_le_iff₀ hkpos).mp h1
    nlinarith [h2]



end Hagi.Theory.WindowQuadratic
