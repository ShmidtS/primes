/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

namespace Hagi.System.MarginalStop
/-!
# Остановка по предельной окупаемости
Выигрыш ранга `r` — `g r`; цена шага — `p > 0` (нат за единицу объёма). Приросты
убывают (вогнутость): `g (r+1) − g r ≤ g r − g (r−1)`. Правило «расти, пока прирост
больше цены» максимизирует чистый выигрыш `g r − p·r`: до точки останова он
не убывает, после — не возрастает.
-/

/-- **Убывающие приросты** (дискретная вогнутость) на `[0, N]`. -/
def ConcaveIncrements (g : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ r, 1 ≤ r → r + 1 ≤ N → g (r + 1) - g r ≤ g r - g (r - 1)

/-- **До точки останова чистый выигрыш не убывает.** -/
theorem net_nondec_before (g : ℕ → ℝ) (p : ℝ) (r : ℕ)
    (h : ∀ k, k < r → p ≤ g (k + 1) - g k) :
    g 0 ≤ g r - p * r := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hn : ∀ k, k < n → p ≤ g (k + 1) - g k := fun k hk => h k (lt_of_lt_of_le hk (Nat.le_succ n))
    have h1 := ih hn
    have h2 : p ≤ g (n + 1) - g n := h n (Nat.lt_succ_self n)
    have e : (g (n + 1) - p * ((n : ℝ) + 1)) - (g n - p * (n : ℝ)) = (g (n + 1) - g n) - p := by ring
    push_cast
    linarith

/-- **Прирост на шаге `k` не больше прироста на шаге `r`** при `r ≤ k` (убывание). -/
theorem increment_le_of_ge (g : ℕ → ℝ) (N r k : ℕ) (hrk : r ≤ k) (hkN : k + 1 ≤ N)
    (hc : ConcaveIncrements g N) : g (k + 1) - g k ≤ g (r + 1) - g r := by
  induction k with
  | zero =>
    have : r = 0 := by omega
    subst this; simp
  | succ n ih =>
    by_cases hn : r ≤ n
    · have h1 := ih hn (by omega)
      have h2 : g (n + 2) - g (n + 1) ≤ g (n + 1) - g n := hc (n + 1) (by omega) (by omega)
      linarith
    · have : r = n + 1 := by omega
      subst this
      simp

/-- **После точки останова чистый выигрыш не возрастает.** -/
theorem net_noninc_after (g : ℕ → ℝ) (p : ℝ) (N r k : ℕ) (hrk : r ≤ k) (hkN : k + 1 ≤ N)
    (hc : ConcaveIncrements g N) (hstop : g (r + 1) - g r ≤ p) :
    g (k + 1) - p * (k + 1) ≤ g k - p * k := by
  have h1 := increment_le_of_ge g N r k hrk hkN hc
  have e : (g (k + 1) - p * ((k : ℝ) + 1)) - (g k - p * (k : ℝ)) = (g (k + 1) - g k) - p := by ring
  push_cast
  linarith

end Hagi.System.MarginalStop
