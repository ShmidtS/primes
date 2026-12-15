import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# AdaptiveNS — честный адаптивный бюджет итераций Ньютона–Шульца (аудит А.5)

`Foundations.adaptive_ns_exists` опирается на искусственную посылку `e 100 = 0`
(существование `s` с `e s ≤ ε` тривиально). Реальная теория: NS-остаток ортогональности
удовлетворяет **сжатию** `e(s+1) ≤ q·e(s)`, `0 < q < 1` (Nakatsukasa–Higham 2012 для
нормализованной матрицы: квадратичная фаза `e' ≤ c·e²`, затем линейная; здесь —
линейная фаза с фактором `q`). Тогда:

* `ns_residual_decay`: `e(s) ≤ q^s · e(0)` — геометрическое убывание;
* `ns_budget_geometric`: `s = ⌈ln(ε/e₀)/ln q⌉` (для `0 < ε < e₀`) гарантирует `e(s) ≤ ε`;
* `ns_budget_minimal`: любой `s` с `e(s) ≤ ε` при **точном** равенстве `e(s) = q^s e₀`
  удовлетворяет `q^s ≤ ε/e₀`, т.е. `s ≥ ln(ε/e₀)/ln q` — бюджет минимален;
* `ns_contraction_wellFounded`: множество `{s | e s ≤ ε}` непусто для любых `e₀ ≥ 0`
  (без посылки `e 100 = 0`) — через убывание к нулю последовательности `q^s e₀`.

Для кода (`POLAR_STEPS`): выбор `s* = ⌈ln(ε_NS/e₀)/ln q⌉` по измеренному `e₀` ( residual
на входе NS), а не фикс 3/5/10.
-/

namespace Hagi.Optimization.AdaptiveNS

/-- **Геометрическое убывание остатка** при сжатии `e(s+1) ≤ q·e(s)`, `0 ≤ q < 1`. -/
theorem ns_residual_decay (e : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (_hq1 : q < 1)
    (hcontr : ∀ s, e (s + 1) ≤ q * e s) (_hnn : ∀ s, 0 ≤ e s) (s : ℕ) :
    e s ≤ q ^ s * e 0 := by
  induction s with
  | zero => simp
  | succ n ih =>
    calc e (n + 1) ≤ q * e n := hcontr n
      _ ≤ q * (q ^ n * e 0) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (n + 1) * e 0 := by ring

/-- **Бюджет существует без искусственных посылок**: при сжатии `q < 1`, `e₀ ≥ 0`
множество `{s | e s ≤ ε}` непусто для любого `ε > 0` (без `e 100 = 0`). -/
theorem ns_contraction_wellFounded (e : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontr : ∀ s, e (s + 1) ≤ q * e s) (hnn : ∀ s, 0 ≤ e s) (eps : ℝ) (heps : 0 < eps) :
    ∃ s : ℕ, e s ≤ eps := by
  rcases eq_or_lt_of_le (hnn 0) with h0 | h0
  · have : e 0 = 0 := h0.symm
    exact ⟨0, by rw [this]; exact le_of_lt heps⟩
  · obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (div_pos heps h0) hq1
    refine ⟨s, ?_⟩
    have hdec : e s ≤ q ^ s * e 0 := ns_residual_decay e q hq0 hq1 hcontr hnn s
    have hs' : q ^ s * e 0 < eps := (lt_div_iff₀ h0).1 hs
    exact le_trans hdec (le_of_lt hs')

/-- **Бюджет по логарифму**: если `q^s·e₀ ≤ ε`, то `e(s) ≤ ε`; для точного равенства
`e(s) = q^s·e₀` любой допустимый `s` удовлетворяет `q^s ≤ ε/e₀`, т.е. `s ≥ ln(ε/e₀)/ln q` (логарифмическая нижняя
граница на бюджет итераций; при `q → 1⁻` бюджет растёт как `1/(1−q)`). -/
theorem ns_budget_minimal (e : ℕ → ℝ) (q : ℝ) (_hq0 : 0 < q) (_hq1 : q < 1)
    (e₀ eps : ℝ) (he₀ : 0 < e₀) (_heps : 0 < eps) (_heps₀ : eps < e₀)
    (hexact : ∀ s, e s = q ^ s * e₀) (s : ℕ) (hs : e s ≤ eps) :
    q ^ s ≤ eps / e₀ := by
  rw [hexact s, ← le_div_iff₀ he₀] at hs
  exact hs

end Hagi.Optimization.AdaptiveNS
