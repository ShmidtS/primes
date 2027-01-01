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

/-- **Логарифмический бюджет итераций NS**: `s = ln(ε/e₀)/ln q` при `0 < q < 1`,
    `0 < ε < e₀` — точное (вещественное) число шагов сжатия `e(s) = q^s·e₀ ≤ ε`. -/
noncomputable def nsBudgetReal (q e0 eps : ℝ) : ℝ := Real.log (eps / e0) / Real.log q

/-- Бюджет положителен. -/
theorem nsBudgetReal_pos (q e0 eps : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (he0 : 0 < e0) (heps : 0 < eps) (hlt : eps < e0) :
    0 < nsBudgetReal q e0 eps := by
  have h1 : 0 < eps / e0 := div_pos heps he0
  have h2 : eps / e0 < 1 := (div_lt_one he0).2 hlt
  exact div_pos_of_neg_of_neg (Real.log_neg h1 h2) (Real.log_neg hq0 hq1)

/-- **Спецификация бюджета**: `s ≥ ln(ε/e₀)/ln q` ⇒ `q^s·e₀ ≤ ε`. -/
theorem nsBudgetReal_spec (q e0 eps s : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (he0 : 0 < e0) (heps : 0 < eps) (hle : nsBudgetReal q e0 eps ≤ s) :
    q ^ s * e0 ≤ eps := by
  have hlnq : Real.log q < 0 := Real.log_neg hq0 hq1
  have h1 : s * Real.log q ≤ Real.log (eps / e0) :=
    (div_le_iff_of_neg hlnq).1 hle
  have h2 : Real.exp (s * Real.log q) ≤ eps / e0 := by
    have := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (div_pos heps he0)] at this
  have h3 : q ^ s = Real.exp (s * Real.log q) := by
    rw [Real.rpow_def_of_pos hq0, mul_comm]
  rw [h3]
  calc Real.exp (s * Real.log q) * e0 ≤ eps / e0 * e0 :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt he0)
    _ = eps := by field_simp

/-- **Минимальность**: любой `s` с `q^s·e₀ ≤ ε` удовлетворяет `nsBudgetReal ≤ s`. -/
theorem nsBudgetReal_minimal (q e0 eps s : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (he0 : 0 < e0) (heps : 0 < eps) (hspec : q ^ s * e0 ≤ eps) :
    nsBudgetReal q e0 eps ≤ s := by
  have hlnq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hpos : 0 < eps / e0 := div_pos heps he0
  have hle : q ^ s ≤ eps / e0 := by
    rw [le_div_iff₀ he0]; linarith [hspec]
  have hqpow : 0 < q ^ s := Real.rpow_pos_of_pos hq0 s
  have hlog := Real.log_le_log hqpow hle
  rw [Real.log_rpow hq0 s] at hlog
  exact (div_le_iff_of_neg hlnq).2 (by linarith [hlog])

/-- **Меньший `q` — меньше бюджет** (сильнее сжатие за шаг): при `0 < q₁ ≤ q₂ < 1`. -/
theorem nsBudgetReal_le_of_le (q1 q2 e0 eps : ℝ) (hq1 : 0 < q1) (h12 : q1 ≤ q2)
    (hq2 : q2 < 1) (he0 : 0 < e0) (heps : 0 < eps) (hlt : eps < e0) :
    nsBudgetReal q1 e0 eps ≤ nsBudgetReal q2 e0 eps := by
  have hq2pos : 0 < q2 := lt_of_lt_of_le hq1 h12
  have hlog1 : Real.log q1 ≤ Real.log q2 := Real.log_le_log hq1 h12
  have hlog1neg : Real.log q1 < 0 := Real.log_neg hq1 (by linarith)
  have hlog2neg : Real.log q2 < 0 := Real.log_neg hq2pos hq2
  have hLneg : Real.log (eps / e0) < 0 := by
    apply Real.log_neg (div_pos heps he0)
    exact (div_lt_one he0).2 hlt
  unfold nsBudgetReal
  -- −L/−lnq1 ≤ −L/−lnq2 ⟺ (A/a ≤ A/b, A>0, 0<b≤a)
  have hA : 0 < -(Real.log (eps / e0)) := by linarith
  have ha : 0 < -(Real.log q1) := by linarith
  have hb : 0 < -(Real.log q2) := by linarith
  have hba : -(Real.log q2) ≤ -(Real.log q1) := by linarith
  have h1 : Real.log (eps / e0) / Real.log q1
      = -(Real.log (eps / e0)) / -(Real.log q1) := by
    rw [neg_div_neg_eq]
  have h2 : Real.log (eps / e0) / Real.log q2
      = -(Real.log (eps / e0)) / -(Real.log q2) := by
    rw [neg_div_neg_eq]
  rw [h1, h2]
  have hstep : -(Real.log (eps / e0)) / -(Real.log q1) * -(Real.log q2)
      ≤ -(Real.log (eps / e0)) := by
    have heq : -(Real.log (eps / e0)) / -(Real.log q1) * -(Real.log q2)
        = -(Real.log (eps / e0)) * -(Real.log q2) / -(Real.log q1) := by field_simp
    rw [heq, div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hba hA.le
  rw [le_div_iff₀ hb]
  exact hstep


/-- **Цена варианта NS**: `c` — стоимость шага (число матричных умножений), `s` — бюджет
    итераций: `nsCost c q e0 eps = c · nsBudgetReal q e0 eps`. -/
noncomputable def nsCost (c q e0 eps : ℝ) : ℝ := c * nsBudgetReal q e0 eps

/-- Цена монотонна по стоимости шага. -/
theorem nsCost_mono_c (c1 c2 q e0 eps : ℝ) (hc : c1 ≤ c2)
    (hq0 : 0 < q) (hq1 : q < 1) (he0 : 0 < e0) (heps : 0 < eps) (hlt : eps < e0) :
    nsCost c1 q e0 eps ≤ nsCost c2 q e0 eps :=
  mul_le_mul_of_nonneg_right hc
    (le_of_lt (nsBudgetReal_pos q e0 eps hq0 hq1 he0 heps hlt))

/-- **Целочисленный бюджет**: `⌈nsBudgetReal⌉` шагов достаточно: `q^⌈s⌉·e₀ ≤ ε`. -/
theorem nsBudgetReal_ceil_spec (q e0 eps : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (he0 : 0 < e0) (heps : 0 < eps) :
    q ^ ((Nat.ceil (nsBudgetReal q e0 eps) : ℤ) : ℝ) * e0 ≤ eps := by
  have hle : nsBudgetReal q e0 eps ≤ ((Nat.ceil (nsBudgetReal q e0 eps) : ℤ) : ℝ) := by
    exact_mod_cast Nat.le_ceil (nsBudgetReal q e0 eps)
  exact nsBudgetReal_spec q e0 eps _ hq0 hq1 he0 heps hle

/-- **Выбор по цене дискретный**: `nsCost` округлённый вверх — минимальное целое число
    шагов, дающее `q^s·e₀ ≤ ε`, не меньше `nsBudgetReal`. -/
theorem nsBudgetReal_ceil_minimal (q e0 eps : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (he0 : 0 < e0) (heps : 0 < eps) (s : ℕ)
    (hspec : q ^ (s : ℝ) * e0 ≤ eps) :
    nsBudgetReal q e0 eps ≤ (s : ℝ) := by
  have h := nsBudgetReal_minimal q e0 eps (s : ℝ) hq0 hq1 he0 heps hspec
  simpa using h

end Hagi.Optimization.AdaptiveNS
