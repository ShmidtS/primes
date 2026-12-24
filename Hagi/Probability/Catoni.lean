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
  · simp only [h1, h2, ite_true, ite_false, neg_neg, neg_inj]; ring_nf
  · simp only [h1, h2, ite_true, ite_false, neg_neg, neg_inj]; ring_nf
  · have e0 : x = 0 := le_antisymm (by linarith) (by linarith)
    subst e0; simp
theorem psi_pos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ psi x := by
  unfold psi; by_cases h : x < 0
  · linarith
  · simp only [h, ite_false]; exact Real.log_nonneg (by nlinarith [sq_nonneg x])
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
    rw [psi, ite_eq_right (not_lt.mpr hx)]
    exact h3
  · intro hx
    have h1 : 1 + (-x) + (-x) ^ 2 / 2 ≤ Real.exp (-x) := Real.quadratic_le_exp_of_nonneg (x := -x) (by linarith)
    have h2 : 0 < 1 + (-x) + (-x) ^ 2 / 2 := by nlinarith [sq_nonneg x]
    have h3 : Real.log (1 + (-x) + (-x) ^ 2 / 2) ≤ -x := (Real.log_le_iff_le_exp h2).mpr h1
    rw [psi]
    have hx' : ¬ x < 0 → x = 0 := by intro h; linarith
    by_cases hz : x < 0
    · have h3 : -Real.log (1 - x + x ^ 2 / 2) = -Real.log (1 + (-x) + (-x) ^ 2 / 2) := by congr 2; ring
      rw [ite_eq_left hz, h3]
      linarith
    · rw [ite_eq_right hz]
      have : x = 0 := le_antisymm hx (not_lt.mp hz)
      subst this; simp
section GradNormVariance

/-- Ожидание на конечном пространстве. -/
noncomputable def E {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, p ω * f ω

/-- **Дисперсия не превышает второго момента:** `Var(X) ≤ E[X²]` для вероятности `p`. -/
theorem var_le_second_moment {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (_hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1) (X : Ω → ℝ) :
    E p (fun ω => (X ω - E p X) ^ 2) ≤ E p (fun ω => X ω ^ 2) := by
  unfold E
  set m := ∑ ω', p ω' * X ω' with hm
  have hexp : ∀ ω, p ω * (X ω - m) ^ 2 = p ω * X ω ^ 2 - p ω * (2 * X ω * m) + p ω * m ^ 2 :=
    fun ω => by ring
  rw [Finset.sum_congr rfl (fun ω _ => hexp ω)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ ω, p ω * (2 * X ω * m) = 2 * m * m := by
    have hA : ∑ ω, p ω * (2 * X ω * m) = 2 * m * (∑ ω, p ω * X ω) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hA]
  have h2 : ∑ ω, p ω * m ^ 2 = m ^ 2 := by
    rw [← Finset.sum_mul, hpsum, one_mul]
  rw [h1, h2]
  have hsq : 0 ≤ m ^ 2 := sq_nonneg m
  linarith

/-- **Var(‖g‖²) ≤ G²·E‖g‖² для клиппированного градиента** (`‖g‖ ≤ G`): `‖g‖⁴ ≤ G²‖g‖²`. -/
theorem var_gradnorm_sq_le {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1) (gnorm : Ω → ℝ) (G : ℝ)
    (hG : 0 ≤ G) (hnn : ∀ ω, 0 ≤ gnorm ω) (hclip : ∀ ω, gnorm ω ≤ G) :
    E p (fun ω => (gnorm ω ^ 2 - E p (fun ω => gnorm ω ^ 2)) ^ 2)
      ≤ G ^ 2 * E p (fun ω => gnorm ω ^ 2) := by
  have h1 := var_le_second_moment p hp hpsum (fun ω => gnorm ω ^ 2)
  unfold E at h1 ⊢
  calc ∑ ω, p ω * (gnorm ω ^ 2 - ∑ ω', p ω' * gnorm ω' ^ 2) ^ 2
      ≤ ∑ ω, p ω * gnorm ω ^ 4 := by convert h1 using 1 ; simp [pow_succ] ; ring
    _ ≤ ∑ ω, p ω * (G ^ 2 * gnorm ω ^ 2) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        have hg : 0 ≤ gnorm ω := hnn ω
        have hG2 : gnorm ω ^ 2 ≤ G ^ 2 := (sq_le_sq₀ hg hG).2 (hclip ω)
        nlinarith [mul_nonneg hg hg, hG2]
    _ = G ^ 2 * ∑ ω, p ω * gnorm ω ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Число окон Катони для радиуса по `‖g‖²`:** при `‖g‖ ≤ G` и `E‖g‖² = s` достаточно
`n ≥ 2G²s·ln(1/α)/tol²` — вычислимо из clip-радиуса `G` (константа кода) и EMA `s`,
измерение Var(‖g‖²) не нужно (консервативная верхняя граница). -/
theorem catoni_n_star_gradnorm (G s alpha tol : ℝ) (hG : 0 < G) (hs : 0 < s) (ha : 0 < alpha)
    (ha1 : alpha < 1) (ht : 0 < tol) :
    ∀ n : ℕ, 2 * (G ^ 2 * s) * Real.log (1 / alpha) / tol ^ 2 ≤ n →
      Real.sqrt ((G ^ 2 * s) * 2 * Real.log (1 / alpha) / n) ≤ tol :=
  catoni_n_star (G ^ 2 * s) alpha tol (mul_pos (sq_pos_of_pos hG) hs) ha ha1 ht

end GradNormVariance

/-! ### Крамер при суб-гауссовской посылке: кодовый радиус (мост к вероятностной границе) -/
theorem cramer_witness_subgauss (sig r : ℝ) (hsig : 0 < sig) (hr : 0 < r) :
    r * (r / sig ^ 2) - (r / sig ^ 2) ^ 2 * sig ^ 2 / 2 = r ^ 2 / (2 * sig ^ 2) := by
  field_simp
  ring

-- кирпич 2: посылка субгауссова MGF => скорость Крамера при lam = r/sig^2 не меньше r^2/(2 sig^2)
theorem cramer_rate_subgauss (sig r L : ℝ) (hsig : 0 < sig) (hr : 0 < r)
    (hmgf : L ≤ (r / sig ^ 2) ^ 2 * sig ^ 2 / 2) :
    r ^ 2 / (2 * sig ^ 2) ≤ r * (r / sig ^ 2) - L := by
  have h1 : r * (r / sig ^ 2) - (r / sig ^ 2) ^ 2 * sig ^ 2 / 2 = r ^ 2 / (2 * sig ^ 2) := by
    field_simp
    ring
  linarith

/-- **Кодовый радиус точен при суб-гауссовской посылке.** При
`r = σ·√(2·ln(1/α)/n)` экспоненциальная граница Крамера `exp(−n·r²/(2σ²))` равна `α`. -/
theorem code_radius_chernoff_tail (sig alpha : ℝ) (n : ℕ) (hsig : 0 < sig)
    (halpha : 0 < alpha) (halpha1 : alpha ≤ 1) (hn : 0 < n) :
    Real.exp (-(n : ℝ) * (sig * Real.sqrt (2 * Real.log (1 / alpha) / n)) ^ 2 / (2 * sig ^ 2))
      = alpha := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have halpha0 : alpha ≠ 0 := ne_of_gt halpha
  have hlog : 0 ≤ Real.log (1 / alpha) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ halpha]
    simp
    linarith [halpha1]
  have hinner : 0 ≤ 2 * Real.log (1 / alpha) / n := by positivity
  have hsq : (sig * Real.sqrt (2 * Real.log (1 / alpha) / n)) ^ 2
      = sig ^ 2 * (2 * Real.log (1 / alpha) / n) := by
    rw [mul_pow, Real.sq_sqrt hinner]
  rw [hsq]
  have hs2 : sig ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hsig)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hE : -(n : ℝ) * (sig ^ 2 * (2 * Real.log (1 / alpha) / n)) / (2 * sig ^ 2)
      = -Real.log (1 / alpha) := by
    field_simp
  rw [hE, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / alpha)]
  exact (one_div alpha).symm ▸ inv_inv alpha
end Hagi.Probability.Catoni
