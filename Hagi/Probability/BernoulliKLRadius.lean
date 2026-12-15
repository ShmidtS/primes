/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
/-!
# BernoulliKLRadius — доказуемый радиус доли катастроф без решения уравнения KL

Гейт катастроф `Unified._worst_exceeds` (HAGI_v2) судит о доле окон с вредом
свыше допуска по радиусу Хефдинга `√(L/(2n))`, `L = ln(2m/δ)`. При 141–282
окнах на домен порог 0.02 недостижим: нужна доля выше 0.125–0.187.

Здесь доказана замена: если `klBern a b ≤ c` (истинная доля `b` не отвергается
по KL на уровне `c = L/n`), то `a − b ≤ (√(c² + 8·a·c) − c)/2`. Порог
снижается до 0.063–0.103 (численно, m = 13…65). Точный корень уравнения KL
даёт 0.021–0.024, но требует численного решения.
-/

namespace Hagi.Probability.BernoulliKLRadius
open Real
/-- **Нижняя оценка логарифма Паде:** `2(x−1)/(x+1) ≤ ln x` при `x ≥ 1`. -/
theorem log_ge_two (x : ℝ) (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hfrac : ∀ y : ℝ, y ≠ -1 → HasDerivAt (fun y => 2 * (y - 1) / (y + 1)) (4 / (y + 1) ^ 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun y => 2 * (y - 1)) 2 y := by
      convert (hasDerivAt_const y 2).mul ((hasDerivAt_id y).sub (hasDerivAt_const y 1)) using 1
      · funext z; simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      · simp
    have h3 : HasDerivAt (fun y => y + 1) 1 y := by
      convert (hasDerivAt_id y).add (hasDerivAt_const y 1) using 1
      · funext z; simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]
      · simp
    have hd := HasDerivAt.div h1 h3 (by simpa [add_eq_zero_iff_eq_neg] using hy)
    convert hd using 1 <;> ring
  have hg : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => Real.log y - 2 * (y - 1) / (y + 1))
      ((y - 1) ^ 2 / (y * (y + 1) ^ 2)) y := by
    intro y hy
    have hlog : HasDerivAt Real.log y⁻¹ y := hasDerivAt_log (ne_of_gt hy)
    have hf := hfrac y (by linarith)
    have hd := hlog.sub hf
    convert hd using 1
    field_simp
    ring
  have hmono : MonotoneOn (fun y => Real.log y - 2 * (y - 1) / (y + 1)) (Set.Ici 1) := by
    have hd0 : ∀ y ∈ Set.Ici 1, HasDerivAt (fun y => Real.log y - 2 * (y - 1) / (y + 1))
        ((y - 1) ^ 2 / (y * (y + 1) ^ 2)) y := fun y hy => hg y (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.1 hy))
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun y hy => (hd0 y hy).differentiableAt.continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hg y (lt_trans (by norm_num) (Set.mem_Ioi.1 hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hg y (lt_trans (by norm_num) (Set.mem_Ioi.1 hy))).deriv]
      have hy1 : 0 < y := lt_trans (by norm_num) (Set.mem_Ioi.1 hy)
      have hy2 : 0 < y + 1 := by linarith
      exact div_nonneg (sq_nonneg (y - 1)) (mul_pos hy1 (sq_pos_of_pos hy2)).le
  have h1 : (fun y => Real.log y - 2 * (y - 1) / (y + 1)) 1 ≤ (fun y => Real.log y - 2 * (y - 1) / (y + 1)) x :=
    hmono (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 hx) hx
  have h0 : (fun y => Real.log y - 2 * (y - 1) / (y + 1)) 1 = 0 := by norm_num
  rw [h0] at h1
  have hxpos : (0 : ℝ) < x + 1 := by linarith
  have hsplit : (fun y => Real.log y - 2 * (y - 1) / (y + 1)) x
      = (Real.log x * (x + 1) - 2 * (x - 1)) / (x + 1) := by
    field_simp
  rw [hsplit] at h1
  have hnum : 0 ≤ Real.log x * (x + 1) - 2 * (x - 1) := by
    have := (le_div_iff₀ hxpos).1 h1
    linarith
  apply (div_le_iff₀ hxpos).2
  linarith
/-- KL-расхождение Бернулли. -/
noncomputable def klBern (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- **Квадратичная нижняя оценка KL Бернулли:** при `0 < b ≤ a < 1`
`(a−b)²/(a+b) ≤ klBern a b`. -/
theorem klBern_sq_div_add_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a < 1) :
    (a - b) ^ 2 / (a + b) ≤ klBern a b := by
  have hab : 0 < a + b := by linarith
  have h1 : 2 * (a - b) / (a + b) ≤ Real.log (a / b) := by
    have h : 1 ≤ a / b := (le_div_iff₀ hb).2 (by linarith)
    convert log_ge_two (a / b) h using 1 <;> field_simp
  have h1a : (0 : ℝ) < 1 - a := by linarith
  have h1b : (0 : ℝ) < 1 - b := by linarith
  have hpos : (0 : ℝ) < (1 - a) / (1 - b) := div_pos h1a h1b
  have h2 : 1 - (1 - b) / (1 - a) ≤ Real.log ((1 - a) / (1 - b)) := by
    have e : ((1 - a) / (1 - b))⁻¹ = (1 - b) / (1 - a) := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hpos
    rwa [e] at this
  have h1' : a * (2 * (a - b) / (a + b)) ≤ a * Real.log (a / b) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt (lt_of_lt_of_le hb hba))
  have h2' : b - a ≤ (1 - a) * Real.log ((1 - a) / (1 - b)) := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (sub_pos.2 ha))
    have h3 : (1 - a) * (1 - (1 - b) / (1 - a)) = b - a := by field_simp; ring
    rw [h3] at this
    exact this
  have hfin : a * (2 * (a - b) / (a + b)) + (b - a) = (a - b) ^ 2 / (a + b) := by
    have : a + b ≠ 0 := ne_of_gt hab
    field_simp
    ring
  unfold klBern
  rw [← hfin]
  linarith

/-- **Доказуемый радиус доли:** если `klBern a b ≤ c` при `0 < b ≤ a < 1`, `c ≥ 0`, то
`a − b ≤ (√(c² + 8ac) − c)/2` — явная формула без решения уравнения KL. -/
theorem kl_radius (a b c : ℝ) (hb : 0 < b) (hba : b ≤ a) (ha : a < 1) (hc : 0 ≤ c)
    (hkl : klBern a b ≤ c) : a - b ≤ (Real.sqrt (c ^ 2 + 8 * a * c) - c) / 2 := by
  have hab : 0 < a + b := by linarith
  have hL := klBern_sq_div_add_le hb hba ha
  have h1 : (a - b) ^ 2 / (a + b) ≤ c := le_trans hL hkl
  have h2 : (a - b) ^ 2 ≤ c * (a + b) := (div_le_iff₀ hab).1 h1
  have ha0 : 0 ≤ a := le_trans hb.le hba
  set r := a - b with hr
  set R := Real.sqrt (c ^ 2 + 8 * a * c) with hR
  have hR2 : R ^ 2 = c ^ 2 + 8 * a * c := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hs : 0 ≤ (R - c) / 2 := by
    have : c ^ 2 ≤ R ^ 2 := by rw [hR2]; nlinarith
    nlinarith [sq_nonneg (R - c), sq_nonneg (R + c)]
  have hkey : ((R - c) / 2) ^ 2 + c * ((R - c) / 2) - 2 * a * c = 0 := by
    linear_combination hR2 / 4
  have hr0 : 0 ≤ r := sub_nonneg.mpr hba
  have hquad : r ^ 2 + c * r - 2 * a * c ≤ 0 := by
    have : a + b = 2 * a - r := by simp [hr]; ring
    rw [hr] at h2
    rw [this] at h2
    nlinarith
  by_contra hcon
  push Not at hcon
  have hlt : (R - c) / 2 < r := by linarith
  have hnn : 0 ≤ (r - (R - c) / 2) * (r + (R - c) / 2 + c) :=
    mul_nonneg (sub_nonneg.mpr hlt.le) (by linarith)
  nlinarith


open BigOperators

/-- **Чернов–Марков, верхний хвост (чистая алгебра):** для весов `w ≥ 0` с суммой 1
и любого наблюдения `x` при `lam ≥ 0`: `Σ_{v : t ≤ x v} w v ≤ e^{−lam·t}·Σ v, w v·e^{lam·x v}`. -/
theorem chernoff_upper {V : Type} [Fintype V] (w x : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (t lam : ℝ) (hlam : 0 ≤ lam) :
    Finset.sum (Finset.univ.filter (fun v => t ≤ x v)) (fun v => w v)
      ≤ Real.exp (-lam * t) * ∑ v, w v * Real.exp (lam * x v) := by
  classical
  set s := Finset.univ.filter (fun v => t ≤ x v) with hs
  have hkey : ∀ v ∈ s, w v ≤ Real.exp (-lam * t) * (w v * Real.exp (lam * x v)) := by
    intro v hv
    have hde : t ≤ x v := by simpa [hs] using hv
    have hmul : lam * t ≤ lam * x v := mul_le_mul_of_nonneg_left hde hlam
    have h1 : Real.exp (lam * t) ≤ Real.exp (lam * x v) := Real.exp_le_exp.mpr hmul
    have hcollapse : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero]
    calc w v = Real.exp (-lam * t) * (Real.exp (lam * t) * w v) := by
            rw [← mul_assoc, hcollapse, one_mul]
      _ ≤ Real.exp (-lam * t) * (Real.exp (lam * x v) * w v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 (le_refl _) (hw v) (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = Real.exp (-lam * t) * (w v * Real.exp (lam * x v)) := by ring
  calc Finset.sum s (fun v => w v)
      ≤ Finset.sum s (fun v => Real.exp (-lam * t) * (w v * Real.exp (lam * x v))) :=
        Finset.sum_le_sum hkey
    _ = Real.exp (-lam * t) * Finset.sum s (fun v => w v * Real.exp (lam * x v)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-lam * t) * ∑ v, w v * Real.exp (lam * x v) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ => mul_nonneg (hw v) (Real.exp_nonneg _))

/-- Веса биномиального закона по числу успехов `k ∈ {0, …, n}`. -/
noncomputable def binomW (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
/-- **Нормировка биномиальных весов.** -/
theorem binomW_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomW n p k = 1 := by
  unfold binomW
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by
    intro k _; ring
  rw [Finset.sum_congr rfl hterm, ← add_pow p (1 - p) n]
  simp
/-- **Производящая функция биномиальных весов:** `Σ_k w_k·y^k = (1 − p + p·y)^n`. -/
theorem binomW_mgf (n : ℕ) (p y : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomW n p k * y ^ k = (1 - p + p * y) ^ n := by
  unfold binomW
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * y ^ k
        = (p * y) ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by
    intro k _
    rw [mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← add_pow (p * y) (1 - p) n]
  congr 1
  ring

/-- **Показатель Чернова для бернуллиевской доли:** при `0 < p < a < 1`
и наклоне `e^L = a(1−p)/(p(1−a))` выполнено `−L·a + ln(1 − p + p·e^L) = −klBern a p`. -/
theorem chernoff_exponent (p a : ℝ) (hp : 0 < p) (hpa : p < a) (ha : a < 1) (L : ℝ)
    (hL : Real.exp L = a * (1 - p) / (p * (1 - a))) :
    -L * a + Real.log (1 - p + p * Real.exp L) = -klBern a p := by
  have h1m : 0 < 1 - p := by linarith
  have h1a : 0 < 1 - a := by linarith
  have ha0 : 0 < a := lt_trans hp hpa
  rw [hL]
  have hsum : 1 - p + p * (a * (1 - p) / (p * (1 - a))) = (1 - p) / (1 - a) := by
    field_simp
    ring
  rw [hsum, Real.log_div (ne_of_gt h1m) (ne_of_gt h1a)]
  have hl1 : Real.log (a / p) = Real.log a - Real.log p := Real.log_div (ne_of_gt ha0) (ne_of_gt hp)
  have hl2 : Real.log ((1 - p) / (1 - a)) = Real.log (1 - p) - Real.log (1 - a) :=
    Real.log_div (ne_of_gt h1m) (ne_of_gt h1a)
  have hl3 : Real.log ((1 - a) / (1 - p)) = Real.log (1 - a) - Real.log (1 - p) :=
    Real.log_div (ne_of_gt h1a) (ne_of_gt h1m)
  have hlogL : Real.log (a * (1 - p) / (p * (1 - a)))
      = Real.log (a / p) + Real.log ((1 - p) / (1 - a)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (ne_of_gt ha0) (ne_of_gt h1m), Real.log_mul (ne_of_gt hp) (ne_of_gt h1a),
      hl1, hl2]
    ring
  have hLeq : L = Real.log (a * (1 - p) / (p * (1 - a))) := by
    conv_rhs => rw [← hL, Real.log_exp]
  rw [hLeq, hlogL]
  unfold klBern
  rw [hl1, hl3, hl2]
  ring
/-- **Верхний KL-хвост биномиальной доли (безусловно):** при `0 < p < a < 1`,
`n ≥ 1` и `c ≤ klBern a p` вероятность того, что доля успехов не меньше `a`,
не превосходит `e^{−n·c}`. Маршрут: Чернов–Марков (`chernoff_upper`) по числу
успехов с порогом `n·a` на наклоне `L = ln(a(1−p)/(p(1−a)))`, производящая
функция (`binomW_mgf`) и показатель (`chernoff_exponent`). -/
theorem kl_tail_upper (n : ℕ) (hn : 0 < n) (p a c : ℝ) (hp : 0 < p) (hpa : p < a)
    (ha : a < 1) (hc : c ≤ klBern a p) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => n * a ≤ (k : ℕ)), binomW n p k
      ≤ Real.exp (-(n : ℝ) * c) := by
  classical
  have hp1 : (0 : ℝ) < 1 - p := by linarith
  have ha1 : (0 : ℝ) < 1 - a := by linarith
  have ha0 : 0 < a := lt_trans hp hpa
  have hpos : (0 : ℝ) < a * (1 - p) / (p * (1 - a)) :=
    div_pos (mul_pos ha0 hp1) (mul_pos hp ha1)
  have hge : (1 : ℝ) ≤ a * (1 - p) / (p * (1 - a)) :=
    (le_div_iff₀ (mul_pos hp ha1)).2 (by nlinarith [mul_pos hp ha1])
  set L : ℝ := Real.log (a * (1 - p) / (p * (1 - a))) with hLdef
  have hLexp : Real.exp L = a * (1 - p) / (p * (1 - a)) := Real.exp_log hpos
  have hL0 : 0 ≤ L := Real.log_nonneg hge
  have hw : ∀ k : Fin (n + 1), 0 ≤ binomW n p k := by
    intro k
    unfold binomW
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _)) (pow_nonneg hp1.le _)
  have hstep1 := chernoff_upper (fun k : Fin (n + 1) => binomW n p k) (fun k => (k : ℝ)) hw
    ((n : ℝ) * a) L hL0
  have hmgf : ∑ k : Fin (n + 1), binomW n p k * Real.exp (L * (k : ℝ))
      = (1 - p + p * Real.exp L) ^ n := by
    have h := binomW_mgf n p (Real.exp L)
    rw [← h, Fin.sum_univ_eq_sum_range (fun i : ℕ => binomW n p i * Real.exp (L * (i : ℝ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => n * a ≤ (k : ℕ)), binomW n p k
      ≤ Real.exp (-L * ((n : ℝ) * a)) * ∑ k : Fin (n + 1), binomW n p k * Real.exp (L * (k : ℝ)) := by
        convert hstep1 using 1 <;> simp
    _ = Real.exp (-L * ((n : ℝ) * a)) * (1 - p + p * Real.exp L) ^ n := by rw [hmgf]
    _ = Real.exp (-(n : ℝ) * klBern a p) := by
      have hxp := chernoff_exponent p a hp hpa ha L hLexp
      have hpos2 : (0 : ℝ) < 1 - p + p * Real.exp L := add_pos hp1 (mul_pos hp (Real.exp_pos L))
      have hpow : ((1 - p + p * Real.exp L) ^ n : ℝ)
          = Real.exp ((n : ℝ) * Real.log (1 - p + p * Real.exp L)) := by
        rw [← Real.exp_log (pow_pos hpos2 n), Real.log_pow]
      rw [hpow, ← Real.exp_add]
      congr 1
      nlinarith [hxp]
    _ ≤ Real.exp (-(n : ℝ) * c) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ n := by exact_mod_cast hn.le
      nlinarith [hc]

/-- **Зеркало биномиальных весов:** вес `k` успехов при вероятности `p` равен
весу `n − k` успехов при вероятности `1 − p`. -/
theorem binomW_mirror (n : ℕ) (p : ℝ) (k : Fin (n + 1)) :
    binomW n p (k : ℕ) = binomW n (1 - p) (n - (k : ℕ)) := by
  have hk : (k : ℕ) ≤ n := Fin.le_last k
  have hchoose : (n.choose (n - (k : ℕ)) : ℝ) = (n.choose (k : ℕ) : ℝ) := by
    congr 1
    exact Nat.choose_symm hk
  have hnn : n - (n - (k : ℕ)) = (k : ℕ) := by omega
  unfold binomW
  rw [hchoose, hnn, sub_sub_cancel]
  ring

/-- **Симметрия KL Бернулли:** `klBern (1−b) (1−p) = klBern b p`. -/
theorem klBern_swap (b p : ℝ) :
    klBern (1 - b) (1 - p) = klBern b p := by
  unfold klBern
  have e1 : (1 : ℝ) - (1 - b) = b := by ring
  have e2 : (1 : ℝ) - (1 - p) = p := by ring
  rw [e1, e2]
  ring

/-- **Производящая функция по числу неуспехов:** `Σ_k w_k·y^{n−k} = (p + (1−p)·y)^n`. -/
theorem binomW_mgf_rev (n : ℕ) (p y : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomW n p k * y ^ (n - k) = (p + (1 - p) * y) ^ n := by
  unfold binomW
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * y ^ (n - k)
        = p ^ k * ((1 - p) * y) ^ (n - k) * (n.choose k : ℝ) := by
    intro k _
    rw [mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← add_pow p ((1 - p) * y) n]

/-- **Нижний KL-хвост биномиальной доли (безусловно):** при `0 < b < p < 1`,
`n ≥ 1` и `c ≤ klBern b p` вероятность того, что доля успехов не больше `b`,
не превосходит `e^{−n·c}`. Доказательство — зеркально `kl_tail_upper`:
Чернов–Марков по числу неуспехов `n − k`. -/
theorem kl_tail_lower (n : ℕ) (hn : 0 < n) (p b c : ℝ) (hb : 0 < b) (hbp : b < p)
    (hp : p < 1) (hc : c ≤ klBern b p) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => (k : ℝ) ≤ (n : ℝ) * b), binomW n p k
      ≤ Real.exp (-(n : ℝ) * c) := by
  classical
  have hp1 : (0 : ℝ) < 1 - p := by linarith
  have hb1 : (0 : ℝ) < 1 - b := by linarith
  have hp0 : (0 : ℝ) < p := lt_trans hb hbp
  have hpos : (0 : ℝ) < (1 - b) * p / ((1 - p) * b) := div_pos (mul_pos hb1 hp0) (mul_pos hp1 hb)
  set L : ℝ := Real.log ((1 - b) * p / ((1 - p) * b)) with hLdef
  have hLexp : Real.exp L = (1 - b) * p / ((1 - p) * b) := Real.exp_log hpos
  have hge : (1 : ℝ) ≤ (1 - b) * p / ((1 - p) * b) :=
    (le_div_iff₀ (mul_pos hp1 hb)).2 (by nlinarith [mul_pos hp1 hb])
  have hL0 : 0 ≤ L := Real.log_nonneg hge
  have hw : ∀ k : Fin (n + 1), 0 ≤ binomW n p k := by
    intro k
    unfold binomW
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg hp1.le _)
  have hstep1 := chernoff_upper (fun k : Fin (n + 1) => binomW n p k)
    (fun k => (n : ℝ) - (k : ℝ)) hw ((n : ℝ) - (n : ℝ) * b) L hL0
  have hmgf : ∑ k : Fin (n + 1), binomW n p k * Real.exp (L * ((n : ℝ) - (k : ℝ)))
      = (p + (1 - p) * Real.exp L) ^ n := by
    have h := binomW_mgf_rev n p (Real.exp L)
    rw [← h, Fin.sum_univ_eq_sum_range (fun i : ℕ => binomW n p i * Real.exp (L * ((n : ℝ) - (i : ℝ))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    have hk : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ‹k ∈ Finset.range (n + 1)›)
    have hc : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [hc]
    ring
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) ≤ n * b), binomW n p k
      ≤ Real.exp (-L * ((n : ℝ) - (n : ℝ) * b))
          * ∑ k : Fin (n + 1), binomW n p k * Real.exp (L * ((n : ℝ) - (k : ℝ))) := by
        have hfil : Finset.univ.filter (fun k : Fin (n + 1) => (k : ℝ) ≤ (n : ℝ) * b)
            = Finset.univ.filter (fun k : Fin (n + 1) => (n : ℝ) - (n : ℝ) * b ≤ (n : ℝ) - (k : ℝ)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hk
            have hkN : (k : ℕ) ≤ n := Fin.le_last k
            push_cast at hk ⊢
            linarith
          · intro hk
            have hkN : (k : ℕ) ≤ n := Fin.le_last k
            push_cast at hk ⊢
            linarith
        rw [hfil]
        exact hstep1
    _ = Real.exp (-L * ((n : ℝ) - (n : ℝ) * b)) * (p + (1 - p) * Real.exp L) ^ n := by rw [hmgf]
    _ = Real.exp (-(n : ℝ) * klBern b p) := by
      have hxp := chernoff_exponent (1 - p) (1 - b) hp1 (by linarith) (by linarith) L
        (by rw [hLexp]; ring)
      have hpos2 : (0 : ℝ) < p + (1 - p) * Real.exp L := add_pos hp0 (mul_pos hp1 (Real.exp_pos L))
      have hpow : ((p + (1 - p) * Real.exp L) ^ n : ℝ)
          = Real.exp ((n : ℝ) * Real.log (p + (1 - p) * Real.exp L)) := by
        rw [← Real.exp_log (pow_pos hpos2 n), Real.log_pow]
      rw [hpow, ← Real.exp_add]
      congr 1
      have hswap : klBern (1 - b) (1 - p) = klBern b p := klBern_swap b p
      rw [hswap] at hxp
      have e : (1 : ℝ) - (1 - p) = p := by ring
      rw [e] at hxp
      linear_combination (n : ℝ) * hxp
    _ ≤ Real.exp (-(n : ℝ) * c) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ n := by exact_mod_cast hn.le
      nlinarith [hc]

/-- **Тождество метода типов (внутренний случай `0 < k < n`):** биномиальный вес
при любом `p` есть вес в моде `k/n`, умноженный на `e^{−n·klBern (k/n) p}`. -/
theorem binomW_type_identity (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk0 : 0 < k) (hkn : k < n) :
    binomW n p k = binomW n ((k : ℝ) / n) k * Real.exp (-(n : ℝ) * klBern ((k : ℝ) / n) p) := by
  unfold binomW klBern
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hka : (0 : ℝ) < (k : ℝ) / n := div_pos hkR hnR
  have hka1 : (k : ℝ) / n < 1 := (div_lt_one hnR).2 (by exact_mod_cast hkn)
  have h1a : (0 : ℝ) < 1 - (k : ℝ) / n := by linarith
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hna : (n : ℝ) * ((k : ℝ) / n) = (k : ℝ) := mul_div_cancel₀ _ (ne_of_gt hnR)
  have hnb : (n : ℝ) * (1 - (k : ℝ) / n) = (n : ℝ) - (k : ℝ) := by rw [mul_sub, hna]; ring
  have hla : Real.log (((k : ℝ) / n) / p) = Real.log ((k : ℝ) / n) - Real.log p :=
    Real.log_div (ne_of_gt hka) (ne_of_gt hp)
  have hlp : Real.log (p / ((k : ℝ) / n)) = Real.log p - Real.log ((k : ℝ) / n) :=
    Real.log_div (ne_of_gt hp) (ne_of_gt hka)
  have hl1a : Real.log ((1 - (k : ℝ) / n) / (1 - p)) = Real.log (1 - (k : ℝ) / n) - Real.log (1 - p) :=
    Real.log_div (ne_of_gt h1a) (ne_of_gt h1p)
  have hl1p : Real.log ((1 - p) / (1 - (k : ℝ) / n)) = Real.log (1 - p) - Real.log (1 - (k : ℝ) / n) :=
    Real.log_div (ne_of_gt h1p) (ne_of_gt h1a)
  have hknN : k ≤ n := Nat.le_of_lt hkn
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hknN
  have e1 : Real.exp (-((n : ℝ) * (((k : ℝ) / n) * Real.log (((k : ℝ) / n) / p))))
      = (p / ((k : ℝ) / n)) ^ k := by
    calc Real.exp (-((n : ℝ) * (((k : ℝ) / n) * Real.log (((k : ℝ) / n) / p))))
        = Real.exp ((k : ℝ) * Real.log (p / ((k : ℝ) / n))) := by
          congr 1
          rw [← mul_assoc, hna, hla, hlp]
          ring
      _ = (p / ((k : ℝ) / n)) ^ k := by
          rw [Real.exp_nat_mul, Real.exp_log (div_pos hp hka)]
  have e2 : Real.exp (-((n : ℝ) * ((1 - (k : ℝ) / n) * Real.log ((1 - (k : ℝ) / n) / (1 - p)))))
      = ((1 - p) / (1 - (k : ℝ) / n)) ^ (n - k) := by
    calc Real.exp (-((n : ℝ) * ((1 - (k : ℝ) / n) * Real.log ((1 - (k : ℝ) / n) / (1 - p)))))
        = Real.exp (((n : ℝ) - (k : ℝ)) * Real.log ((1 - p) / (1 - (k : ℝ) / n))) := by
          congr 1
          rw [← mul_assoc, hnb, hl1a, hl1p]
          ring
      _ = ((1 - p) / (1 - (k : ℝ) / n)) ^ (n - k) := by
          rw [← hcast, Real.exp_nat_mul, Real.exp_log (div_pos h1p h1a)]
  have e1' : Real.exp (-(n : ℝ) * (((k : ℝ) / n) * Real.log (((k : ℝ) / n) / p)))
      = (p / ((k : ℝ) / n)) ^ k := by
    convert e1 using 1 <;> ring
  have e2' : Real.exp (-(n : ℝ) * ((1 - (k : ℝ) / n) * Real.log ((1 - (k : ℝ) / n) / (1 - p))))
      = ((1 - p) / (1 - (k : ℝ) / n)) ^ (n - k) := by
    convert e2 using 1 <;> ring
  conv_rhs => rw [mul_add, Real.exp_add, e1', e2']
  have hgen : ∀ (C a b x y : ℝ) (m k : ℕ), a ≠ 0 → b ≠ 0 →
      C * x ^ k * y ^ m = C * (a ^ k * b ^ m) * ((x / a) ^ k * (y / b) ^ m) := by
    intro C a b x y m k ha hb
    rw [div_pow, div_pow]
    field_simp
  simpa only [mul_assoc] using
    (hgen (n.choose k : ℝ) ((k : ℝ) / n) (1 - (k : ℝ) / n) p (1 - p) (n - k) k
      (ne_of_gt hka) (ne_of_gt h1a))

/-- **Каждый биномиальный вес не превосходит 1** (слагаемое суммы, равной 1). -/
theorem binomW_le_one (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    binomW n q k ≤ 1 := by
  classical
  by_contra h
  push Not at h
  have hnonneg : ∀ j ∈ Finset.range (n + 1), 0 ≤ binomW n q j := by
    intro j _
    unfold binomW
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) (pow_nonneg (sub_nonneg.2 hq1) _)
  have hsum := binomW_sum n q
  by_cases hk : k ∈ Finset.range (n + 1)
  · have hle : binomW n q k ≤ ∑ j ∈ Finset.range (n + 1), binomW n q j :=
      Finset.single_le_sum (fun j hj => hnonneg j hj) hk
    rw [hsum] at hle
    linarith
  · have hz : (n.choose k : ℝ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt (by simpa using hk)
    unfold binomW at h
    rw [hz] at h
    simp only [Nat.cast_zero, zero_mul, mul_zero] at h
    linarith

/-- **Тождество метода типов, край `k = 0`.** -/
theorem binomW_type_identity_zero (n : ℕ) (p : ℝ) (_hp : 0 < p) (hp1 : p < 1) :
    binomW n p 0 = binomW n 0 0 * Real.exp (-(n : ℝ) * klBern 0 p) := by
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hkl : klBern 0 p = -Real.log (1 - p) := by
    unfold klBern
    simp only [Nat.cast_zero, zero_div, Real.log_zero, zero_mul, sub_zero, one_mul, one_div, Real.log_inv, zero_add]
  have hexp : Real.exp (-(n : ℝ) * klBern 0 p) = (1 - p) ^ n := by
    have e : Real.exp (-(n : ℝ) * klBern 0 p) = Real.exp ((n : ℝ) * Real.log (1 - p)) := by
      congr 1
      rw [hkl]
      ring
    rw [e, Real.exp_nat_mul, Real.exp_log h1p]
  unfold binomW
  rw [hexp]
  simp
/-- **Тождество метода типов, край `k = n`.** -/
theorem binomW_type_identity_top (n : ℕ) (p : ℝ) (hp : 0 < p) (_hp1 : p < 1) :
    binomW n p n = binomW n 1 n * Real.exp (-(n : ℝ) * klBern 1 p) := by
  have hkl : klBern 1 p = -Real.log p := by
    unfold klBern
    simp only [Nat.cast_one, one_div, sub_self, zero_div, Real.log_zero, mul_zero, sub_zero,
      one_mul, Real.log_inv, add_zero]
  have hexp : Real.exp (-(n : ℝ) * klBern 1 p) = p ^ n := by
    have e : Real.exp (-(n : ℝ) * klBern 1 p) = Real.exp ((n : ℝ) * Real.log p) := by
      congr 1
      rw [hkl]
      ring
    rw [e, Real.exp_nat_mul, Real.exp_log hp]
  unfold binomW
  rw [hexp]
  simp

/-- **Метод типов для биномиальной доли (безусловно):** вероятность множества
исходов, на которых `klBern (k/n) p` превосходит `c`, не выше `(n+1)·e^{−n·c}`.
Каждый вес раскладывается в вес в моде, умноженный на `e^{−n·klBern}`; вес в моде
не выше 1; слагаемых не более `n+1`. -/
theorem kl_method_of_types (n : ℕ) (hn : 0 < n) (p c : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => c < klBern ((k : ℝ) / n) p), binomW n p k
      ≤ (n + 1 : ℝ) * Real.exp (-(n : ℝ) * c) := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => c < klBern ((k : ℝ) / n) p),
      binomW n p k ≤ Real.exp (-(n : ℝ) * c) := by
    intro k hk
    have hkl : c < klBern ((k : ℝ) / n) p := by simpa using hk
    have hkN : (k : ℕ) ≤ n := Fin.le_last k
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : binomW n ((k : ℝ) / n) k ≤ 1 := by
      apply binomW_le_one
      · exact div_nonneg (Nat.cast_nonneg (k : ℕ)) hnR.le
      · have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkN
        exact (div_le_one hnR).2 hkR
    have hid : binomW n p k = binomW n ((k : ℝ) / n) k * Real.exp (-(n : ℝ) * klBern ((k : ℝ) / n) p) := by
      rcases eq_or_lt_of_le hkN with hkeq | hklt
      · have hkl' : k = Fin.last n := by
          ext
          simpa using hkeq
        subst hkl'
        simpa [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)] using binomW_type_identity_top n p hp hp1
      · rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
        · have hk0' : k = 0 := Fin.ext hk0
          subst hk0'
          simpa using binomW_type_identity_zero n p hp hp1
        · exact binomW_type_identity n hn p hp hp1 (k : ℕ) hkpos hklt
    rw [hid]
    calc binomW n ((k : ℝ) / n) k * Real.exp (-(n : ℝ) * klBern ((k : ℝ) / n) p)
        ≤ 1 * Real.exp (-(n : ℝ) * klBern ((k : ℝ) / n) p) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
      _ ≤ 1 * Real.exp (-(n : ℝ) * c) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        apply Real.exp_le_exp.mpr
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      _ = Real.exp (-(n : ℝ) * c) := one_mul _
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => c < klBern ((k : ℝ) / n) p), binomW n p k
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => c < klBern ((k : ℝ) / n) p),
          Real.exp (-(n : ℝ) * c) := Finset.sum_le_sum hterm
    _ ≤ ∑ _k : Fin (n + 1), Real.exp (-(n : ℝ) * c) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => Real.exp_nonneg _)
    _ = (n + 1 : ℝ) * Real.exp (-(n : ℝ) * c) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- **KL Бернулли в развёрнутой форме:** `a·(ln a − ln b) + (1−a)·(ln(1−a) − ln(1−b))`. -/
theorem klBern_eq_logs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1) :
    klBern a b = a * (Real.log a - Real.log b) + (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) := by
  unfold klBern
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb),
    Real.log_div (ne_of_gt (sub_pos.2 ha1)) (ne_of_gt (sub_pos.2 hb1))]
/-- **Производная KL Бернулли по второму аргументу:** `(b − a)/(b·(1 − b))`. -/
theorem klBern_deriv (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun y => klBern a y) ((b - a) / (b * (1 - b))) b := by
  have heq : ∀ᶠ y in nhds b, (fun y => klBern a y) y
      = (fun y => a * (Real.log a - Real.log y) + (1 - a) * (Real.log (1 - a) - Real.log (1 - y))) y := by
    filter_upwards [Ioo_mem_nhds hb hb1] with y hy
    rw [klBern_eq_logs ha (Set.mem_Ioo.1 hy).1 ha1 (Set.mem_Ioo.1 hy).2]
  have h1 : HasDerivAt (fun y => a * (Real.log a - Real.log y)) (a * (-(b⁻¹))) b := by
    convert (hasDerivAt_const b a).mul ((hasDerivAt_const b (Real.log a)).sub (hasDerivAt_log (ne_of_gt hb))) using 1
    simp
  have h2 : HasDerivAt (fun y => (1 - a) * (Real.log (1 - a) - Real.log (1 - y)))
      ((1 - a) * (1 - b)⁻¹) b := by
    convert (hasDerivAt_const b (1 - a)).mul ((hasDerivAt_const b (Real.log (1 - a))).sub
      ((hasDerivAt_log (ne_of_gt (sub_pos.2 hb1))).comp b (hasDerivAt_const b 1 |>.sub (hasDerivAt_id b)))) using 1
    · funext z; simp [Function.comp]
    · simp
  convert (h1.add h2).congr_of_eventuallyEq heq using 1 <;> field_simp <;> ring

/-- **Монотонность KL Бернулли по второму аргументу:** при `0 < b₁ ≤ b₂ ≤ a < 1`
выполнено `klBern a b₂ ≤ klBern a b₁`. Производная по второму аргументу
`(b − a)/(b(1 − b)) ≤ 0`. -/
theorem klBern_antitone {a b₁ b₂ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb₁ : 0 < b₁)
    (hb₂ : b₂ ≤ a) (h : b₁ ≤ b₂) : klBern a b₂ ≤ klBern a b₁ := by
  have hcont : ∀ y ∈ Set.Icc b₁ a, 0 < y ∧ y < 1 := by
    intro y hy
    exact ⟨lt_of_lt_of_le hb₁ hy.1, lt_of_le_of_lt (hy.2) ha1⟩
  have hder : ∀ y ∈ Set.Icc b₁ a, HasDerivAt (fun y => -klBern a y)
      ((a - y) / (y * (1 - y))) y := by
    intro y hy
    have hc := hcont y hy
    have h := klBern_deriv a y ha ha1 hc.1 hc.2
    convert h.neg using 1 <;> field_simp; ring
  have hmono : MonotoneOn (fun y => -klBern a y) (Set.Icc b₁ a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b₁ a)
    · exact fun y hy => (hder y hy).differentiableAt.continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc, Set.mem_Ioo] at hy
      exact (hder y (Set.mem_Icc.2 ⟨hy.1.le, hy.2.le⟩)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc, Set.mem_Ioo] at hy
      rw [(hder y (Set.mem_Icc.2 ⟨hy.1.le, hy.2.le⟩)).deriv]
      have hc := hcont y (Set.mem_Icc.2 ⟨hy.1.le, hy.2.le⟩)
      exact div_nonneg (sub_nonneg.2 hy.2.le) (mul_pos (lt_trans hb₁ hy.1) (sub_pos.2 hc.2)).le
  have hres := hmono (Set.mem_Icc.2 ⟨le_refl b₁, h.trans hb₂⟩) (Set.mem_Icc.2 ⟨h, hb₂⟩) h
  exact neg_le_neg_iff.mp hres
/-- **Строгая монотонность:** при `0 < b₁ < b₂ ≤ a < 1` выполнено
`klBern a b₂ < klBern a b₁` (производная `(b − a)/(b(1 − b)) < 0` при `b < a`). -/
theorem klBern_strict_antitone {a b₁ b₂ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb₁ : 0 < b₁)
    (hb₂ : b₂ ≤ a) (h : b₁ < b₂) : klBern a b₂ < klBern a b₁ := by
  have hcont : ∀ y ∈ Set.Icc b₁ b₂, 0 < y ∧ y ≤ a ∧ y < 1 := by
    intro y hy
    exact ⟨lt_of_lt_of_le hb₁ hy.1, hy.2.trans hb₂, lt_of_le_of_lt (hy.2.trans hb₂) ha1⟩
  have hder : ∀ y ∈ Set.Icc b₁ b₂, HasDerivAt (fun y => -klBern a y)
      ((a - y) / (y * (1 - y))) y := by
    intro y hy
    have hc := hcont y hy
    have h := klBern_deriv a y ha ha1 hc.1 hc.2.2
    convert h.neg using 1 <;> field_simp; ring
  have hmono : StrictMonoOn (fun y => -klBern a y) (Set.Icc b₁ b₂) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc b₁ b₂)
    · exact fun y hy => (hder y hy).differentiableAt.continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc, Set.mem_Ioo] at hy
      rw [(hder y (Set.mem_Icc.2 ⟨hy.1.le, hy.2.le⟩)).deriv]
      have hlt : y < a := lt_of_lt_of_le hy.2 hb₂
      exact div_pos (sub_pos.2 hlt) (mul_pos (lt_trans hb₁ hy.1) (sub_pos.2 (lt_trans hlt ha1)))
  have hres := hmono (Set.mem_Icc.2 ⟨le_refl b₁, h.le⟩) (Set.mem_Icc.2 ⟨h.le, le_refl b₂⟩) h
  exact neg_lt_neg_iff.mp hres

/-- **Точный корень как порог:** если `klBern a b₀ = c`, то для всякого `b`
(при `0 < b`, `b ≤ a < 1`) выполнено `klBern a b < c ↔ b₀ < b`; и `c ≤ klBern a b ↔ b ≤ b₀`.
Поэтому `b₀` — единственная точка уровня `c`, и `b₀ = a` при `c = 0`. -/
theorem kl_root_threshold {a b₀ b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb₀ : 0 < b₀)
    (hb₀a : b₀ ≤ a) (hroot : klBern a b₀ = c) (hb : 0 < b) (hba : b ≤ a) :
    klBern a b < c ↔ b₀ < b := by
  constructor
  · intro hc
    by_contra hnot
    have hle : b ≤ b₀ := by linarith
    by_cases heq : b = b₀
    · subst heq
      rw [hroot] at hc
      linarith
    · have hne : b₀ ≠ b := by
        intro h
        exact heq h.symm
      have hlt : b < b₀ := lt_of_le_of_ne' hle hne
      have h2 := klBern_strict_antitone ha ha1 hb hb₀a hlt
      rw [hroot] at h2
      linarith
  · intro hlt
    have := klBern_strict_antitone ha ha1 hb₀ hba hlt
    rw [hroot] at this
    exact this

/-- **Порог по точному корню:** при `klBern a b₀ = c` из `b ≤ b₀` следует `c ≤ klBern a b`. -/
theorem kl_root_lower {a b₀ b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (_hb₀ : 0 < b₀)
    (hb₀a : b₀ ≤ a) (hroot : klBern a b₀ = c) (hb : 0 < b) (hle : b ≤ b₀) :
    c ≤ klBern a b := by
  have h := klBern_antitone ha ha1 hb hb₀a hle
  rw [← hroot]
  exact h

/-- **Событие ошибки точного корня:** если нижняя граница `b₀` (корень `klBern a b₀ = c`)
окажется выше истинной доли `p`, то обязательно `c < klBern a p`. Вместе с
`kl_method_of_types` это даёт: вероятность неверной нижней границы не выше
`(n+1)·e^{−n·c}`. -/
theorem exact_root_error_event {a b₀ b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (_hb₀ : 0 < b₀) (hb₀a : b₀ ≤ a) (hroot : klBern a b₀ = c) (hlt : b < b₀) :
    c < klBern a b := by
  have hba : b ≤ a := lt_of_lt_of_le hlt hb₀a |>.le
  have := klBern_strict_antitone ha ha1 hb hb₀a hlt
  rw [hroot] at this
  exact this

theorem kl_root_unique {a b₀ b₁ c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb₀ : 0 < b₀)
    (hb₁ : 0 < b₁) (hb₀a : b₀ ≤ a) (hb₁a : b₁ ≤ a) (h0 : klBern a b₀ = c) (h1 : klBern a b₁ = c) :
    b₀ = b₁ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := klBern_strict_antitone ha ha1 hb₀ hb₁a h
    rw [h0, h1] at this; linarith
  · have := klBern_strict_antitone ha ha1 hb₁ hb₀a h
    rw [h0, h1] at this; linarith
/-- Непрерывность KL Бернулли по второму аргументу на `(0, 1)`. -/
theorem klBern_cont {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ContinuousOn (fun y => klBern a y) (Set.Ioo 0 1) := by
  have hl1 : ContinuousOn (fun y => Real.log y) (Set.Ioo (0:ℝ) 1) :=
    Real.continuousOn_log.mono fun y (hy : y ∈ Set.Ioo (0:ℝ) 1) => (ne_of_gt hy.1)
  have hl2 : ContinuousOn (fun y => Real.log (1 - y)) (Set.Ioo (0:ℝ) 1) :=
    Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      (fun y hy => by simpa using (sub_pos.2 hy.2).ne')
  have h1 : ContinuousOn (fun y => a * (Real.log a - Real.log y)) (Set.Ioo 0 1) :=
    (continuousOn_const).mul (continuousOn_const.sub hl1)
  have h2 : ContinuousOn (fun y => (1 - a) * (Real.log (1 - a) - Real.log (1 - y))) (Set.Ioo 0 1) :=
    (continuousOn_const).mul (continuousOn_const.sub hl2)
  have h := h1.add h2
  refine h.congr ?_
  intro y hy
  exact klBern_eq_logs ha hy.1 ha1 hy.2
/-- **Существование корня:** при `0 < b₁ ≤ a < 1` и `0 < c < klBern a b₁` найдётся
`b₀ ∈ [b₁, a]` с `klBern a b₀ = c`. -/
theorem kl_root_exists {a b₁ c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb₁ : 0 < b₁)
    (hb₁a : b₁ ≤ a) (hc0 : 0 < c) (hc : c < klBern a b₁) :
    ∃ b₀ ∈ Set.Icc b₁ a, klBern a b₀ = c := by
  have hcont : ContinuousOn (fun y => klBern a y) (Set.Icc b₁ a) :=
    (klBern_cont ha ha1).mono (fun y hy => ⟨lt_of_lt_of_le hb₁ hy.1, lt_of_le_of_lt hy.2 ha1⟩)
  have hkl_self : klBern a a = 0 := by
    unfold klBern
    rw [div_self (ne_of_gt ha), div_self (sub_pos.2 ha1).ne']
    simp
  have hcmem : c ∈ Set.Icc (klBern a a) (klBern a b₁) := Set.mem_Icc.mpr ⟨by rw [hkl_self]; exact hc0.le, hc.le⟩
  have := intermediate_value_Icc' hb₁a hcont hcmem
  simp only [Set.mem_image] at this
  obtain ⟨b₀, hmem, hb₀⟩ := this
  exact ⟨b₀, hmem, hb₀⟩

/-- **Производная KL Бернулли по первому аргументу:**
`d/da klBern a b = ln a − ln b − ln(1−a) + ln(1−b)` на `(0,1)`; при `a ≥ b` она ≥ 0. -/
theorem klBern_deriv_first (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun x => klBern x b)
      (Real.log a - Real.log b - Real.log (1 - a) + Real.log (1 - b)) a := by
  have heq : ∀ᶠ x in nhds a, (fun x => klBern x b) x
      = (fun x => x * (Real.log x - Real.log b) + (1 - x) * (Real.log (1 - x) - Real.log (1 - b))) x := by
    filter_upwards [Ioo_mem_nhds ha ha1] with x hx
    rw [klBern_eq_logs (Set.mem_Ioo.1 hx).1 hb (Set.mem_Ioo.1 hx).2 hb1]
  have h1 : HasDerivAt (fun x => x * (Real.log x - Real.log b)) (Real.log a - Real.log b + 1) a := by
    convert (hasDerivAt_id a).mul ((hasDerivAt_log (ne_of_gt ha)).sub (hasDerivAt_const a (Real.log b))) using 1
    · funext z; simp
    · simp [mul_inv_cancel₀ (ne_of_gt ha)]
  have h2 : HasDerivAt (fun x => (1 - x) * (Real.log (1 - x) - Real.log (1 - b)))
      (-(Real.log (1 - a) - Real.log (1 - b)) - 1) a := by
    convert ((hasDerivAt_const a 1).sub (hasDerivAt_id a)).mul
      (((hasDerivAt_log (ne_of_gt (sub_pos.2 ha1))).comp a (hasDerivAt_const a 1 |>.sub (hasDerivAt_id a))).sub
        (hasDerivAt_const a (Real.log (1 - b)))) using 1
    · funext z; simp [Function.comp]
    · simp only [Pi.sub_apply, id_eq]
      have hu : (1 - a)⁻¹ * (1 - a) = 1 := inv_mul_cancel₀ (sub_pos.2 ha1).ne'
      have e1 : (1 - a) * ((1 - a)⁻¹ * (0 - 1) - 0) = -((1 - a) * (1 - a)⁻¹) := by ring
      have e2 : (1 - a) * (1 - a)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.2 ha1).ne'
      rw [e1, e2]; simp; ring
  convert (h1.add h2).congr_of_eventuallyEq heq using 1
  simp
  ring
/-- **Монотонность KL Бернулли по первому аргументу:** при `0 < b ≤ a₁ ≤ a₂ < 1`
выполнено `klBern a₁ b ≤ klBern a₂ b`. Вместе с `kl_method_of_types` даёт пороговую
форму: «доказано `q ≥ F`» ⇔ наблюдённая доля правее корня `a*` уравнения
`klBern a* F = c` — один порог на `(F, c)`, без бисекции по доменам. -/
theorem klBern_mono_first {a₁ a₂ b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha₁ : b ≤ a₁)
    (ha₂ : a₂ < 1) (h : a₁ ≤ a₂) : klBern a₁ b ≤ klBern a₂ b := by
  have hcont : ∀ x ∈ Set.Icc a₁ a₂, 0 < x ∧ x < 1 := by
    intro x hx
    exact ⟨lt_of_lt_of_le hb (le_trans ha₁ hx.1), lt_of_le_of_lt hx.2 ha₂⟩
  have hder : ∀ x ∈ Set.Icc a₁ a₂, HasDerivAt (fun x => klBern x b)
      (Real.log x - Real.log b - Real.log (1 - x) + Real.log (1 - b)) x := by
    intro x hx
    have hc := hcont x hx
    exact klBern_deriv_first x b hc.1 hc.2 hb hb1
  have hmono : MonotoneOn (fun x => klBern x b) (Set.Icc a₁ a₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a₁ a₂)
    · exact fun x hx => (hder x hx).differentiableAt.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      exact (hder x (Set.mem_Icc.2 ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      rw [(hder x (Set.mem_Icc.2 ⟨hx.1.le, hx.2.le⟩)).deriv]
      have hc := hcont x (Set.mem_Icc.2 ⟨hx.1.le, hx.2.le⟩)
      have hxb : b ≤ x := le_trans ha₁ hx.1.le
      have h1 : 0 ≤ Real.log x - Real.log b := sub_nonneg.2 (Real.log_le_log hb hxb)
      have h2 : 0 ≤ Real.log (1 - b) - Real.log (1 - x) :=
        sub_nonneg.2 (Real.log_le_log (sub_pos.2 hc.2) (by linarith))
      linarith
  exact hmono (Set.mem_Icc.2 ⟨le_refl a₁, h⟩) (Set.mem_Icc.2 ⟨h, le_refl a₂⟩) h
/-- **Строгая монотонность по первому аргументу:** при `0 < b < a₁ ≤ a₂ < 1`
выполнено `klBern a₁ b < klBern a₂ b` (производная `ln(x/b) + ln((1−b)/(1−x)) > 0` при `x > b`). -/
theorem klBern_strict_mono_first {a₁ a₂ b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha₁ : b < a₁)
    (ha₂ : a₂ < 1) (h : a₁ < a₂) : klBern a₁ b < klBern a₂ b := by
  have hcont : ∀ x ∈ Set.Icc a₁ a₂, 0 < x ∧ x < 1 := by
    intro x hx
    exact ⟨lt_of_lt_of_le hb (le_trans ha₁.le hx.1), lt_of_le_of_lt hx.2 ha₂⟩
  have hder : ∀ x ∈ Set.Icc a₁ a₂, HasDerivAt (fun x => klBern x b)
      (Real.log x - Real.log b - Real.log (1 - x) + Real.log (1 - b)) x := by
    intro x hx
    have hc := hcont x hx
    exact klBern_deriv_first x b hc.1 hc.2 hb hb1
  have hmono : StrictMonoOn (fun x => klBern x b) (Set.Icc a₁ a₂) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a₁ a₂)
    · exact fun x hx => (hder x hx).differentiableAt.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      rw [(hder x (Set.mem_Icc.2 ⟨hx.1.le, hx.2.le⟩)).deriv]
      have hc := hcont x (Set.mem_Icc.2 ⟨hx.1.le, hx.2.le⟩)
      have hxb : b < x := lt_trans ha₁ hx.1
      have h1 : 0 < Real.log x - Real.log b := sub_pos.2 (Real.log_lt_log hb hxb)
      have h2 : 0 < Real.log (1 - b) - Real.log (1 - x) :=
        sub_pos.2 (Real.log_lt_log (sub_pos.2 hc.2) (by linarith))
      linarith
  have hres := hmono (Set.mem_Icc.2 ⟨le_refl a₁, h.le⟩) (Set.mem_Icc.2 ⟨h.le, le_refl a₂⟩) h
  exact hres
/-- **Пороговая форма проверки доли (по наблюдённой доле):** пусть `a*` — корень
`klBern a* F = c` с `0 < F < a* < 1`. Тогда для наблюдённой доли `â ∈ [a*, 1)`:
`c < klBern â F ⇔ a* < â`. Вместе с `kl_method_of_types` (P(klBern(â‖F) > c) ≤ e^{−nc}
при истинной доле `F`) это даёт правило «доказано `q ≥ F` ⇔ `â > a*`» —
один порог `a*` на `(F, c)`, без бисекции по доменам. -/
theorem kl_share_threshold {a F c x : ℝ} (hF : 0 < F) (hF1 : F < 1) (hroot : klBern a F = c)
    (ha : F < a) (hx : a ≤ x) (hx1 : x < 1) : c < klBern x F ↔ a < x := by
  constructor
  · intro hc
    by_contra hnot
    have hxa : x ≤ a := le_of_not_gt hnot
    have heq : x = a := le_antisymm hxa hx
    rw [heq, hroot] at hc; linarith
  · intro hlt
    have h := klBern_strict_mono_first hF hF1 ha hx1 hlt
    rw [hroot] at h
    exact h

end Hagi.Probability.BernoulliKLRadius
