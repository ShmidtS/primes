/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Probability.Optimality

set_option linter.style.header false

/-!
# HoltzItems — формальные ядра из arXiv:2612.03144 (Хольц), перенесённые на HAGI

Каждый пункт — минимальное доказуемое ядро без внешних аксиом:
- `depth_scaled_stackGain_le_exp`: `(1+κ/m)^m ≤ e^κ` — глубинное демпфирование ограничивает
  `stackGain` (Теорема F.1).
- `optimal_amplification_depth`, `amplification_value_at_opt`: `c₁/m + c₂ m/x` имеет нижнюю
  грань `2√(c₁c₂/x)`, достигаемую в `m* = √(c₁x/c₂)` — объём данных задаёт глубину (F.2).
- `behrend_no_midpoint`: на сфере `‖u‖=‖v‖=‖w‖` из `u + w = 2v` следует `u = v = w` (G.2).
- `unimodular_det_inv`: `det C = ±1 ⇒ det((YC)ᵀ(YC)) = det(YᵀY)` (D).
- `quartic_grid_iff`, `log_quartic`: сетка `j⁴ ≤ T⁴` ⇔ `j ≤ T`; лог-штраф `4 log T` (A).
- `rieszKernelSum`: дискретный Рисс-интеграл `∑_{a≤y} g_a (1/a − 1/y)`, неотрицателен (A).
-/

namespace Hagi.Theory.HoltzItems

/-! ### Теорема F.1 — глубинное демпфирование -/

theorem depth_scaled_stackGain_le_exp (κ : ℝ) {m : ℕ} (hm : 1 ≤ m) (hk : -m ≤ κ) :
    (1 + κ / m) ^ m ≤ Real.exp κ := by
  have h1 : 1 + κ / m ≤ Real.exp (κ / m) := by rw [add_comm]; exact Real.add_one_le_exp _
  have key : ∀ n : ℕ, (1 + κ / m) ^ n ≤ Real.exp (κ / m * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : (1 + κ / m) ^ (n + 1) = (1 + κ / m) ^ n * (1 + κ / m) := pow_succ _ _
      have h3 : Real.exp (κ / m * (n + 1)) = Real.exp (κ / m * n) * Real.exp (κ / m) := by
        rw [mul_add, mul_one, Real.exp_add]
      rw [Nat.cast_add, Nat.cast_one, h2, h3]
      have hm' : (0:ℝ) < m := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm
      have hk' : (-m : ℝ) ≤ κ := by exact_mod_cast hk
      have hb : 0 ≤ 1 + κ / m := by
        have hb2 : κ ≥ (-1 : ℝ) * m := by linarith
        have := (le_div_iff₀ hm').2 hb2
        linarith
      gcongr
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm)
  have := key m
  rw [show κ / m * m = κ by field_simp] at this
  exact this

/-! ### Теорема F.2 — оптимальная глубина усиления -/

theorem optimal_amplification_depth {c₁ c₂ x m : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hx : 0 < x)
    (hm : 0 < m) :
    2 * Real.sqrt (c₁ * c₂ / x) ≤ c₁ / m + c₂ * m / x := by
  have hkey : ∀ a b : ℝ, 0 < a → 0 < b → 2 * Real.sqrt (a * b) ≤ a + b := by
    intro a b ha hb
    rw [Real.sqrt_mul ha.le b]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have h1 := hkey (c₁ / m) (c₂ * m / x) (by positivity) (by positivity)
  have h2 : (c₁ / m) * (c₂ * m / x) = c₁ * c₂ / x := by field_simp
  rw [h2] at h1
  exact h1

theorem amplification_value_at_opt {c₁ c₂ x : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hx : 0 < x) :
    c₁ / Real.sqrt (c₁ * x / c₂) + c₂ * Real.sqrt (c₁ * x / c₂) / x
      = 2 * Real.sqrt (c₁ * c₂ / x) := by
  have hsq : (Real.sqrt (c₁ * x / c₂)) ^ 2 = c₁ * x / c₂ := Real.sq_sqrt (by positivity)
  have hnn : (0:ℝ) ≤ c₁ / Real.sqrt (c₁ * x / c₂) ∧ (0:ℝ) ≤ c₂ * Real.sqrt (c₁ * x / c₂) / x :=
    ⟨by positivity, by positivity⟩
  have e1 : (c₁ / Real.sqrt (c₁ * x / c₂)) ^ 2 = (Real.sqrt (c₁ * c₂ / x)) ^ 2 := by
    rw [div_pow, hsq, Real.sq_sqrt (by positivity)]
    field_simp
  have e2 : (c₂ * Real.sqrt (c₁ * x / c₂) / x) ^ 2 = (Real.sqrt (c₁ * c₂ / x)) ^ 2 := by
    rw [div_pow, mul_pow, hsq, Real.sq_sqrt (by positivity)]
    field_simp
  have s1 := (sq_eq_sq₀ hnn.1 (Real.sqrt_nonneg _)).mp e1
  have s2 := (sq_eq_sq₀ hnn.2 (Real.sqrt_nonneg _)).mp e2
  linarith

/-! ### Теорема G.2 — Бехренд: строгость выпуклости сферы -/

theorem behrend_no_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) (R : ℝ) (hu : ‖u‖ = R) (hv : ‖v‖ = R) (hw : ‖w‖ = R) (h : u + w = (2:ℝ) • v) :
    u = v ∧ w = v := by
  have h2 : u + w = v + v := by rw [h, two_smul]
  have huw : inner ℝ (u + w) (u + w) = 2 * R ^ 2 + 2 * inner ℝ u w := by
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm w u]
    rw [hu, hw]
    ring
  have hvv : inner ℝ (v + v) (v + v) = 4 * R ^ 2 := by
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [hv]
    ring
  have hpar : inner ℝ (u - w) (u - w) = 2 * R ^ 2 - 2 * inner ℝ u w := by
    simp only [sub_eq_add_neg, inner_add_left, inner_add_right, inner_neg_right, inner_neg_left,
      real_inner_self_eq_norm_sq, real_inner_comm w u]
    rw [hu, hw]
    ring
  rw [h2, hvv] at huw
  have hz : inner ℝ (u - w) (u - w) = 0 := by linarith
  have hzw' : u = w := by
    have hn' := real_inner_self_eq_norm_sq (u - w)
    rw [hz] at hn'
    have := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hn'.symm)
    exact sub_eq_zero.mp this
  rw [← hzw'] at h
  rw [← two_smul ℝ u] at h
  have hh := congrArg ((2:ℝ)⁻¹ • ·) h
  rw [inv_smul_smul₀ (two_ne_zero), inv_smul_smul₀ (two_ne_zero)] at hh
  exact ⟨hh, by rw [← hzw', hh]⟩

/-! ### Теорема D — унимодулярная инвариантность объёма -/

theorem unimodular_det_inv {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (Y C : Matrix n n R) (hC : C.det = 1 ∨ C.det = -1) :
    (Matrix.transpose (Y * C) * (Y * C)).det = (Matrix.transpose Y * Y).det := by
  simp only [Matrix.transpose_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases hC with h | h <;> rw [h] <;> ring

/-! ### Теорема A — четвёртостепенная сетка и Рисс-ядро -/

theorem quartic_grid_iff (j T : ℕ) : j ^ 4 ≤ T ^ 4 ↔ j ≤ T := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun hcon => Nat.not_le_of_gt (Nat.pow_lt_pow_left hcon (by decide)) h
  · intro h
    exact Nat.pow_le_pow_left h 4

theorem log_quartic {T : ℝ} : Real.log (T ^ 4) = 4 * Real.log T := by
  rw [Real.log_pow]; norm_num

/-- Дискретный Рисс-1 интеграл: `∑_{a≤y} g_a (1/a − 1/y)`. -/
noncomputable def rieszKernelSum (g : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 y, g a * ((1 : ℝ) / a - 1 / y)

theorem rieszKernelSum_nonneg (g : ℕ → ℝ) (y : ℕ) (hg : ∀ a, 0 ≤ g a) :
    0 ≤ rieszKernelSum g y := by
  unfold rieszKernelSum
  apply Finset.sum_nonneg
  intro a ha
  rw [Finset.mem_Icc] at ha
  have ha0 : (a : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one ha.1)
  have hy : (y : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans ha.1 ha.2))
  have hle : (1 : ℝ) / y ≤ 1 / a := by
    have ha0' : 0 < (a:ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ha.1
    exact one_div_le_one_div_of_le ha0' (by exact_mod_cast ha.2)
  exact mul_nonneg (hg a) (sub_nonneg.mpr hle)

/-! ### Унимодулярная редукция: когда она бесполезна -/

/-- Шаг размерной редукции столбца `y` относительно опорного `u ≠ 0`:
  `y ↦ y − round(⟨y, u⟩/‖u‖²) · u` — целочисленный (унимодулярный) сдвиг базиса. -/
noncomputable def sizeReduce (n : ℕ) (u y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => y i - ((round ((∑ k, y k * u k) / ∑ k, u k * u k) : ℤ) : ℝ) * u i

/-- Для ортогональных столбцов редукция — тождество: `round(0) = 0`. Значит для
  ортогональных блоков поляризованного спектрального шага (столбцы почти ортогональны)
  целочисленный шаг базиса ничего не
  меняет — дефект Адамара (произведение норм столбцов к корню детерминанта грамиана)
  уже близок к 1, улучшать нечего, а метаданные обратной матрицы — чистый оверхед. -/
theorem sizeReduce_id_of_orthogonal (n : ℕ) (u y : Fin n → ℝ)
    (_hu : ∑ k, u k * u k ≠ 0) (horth : ∑ k, y k * u k = 0) : sizeReduce n u y = y := by
  funext i
  unfold sizeReduce
  rw [horth, zero_div, round_zero, Int.cast_zero, zero_mul, sub_zero]

/-- **Сдвиг меняет нормы, но не объём**: `det` инвариантен (`unimodular_det_inv`), поэтому
  дефект Адамара `Δ_orth` под унимодулярной редукцией может только уменьшаться или расти за
  счёт `∏‖y_j‖` — и для коллинеарных столбцов (`y = c·u`, не целого) уменьшение существенно:
  `round(c)` снимает целую часть коллинеарности. -/
theorem sizeReduce_collinear (n : ℕ) (u : Fin n → ℝ) (c : ℝ) (_hu : ∑ k, u k * u k ≠ 0) :
    sizeReduce n u (fun i => c * u i) = fun i => (c - (round c : ℤ)) * u i := by
  funext i
  unfold sizeReduce
  have hinner : (∑ k, (c * u k) * u k) = c * ∑ k, u k * u k := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hinner, mul_div_cancel_right₀ c _hu]
  push_cast
  ring




/-- Для дрейфа `g a = β` сглаженная сумма равна `β·(H_y − 1)`: медленный дрейф не
  маскируется сглаживанием (сглаживание действует на осцилляции, не на тренд). -/
theorem rieszKernelSum_const (β : ℝ) {y : ℕ} (hy : 1 ≤ y) :
    rieszKernelSum (fun _ => β) y = β * ((∑ a ∈ Finset.Icc 1 y, (1:ℝ) / a) - 1) := by
  classical
  have hypos : (0:ℝ) < y := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hy)
  have hy' : (y : ℝ) ≠ 0 := hypos.ne'
  have hcard : (Finset.Icc (1:ℕ) y).card = y := by rw [Nat.card_Icc]; omega
  have hsum : (∑ a ∈ Finset.Icc 1 y, ((1:ℝ) / a - 1 / y)) = (∑ a ∈ Finset.Icc 1 y, (1:ℝ) / a) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    rw [mul_one_div_cancel hy']
  unfold rieszKernelSum
  simp only []
  conv_rhs => rw [← hsum, Finset.mul_sum]

end Hagi.Theory.HoltzItems
