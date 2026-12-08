/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Energy.PoEBound
import Hagi.Model.CEDescent
import Hagi.Theory.CEChain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Адаптивный по дисперсии мажоризатор перекрёстной энтропии (точная оценка Беннетта)

Мажоризатор по размаху
`Hagi.Energy.lse_shift_upper` ограничивает сдвиг lse величиной
`r ^ 2 / 8`, что использует только РАЗМАХ смещения логитов и
игнорирует дисперсию под целевым распределением.  Ближе к концу
обучения мягкая цель концентрируется (предел one-hot), дисперсия
смещения под `smax x` схлопывается, а размах нет —
сертифицированные шаги остаются неоправданно малыми.

КАНОН (точный): с точным множителем Беннетта
`kappa r = (Real.exp r - 1 - r) / r ^ 2`,

`log (∑ v, exp (y v)) ≤ log (∑ v, exp (x v)) + ⟨smax x, y − x⟩
  + kappa r * varWeight (smax x) (y − x)`

с `1/2 ≤ kappa r ≤ Real.exp r` на `r > 0` (`kappa_ge_half`,
`kappa_le_expR`; монотонный `kappa_mono`).  Каждая СЛАБАЯ теорема этого
модуля (семейство с множителем `Real.exp r` и более слабой
гипотезой `0 ≤ r` вместо `0 < r`) — одношаговое
СЛЕДСТВИЕ своего точного двойника через `kappa_le_expR` плюс
вырожденный случай `r = 0` (постоянное смещение, нулевая дисперсия) —
параллельные доказательства не поддерживаются.

Механизм намеренно без рядов:

- `kappa_mono` через `exp_aux_N_nonneg`: `N t = e ^ t * (t − 2) + t + 2`
   имеет `N 0 = N' 0 = 0`, `N'' t = t * e ^ t ≥ 0` — теорема Лагранжа (MVT) дважды;
- положительная сторона: Тейлор–Лагранж второго порядка для `exp` через ДВА
   применения MVT Лагранжа (`exp_split_mvt`);
- отрицательная сторона: алгебраическое тождество
   `(1 − u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) = 1 + u ^ 4 / 4`
   поверх `Real.quadratic_le_exp_of_nonneg`.

## Основные результаты (точный канон; слабые двойники — следствия)

- `varMgf_le_tight` — чувствительная к дисперсии оценка CGF (Беннетт)
   `log (∑ q v * exp (g v)) ≤ μ + kappa R * varWeight q g` для
   весов с центром в μ и размахом не более `R > 0`; слабая
   `varMgf_le` (`Real.exp R`, `0 ≤ R`) — её следствие.
- `lse_shift_upper_var_tight` — адаптивный двойник
   `Hagi.Energy.lse_shift_upper`; слабая `lse_shift_upper_var` — следствие.
- `ceOneHot_next_le_adaptive_tight` — мажоризатор шага CE с
   кривизной `ceAdaptiveCurvTight`, верный для размеров шага `η ∈ [0, 1]`
   (ограничение честное: кривизна Беннетта `kappa (η * R)` НЕ
   равномерна по `η`, поэтому закон `UniversalSafeStep` для всех η не может выполняться
   с константой типа Беннетта; `kappa_mono` доминирует `kappa (η * R)`
   через `kappa R` при `η ≤ 1`); слабая `ceOneHot_next_le_adaptive`
   (множитель `Real.exp R`) — её следствие.
- `adaptive_descent` / `ce_adaptive_descent_tight` (и слабый
   `ce_adaptive_descent`) — безопасный шаг `η* = A / (2 * C)` с падением
   `A ^ 2 / (4 * C)` всякий раз, когда `A / (2 * C) ≤ 1` (квадратичная
   минимизация, алгебра `universal_descent` при ограниченном η).
- `ce_adaptive_drop_dominates_tight` (и слабый двойник) — при
   `varWeight ≤ R ^ 2 / (8 * kappa R)` адаптивное падение доминирует
  над падением по размаху `2 * A ^ 2 / R ^ 2` из `singleSampleStep`.
- `ceOneHot_next_le_linear_of_zero_var_tight` (и слабый двойник) —
   при концентрированных целях (нулевая дисперсия) член кривизны
   исчезает, и мажоризатор в точности линеен для каждого `η ≤ 1`.

## Ограничение

Адаптивная оценка НЕ равномерно лучше оценки по размаху:
Поповичиу допускает `varWeight ≤ R ^ 2 / 4`, тогда как порог доминирования
(точный) есть `R ^ 2 / (8 * kappa R)`, который сужается с ростом `R`.
Для рассеянных целей и больших размахов побеждает мажоризатор по размаху;
для концентрированных целей (режим конца обучения, на который нацелен этот модуль)
побеждает адаптивный.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.AdaptiveMajorizer

open Finset Real

/-! ## The weighted variance functional -/

/-- Взвешенная дисперсия `f` под весами `q` (конечные суммы, без
теории меры): `varWeight q f = ∑ v, q v * (f v − ∑ w, q w * f w) ^ 2`. -/

noncomputable def varWeight {V : Type} [Fintype V] (q f : V → ℝ) : ℝ :=
  ∑ v, q v * (f v - ∑ w, q w * f w) ^ 2

/-- The weighted variance is nonnegative for nonnegative weights. -/

theorem varWeight_nonneg {V : Type} [Fintype V] {q : V → ℝ}
    (hq : ∀ v, 0 ≤ q v) (f : V → ℝ) :
    0 ≤ varWeight q f := by
  unfold varWeight
  exact Finset.sum_nonneg (fun v _ => mul_nonneg (hq v) (sq_nonneg _))

/-- Дисперсия квадратична: дисперсия масштабированной функции
`η • f` под теми же весами равна `η ^ 2 *` дисперсии `f`. -/

theorem varWeight_scale {V : Type} [Fintype V] (q : V → ℝ)
    (f : V → ℝ) (η : ℝ) :
    varWeight q (fun v => η * f v) = η ^ 2 * varWeight q f := by
  classical
  have hexp : ∑ w, q w * (η * f w) = η * ∑ w, q w * f w := by
    have h1 : ∑ w, q w * (η * f w) = ∑ w, η * (q w * f w) :=
      Finset.sum_congr rfl (fun w _ => by ring)
    have h2 : ∑ w, η * (q w * f w) = η * ∑ w, q w * f w :=
      (Finset.mul_sum Finset.univ (fun w => q w * f w) η).symm
    rw [h1, h2]
  unfold varWeight
  simp only [hexp]
  show ∑ v, q v * (η * f v - η * ∑ w, q w * f w) ^ 2
      = η ^ 2 * ∑ v, q v * (f v - ∑ w, q w * f w) ^ 2
  have h3 : ∑ v, q v * (η * f v - η * ∑ w, q w * f w) ^ 2
      = ∑ v, η ^ 2 * (q v * (f v - ∑ w, q w * f w) ^ 2) :=
    Finset.sum_congr rfl (fun v _ => by ring)
  have h4 : ∑ v, η ^ 2 * (q v * (f v - ∑ w, q w * f w) ^ 2)
      = η ^ 2 * ∑ v, q v * (f v - ∑ w, q w * f w) ^ 2 :=
    (Finset.mul_sum Finset.univ
      (fun v => q v * (f v - ∑ w, q w * f w) ^ 2) (η ^ 2)).symm
  rw [h3, h4]

/-! ## The pointwise quadratic majorant of `exp` (series-free) -/

/-- Тейлор–Лагранж второго порядка для `exp` через два применения
MVT Лагранжа: `exp y = 1 + y + y * ξ1 * exp ξ2`, где
`0 < ξ2 < ξ1 < y`. -/

theorem exp_split_mvt {y : ℝ} (hy : 0 < y) :
    ∃ ξ1 ξ2 : ℝ, 0 < ξ1 ∧ ξ1 < y ∧ 0 < ξ2 ∧ ξ2 < ξ1 ∧
      Real.exp y = 1 + y + y * ξ1 * Real.exp ξ2 := by
  obtain ⟨ξ1, hξ1, h1⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hy
    (continuous_exp.continuousOn) (fun x _ => (Real.hasDerivAt_exp x))
  obtain ⟨ξ2, hξ2, h2⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hξ1.1
    (continuous_exp.continuousOn) (fun x _ => (Real.hasDerivAt_exp x))
  refine ⟨ξ1, ξ2, hξ1.1, hξ1.2, hξ2.1, hξ2.2, ?_⟩
  simp only [Real.exp_zero] at h1 h2
  field_simp at h1
  have key1 : Real.exp y = 1 + y * Real.exp ξ1 := by linarith
  have hξ1pos : (0:ℝ) < ξ1 := hξ1.1
  have key2 : Real.exp ξ1 = 1 + ξ1 * Real.exp ξ2 := by
    rw [h2]
    field_simp
    ring
  rw [key1, key2]
  ring

/-- Квадратичный мажорант отрицательной стороны
`exp y ≤ 1 + y + y ^ 2 / 2` для `y ≤ 0`, через алгебраическое тождество
`(1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) = 1 + u ^ 4 / 4` поверх
`Real.quadratic_le_exp_of_nonneg`. -/

theorem exp_quad_neg {y : ℝ} (hy : y ≤ 0) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  have hu : 0 ≤ -y := by linarith
  have hlow := Real.quadratic_le_exp_of_nonneg hu
  have hpos : 0 < 1 + -y + (-y) ^ 2 / 2 := by
    have hsq := sq_nonneg (-y)
    nlinarith
  have hprod : (1 - -y + (-y) ^ 2 / 2) * (1 + -y + (-y) ^ 2 / 2)
      = 1 + (-y) ^ 4 / 4 := by ring
  have hinv : (1 + -y + (-y) ^ 2 / 2)⁻¹ ≤ 1 - -y + (-y) ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos, hprod]
    nlinarith
  have hexpinv : Real.exp y = (Real.exp (-y))⁻¹ := by
    rw [← Real.exp_neg]
    simp
  have hq : 0 < Real.exp (-y) := Real.exp_pos _
  calc Real.exp y = (Real.exp (-y))⁻¹ := hexpinv
    _ ≤ (1 + -y + (-y) ^ 2 / 2)⁻¹ :=
        (inv_le_inv₀ hq hpos).mpr hlow
    _ ≤ 1 - -y + (-y) ^ 2 / 2 := hinv
    _ = 1 + y + y ^ 2 / 2 := by ring

/-! ## Точный множитель Беннетта `kappa`

Точная константа Беннетта `kappa R = (Real.exp R - 1 - R) / R ^ 2`
и её законы сравнения — КАНОН модуля; каждое слабое
утверждение с `Real.exp R` ниже — следствие этих.  Механизм без рядов:
`kappa_mono` через `exp_aux_N_nonneg` (`N 0 = N' 0 = 0`,
`N'' t = t * e ^ t ≥ 0`, два применения MVT) и поточечные
мажоранты через `exp_split_mvt` / `Real.quadratic_le_exp_of_nonneg`. -/

/-- Точный дисперсионный множитель Беннетта
`kappa R = (Real.exp R - 1 - R) / R ^ 2` (заметьте, `kappa 0 = 0` из-за деления в Lean;
все теоремы ниже предполагают `0 < R`). -/

noncomputable def kappa (R : ℝ) : ℝ := (Real.exp R - 1 - R) / R ^ 2

/-- Вспомогательная полиномиально-экспоненциальная функция `N x = e ^ x * (x - 2) + x + 2`
неотрицательна на `[0, ∞)`: `N 0 = N' 0 = 0` и `N'' x = x * e ^ x ≥ 0`
через два применения MVT Лагранжа (без рядов). -/

theorem exp_aux_N_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x * (x - 2) + x + 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => Real.exp t * (t - 2) + t + 2)
      (Real.exp t * (t - 1) + 1) t := by
    intro t
    have hd : HasDerivAt (fun t => t - 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const 2
    have h1 : HasDerivAt (fun t => Real.exp t * (t - 2))
        (Real.exp t * (t - 1)) t := by
      refine ((hasDerivAt_exp t).mul hd).congr_deriv ?_
      ring
    refine ((h1.add (hasDerivAt_id t)).add_const 2).congr_deriv ?_
    ring
  have hderiv2 : ∀ t : ℝ,
      HasDerivAt (fun t => Real.exp t * (t - 1) + 1) (t * Real.exp t) t := by
    intro t
    have hd : HasDerivAt (fun t => t - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const 1
    have h1 : HasDerivAt (fun t => Real.exp t * (t - 1))
        (t * Real.exp t) t := by
      refine ((hasDerivAt_exp t).mul hd).congr_deriv ?_
      ring
    exact (h1.add_const 1).congr_deriv (by ring)
  obtain ⟨ξ1, hξ1, h1⟩ := exists_hasDerivAt_eq_slope
    (fun t => Real.exp t * (t - 2) + t + 2)
    (fun t => Real.exp t * (t - 1) + 1) hx'
    (by fun_prop) (fun t _ => hderiv t)
  obtain ⟨ξ2, hξ2, h2⟩ := exists_hasDerivAt_eq_slope
    (fun t => Real.exp t * (t - 1) + 1)
    (fun t => t * Real.exp t) hξ1.1
    (by fun_prop) (fun t _ => hderiv2 t)
  norm_num [Real.exp_zero] at h1 h2
  have he2 : 0 ≤ ξ2 * Real.exp ξ2 := mul_nonneg hξ2.1.le (Real.exp_nonneg _)
  have hpos : 0 < ξ1 := hξ1.1
  have hg : 0 ≤ Real.exp ξ1 * (ξ1 - 1) + 1 := by
    have hthis := h2
    field_simp at hthis ⊢
    nlinarith [he2]
  have hNx : Real.exp x * (x - 2) + x + 2
      = x * (Real.exp ξ1 * (ξ1 - 1) + 1) := by
    rw [h1]
    field_simp
  nlinarith

/-- Производная `h t = (e ^ t - 1 - t) / t ^ 2` равна
`t * N t / t ^ 4`. -/

private theorem kappa_deriv_aux (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => (Real.exp t - 1 - t) / t ^ 2)
      (x * (Real.exp x * (x - 2) + x + 2) / x ^ 4) x := by
  have hnum : HasDerivAt (fun t => Real.exp t - 1 - t) (Real.exp x - 1) x :=
    (((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun t => t ^ 2) (2 * x) x :=
    ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
  have hdiv := hnum.div hden (pow_ne_zero 2 hx)
  refine hdiv.congr_deriv ?_
  field_simp
  ring

/-- **Монотонность множителя Беннетта**: `kappa` монотонна на
`(0, ∞)` (третье применение MVT к `h t = (e ^ t - 1 - t) / t ^ 2`, знак производной
из `exp_aux_N_nonneg`). -/

theorem kappa_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    kappa a ≤ kappa b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rfl
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope
    (fun t => (Real.exp t - 1 - t) / t ^ 2)
    (fun t => t * (Real.exp t * (t - 2) + t + 2) / t ^ 4) hab'
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => pow_ne_zero 2 (by
        have h1 : a ≤ t := ht.1
        linarith)))
    (fun t ht => kappa_deriv_aux t (by
      obtain ⟨h1, h2⟩ := ht
      linarith))
  have hξ0 : 0 < ξ := lt_trans ha hξ.1
  have hNpos : 0 ≤ ξ * (Real.exp ξ * (ξ - 2) + ξ + 2) :=
    mul_nonneg hξ0.le (exp_aux_N_nonneg hξ0.le)
  have hne : (b:ℝ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab'.ne)
  have key := (div_eq_iff hne).mp h.symm
  have hpos : (0:ℝ) ≤ ξ * (Real.exp ξ * (ξ - 2) + ξ + 2) / ξ ^ 4 * (b - a) :=
    mul_nonneg (div_nonneg hNpos (by positivity))
      (sub_nonneg.mpr (le_of_lt hab'))
  unfold kappa
  linarith [key, hpos]

/-- `kappa R ≥ 1/2` for `R > 0` (Taylor: `e ^ R ≥ 1 + R + R ^ 2 / 2`). -/

theorem kappa_ge_half {R : ℝ} (hR : 0 < R) :
    1 / 2 ≤ kappa R := by
  have h := Real.quadratic_le_exp_of_nonneg hR.le
  unfold kappa
  rw [le_div_iff₀ (by positivity : (0:ℝ) < R ^ 2)]
  nlinarith

/-- `kappa R > 0` for `R > 0`. -/

theorem kappa_pos {R : ℝ} (hR : 0 < R) : 0 < kappa R :=
  lt_of_lt_of_le (by norm_num) (kappa_ge_half hR)

/-- **Теорема сравнения**: точный множитель Беннетта всегда
проигрывает ослабленному множителю `Real.exp R` для каждого
`R > 0` (через `1 - R ≤ e ^ (-R)`, т.е. `e ^ R - 1 ≤ R * e ^ R`). -/

theorem kappa_le_expR {R : ℝ} (hR : 0 < R) :
    kappa R ≤ Real.exp R := by
  have hneg := Real.one_sub_le_exp_neg R
  have hexp : 0 < Real.exp R := Real.exp_pos _
  have key : Real.exp R * (1 - R) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hneg hexp.le
    rw [Real.exp_neg, inv_mul_cancel₀ (ne_of_gt hexp)] at hmul
    linarith
  unfold kappa
  rw [div_le_iff₀ (by positivity : (0:ℝ) < R ^ 2)]
  nlinarith

/-- **Точный квадратичный мажорант положительной стороны**: для `y ∈ [0, R]`
при `R > 0` `e ^ y ≤ 1 + y + kappa R * y ^ 2` (монотонность
`kappa` против `kappa y`). -/

theorem exp_quad_pos_tight {y R : ℝ} (hR : 0 < R) (hy0 : 0 ≤ y)
    (hyR : y ≤ R) :
    Real.exp y ≤ 1 + y + kappa R * y ^ 2 := by
  rcases eq_or_lt_of_le hy0 with rfl | hy'
  · simp
  have hmono := kappa_mono hy' hyR
  have hmul : kappa y * y ^ 2 ≤ kappa R * y ^ 2 :=
    mul_le_mul_of_nonneg_right hmono (sq_nonneg y)
  unfold kappa at hmul ⊢
  field_simp at hmul ⊢
  linarith

/-- **Точный двусторонний квадратичный мажорант**: на `|y| ≤ R` при
`R > 0` `e ^ y ≤ 1 + y + kappa R * y ^ 2` (отрицательная сторона: `y ^ 2 / 2`
из `exp_quad_neg` доминируется `kappa R ≥ 1/2`). -/

theorem exp_quad_bound_tight {y R : ℝ} (hR : 0 < R) (hyR : |y| ≤ R) :
    Real.exp y ≤ 1 + y + kappa R * y ^ 2 := by
  by_cases hy0 : 0 ≤ y
  · exact exp_quad_pos_tight hR hy0 (by rw [abs_of_nonneg hy0] at hyR; exact hyR)
  · have hhalf : y ^ 2 / 2 ≤ kappa R * y ^ 2 := by
      have h1 : (1:ℝ) / 2 ≤ kappa R := kappa_ge_half hR
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      calc y ^ 2 / 2 = (1 / 2) * y ^ 2 := by ring
        _ ≤ kappa R * y ^ 2 := mul_le_mul_of_nonneg_right h1 hy2
    have hyle : y ≤ 0 := by linarith
    have hn := exp_quad_neg hyle
    nlinarith

/-- Нулевой размах убивает дисперсию: если `g u - g v ≤ 0` для всех `u, v`
(тогда `g` постоянна), `varWeight q g = 0`. -/

theorem varWeight_eq_zero_of_range_le_zero {V : Type} [Fintype V]
    [Nonempty V] (q : V → ℝ) (hq1 : ∑ v, q v = 1)
    (g : V → ℝ) (hr : ∀ u v, g u - g v ≤ 0) :
    varWeight q g = 0 := by
  obtain ⟨w⟩ : Nonempty V := ‹_›
  have hconst : ∀ v, g v = g w := by
    intro v
    have h1 : g v ≤ g w := by linarith [hr v w]
    have h2 : g w ≤ g v := by linarith [hr w v]
    linarith
  have hμ : ∑ v, q v * g v = g w := by
    have hterm : ∀ v, q v * g v = q v * g w := fun v => by rw [hconst v]
    have hsum : ∑ v, q v * g v = ∑ v, q v * g w :=
      Finset.sum_congr rfl (fun v _ => hterm v)
    rw [hsum, ← Finset.sum_mul, hq1, one_mul]
  unfold varWeight
  rw [hμ]
  simp [hconst]

/-! ## The variance-sensitive CGF bound (tight, weak follows) -/

/-- Оценка CGF, чувствительная к дисперсии, с ТОЧНЫМ множителем
Беннетта `kappa R = (e ^ R - 1 - R) / R ^ 2`: для весов `q` полной массой единица
и функции `g` с размахом не более `R > 0` log-mgf ограничен средним плюс `kappa R`,
умноженным на `q`-дисперсию.
Доминирует `varMgf_le` через `kappa_le_expR`. -/

theorem varMgf_le_tight {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (g : V → ℝ) {R : ℝ} (hR : 0 < R)
    (hr : ∀ u v, g u - g v ≤ R) :
    Real.log (∑ v, q v * Real.exp (g v))
      ≤ (∑ v, q v * g v) + kappa R * varWeight q g := by
  set μ : ℝ := ∑ v, q v * g v with hμdef
  -- -- центрированная функция имеет q-математическое ожидание ноль
  have hcenter : ∑ v, q v * (g v - μ) = 0 := by
    have h1 : ∑ v, q v * (g v - μ)
        = ∑ v, (q v * g v - q v * μ) :=
      Finset.sum_congr rfl (fun v _ => by ring)
    have h2 : ∑ v, (q v * g v - q v * μ)
        = (∑ v, q v * g v) - (μ * ∑ v, q v) := by
      have hs : ∑ v, (q v * g v - q v * μ)
          = (∑ v, q v * g v) - ∑ v, q v * μ :=
        Finset.sum_sub_distrib _ _
      have hm : ∑ v, q v * μ = μ * ∑ v, q v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [hs, hm]
    rw [h1, h2, hq1, mul_one, ← hμdef]
    ring
  -- -- центрированная функция заключена в [-R, R]
  have hconf : ∀ u, |g u - μ| ≤ R := by
    intro u
    have hup : g u - μ ≤ R := by
      have hstep : ∀ v, q v * (g u - μ) ≤ q v * ((g v - μ) + R) := by
        intro v
        have huv : g u - g v ≤ R := hr u v
        exact mul_le_mul_of_nonneg_left (by simp only [hμdef]; linarith)
          (hq0 v)
      have hsum : ∑ v, q v * (g u - μ)
          ≤ ∑ v, q v * ((g v - μ) + R) :=
        Finset.sum_le_sum (fun v _ => hstep v)
      have hleft : ∑ v, q v * (g u - μ) = (g u - μ) * ∑ v, q v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hright : ∑ v, q v * ((g v - μ) + R)
          = (∑ v, q v * (g v - μ)) + R * ∑ v, q v := by
        have hsplit : ∑ v, q v * ((g v - μ) + R)
            = ∑ v, (q v * (g v - μ) + q v * R) :=
          Finset.sum_congr rfl (fun v _ => by ring)
        have hsa : ∑ v, (q v * (g v - μ) + q v * R)
            = (∑ v, q v * (g v - μ)) + ∑ v, q v * R :=
          Finset.sum_add_distrib
        have hm : ∑ v, q v * R = R * ∑ v, q v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        rw [hsplit, hsa, hm]
      rw [hleft, hright, hq1, mul_one, hcenter] at hsum
      linarith
    have hdown : -R ≤ g u - μ := by
      have hstep : ∀ v, q v * (g v - μ) ≤ q v * ((g u - μ) + R) := by
        intro v
        have hvu : g v - g u ≤ R := hr v u
        exact mul_le_mul_of_nonneg_left (by simp only [hμdef]; linarith)
          (hq0 v)
      have hsum : ∑ v, q v * (g v - μ)
          ≤ ∑ v, q v * ((g u - μ) + R) :=
        Finset.sum_le_sum (fun v _ => hstep v)
      have hright : ∑ v, q v * ((g u - μ) + R)
          = (∑ v, q v * (g u - μ)) + R * ∑ v, q v := by
        have hsplit : ∑ v, q v * ((g u - μ) + R)
            = ∑ v, (q v * (g u - μ) + q v * R) :=
          Finset.sum_congr rfl (fun v _ => by ring)
        have hsa : ∑ v, (q v * (g u - μ) + q v * R)
            = (∑ v, q v * (g u - μ)) + ∑ v, q v * R :=
          Finset.sum_add_distrib
        have hm : ∑ v, q v * R = R * ∑ v, q v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        rw [hsplit, hsa, hm]
      have hleft : ∑ v, q v * (g u - μ) = (g u - μ) * ∑ v, q v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [hright, hleft, hq1, mul_one] at hsum
      rw [hcenter] at hsum
      linarith
    exact abs_le.mpr ⟨hdown, hup⟩
  -- -- поточечный точный мажорант, просуммированный с весами q
  have hsum : ∑ v, q v * Real.exp (g v - μ)
      ≤ ∑ v, q v * (1 + (g v - μ) + kappa R * (g v - μ) ^ 2) :=
    Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_left (exp_quad_bound_tight hR (hconf v)) (hq0 v))
  have hvw : varWeight q g = ∑ v, q v * (g v - μ) ^ 2 := by
    unfold varWeight
    rw [← hμdef]
  have hopen : ∑ v, q v * (1 + (g v - μ) + kappa R * (g v - μ) ^ 2)
      = 1 + kappa R * varWeight q g := by
    have hsplit : ∑ v, q v * (1 + (g v - μ) + kappa R * (g v - μ) ^ 2)
        = (∑ v, q v) + (∑ v, q v * (g v - μ))
          + kappa R * ∑ v, q v * (g v - μ) ^ 2 := by
      have ha : ∑ v, q v * (1 + (g v - μ) + kappa R * (g v - μ) ^ 2)
          = ∑ v, (q v + q v * (g v - μ)
            + kappa R * (q v * (g v - μ) ^ 2)) :=
        Finset.sum_congr rfl (fun v _ => by ring)
      have hsa : ∑ v, (q v + q v * (g v - μ)
          + kappa R * (q v * (g v - μ) ^ 2))
          = (∑ v, q v) + (∑ v, q v * (g v - μ))
            + ∑ v, kappa R * (q v * (g v - μ) ^ 2) := by
        have h1 : ∑ v, (q v + q v * (g v - μ)
            + kappa R * (q v * (g v - μ) ^ 2))
            = (∑ v, (q v + q v * (g v - μ)))
              + ∑ v, kappa R * (q v * (g v - μ) ^ 2) :=
          Finset.sum_add_distrib
        have h2 : (∑ v, (q v + q v * (g v - μ)))
            = (∑ v, q v) + (∑ v, q v * (g v - μ)) :=
          Finset.sum_add_distrib
        rw [h1, h2]
      have hm : ∑ v, kappa R * (q v * (g v - μ) ^ 2)
          = kappa R * ∑ v, q v * (g v - μ) ^ 2 :=
        (Finset.mul_sum Finset.univ
          (fun v => q v * (g v - μ) ^ 2) (kappa R)).symm
      rw [ha, hsa, hm]
    rw [hsplit, hq1, hcenter, hvw]
    ring
  rw [hopen] at hsum
  -- -- центрированная mgf не менее единицы
  have hvw0 : 0 ≤ varWeight q g := varWeight_nonneg hq0 g
  have hE : 0 ≤ kappa R := (kappa_pos hR).le
  have hlinsum : ∑ v, q v * (1 + (g v - μ))
      = 1 + ∑ v, q v * (g v - μ) := by
    have hsplit : ∑ v, q v * (1 + (g v - μ))
        = ∑ v, (q v + q v * (g v - μ)) :=
      Finset.sum_congr rfl (fun v _ => by ring)
    have hsa : ∑ v, (q v + q v * (g v - μ))
        = (∑ v, q v) + ∑ v, q v * (g v - μ) :=
      Finset.sum_add_distrib
    rw [hsplit, hsa, hq1]
  have hlowS : ∑ v, q v * (1 + (g v - μ))
      ≤ ∑ v, q v * Real.exp (g v - μ) :=
    Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_left
        (by have := Real.add_one_le_exp (g v - μ); linarith) (hq0 v))
  have hS1 : (1:ℝ) ≤ ∑ v, q v * Real.exp (g v - μ) := by
    have h1 : (1:ℝ) + ∑ v, q v * (g v - μ)
        ≤ ∑ v, q v * Real.exp (g v - μ) := by
      rw [← hlinsum]
      exact hlowS
    rw [hcenter, add_zero] at h1
    exact h1
  have hSpos : 0 < ∑ v, q v * Real.exp (g v - μ) := by linarith
  -- -- логарифм центрированной mgf ограничен членом дисперсии
  have hlogS : Real.log (∑ v, q v * Real.exp (g v - μ))
      ≤ kappa R * varWeight q g := by
    refine le_trans (Real.log_le_log hSpos hsum) ?_
    have h1 : 0 < 1 + kappa R * varWeight q g := by
      have hmul := mul_nonneg hE hvw0
      nlinarith
    have h2 := Real.log_le_sub_one_of_pos h1
    linarith
  -- -- выносим среднее из экспоненты
  have hshift : ∑ v, q v * Real.exp (g v)
      = Real.exp μ * ∑ v, q v * Real.exp (g v - μ) := by
    have hterm : ∀ v, q v * Real.exp (g v)
        = Real.exp μ * (q v * Real.exp (g v - μ)) := by
      intro v
      rw [Real.exp_sub]
      field_simp
    rw [Finset.mul_sum Finset.univ
      (fun v => q v * Real.exp (g v - μ)) (Real.exp μ)]
    exact Finset.sum_congr rfl (fun v _ => hterm v)
  rw [hshift, Real.log_mul (Real.exp_ne_zero μ) (ne_of_gt hSpos),
    Real.log_exp]
  linarith

/-- Оценка CGF, чувствительная к дисперсии (Беннетт с ослабленным
множителем `Real.exp R`): для весов `q` полной массой единица и
функции `g` с размахом не более `R ≥ 0` log-mgf в `g` ограничен
средним плюс `Real.exp R`, умноженным на `q`-дисперсию `g`.
Следствие точной `varMgf_le_tight` через `kappa_le_expR`;
вырожденный случай `R = 0` — равенство для постоянной `g`. -/

theorem varMgf_le {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (g : V → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ u v, g u - g v ≤ R) :
    Real.log (∑ v, q v * Real.exp (g v))
      ≤ (∑ v, q v * g v) + Real.exp R * varWeight q g := by
  rcases eq_or_lt_of_le hR with hR0 | hR'
  · -- R = 0: g is constant, variance zero, log-mgf = mean
    have hg : ∀ u v, g u - g v ≤ 0 := by
      intro u v
      have h2 := hr u v
      rw [← hR0] at h2
      linarith
    have hvw : varWeight q g = 0 :=
      varWeight_eq_zero_of_range_le_zero q hq1 g hg
    obtain ⟨w⟩ : Nonempty V := ‹_›
    have hconst : ∀ v, g v = g w := by
      intro v
      have h1 : g v - g w ≤ 0 := hg v w
      have h2 : g w - g v ≤ 0 := hg w v
      linarith
    have hsume : ∑ v, q v * Real.exp (g v) = Real.exp (g w) := by
      have hc : ∑ v, q v * Real.exp (g v)
          = ∑ v, q v * Real.exp (g w) :=
        Finset.sum_congr rfl (fun v _ => by rw [hconst v])
      rw [hc, ← Finset.sum_mul, hq1, one_mul]
    have hsumg : ∑ v, q v * g v = g w := by
      have hc : ∑ v, q v * g v = ∑ v, q v * g w :=
        Finset.sum_congr rfl (fun v _ => by rw [hconst v])
      rw [hc, ← Finset.sum_mul, hq1, one_mul]
    rw [hvw, hsume, hsumg]
    simp
  · -- R > 0: the tight twin dominates coefficient-wise
    have h := varMgf_le_tight q hq0 hq1 g hR' hr
    have hk := kappa_le_expR hR'
    have hvw0 : 0 ≤ varWeight q g := varWeight_nonneg hq0 g
    nlinarith


/-- **Оценка lse, адаптивная по дисперсии, с точным множителем
Беннетта**: точный двойник `lse_shift_upper_var` (и
`Hagi.Energy.lse_shift_upper`); доминирует обе через `kappa_le_expR`. -/

theorem lse_shift_upper_var_tight {V : Type} [Fintype V] [Nonempty V]
    (x y : V → ℝ) (r : ℝ) (hr0 : 0 < r)
    (hr : ∀ u v, (y u - x u) - (y v - x v) ≤ r) :
    Real.log (∑ v, Real.exp (y v)) ≤ Real.log (∑ v, Real.exp (x v))
      + ∑ v, Hagi.Energy.smax x v * (y v - x v)
      + kappa r * varWeight (Hagi.Energy.smax x) (fun v => y v - x v) := by
  have hZx := Hagi.Energy.sum_exp_pos x
  have hZy := Hagi.Energy.sum_exp_pos y
  have hmgf := varMgf_le_tight (Hagi.Energy.smax x)
    (fun v => Hagi.Energy.smax_nonneg x v) (Hagi.Energy.smax_sum_one x)
    (fun v => y v - x v) hr0 hr
  have hE : ∑ v, Hagi.Energy.smax x v * Real.exp ((fun v => y v - x v) v)
      = (∑ v, Real.exp (y v)) / (∑ v, Real.exp (x v)) := by
    rw [Hagi.Energy.sum_smax_exp (x := x) (fun v => y v - x v)]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by
      congr 1
      ring)
  simp only [hE] at hmgf
  rw [Real.log_div (ne_of_gt hZy) (ne_of_gt hZx)] at hmgf
  have hμ : ∑ v, Hagi.Energy.smax x v * (y v - x v)
      = ∑ v, Hagi.Energy.smax x v * ((fun v => y v - x v) v) := rfl
  rw [hμ] at hmgf ⊢
  linarith

/-! ## The adaptive lse majorant -/

/-- **Оценка lse, адаптивная по дисперсии**: адаптивный двойник
`Hagi.Energy.lse_shift_upper`.  Отклонение `lse(y) − lse(x)`
превосходит член первого порядка не более чем на
`Real.exp r * varWeight (smax x) (y − x)`, когда размах
`y − x` доминируется `r`.  При концентрированном `smax x` (предел one-hot)
член дисперсии схлопывается, а `r ^ 2 / 8` нет. -/

theorem lse_shift_upper_var {V : Type} [Fintype V] [Nonempty V]
    (x y : V → ℝ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ u v, (y u - x u) - (y v - x v) ≤ r) :
    Real.log (∑ v, Real.exp (y v)) ≤ Real.log (∑ v, Real.exp (x v))
      + ∑ v, Hagi.Energy.smax x v * (y v - x v)
      + Real.exp r * varWeight (Hagi.Energy.smax x) (fun v => y v - x v) := by
  have hZx := Hagi.Energy.sum_exp_pos x
  have hZy := Hagi.Energy.sum_exp_pos y
  have hmgf := varMgf_le (Hagi.Energy.smax x)
    (fun v => Hagi.Energy.smax_nonneg x v) (Hagi.Energy.smax_sum_one x)
    (fun v => y v - x v) hr0 hr
  have hE : ∑ v, Hagi.Energy.smax x v * Real.exp ((fun v => y v - x v) v)
      = (∑ v, Real.exp (y v)) / (∑ v, Real.exp (x v)) := by
    rw [Hagi.Energy.sum_smax_exp (x := x) (fun v => y v - x v)]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by
      congr 1
      ring)
  simp only [hE] at hmgf
  rw [Real.log_div (ne_of_gt hZy) (ne_of_gt hZx)] at hmgf
  have hμ : ∑ v, Hagi.Energy.smax x v * (y v - x v)
      = ∑ v, Hagi.Energy.smax x v * ((fun v => y v - x v) v) := rfl
  rw [hμ] at hmgf ⊢
  linarith

/-! ## The CE consumer: adaptive safe step -/

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- **Адаптивный безопасный шаг (форма с ограниченным η)**: квадратичный
мажоризатор, верный для всех `η ∈ [0, 1]`, даёт сертифицированное падение
`A ^ 2 / (4 * C)` в `η* = A / (2 * C)` всякий раз, когда `η* ≤ 1` —
алгебра `universal_descent` при ограниченном размере шага. -/

theorem adaptive_descent {L : ℝ} (next : ℝ → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 < C)
    (hmq : ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      next η ≤ L - η * A + η ^ 2 * C)
    (hstar : A / (2 * C) ≤ 1) :
    next (A / (2 * C)) ≤ L - A ^ 2 / (4 * C) := by
  have hη0 : 0 ≤ A / (2 * C) := div_nonneg hA (by positivity)
  have h := hmq _ hη0 hstar
  have hkey : A / (2 * C) * A - (A / (2 * C)) ^ 2 * C
      = A ^ 2 / (4 * C) := by
    field_simp
    ring
  linarith

/-- Адаптивная кривизна односемплового шага CE: ослабленный
множитель Беннетта `Real.exp R` на единичном размахе логитов
`R = ceStepRange`, умноженный на дисперсию направленного
смещения логитов под текущей мягкой целью
`smax (ceLogits X θ)`. Ослабленная форма (`Real.exp R` как
множитель); точный канон Беннетта — `ceAdaptiveCurvTight` с
`κ R = (Real.exp R - 1 - R) / R ^ 2`, который доминирует эту по коэффициентам через
`kappa_le_expR`. -/

noncomputable def ceAdaptiveCurv (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) : ℝ :=
  Real.exp (Hagi.Model.ceStepRange X θ t)
    * varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)

/-- Точная адаптивная кривизна односемплового шага CE: множитель
Беннетта `kappa` на единичном размахе логитов, умноженный на
дисперсию направленного смещения логитов под мягкой
целью. Доминирует `ceAdaptiveCurv` по коэффициентам через
`kappa_le_expR`. -/

noncomputable def ceAdaptiveCurvTight (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) : ℝ :=
  kappa (Hagi.Model.ceStepRange X θ t)
    * varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)

/-- **Точный адаптивный мажоризатор шага CE**: для каждого размера шага
`η ∈ [0, 1]` перекрёстная энтропия после шага ограничена с
кривизной Беннетта `ceAdaptiveCurvTight`. При `η = 0` или нулевом размахе
шага член кривизны исчезает (постоянное смещение имеет нулевую
дисперсию, так что мажоризатор в точности линеен); при `η > 0` и положительном размахе доказательство использует
`kappa_mono` вместо монотонности `exp`.  Эта теорема —
КАНОН; слабая `ceOneHot_next_le_adaptive` — её
следствие. -/

theorem ceOneHot_next_le_adaptive_tight (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η)
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - η * Hagi.Model.ceAlignment X θ t
        + η ^ 2 * ceAdaptiveCurvTight X θ t := by
  rcases eq_or_lt_of_le hη0 with rfl | hη'
  · -- eta = 0: the step is the identity; the bound is an equality
    have hstep : Hagi.Model.ceNextLogits X θ t 0 = Hagi.Model.ceLogits X θ := by
      funext v
      rw [Hagi.Model.ceNextLogits_apply X θ t 0 v]
      ring
    rw [hstep]
    simp
  have hR : 0 ≤ Hagi.Model.ceStepRange X θ t :=
    Hagi.Model.ceStepRange_nonneg X θ t
  rcases eq_or_lt_of_le hR with hR0 | hR'
  · -- zero step range: the displacement is constant, variance zero
    have hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      = 0 := by
      refine varWeight_eq_zero_of_range_le_zero _
        (Hagi.Energy.smax_sum_one _) _ ?_
      intro u v
      have hr := Hagi.Model.ce_displacement_range X θ t hη0
      rw [← hR0] at hr
      have hu : Hagi.Model.ceNextLogits X θ t η u
          - Hagi.Model.ceLogits X θ u
          = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) u := by
        rw [Hagi.Model.ceNextLogits_apply X θ t η u]
        ring
      have hv : Hagi.Model.ceNextLogits X θ t η v
          - Hagi.Model.ceLogits X θ v
          = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v := by
        rw [Hagi.Model.ceNextLogits_apply X θ t η v]
        ring
      have hcomb : (Hagi.Model.ceNextLogits X θ t η u - Hagi.Model.ceLogits X θ u)
          - (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
          = η * (Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) u
              - Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
        rw [hu, hv]
        ring
      have hruv := hr u v
      nlinarith [hruv, hcomb, hη']
    have hcurv0 : ceAdaptiveCurvTight X θ t = 0 := by
      unfold ceAdaptiveCurvTight
      unfold kappa
      rw [← hR0]
      simp
    rw [hcurv0, mul_zero, add_zero]
    -- -- линейная оценка инлайн (без зависимости от слабого семейства): слабый
    -- -- двойник lse при r = η * R = 0 с схлопнутой дисперсией
    rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at hvar
    have hlse0 := lse_shift_upper_var (Hagi.Model.ceLogits X θ)
      (Hagi.Model.ceNextLogits X θ t η) (η * Hagi.Model.ceStepRange X θ t)
      (mul_nonneg hη0 hR) (Hagi.Model.ce_displacement_range X θ t hη0)
    have hlin := Hagi.Model.ce_first_order_eq X θ t η
    have ht := Hagi.Model.ceNextLogits_apply X θ t η t
    classical
    have honehot : ∑ v, (if v = t then (1 : ℝ) else 0)
        * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
        = Hagi.Model.ceNextLogits X θ t η t - Hagi.Model.ceLogits X θ t := by
      simp
    simp only [Hagi.Model.ceResidual, sub_mul, Finset.sum_sub_distrib] at hlin
    rw [honehot, ht] at hlin
    rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at hlse0
    have hsoft : ∑ v, Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ) v
        * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
        = -η * Hagi.Model.ceAlignment X θ t
          + η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) t := by
      linarith
    rw [hsoft] at hlse0
    have happly : ∀ v, Hagi.Model.ceNextLogits X θ t η v
        - Hagi.Model.ceLogits X θ v
        = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v := by
      intro v
      rw [Hagi.Model.ceNextLogits_apply X θ t η v]
      ring
    have hscale : varWeight
        (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceNextLogits X θ t η v
          - Hagi.Model.ceLogits X θ v)
        = η ^ 2 * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
      have hvar2 := varWeight_scale
        (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) η
      have hfun : (fun v => η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
          = (fun v => Hagi.Model.ceNextLogits X θ t η v
              - Hagi.Model.ceLogits X θ v) := by
        funext v
        rw [happly v]
      rw [← hfun]
      exact hvar2
    rw [hscale, hvar, mul_zero, mul_zero, add_zero] at hlse0
    unfold Hagi.ceOneHot Hagi.Core.lse
    rw [ht]
    linarith
  have hlse := lse_shift_upper_var_tight (Hagi.Model.ceLogits X θ)
    (Hagi.Model.ceNextLogits X θ t η) (η * Hagi.Model.ceStepRange X θ t)
    (mul_pos hη' hR') (Hagi.Model.ce_displacement_range X θ t hη0)
  have hlin := Hagi.Model.ce_first_order_eq X θ t η
  have ht := Hagi.Model.ceNextLogits_apply X θ t η t
  classical
  have honehot : ∑ v, (if v = t then (1 : ℝ) else 0)
      * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
      = Hagi.Model.ceNextLogits X θ t η t - Hagi.Model.ceLogits X θ t := by
    simp
  simp only [Hagi.Model.ceResidual, sub_mul, Finset.sum_sub_distrib] at hlin
  rw [honehot, ht] at hlin
  rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at hlse
  have hsoft : ∑ v, Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ) v
      * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
      = -η * Hagi.Model.ceAlignment X θ t
        + η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) t := by
    linarith
  have happly : ∀ v, Hagi.Model.ceNextLogits X θ t η v
      - Hagi.Model.ceLogits X θ v
      = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v := by
    intro v
    rw [Hagi.Model.ceNextLogits_apply X θ t η v]
    ring
  rw [hsoft] at hlse
  -- -- дисперсия смещения, масштабированного на eta (веса softDef)
  have hscale : varWeight
      (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
      (fun v => Hagi.Model.ceNextLogits X θ t η v
        - Hagi.Model.ceLogits X θ v)
      = η ^ 2 * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
          (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
    have hvar' := varWeight_scale
      (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) η
    have hfun : (fun v => η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
        = (fun v => Hagi.Model.ceNextLogits X θ t η v
            - Hagi.Model.ceLogits X θ v) := by
      funext v
      rw [happly v]
    rw [← hfun]
    exact hvar'
  rw [hscale] at hlse
  -- -- kappa (eta * R) ≤ kappa R по kappa_mono
  have hkap : kappa (η * Hagi.Model.ceStepRange X θ t)
      ≤ kappa (Hagi.Model.ceStepRange X θ t) :=
    kappa_mono (mul_pos hη' hR')
      (by nlinarith [mul_le_mul_of_nonneg_right hη1 hR])
  have hvD0 : 0 ≤ varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
    have h := varWeight_nonneg
      (fun v => Hagi.Energy.smax_nonneg (Hagi.Model.ceLogits X θ) v)
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
    rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at h
    exact h
  -- -- реассоциируем и доминируем kappa (eta * R) через kappa R
  have hswap : kappa (η * Hagi.Model.ceStepRange X θ t)
      * (η ^ 2 * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
          (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v))
      = η ^ 2 * (kappa (η * Hagi.Model.ceStepRange X θ t)
          * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)) := by
    ring
  rw [hswap] at hlse
  have hmono2 : η ^ 2 * (kappa (η * Hagi.Model.ceStepRange X θ t)
          * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v))
      ≤ η ^ 2 * (kappa (Hagi.Model.ceStepRange X θ t)
          * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hkap hvD0) (sq_nonneg η)
  unfold Hagi.ceOneHot Hagi.Core.lse
  rw [ht]
  unfold ceAdaptiveCurvTight
  rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)]
  linarith [hlse, hmono2]

/-- Адаптивный мажоризатор шага CE с ослабленным множителем
`Real.exp R` (формулировка): для каждого размера шага `η ∈ [0, 1]`
перекрёстная энтропия после шага ограничена текущей минус
`η * A` плюс `η ^ 2 *` ослабленная адаптивная кривизна
`ceAdaptiveCurv`.  Следствие точной
`ceOneHot_next_le_adaptive_tight` через мост по коэффициентам
`kappa R ≤ Real.exp R` (`kappa_le_expR`); единичное ограничение на `η`
честное (см. точный двойник). -/

theorem ceOneHot_next_le_adaptive (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η)
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - η * Hagi.Model.ceAlignment X θ t
        + η ^ 2 * ceAdaptiveCurv X θ t := by
  have h := ceOneHot_next_le_adaptive_tight X θ t hη0 hη1
  have hR : 0 ≤ Hagi.Model.ceStepRange X θ t :=
    Hagi.Model.ceStepRange_nonneg X θ t
  have hcurv : ceAdaptiveCurvTight X θ t ≤ ceAdaptiveCurv X θ t := by
    rcases eq_or_lt_of_le hR with hR0 | hR'
    · unfold ceAdaptiveCurvTight ceAdaptiveCurv kappa
      rw [← hR0]
      have hv : 0 ≤ varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
          (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) :=
        varWeight_nonneg
          (fun v => Hagi.Energy.smax_nonneg (Hagi.Model.ceLogits X θ) v) _
      simp
      exact hv
    · unfold ceAdaptiveCurvTight ceAdaptiveCurv
      exact mul_le_mul_of_nonneg_right (kappa_le_expR hR')
        (varWeight_nonneg
          (fun v => Hagi.Energy.smax_nonneg (Hagi.Model.ceLogits X θ) v) _)
  nlinarith [sq_nonneg η, hcurv]


/-- Безопасный шаг адаптивного CE: при положительной адаптивной кривизне и
размере безопасного шага в пределах единичного ограничения перекрёстная энтропия падает
не менее чем на `A ^ 2 / (4 * C)` с `C = ceAdaptiveCurv`. -/

theorem ce_adaptive_descent (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hC : 0 < ceAdaptiveCurv X θ t)
    (hA : 0 ≤ Hagi.Model.ceAlignment X θ t)
    (hstar : Hagi.Model.ceAlignment X θ t / (2 * ceAdaptiveCurv X θ t)
      ≤ 1) :
    Hagi.ceOneHot t
        (Hagi.Model.ceNextLogits X θ t
          (Hagi.Model.ceAlignment X θ t / (2 * ceAdaptiveCurv X θ t)))
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - Hagi.Model.ceAlignment X θ t ^ 2
          / (4 * ceAdaptiveCurv X θ t) :=
  adaptive_descent
    (fun η => Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η))
    (Hagi.Model.ceAlignment X θ t) (ceAdaptiveCurv X θ t)
    hA hC (fun _η h0 h1 => ceOneHot_next_le_adaptive X θ t h0 h1) hstar

/-- Точный безопасный шаг адаптивного CE: при положительной точной кривизне и
размере безопасного шага в пределах единичного ограничения перекрёстная энтропия падает
не менее чем на `A ^ 2 / (4 * C)` с `C = ceAdaptiveCurvTight`. -/

theorem ce_adaptive_descent_tight (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hC : 0 < ceAdaptiveCurvTight X θ t)
    (hA : 0 ≤ Hagi.Model.ceAlignment X θ t)
    (hstar : Hagi.Model.ceAlignment X θ t / (2 * ceAdaptiveCurvTight X θ t)
      ≤ 1) :
    Hagi.ceOneHot t
        (Hagi.Model.ceNextLogits X θ t
          (Hagi.Model.ceAlignment X θ t / (2 * ceAdaptiveCurvTight X θ t)))
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - Hagi.Model.ceAlignment X θ t ^ 2
          / (4 * ceAdaptiveCurvTight X θ t) :=
  adaptive_descent
    (fun η => Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η))
    (Hagi.Model.ceAlignment X θ t) (ceAdaptiveCurvTight X θ t)
    hA hC (fun _η h0 h1 => ceOneHot_next_le_adaptive_tight X θ t h0 h1) hstar

/-! ## Dominance over the range bound -/

omit [Nonempty V] in

/-- Доминирование кривизны: если направленная дисперсия под мягкой
целью не более `R ^ 2 / (8 * Real.exp R)`, адаптивная кривизна
не более кривизны Хёфдинга `R ^ 2 / 8` из `singleSampleStep`. -/

theorem ce_adaptive_curv_le_range (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      ≤ Hagi.Model.ceStepRange X θ t ^ 2
        / (8 * Real.exp (Hagi.Model.ceStepRange X θ t))) :
    ceAdaptiveCurv X θ t ≤ Hagi.Model.ceStepRange X θ t ^ 2 / 8 := by
  have hE : 0 < Real.exp (Hagi.Model.ceStepRange X θ t) :=
    Real.exp_pos _
  have h1 : Real.exp (Hagi.Model.ceStepRange X θ t)
      * varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
          (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      ≤ Real.exp (Hagi.Model.ceStepRange X θ t)
        * (Hagi.Model.ceStepRange X θ t ^ 2
          / (8 * Real.exp (Hagi.Model.ceStepRange X θ t))) :=
    mul_le_mul_of_nonneg_left hvar hE.le
  have h2 : Real.exp (Hagi.Model.ceStepRange X θ t)
      * (Hagi.Model.ceStepRange X θ t ^ 2
        / (8 * Real.exp (Hagi.Model.ceStepRange X θ t)))
      = Hagi.Model.ceStepRange X θ t ^ 2 / 8 := by
    field_simp
  unfold ceAdaptiveCurv
  linarith

/-- **Доминирование падения (теорема полезности)**: при пороге дисперсии
из `ce_adaptive_curv_le_range`, положительной сонаправленности и
положительной адаптивной кривизне адаптивное сертифицированное падение
`A ^ 2 / (4 * C)` доминирует сертифицированное падение по размаху
`universalDrop (singleSampleStep X t) θ = 2 * A ^ 2 / R ^ 2` экземпляра
`singleSampleStep`.  Честная оговорка: гипотеза — РЕАЛЬНОЕ
ограничение — по Поповичиу дисперсия может достигать `R ^ 2 / 4`,
выше порога `R ^ 2 / (8 * Real.exp R)`, поэтому для рассеянных
целей и больших размахов побеждает оценка по размаху (см. Ограничение модуля). -/

theorem ce_adaptive_drop_dominates (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hR : Hagi.Model.ceStepRange X θ t ≠ 0)
    (_hA : 0 < Hagi.Model.ceAlignment X θ t)
    (hC : 0 < ceAdaptiveCurv X θ t)
    (hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      ≤ Hagi.Model.ceStepRange X θ t ^ 2
        / (8 * Real.exp (Hagi.Model.ceStepRange X θ t))) :
    Hagi.Theory.CEChain.universalDrop
        (Hagi.Theory.CEChain.singleSampleStep X t) θ
      ≤ Hagi.Model.ceAlignment X θ t ^ 2
          / (4 * ceAdaptiveCurv X θ t) := by
  have hcurv := ce_adaptive_curv_le_range X θ t hvar
  have hident := Hagi.Theory.CEChain.singleSample_drop_ident X θ t hR
  have hA2 : 0 ≤ Hagi.Model.ceAlignment X θ t ^ 2 := sq_nonneg _
  rw [hident]
  rw [div_le_div_iff₀ (by positivity :
      (0:ℝ) < Hagi.Model.ceStepRange X θ t ^ 2)
    (by positivity : (0:ℝ) < 4 * ceAdaptiveCurv X θ t)]
  nlinarith [hcurv, hA2]

omit [Nonempty V] in

/-- Доминирование точной кривизны: если направленная дисперсия под
мягкой целью не более `R ^ 2 / (8 * kappa R)`, точная адаптивная
кривизна не более кривизны Хёфдинга `R ^ 2 / 8` — БОЛЕЕ СЛАБЫЙ
порог дисперсии, чем `ce_adaptive_curv_le_range` (так как
`kappa R ≤ e ^ R`, `kappa_le_expR`). -/

theorem ce_adaptive_curv_le_range_tight (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      ≤ Hagi.Model.ceStepRange X θ t ^ 2
        / (8 * kappa (Hagi.Model.ceStepRange X θ t))) :
    ceAdaptiveCurvTight X θ t ≤ Hagi.Model.ceStepRange X θ t ^ 2 / 8 := by
  have hR : 0 ≤ Hagi.Model.ceStepRange X θ t :=
    Hagi.Model.ceStepRange_nonneg X θ t
  rcases eq_or_lt_of_le hR with hR0 | hR'
  · unfold ceAdaptiveCurvTight
    unfold kappa
    rw [← hR0]
    simp
  have hE : 0 < kappa (Hagi.Model.ceStepRange X θ t) := kappa_pos hR'
  have h1 : kappa (Hagi.Model.ceStepRange X θ t)
      * varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
          (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      ≤ kappa (Hagi.Model.ceStepRange X θ t)
        * (Hagi.Model.ceStepRange X θ t ^ 2
          / (8 * kappa (Hagi.Model.ceStepRange X θ t))) :=
    mul_le_mul_of_nonneg_left hvar hE.le
  have h2 : kappa (Hagi.Model.ceStepRange X θ t)
      * (Hagi.Model.ceStepRange X θ t ^ 2
        / (8 * kappa (Hagi.Model.ceStepRange X θ t)))
      = Hagi.Model.ceStepRange X θ t ^ 2 / 8 := by
    field_simp
  unfold ceAdaptiveCurvTight
  linarith

/-- **Доминирование точного падения**: при (более слабом) пороге дисперсии из
`ce_adaptive_curv_le_range_tight` точное сертифицированное падение
`A ^ 2 / (4 * C)` доминирует сертифицированное падение по размаху
`2 * A ^ 2 / R ^ 2` из `singleSampleStep`. -/

theorem ce_adaptive_drop_dominates_tight (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hR : Hagi.Model.ceStepRange X θ t ≠ 0)
    (_hA : 0 < Hagi.Model.ceAlignment X θ t)
    (hC : 0 < ceAdaptiveCurvTight X θ t)
    (hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      ≤ Hagi.Model.ceStepRange X θ t ^ 2
        / (8 * kappa (Hagi.Model.ceStepRange X θ t))) :
    Hagi.Theory.CEChain.universalDrop
        (Hagi.Theory.CEChain.singleSampleStep X t) θ
      ≤ Hagi.Model.ceAlignment X θ t ^ 2
          / (4 * ceAdaptiveCurvTight X θ t) := by
  have hcurv := ce_adaptive_curv_le_range_tight X θ t hvar
  have hident := Hagi.Theory.CEChain.singleSample_drop_ident X θ t hR
  have hA2 : 0 ≤ Hagi.Model.ceAlignment X θ t ^ 2 := sq_nonneg _
  rw [hident]
  rw [div_le_div_iff₀ (by positivity :
      (0:ℝ) < Hagi.Model.ceStepRange X θ t ^ 2)
    (by positivity : (0:ℝ) < 4 * ceAdaptiveCurvTight X θ t)]
  nlinarith [hcurv, hA2]

/-! ## The concentrated-target limit -/

/-- **Нулевая дисперсия убивает кривизну**: если направленное смещение
логитов имеет нулевую дисперсию под мягкой целью (концентрированный
режим, предел one-hot), мажоризатор в точности линеен для каждого `η ≤ 1` —
сертифицированный спуск вообще не платит за кривизну.
descent has no curvature penalty at all. -/

theorem ceOneHot_next_le_linear_of_zero_var (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      = 0) :
    Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η)
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - η * Hagi.Model.ceAlignment X θ t := by
  have h := ceOneHot_next_le_adaptive X θ t hη0 hη1
  unfold ceAdaptiveCurv at h
  rw [hvar, mul_zero, mul_zero, add_zero] at h
  exact h

/-- **Нулевая дисперсия убивает точную кривизну** (точный двойник
`ceOneHot_next_le_linear_of_zero_var`). -/

theorem ceOneHot_next_le_linear_of_zero_var_tight (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      = 0) :
    Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η)
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - η * Hagi.Model.ceAlignment X θ t := by
  have h := ceOneHot_next_le_adaptive_tight X θ t hη0 hη1
  unfold ceAdaptiveCurvTight at h
  rw [hvar, mul_zero, mul_zero, add_zero] at h
  exact h

/-! ## Мост к коду: утверждение реализации на точном размахе

HAGI_v2 `hagi/lm.py` (`CertifiedStepLM._adaptive_step`)
возвращает утверждение `A * η - C * η ^ 2` на том `η`, которое фактически берёт,
с `C = kappa R * Var`, где `R` — МАКСИМАЛЬНЫЙ размах направленного
смещения логитов. `Hagi.Model.ceStepRange = 2 * ∑ |g|` — лишь
вычислимая оценка этого размаха, поэтому канон сначала переформулируется на
точном размахе; затем утверждение сертифицируется на каждом шаге в
области мажоризатора. -/

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- The exact range of the directional logit displacement. -/

noncomputable def ceDispRange (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
    - Finset.inf' Finset.univ Finset.univ_nonempty
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)

/-- The exact range is nonnegative. -/

theorem ceDispRange_nonneg (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) : 0 ≤ ceDispRange X θ t := by
  obtain ⟨w⟩ := ‹Nonempty V›
  have hlo := Finset.inf'_le (s := Finset.univ) (fun v =>
    Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) (Finset.mem_univ w)
  have hhi := Finset.le_sup' (s := Finset.univ) (fun v =>
    Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) (Finset.mem_univ w)
  unfold ceDispRange
  linarith

/-- Смещение, масштабированное на eta, имеет размах не более `η`, умноженного на
размах направления. -/

theorem ce_direction_range (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ} (hη : 0 ≤ η) (u v : V) :
    Hagi.Model.ceNextLogits X θ t η u - Hagi.Model.ceLogits X θ u
      - (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
      ≤ η * ceDispRange X θ t := by
  have hu : Hagi.Model.ceNextLogits X θ t η u - Hagi.Model.ceLogits X θ u
      = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) u := by
    rw [Hagi.Model.ceNextLogits_apply X θ t η u]
    ring
  have hv : Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v
      = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v := by
    rw [Hagi.Model.ceNextLogits_apply X θ t η v]
    ring
  have hsu := Finset.le_sup' (s := Finset.univ) (fun v =>
    Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) (Finset.mem_univ u)
  have hiv := Finset.inf'_le (s := Finset.univ) (fun v =>
    Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) (Finset.mem_univ v)
  unfold ceDispRange at *
  rw [hu, hv]
  nlinarith

/-- Адаптивная кривизна на точном размахе (точный канон
там). -/

noncomputable def ceAdaptiveCurvRange (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) : ℝ :=
  kappa (ceDispRange X θ t)
    * varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)

/-- **Адаптивный мажоризатор шага CE на ТОЧНОМ размахе**: точный
канон `ceOneHot_next_le_adaptive_tight` с множителем Беннетта,
вычисленным в `ceDispRange` вместо вычислимой оценки
`Hagi.Model.ceStepRange`. То же доказательство; гипотеза о размахе
смещения поставляется `ce_direction_range`. -/

theorem ceOneHot_next_le_adaptive_range (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η)
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - η * Hagi.Model.ceAlignment X θ t
        + η ^ 2 * ceAdaptiveCurvRange X θ t := by
  rcases eq_or_lt_of_le hη0 with rfl | hη'
  · -- eta = 0: the step is the identity; the bound is an equality
    have hstep : Hagi.Model.ceNextLogits X θ t 0 = Hagi.Model.ceLogits X θ := by
      funext v
      rw [Hagi.Model.ceNextLogits_apply X θ t 0 v]
      ring
    rw [hstep]
    simp
  have hR : 0 ≤ ceDispRange X θ t :=
    ceDispRange_nonneg X θ t
  rcases eq_or_lt_of_le hR with hR0 | hR'
  · -- zero step range: the displacement is constant, variance zero
    have hvar : varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
      = 0 := by
      refine varWeight_eq_zero_of_range_le_zero _
        (Hagi.Energy.smax_sum_one _) _ ?_
      intro u v
      have hr := ce_direction_range X θ t hη0
      rw [← hR0] at hr
      have hu : Hagi.Model.ceNextLogits X θ t η u
          - Hagi.Model.ceLogits X θ u
          = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) u := by
        rw [Hagi.Model.ceNextLogits_apply X θ t η u]
        ring
      have hv : Hagi.Model.ceNextLogits X θ t η v
          - Hagi.Model.ceLogits X θ v
          = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v := by
        rw [Hagi.Model.ceNextLogits_apply X θ t η v]
        ring
      have hcomb : (Hagi.Model.ceNextLogits X θ t η u - Hagi.Model.ceLogits X θ u)
          - (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
          = η * (Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) u
              - Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
        rw [hu, hv]
        ring
      have hruv := hr u v
      nlinarith [hruv, hcomb, hη']
    have hcurv0 : ceAdaptiveCurvRange X θ t = 0 := by
      unfold ceAdaptiveCurvRange
      unfold kappa
      rw [← hR0]
      simp
    rw [hcurv0, mul_zero, add_zero]
    -- -- линейная оценка инлайн (без зависимости от слабого семейства): слабый
    -- -- двойник lse при r = η * R = 0 с схлопнутой дисперсией
    rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at hvar
    have hlse0 := lse_shift_upper_var (Hagi.Model.ceLogits X θ)
      (Hagi.Model.ceNextLogits X θ t η) (η * ceDispRange X θ t)
      (mul_nonneg hη0 hR) (ce_direction_range X θ t hη0)
    have hlin := Hagi.Model.ce_first_order_eq X θ t η
    have ht := Hagi.Model.ceNextLogits_apply X θ t η t
    classical
    have honehot : ∑ v, (if v = t then (1 : ℝ) else 0)
        * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
        = Hagi.Model.ceNextLogits X θ t η t - Hagi.Model.ceLogits X θ t := by
      simp
    simp only [Hagi.Model.ceResidual, sub_mul, Finset.sum_sub_distrib] at hlin
    rw [honehot, ht] at hlin
    rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at hlse0
    have hsoft : ∑ v, Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ) v
        * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
        = -η * Hagi.Model.ceAlignment X θ t
          + η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) t := by
      linarith
    rw [hsoft] at hlse0
    have happly : ∀ v, Hagi.Model.ceNextLogits X θ t η v
        - Hagi.Model.ceLogits X θ v
        = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v := by
      intro v
      rw [Hagi.Model.ceNextLogits_apply X θ t η v]
      ring
    have hscale : varWeight
        (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceNextLogits X θ t η v
          - Hagi.Model.ceLogits X θ v)
        = η ^ 2 * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
      have hvar2 := varWeight_scale
        (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) η
      have hfun : (fun v => η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
          = (fun v => Hagi.Model.ceNextLogits X θ t η v
              - Hagi.Model.ceLogits X θ v) := by
        funext v
        rw [happly v]
      rw [← hfun]
      exact hvar2
    rw [hscale, hvar, mul_zero, mul_zero, add_zero] at hlse0
    unfold Hagi.ceOneHot Hagi.Core.lse
    rw [ht]
    linarith
  have hlse := lse_shift_upper_var_tight (Hagi.Model.ceLogits X θ)
    (Hagi.Model.ceNextLogits X θ t η) (η * ceDispRange X θ t)
    (mul_pos hη' hR') (ce_direction_range X θ t hη0)
  have hlin := Hagi.Model.ce_first_order_eq X θ t η
  have ht := Hagi.Model.ceNextLogits_apply X θ t η t
  classical
  have honehot : ∑ v, (if v = t then (1 : ℝ) else 0)
      * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
      = Hagi.Model.ceNextLogits X θ t η t - Hagi.Model.ceLogits X θ t := by
    simp
  simp only [Hagi.Model.ceResidual, sub_mul, Finset.sum_sub_distrib] at hlin
  rw [honehot, ht] at hlin
  rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at hlse
  have hsoft : ∑ v, Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ) v
      * (Hagi.Model.ceNextLogits X θ t η v - Hagi.Model.ceLogits X θ v)
      = -η * Hagi.Model.ceAlignment X θ t
        + η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) t := by
    linarith
  have happly : ∀ v, Hagi.Model.ceNextLogits X θ t η v
      - Hagi.Model.ceLogits X θ v
      = η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v := by
    intro v
    rw [Hagi.Model.ceNextLogits_apply X θ t η v]
    ring
  rw [hsoft] at hlse
  -- -- дисперсия смещения, масштабированного на eta (веса softDef)
  have hscale : varWeight
      (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
      (fun v => Hagi.Model.ceNextLogits X θ t η v
        - Hagi.Model.ceLogits X θ v)
      = η ^ 2 * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
          (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
    have hvar' := varWeight_scale
      (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) η
    have hfun : (fun v => η * Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
        = (fun v => Hagi.Model.ceNextLogits X θ t η v
            - Hagi.Model.ceLogits X θ v) := by
      funext v
      rw [happly v]
    rw [← hfun]
    exact hvar'
  rw [hscale] at hlse
  -- -- kappa (eta * R) ≤ kappa R по kappa_mono
  have hkap : kappa (η * ceDispRange X θ t)
      ≤ kappa (ceDispRange X θ t) :=
    kappa_mono (mul_pos hη' hR')
      (by nlinarith [mul_le_mul_of_nonneg_right hη1 hR])
  have hvD0 : 0 ≤ varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v) := by
    have h := varWeight_nonneg
      (fun v => Hagi.Energy.smax_nonneg (Hagi.Model.ceLogits X θ) v)
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)
    rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)] at h
    exact h
  -- -- реассоциируем и доминируем kappa (eta * R) через kappa R
  have hswap : kappa (η * ceDispRange X θ t)
      * (η ^ 2 * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
          (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v))
      = η ^ 2 * (kappa (η * ceDispRange X θ t)
          * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)) := by
    ring
  rw [hswap] at hlse
  have hmono2 : η ^ 2 * (kappa (η * ceDispRange X θ t)
          * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v))
      ≤ η ^ 2 * (kappa (ceDispRange X θ t)
          * varWeight (Hagi.Prelude.softDef (Hagi.Model.ceLogits X θ))
            (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hkap hvD0) (sq_nonneg η)
  unfold Hagi.ceOneHot Hagi.Core.lse
  rw [ht]
  unfold ceAdaptiveCurvRange
  rw [Hagi.Energy.smax_eq_softDef (Hagi.Model.ceLogits X θ)]
  linarith [hlse, hmono2]

/-- Множитель Беннетта реализации: предел `1 / 2`
ниже `10 ^ (-5 : ℤ)` (замкнутая форма теряет всю точность там),
иначе значение на ограниченном размахе `min R 50`. -/

noncomputable def kappaClamp (R : ℝ) : ℝ :=
  if R ≤ 10 ^ (-5 : ℤ) then 1 / 2 else kappa (min R 50)

/-- The adaptive curvature AS COMPUTED by the implementation. -/

noncomputable def ceAdaptiveCurvCode (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) : ℝ :=
  kappaClamp (ceDispRange X θ t)
    * varWeight (Hagi.Energy.smax (Hagi.Model.ceLogits X θ))
        (fun v => Hagi.Model.ceLogits X (Hagi.Model.ceDirection X θ t) v)

/-- На размахе строго выше порога клампирования и вплоть до ограничения
клампированный множитель ЯВЛЯЕТСЯ точным. Вне этого окна он
только ограничивает: ниже порога `1 / 2 ≤ kappa R`
(`kappa_ge_half`), за пределами ограничения `kappa 50 ≤ kappa R`
(`kappa_mono`); там вычисленная кривизна занижает канон,
поэтому утверждение этим мостом НЕ сертифицировано. -/

theorem kappaClamp_eq_kappa {R : ℝ} (hlo : 10 ^ (-5 : ℤ) < R) (hcap : R ≤ 50) :
    kappaClamp R = kappa R := by
  unfold kappaClamp
  by_cases h : R ≤ 10 ^ (-5 : ℤ)
  · exact absurd h (not_le.mpr hlo)
  · rw [if_neg h, min_eq_left hcap]

/-- **Мост к реализации, адаптивная ветвь (мажоризатор на
фактически сделанном шаге)**: для `η ∈ [0, 1]` перекрёстная энтропия после
шага не более текущей минус `η * A - η ^ 2 * C` с
ВЫЧИСЛЕННОЙ кривизной `C = ceAdaptiveCurvCode`, ПРИ УСЛОВИИ, что
точный размах лежит строго между порогом клампирования и ограничением
(окно, где вычисленный множитель точен). Никакая
гипотеза не связывает `η` с `A / (2 * C)`: утверждение — сам мажоризатор,
поэтому оно сертифицировано на любом масштабированном шаге. -/

theorem ce_adaptive_code_drop (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ}
    (hlo : 10 ^ (-5 : ℤ) < ceDispRange X θ t)
    (hcap : ceDispRange X θ t ≤ 50)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η)
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - (η * Hagi.Model.ceAlignment X θ t
          - η ^ 2 * ceAdaptiveCurvCode X θ t) := by
  have h := ceOneHot_next_le_adaptive_range X θ t hη0 hη1
  have hκ : kappaClamp (ceDispRange X θ t) = kappa (ceDispRange X θ t) :=
    kappaClamp_eq_kappa hlo hcap
  have hC : ceAdaptiveCurvCode X θ t = ceAdaptiveCurvRange X θ t := by
    unfold ceAdaptiveCurvCode ceAdaptiveCurvRange
    rw [hκ]
  rw [hC]
  linarith

/-- **Мост к реализации, ветвь размаха**: для каждого
`η ≥ 0` утверждение `η * A - η ^ 2 * (R ^ 2 / 8)` с кривизной
по размаху `Hagi.Theory.CEChain.singleSampleStep` сертифицировано
(без единичного ограничения: мажоризатор по размаху верен на `[0, ∞)`). Переформулирует
`Hagi.Model.ceOneHot_next_le` в форме утверждения. -/

theorem ce_range_code_drop (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {η : ℝ} (hη0 : 0 ≤ η) :
    Hagi.ceOneHot t (Hagi.Model.ceNextLogits X θ t η)
      ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
        - (η * Hagi.Model.ceAlignment X θ t
          - η ^ 2 * (Hagi.Model.ceStepRange X θ t ^ 2 / 8)) := by
  have h := Hagi.Model.ceOneHot_next_le X θ t hη0
  have hsq : (η * Hagi.Model.ceStepRange X θ t) ^ 2 / 8
      = η ^ 2 * (Hagi.Model.ceStepRange X θ t ^ 2 / 8) := by ring
  rw [hsq] at h
  linarith

/-- **Масштабированное утверждение (чистая алгебра)**: на шаге
`s * (A / (2 * C))` при `C > 0` утверждение `A * η - C * η ^ 2`
равно `(2 * s - s ^ 2)`, умноженному на оптимальное падение `A ^ 2 / (4 * C)`. -/

theorem adaptive_claim_scaled (A C s : ℝ) (hC : 0 < C) :
    A * (s * (A / (2 * C))) - C * (s * (A / (2 * C))) ^ 2
      = (2 * s - s ^ 2) * (A ^ 2 / (4 * C)) := by
  field_simp
  ring

/-- **Масштабированное утверждение честно и не является оптимальным падением**: для
`s ∈ [0, 1]` и `C > 0` утверждение на `s * (A / (2 * C))` лежит
между `s ^ 2` и одним, умноженными на `A ^ 2 / (4 * C)`. Верхняя сторона —
дефект: утверждение полного `A ^ 2 / (4 * C)` для шага, масштабированного
на `s < 1`, завышает (при `s = 0` утверждение должно быть `0`). -/

theorem adaptive_claim_scaled_bounds (A C s : ℝ) (hC : 0 < C)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 2 * (A ^ 2 / (4 * C))
      ≤ A * (s * (A / (2 * C))) - C * (s * (A / (2 * C))) ^ 2
      ∧ A * (s * (A / (2 * C))) - C * (s * (A / (2 * C))) ^ 2
        ≤ A ^ 2 / (4 * C) := by
  rw [adaptive_claim_scaled A C s hC]
  have hk : 0 ≤ A ^ 2 / (4 * C) := by positivity
  have hlo : s ^ 2 ≤ 2 * s - s ^ 2 := by nlinarith [sq_nonneg s]
  have hhi : 2 * s - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s - 1)]
  exact ⟨mul_le_mul_of_nonneg_right hlo hk,
    by simpa using mul_le_mul_of_nonneg_right hhi hk⟩

end Hagi.Theory.AdaptiveMajorizer
