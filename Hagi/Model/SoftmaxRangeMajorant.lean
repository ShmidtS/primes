/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Hagi.Model.LogitBennettBatch

/-!
# Softmax: мажоранта CE через диапазон сдвига логитов

Доказательство того, что квадратичная ветвь мажоранты кода
(`η·a + η²R²/8`, 'optimal_lm.py' 'certified_step') мажорирует
многокомпонентную кросс-энтропию. Здесь алгебраическая и общая аналитическая
части; связка с самой CE — следующий шаг.

* `finite_var_le_range` — Поповицу для конечного распределения: если `w`
  принимает значения в `[lo, hi]` с вероятностями `p` (`∑ p = 1`), то
  `E[w²] − E[w]² ≤ (hi − lo)²/4`.
* `second_deriv_majorant` — мост Тейлора: если `f'' ≤ c` всюду, то
  `f 1 − f 0 − f' 0 ≤ c/2` (через монотонность `f' 0 + cη − f' η`).
* `smSum`, `smLog_deriv`, `smLog_deriv''` — производные `log ∑ e^{z + ηδ}`:
  первая равна среднему `δ` по softmax, вторая — дисперсии `δ` по softmax
  (`smLog_second_eq_var`, `smSum_softmax`).
* `softmaxCE_range_majorant` — итог: для сдвига логитов `δ` с
  `lo ≤ δ v ≤ hi` изменение многокомпонентной CE не превосходит
  `∑ p v·δ v − δ y + (hi − lo)²/8`. Это квадратичная ветвь мажоранты кода
  (`η·a + η²R²/8`, 'optimal_lm.py' 'certified_step') — доказанная мажоранта.
* `batch_mix_descent` — сертифицированный спуск для батчевой `min`-мажоранты:
  если `G 0 = 0`, `G` непрерывна и коэрцитивна на `[0, ∞)`,
  `G η ≤ −Aη + Cη²`, `ΔL η ≤ G η`, то аргмин `G` существует, положителен и
  `ΔL x₀ ≤ −A²/(4C) < 0` — независимо от невыпуклости `G`.
* `convexOn_bennettB_scaled`, `convexOn_quad`, `convexOn_min_piece`,
  `bennettMix_convexOn_pieces` — кусочная выпуклость: ветвь Беннетта и
  квадратичная ветвь выпуклы, поэтому `min`-мажоранта выпукла на `[0, η₃]` и
  на `[η₃, ∞)` по отдельности. Внутри каждого куска бисекция по производной
  корректна; глобальный аргмин — минимум по кускам.
* `softmaxCE_perturb_le` — если каждая компонента сдвига `r` не больше `ε` по
  модулю, CE растёт не более чем на `2ε + ε²/2`. Применение к нелинейному
  остатку мажоранты кода: член `2ρ‖D‖²η²` покрывает только `2ε`,
  добавка `ε²/2 = O(η⁴)` в коде отсутствует.
* `remainder_bound_of_deriv2` — если `|g''| ≤ K` всюду, то
  `|g η − g 0 − η g' 0| ≤ Kη²/2`: измеримое условие на якобиан вдоль луча,
  из которого выводится остаток (вместо эмпирической монотонности `ρ`).
* `step_choice_by_value` — если мажоранта не возрастает на `[0, η_b]` и
  `η_cert ∈ [0, η_b]` с `g η_cert ≤ −A²/(4C)`, то `g η_b ≤ −A²/(4C)`: обрезка
  шага до `η_cert` для гарантии убывания не нужна, она лишь укорачивает шаг.
* `rho_endpoint_max_valid` — если ρ монотонна на отрезке (в любую сторону), то
  `max (ρ a) (ρ b)` допустимая константа остатка на всём отрезке.
* `rho_endpoint_scheme_needs_monotone` — контрпример: без монотонности двух
  концевых измерений ρ недостаточно.
* `second_deriv_majorant_on`, `remainder_bound_of_deriv2_on` — достаточно границы
  второй производной только на `[0, η]`: `|g η − g 0 − η g' 0| ≤ K η²/2`.
* `remainder_point_insufficient_right` — остаток в точке не валиден правее неё.
* `rho_finite_points_insufficient` — любой конечный набор точек не отличает
  неотрицательную ρ от нуля: добавление точек измерения гарантии не даёт.
* `range_majorant_cross_term`, `majorant_rho_term_insufficient` — при сдвиге
  `η·JD + rem`, `|rem| ≤ ρη²D`, член `2ρD²η²` не покрывает перекрёстный член
  диапазонной мажоранты, как только `ηR ≥ 4`.
-/

namespace Hagi.Model

open Finset Set

variable {V : Type*} [Fintype V]

/-- **Поповицу для конечного распределения.** Если случайная величина `w`
принимает значения в `[lo, hi]` относительно вероятностей `p` (сумма 1), то
её дисперсия `E[w²] − E[w]²` не превосходит `(hi − lo)²/4`. -/
theorem finite_var_le_range {V : Type*} [Fintype V] (p w : V → ℝ) (lo hi : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hpsum : ∑ v, p v = 1)
    (hw : ∀ v, lo ≤ w v ∧ w v ≤ hi) :
    (∑ v, p v * w v ^ 2) - (∑ v, p v * w v) ^ 2 ≤ (hi - lo) ^ 2 / 4 := by
  -- ключ: (w − lo)(hi − w) ≥ 0 для каждого v ⇒ в среднем
  have hprod : ∀ v, 0 ≤ p v * ((w v - lo) * (hi - w v)) := by
    intro v
    exact mul_nonneg (hp v) (mul_nonneg (sub_nonneg.mpr (hw v).1) (sub_nonneg.mpr (hw v).2))
  have hsum : 0 ≤ ∑ v, p v * ((w v - lo) * (hi - w v)) := Finset.sum_nonneg (fun v _ => hprod v)
  -- раскрытие: p·((w−lo)(hi−w)) = p·(w·hi − w² − lo·hi + lo·w)
  have hexpand : ∀ v, p v * ((w v - lo) * (hi - w v))
      = p v * (w v * hi) - p v * w v ^ 2 - p v * (lo * hi) + p v * (lo * w v) := by
    intro v; ring
  simp only [hexpand] at hsum
  -- суммы линейны
  have e1 : ∑ v, (p v * (w v * hi)) = (∑ v, p v * w v) * hi := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
  have e3 : ∑ v, (p v * (lo * hi)) = lo * hi := by
    rw [← Finset.sum_mul, hpsum, one_mul]
  have e4 : ∑ v, (p v * (lo * w v)) = (∑ v, p v * w v) * lo := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
  -- перегруппировка суммы из hsum
  have hsum2 : (∑ v, p v * (w v * hi)) - (∑ v, p v * w v ^ 2) - (∑ v, p v * (lo * hi))
      + (∑ v, p v * (lo * w v)) ≥ 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    exact hsum
  rw [e1, e3, e4] at hsum2
  set m : ℝ := ∑ v, p v * w v with hm
  -- Var = E[w²] − m² ≤ (lo+hi)·m − lo·hi − m² = (m − lo)(hi − m) ≤ (hi−lo)²/4
  have hvar : (∑ v, p v * w v ^ 2) ≤ hi * m + lo * m - lo * hi := by linarith
  have hquad : (∑ v, p v * w v ^ 2) - m ^ 2 ≤ (m - lo) * (hi - m) := by linarith
  have hamgm : (m - lo) * (hi - m) ≤ ((m - lo) + (hi - m)) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((m - lo) - (hi - m))]
  have hspan : ((m - lo) + (hi - m)) = hi - lo := by ring
  rw [hspan] at hamgm
  linarith

/-- **Мост Тейлора с ограниченной второй производной.** Если `f`, `f'`
непрерывны, `f` дифференцируема с производной `f'`, `f'` — с производной `f''`,
и `f'' ≤ c` всюду, то `f 1 − f 0 − f' 0 ≤ c / 2`. Доказательство:
`k η = f' 0 + cη − f' η` имеет `k' = c − f'' ≥ 0`, `k 0 = 0`, так что `k ≥ 0`
на `[0,1]`; тогда `h η = f η − f 0 − η f' 0 − cη²/2` имеет `h' = −k ≤ 0`,
`h 0 = 0`, откуда `h 1 ≤ 0`. -/
theorem second_deriv_majorant (f f' f'' : ℝ → ℝ) (c : ℝ)
    (hf : Continuous f) (hf' : Continuous f')
    (hfd : ∀ x, HasDerivAt f (f' x) x)
    (hf'd : ∀ x, HasDerivAt f' (f'' x) x) (hbdd : ∀ x, f'' x ≤ c) :
    f 1 - f 0 - f' 0 ≤ c / 2 := by
  have hk' : ∀ x, HasDerivAt (fun η => f' 0 + c * η - f' η) (c - f'' x) x := by
    intro x
    exact (((hasDerivAt_const x (f' 0)).add (hasDerivAt_const_mul c)).sub (hf'd x))
      |>.congr_deriv (by ring)
  have kcont : Continuous (fun η => f' 0 + c * η - f' η) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sub hf'
  have kmono : MonotoneOn (fun η => f' 0 + c * η - f' η) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) kcont.continuousOn
    · intro x _
      exact (hk' x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hk' x).deriv]
      have hx' : x ∈ Set.Icc 0 1 := by
        rw [interior_Icc] at hx
        exact ⟨(Set.mem_Ioo.1 hx).1.le, (Set.mem_Ioo.1 hx).2.le⟩
      linarith [hbdd x]
  have hk0 : (fun η => f' 0 + c * η - f' η) 0 = 0 := by simp
  have hknonneg : ∀ η ∈ Set.Icc 0 1, 0 ≤ f' 0 + c * η - f' η := by
    intro η hη
    have h := kmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) hη hη.1
    rw [hk0] at h
    exact h
  have hh' : ∀ x, HasDerivAt (fun η => f η - f 0 - η * f' 0 - c * η ^ 2 / 2)
      (f' x - f' 0 - c * x) x := by
    intro x
    have h1 : HasDerivAt (fun η => f η - f 0 - η * f' 0) (f' x - f' 0) x := by
      have ha : HasDerivAt (fun η => f η - f 0) (f' x) x :=
        ((hfd x).sub (hasDerivAt_const x (f 0))).congr_deriv (by ring)
      have hb : HasDerivAt (fun η => η * f' 0) (f' 0) x :=
        ((hasDerivAt_id x).mul_const (f' 0)).congr_deriv (by ring)
      exact (ha.sub hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun η => c * η ^ 2 / 2) (c * x) x := by
      have h3 : HasDerivAt (fun η => c * η ^ 2) (c * (2 * x)) x :=
        ((hasDerivAt_const x c).mul (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      exact (h3.div_const 2).congr_deriv (by ring)
    exact (h1.sub h2)
  have hcont : Continuous (fun η => f η - f 0 - η * f' 0 - c * η ^ 2 / 2) :=
    ((hf.sub continuous_const).sub (continuous_id.mul continuous_const)).sub
      ((continuous_const.mul (continuous_pow 2)).div_const 2)
  have hanti : ∀ η ∈ Set.Icc 0 1, f η - f 0 - η * f' 0 - c * η ^ 2 / 2 ≤ 0 := by
    have hmono : MonotoneOn (fun η => -(f η - f 0 - η * f' 0 - c * η ^ 2 / 2)) (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact hcont.neg.continuousOn
      · intro x _
        exact (((hh' x).neg).differentiableAt).differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc 0 1 := by
          rw [interior_Icc] at hx
          exact ⟨(Set.mem_Ioo.1 hx).1.le, (Set.mem_Ioo.1 hx).2.le⟩
        have hdn : HasDerivAt (fun η => -(f η - f 0 - η * f' 0 - c * η ^ 2 / 2))
            (-(f' x - f' 0 - c * x)) x := (hh' x).neg
        rw [hdn.deriv]
        have := hknonneg x hx'
        linarith
    intro η hη
    have h := hmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) hη hη.1
    have h0 : -(f 0 - f 0 - 0 * f' 0 - c * 0 ^ 2 / 2) = 0 := by ring
    have h' := h
    simp only [neg_sub] at h'
    linarith
  have h1 : f 1 - f 0 - 1 * f' 0 -
      c * 1 ^ 2 / 2 ≤ 0 := hanti 1 (Set.mem_Icc.2 ⟨by norm_num, le_rfl⟩)
  linarith

/-- `S η = ∑ v, exp (z v + η·δ v)` — знаменатель softmax вдоль направления `δ`. -/
noncomputable def smSum (z δ : V → ℝ) : ℝ → ℝ :=
  fun η => ∑ v, Real.exp (z v + η * δ v)

theorem hasDerivAt_exp_linear (a d η : ℝ) :
    HasDerivAt (fun y => Real.exp (a + y * d)) (d * Real.exp (a + η * d)) η := by
  have h1 : HasDerivAt (fun y => a + y * d) d η := by
    exact ((hasDerivAt_const η a).add ((hasDerivAt_id η).mul_const d)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y => Real.exp (a + y * d)) (Real.exp (a + η * d) * d) η :=
    h1.exp
  exact h2.congr_deriv (by ring)

theorem smSum_pos [Nonempty V] (z δ : V → ℝ) (η : ℝ) : 0 < smSum z δ η :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem smSum_deriv (z δ : V → ℝ) (η : ℝ) :
    HasDerivAt (smSum z δ) (∑ v, δ v * Real.exp (z v + η * δ v)) η :=
  HasDerivAt.fun_sum (fun v _ => hasDerivAt_exp_linear (z v) (δ v) η)

theorem smSum_deriv' (z δ : V → ℝ) (η : ℝ) :
    HasDerivAt (fun η => ∑ v, δ v * Real.exp (z v + η * δ v))
      (∑ v, δ v * (δ v * Real.exp (z v + η * δ v))) η :=
  HasDerivAt.fun_sum (fun v _ =>
    ((hasDerivAt_const η (δ v)).mul (hasDerivAt_exp_linear (z v) (δ v) η)).congr_deriv (by ring))

theorem continuous_smSum (z δ : V → ℝ) : Continuous (smSum z δ) :=
  Differentiable.continuous (fun η => (smSum_deriv z δ η).differentiableAt)

theorem continuous_smSum_deriv (z δ : V → ℝ) :
    Continuous (fun η => ∑ v, δ v * Real.exp (z v + η * δ v)) :=
  Differentiable.continuous (fun η => (smSum_deriv' z δ η).differentiableAt)

/-- `L η = log S η`; `L' η = (∑ δ v · e^{z v + ηδ v}) / S η` — среднее `δ` по softmax. -/
theorem smLog_deriv [Nonempty V] (z δ : V → ℝ) (η : ℝ) :
    HasDerivAt (fun η => Real.log (smSum z δ η))
      ((∑ v, δ v * Real.exp (z v + η * δ v)) / smSum z δ η) η :=
  (smSum_deriv z δ η).log (smSum_pos z δ η).ne'

/-- `L'' η = (S''·S − S'·S')/S²` — дисперсия `δ` по softmax в точке `η`. -/
theorem smLog_deriv'' [Nonempty V] (z δ : V → ℝ) (η : ℝ) :
    HasDerivAt (fun η => (∑ v, δ v * Real.exp (z v + η * δ v)) / smSum z δ η)
      (((∑ v, δ v * (δ v * Real.exp (z v + η * δ v))) * smSum z δ η
        - (∑ v, δ v * Real.exp (z v + η * δ v)) * (∑ v, δ v * Real.exp (z v + η * δ v)))
        / smSum z δ η ^ 2) η :=
  (smSum_deriv' z δ η).div (smSum_deriv z δ η) (smSum_pos z δ η).ne'

/-- **Дисперсия `δ` по softmax равна второй производной `log S`.** -/
theorem smLog_second_eq_var [Nonempty V] (z δ : V → ℝ) (η : ℝ) :
    (∑ v, (Real.exp (z v + η * δ v) / smSum z δ η) * δ v ^ 2)
        - (∑ v, (Real.exp (z v + η * δ v) / smSum z δ η) * δ v) ^ 2
      = (((∑ v, δ v * (δ v * Real.exp (z v + η * δ v))) * smSum z δ η
        - (∑ v, δ v * Real.exp (z v + η * δ v)) * (∑ v, δ v * Real.exp (z v + η * δ v)))
        / smSum z δ η ^ 2) := by
  have hS : smSum z δ η ≠ 0 := (smSum_pos z δ η).ne'
  have e2 : (∑ v, (Real.exp (z v + η * δ v) / smSum z δ η) * δ v ^ 2)
      = (∑ v, δ v * (δ v * Real.exp (z v + η * δ v))) / smSum z δ η := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by field_simp
  have e1 : (∑ v, (Real.exp (z v + η * δ v) / smSum z δ η) * δ v)
      = (∑ v, δ v * Real.exp (z v + η * δ v)) / smSum z δ η := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by field_simp
  rw [e2, e1]
  have hS2 : smSum z δ η ^ 2 ≠ 0 := (pow_pos (smSum_pos z δ η) 2).ne'
  rw [eq_div_iff hS2]
  have hc1 : (∑ v, δ v * (δ v * Real.exp (z v + η * δ v))) / smSum z δ η * smSum z δ η ^ 2
      = (∑ v, δ v * (δ v * Real.exp (z v + η * δ v))) * smSum z δ η := by
    field_simp
    exact Finset.sum_congr rfl fun v _ => by ring
  have hc2 : ((∑ v, δ v * Real.exp (z v + η * δ v)) / smSum z δ η) ^ 2 * smSum z δ η ^ 2
      = (∑ v, δ v * Real.exp (z v + η * δ v)) * (∑ v, δ v * Real.exp (z v + η * δ v)) := by
    field_simp
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [sub_mul, hc1, hc2]

theorem smSum_softmax [Nonempty V] (z δ : V → ℝ) (η : ℝ) :
    ∑ v, Real.exp (z v + η * δ v) / smSum z δ η = 1 := by
  rw [← Finset.sum_div]
  exact div_self (smSum_pos z δ η).ne'

/-- **Квадратичная ветвь кода — доказанная мажоранта многокомпонентной CE.**
Для сдвига логитов `δ` с `lo ≤ δ v ≤ hi`:
`log ∑ e^{z+δ} − (z y + δ y) − (log ∑ e^{z} − z y) ≤ (∑ p v δ v − δ y) + (hi−lo)²/8`,
где `p = softmax z`. Вторая производная по направлению равна дисперсии `δ`
по softmax (≤ (hi−lo)²/4 по Поповицу), мост Тейлора даёт множитель 1/2. -/
theorem softmaxCE_range_majorant [Nonempty V] (z δ : V → ℝ) (y : V) (lo hi : ℝ)
    (hlo : ∀ v, lo ≤ δ v) (hhi : ∀ v, δ v ≤ hi) :
    Real.log (∑ v, Real.exp (z v + δ v)) - (z y + δ y)
        - (Real.log (∑ v, Real.exp (z v)) - z y)
      ≤ (∑ v, δ v * Real.exp (z v)) / (∑ v, Real.exp (z v)) - δ y + (hi - lo) ^ 2 / 8 := by
  set f : ℝ → ℝ := fun η => Real.log (smSum z δ η) - z y - η * δ y with hfdef
  set f' : ℝ → ℝ := fun η => (∑ v, δ v * Real.exp (z v + η * δ v)) / smSum z δ η - δ y with hf'def
  set f'' : ℝ → ℝ := fun η =>
    (((∑ v, δ v * (δ v * Real.exp (z v + η * δ v))) * smSum z δ η
      - (∑ v, δ v * Real.exp (z v + η * δ v)) *
        (∑ v, δ v * Real.exp (z v + η * δ v))) / smSum z δ η ^ 2) with hf''def
  have hfd : ∀ η, HasDerivAt f (f' η) η := by
    intro η
    have h1 : HasDerivAt (fun η => Real.log (smSum z δ η) - z y - η * δ y)
        ((∑ v, δ v * Real.exp (z v + η * δ v)) / smSum z δ η - δ y) η := by
      have ha := (smLog_deriv z δ η).sub (hasDerivAt_const η (z y))
      have hb : HasDerivAt (fun η => η * δ y) (δ y) η :=
        ((hasDerivAt_id η).mul_const (δ y)).congr_deriv (by ring)
      exact ((ha.sub hb).congr_deriv (by ring))
    exact h1
  have hf'd : ∀ η, HasDerivAt f' (f'' η) η := by
    intro η
    simp only [hf'def, hf''def]
    exact (smLog_deriv'' z δ η).sub_const (δ y)
  have hcont : Continuous f := Differentiable.continuous (fun η => (hfd η).differentiableAt)
  have hcont' : Continuous f' := Differentiable.continuous (fun η => (hf'd η).differentiableAt)
  -- вторая производная = дисперсия δ по softmax ≤ (hi − lo)²/4
  have hbdd : ∀ η, f'' η ≤ (hi - lo) ^ 2 / 4 := by
    intro η
    have hvar := smLog_second_eq_var z δ η
    simp only [hf''def]
    rw [← hvar]
    apply finite_var_le_range (fun v => Real.exp (z v + η * δ v) / smSum z δ η) δ lo hi
    · intro v
      exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (smSum_pos z δ η))
    · exact smSum_softmax z δ η
    · intro v; exact ⟨hlo v, hhi v⟩
  have hmain := second_deriv_majorant f f' f'' ((hi - lo) ^ 2 / 4) hcont hcont' hfd hf'd hbdd
  -- значения в 0 и 1
  have hS0 : smSum z δ 0 = ∑ v, Real.exp (z v) := by
    unfold smSum; simp
  have hS1 : smSum z δ 1 = ∑ v, Real.exp (z v + δ v) := by
    unfold smSum; simp
  have hS'0 : (∑ v, δ v * Real.exp (z v + 0 * δ v)) = ∑ v, δ v * Real.exp (z v) := by
    simp
  have hSpos : smSum z δ 0 ≠ 0 := by rw [hS0]; exact (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty).ne'
  have hval : f 1 - f 0 - f' 0
      = (Real.log (∑ v, Real.exp (z v + δ v)) - (z y + δ y)
          - (Real.log (∑ v, Real.exp (z v)) - z y)
          - ((∑ v, δ v * Real.exp (z v)) / (∑ v, Real.exp (z v)) - δ y)) := by
    rw [hfdef, hf'def]
    simp only
    rw [hS1, hS0, hS'0]
    ring
  rw [hval] at hmain
  have hhalf : (hi - lo) ^ 2 / 4 / 2 = (hi - lo) ^ 2 / 8 := by ring
  rw [hhalf] at hmain
  linarith

/-- **Сертифицированный спуск для батчевой `min`-мажоранты.** Пусть `ΔL η` —
изменение потери при шаге `η ≥ 0` вдоль направления, `G` — мажоранта кода
(сумма по образцам `min`-ветвей плюс `κη²`), и выполнено:
`G 0 = 0`, `G` непрерывна и коэрцитивна на `[0, ∞)`,
`G η ≤ −Aη + Cη²` (квадратичная верхняя оценка; `A, C > 0`),
`ΔL η ≤ G η`. Тогда аргмин `G` существует, положителен, и
`ΔL x₀ ≤ G x₀ ≤ −A²/(4C) < 0` — гарантированное убывание 'certified_step'
(строка 'gain_cert = A_pos²/(4C)'), независимо от невыпуклости `G`. -/
theorem batch_mix_descent (ΔL G : ℝ → ℝ) (A C : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hG0 : G 0 = 0) (hGcont : ContinuousOn G (Set.Ici 0))
    (hGcoerce : ∀ K : ℝ, ∃ B, K ≤ B ∧ ∀ η, B ≤ η → K ≤ G η)
    (hGquad : ∀ η, 0 ≤ η → G η ≤ -A * η + C * η ^ 2)
    (hmaj : ∀ η, 0 ≤ η → ΔL η ≤ G η) :
    ∃ x₀, 0 < x₀ ∧ (∀ η, 0 ≤ η → G x₀ ≤ G η) ∧ ΔL x₀ ≤ -(A ^ 2 / (4 * C)) := by
  -- точка с отрицательным значением: a = A/(2C)
  have ha : 0 < A / (2 * C) := by positivity
  have haval : (-A) * (A / (2 * C)) + C * (A / (2 * C)) ^ 2 = -(A ^ 2 / (4 * C)) := by
    field_simp
    ring
  have hGa : G (A / (2 * C)) ≤ -(A ^ 2 / (4 * C)) := by
    calc G (A / (2 * C)) ≤ (-A) * (A / (2 * C)) + C * (A / (2 * C)) ^ 2 :=
        hGquad (A / (2 * C)) ha.le
      _ = -(A ^ 2 / (4 * C)) := haval
  have hneg : -(A ^ 2 / (4 * C)) < 0 :=
    neg_neg_iff_pos.2 (div_pos (sq_pos_of_pos hA) (by positivity))
  -- аргмин на компакте [0, B'], B' = max B (A/(2C))
  obtain ⟨B, hB, hBge⟩ := hGcoerce 1
  set B' : ℝ := max B (A / (2 * C)) with hB'def
  have hB'pos : 0 < B' := lt_of_lt_of_le (by norm_num) (le_trans hB (le_max_left _ _))
  obtain ⟨x₀, hx₀mem, hx₀min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hB'pos.le) (hGcont.mono fun _ hx => hx.1)
  have hx₀ : 0 ≤ x₀ := (Set.mem_Icc.1 hx₀mem).1
  have hminIcc : ∀ η ∈ Set.Icc 0 B', G x₀ ≤ G η := fun η hη => hx₀min hη
  have hle0 : G x₀ ≤ G (A / (2 * C)) :=
    hminIcc _ (Set.mem_Icc.2 ⟨ha.le, le_max_right _ _⟩)
  have hx₀pos : 0 < x₀ := by
    by_contra hcon
    have hx0 : x₀ = 0 := le_antisymm (le_of_not_gt hcon) hx₀
    rw [hx0, hG0] at hle0
    linarith
  refine ⟨x₀, hx₀pos, ?_, le_trans (hmaj x₀ hx₀) (le_trans hle0 hGa)⟩
  intro η hη
  rcases le_or_gt η B' with hle | hgt
  · exact hminIcc η (Set.mem_Icc.2 ⟨hη, hle⟩)
  · have hηB : B < η := lt_of_le_of_lt (le_max_left _ _) hgt
    have h1 : 1 ≤ G η := hBge η hηB.le
    have h2 : G x₀ < 1 := lt_of_le_of_lt (le_trans hle0 hGa) (lt_trans hneg (by norm_num))
    exact le_of_lt (lt_of_lt_of_le h2 h1)

/-- **Ветвь Беннетта выпукла на `[0, ∞)`** (при `c ≥ 0`): вторая производная
`c·M²·e^{ηM} ≥ 0`. -/
theorem convexOn_bennettB_scaled (g c M : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Ici 0) (fun η => bennettB g c (η * M)) := by
  have hlin : ∀ η, HasDerivAt (fun y => y * M) M η := by
    intro η
    exact ((hasDerivAt_id η).mul_const M).congr_deriv (by ring)
  have hexp : ∀ η, HasDerivAt (fun y => Real.exp (y * M)) (Real.exp (η * M) * M) η := by
    intro η
    have h0 : HasDerivAt (fun y => Real.exp (0 + y * M)) (Real.exp (η * M) * M) η :=
      (hasDerivAt_exp_linear 0 M η).congr_deriv (by ring)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => by simp))
  have hfd :
      ∀ η, HasDerivAt (fun y => bennettB g c (y * M))
        ((-g + c * (Real.exp (η * M) - 1)) * M) η := by
    intro η
    exact HasDerivAt.comp η (hasDerivAt_bennettB g c (η * M)) (hlin η)
  have hfd2 : ∀ η, HasDerivAt (fun y => (-g + c * (Real.exp (y * M) - 1)) * M)
      (c * (Real.exp (η * M) * M) * M) η := by
    intro η
    have h1 : HasDerivAt (fun y => Real.exp (y * M) - 1) (Real.exp (η * M) * M) η :=
      ((hexp η).sub (hasDerivAt_const η 1)).congr_deriv (by ring)
    have h2 :
      HasDerivAt (fun y => -g + c * (Real.exp (y * M) - 1)) (c * (Real.exp (η * M) * M)) η :=
      ((hasDerivAt_const η (-g)).add (h1.const_mul c)).congr_deriv (by ring)
    exact (h2.mul_const M).congr_deriv (by ring)
  have hd1 :
      deriv (fun y => bennettB g c (y * M)) = (fun y => (-g + c * (Real.exp (y * M) - 1)) * M) :=
    funext fun y => (hfd y).deriv
  have hd2 :
      deriv (fun y => (-g + c * (Real.exp (y * M) - 1)) * M) =
        (fun y => c * (Real.exp (y * M) * M) * M) :=
    funext fun y => (hfd2 y).deriv
  apply convexOn_of_deriv2_nonneg (convex_Ici 0)
  · exact (Differentiable.continuous (fun x => (hfd x).differentiableAt)).continuousOn
  · intro x _
    exact (hfd x).differentiableAt.differentiableWithinAt
  · intro x _
    rw [hd1]
    exact (hfd2 x).differentiableAt.differentiableWithinAt
  · intro x _
    show 0 ≤ deriv (deriv (fun y => bennettB g c (y * M))) x
    rw [hd1, hd2]
    have := Real.exp_pos (x * M)
    nlinarith [mul_nonneg hc (sq_nonneg M)]

/-- **Квадратичная ветвь выпукла** (при `d ≥ 0`): вторая производная `2d ≥ 0`. -/
theorem convexOn_quad (g d : ℝ) (hd : 0 ≤ d) :
    ConvexOn ℝ (Ici 0) (fun η => d * η ^ 2 - g * η) := by
  have hfd : ∀ η, HasDerivAt (fun y => d * y ^ 2 - g * y) (d * (2 * η) - g) η := by
    intro η
    have h1 : HasDerivAt (fun y => d * y ^ 2) (d * (2 * η)) η :=
      ((hasDerivAt_const η d).mul (hasDerivAt_pow 2 η)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => g * y) g η := hasDerivAt_const_mul g
    exact (h1.sub h2).congr_deriv (by ring)
  have hfd2 : ∀ η, HasDerivAt (fun y => d * (2 * y) - g) (2 * d) η := by
    intro η
    have h1 : HasDerivAt (fun y => d * (2 * y)) (2 * d) η :=
      ((hasDerivAt_const η d).mul (hasDerivAt_const_mul 2)).congr_deriv (by ring)
    exact (h1.sub (hasDerivAt_const η g)).congr_deriv (by ring)
  have hd1 : deriv (fun y => d * y ^ 2 - g * y) = (fun y => d * (2 * y) - g) :=
    funext fun y => (hfd y).deriv
  have hd2 : deriv (fun y => d * (2 * y) - g) = (fun y => 2 * d) :=
    funext fun y => (hfd2 y).deriv
  apply convexOn_of_deriv2_nonneg (convex_Ici 0)
  · exact (Differentiable.continuous (fun x => (hfd x).differentiableAt)).continuousOn
  · intro x _
    exact (hfd x).differentiableAt.differentiableWithinAt
  · intro x _
    rw [hd1]
    exact (hfd2 x).differentiableAt.differentiableWithinAt
  · intro x _
    show 0 ≤ deriv (deriv (fun y => d * y ^ 2 - g * y)) x
    rw [hd1, hd2]
    linarith

/-- **Кусок `min`-мажоранты выпукл там, где одна ветвь доминирует.** -/
theorem convexOn_min_piece (F H : ℝ → ℝ) (a b : ℝ) (hF : ConvexOn ℝ (Icc a b) F)
    (hle : ∀ x ∈ Icc a b, F x ≤ H x) :
    ConvexOn ℝ (Icc a b) (fun η => min (F η) (H η)) :=
  hF.congr fun x hx => (min_eq_left (hle x hx)).symm

/-- **Кусочная выпуклость `min`-мажоранты (случай B).** На `[0, η₃]` мажоранта
совпадает с ветвью Беннетта (выпукла), на `[η₃, ∞)` — с квадратичной (выпукла).
Внутри каждого из этих интервалов `g` выпукла, и бисекция по `g'` корректна;
глобальный аргмин — минимум по кускам. -/
theorem bennettMix_convexOn_pieces (g c d M κ η₃ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hκ : 0 ≤ κ) (hd : 0 < d + κ) (hcurv : c * M ^ 2 < 2 * d) (hη₃ : 0 < η₃)
    (hroot : mixDiff c d M η₃ = 0) :
    ConvexOn ℝ (Icc 0 η₃) (fun η => min (bennettMixF' g c d M κ η) (bennettMixH' g d κ η))
    ∧ ConvexOn ℝ (Ici η₃) (fun η => min (bennettMixF' g c d M κ η) (bennettMixH' g d κ η)) := by
  have hκ2 : 0 ≤ d + κ := hd.le
  -- F' = bennettB + κη² выпукла на Ici 0
  have hF : ConvexOn ℝ (Ici 0) (bennettMixF' g c d M κ) := by
    have h1 : ConvexOn ℝ (Ici 0) (fun η => bennettB (g / M) c (η * M)) :=
    convexOn_bennettB_scaled _ _ _ hc.le
    have h2 : ConvexOn ℝ (Ici 0) (fun η => κ * η ^ 2) := (convexOn_pow 2).smul hκ
    exact h1.add h2
  -- H' = (d+κ)η² − gη выпукла на Ici 0
  have hH : ConvexOn ℝ (Ici 0) (bennettMixH' g d κ) := convexOn_quad g (d + κ) hκ2
  obtain ⟨hleft, hright⟩ := mixDiff_sign_split c d M η₃ hc hM hcurv hη₃ hroot
  have key := bennettMixF'_sub_H' g c d M κ hM.ne'
  constructor
  · apply convexOn_min_piece (bennettMixF' g c d M κ) (bennettMixH' g d κ) 0 η₃
    · exact (hF.subset (fun x hx => (Set.mem_Icc.1 hx).1) (convex_Icc 0 η₃))
    · intro x hx
      have h := key x
      linarith [hleft x hx.1 hx.2]
  · apply ConvexOn.congr (hH.subset (fun x hx => le_trans hη₃.le (Set.mem_Ici.1 hx))
      (convex_Ici η₃))
    intro x hx
    have h := key x
    exact (min_eq_right (by linarith [hright x hx])).symm

/-- **Линейно-квадратичная оценка сдвига логитов.** Если каждая компонента
сдвига `r` не превосходит `ε` по модулю, то многокомпонентная CE растёт не
более чем на `2ε + ε²/2` (линейный член `⟨p − e_y, r⟩ ≤ 2ε`, квадратичный
`(2ε)²/8` по `softmaxCE_range_majorant`). При `ε ≤ 2` — не более `3ε`.
Применение: нелинейный остаток `r` мажоранты кода с `ε = ρ‖D‖²η²` даёт член
`2ρ‖D‖²η² + ε²/2` — коэффициент `2` в коде (`C = R2/8 + 2ρD²`) покрывает
только главный член, добавка `ε²/2 = O(η⁴)` в коде отсутствует. -/
theorem softmaxCE_perturb_le [Nonempty V] (z : V → ℝ) (y : V) (r : V → ℝ) (ε : ℝ)
    (hr : ∀ v, |r v| ≤ ε) :
    Real.log (∑ v, Real.exp (z v + r v)) - (z y + r y)
        - (Real.log (∑ v, Real.exp (z v)) - z y)
      ≤ 2 * ε + ε ^ 2 / 2 := by
  have hlo : ∀ v, -ε ≤ r v := fun v => le_trans (neg_le_neg (hr v)) (neg_abs_le (r v))
  have hhi : ∀ v, r v ≤ ε := fun v => (le_abs_self (r v)).trans (hr v)
  have hmajor := softmaxCE_range_majorant z r y (-ε) ε hlo hhi
  have hsum : (∑ v, r v * Real.exp (z v)) / (∑ v, Real.exp (z v)) ≤ ε := by
    apply (div_le_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)).2
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => by
      nlinarith [mul_le_mul_of_nonneg_right (hhi v) (le_of_lt (Real.exp_pos (z v)))]
  have hrange : (ε - -ε) ^ 2 / 8 = ε ^ 2 / 2 := by ring
  rw [hrange] at hmajor
  have hry : -r y ≤ ε := neg_le.2 (hlo y)
  have h1 : (∑ v, r v * Real.exp (z v)) / (∑ v, Real.exp (z v)) - r y + ε ^ 2 / 2
      ≤ 2 * ε + ε ^ 2 / 2 := by
    linarith
  exact hmajor.trans h1

/-- **Остаток Тейлора при ограниченной второй производной.** Если `g` дважды
дифференцируема и `|g'' x| ≤ K` всюду, то для `η ≥ 0`
`|g η − g 0 − η g' 0| ≤ K η²/2` (масштабирование `s ↦ η s` и
`second_deriv_majorant`, применённый к `h` и к `−h`). Это достаточное условие
для члена нелинейного остатка в мажоранте кода: `‖f″‖_∞ ≤ K` вдоль луча даёт
`‖r(η)‖_∞ ≤ Kη²/2` покомпонентно. -/
theorem remainder_bound_of_deriv2 (g g' g'' : ℝ → ℝ) (K η : ℝ)
    (hgd : ∀ x, HasDerivAt g (g' x) x) (hgd2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hK : ∀ x, |g'' x| ≤ K) :
    |g η - g 0 - η * g' 0| ≤ K * η ^ 2 / 2 := by
  have hlin : ∀ s, HasDerivAt (fun s => η * s) η s := fun s => hasDerivAt_const_mul η
  have hhd : ∀ s, HasDerivAt (fun s => g (η * s) - g 0 - η * s * g' 0)
      (η * g' (η * s) - η * g' 0) s := by
    intro s
    have h1 : HasDerivAt (fun s => g (η * s)) (g' (η * s) * η) s :=
      HasDerivAt.comp s (hgd (η * s)) (hlin s)
    have h2 : HasDerivAt (fun s => η * s * g' 0) (η * g' 0) s :=
      ((hasDerivAt_const_mul η).mul_const (g' 0)).congr_deriv (by ring)
    exact ((h1.sub (hasDerivAt_const s (g 0))).sub h2).congr_deriv (by ring)
  have hhd2 : ∀ s, HasDerivAt (fun s => η * g' (η * s) - η * g' 0)
      (η * (g'' (η * s) * η)) s := by
    intro s
    have h1 : HasDerivAt (fun s => g' (η * s)) (g'' (η * s) * η) s :=
      HasDerivAt.comp s (hgd2 (η * s)) (hlin s)
    have h2 : HasDerivAt (fun s => η * g' (η * s)) (η * (g'' (η * s) * η)) s :=
      h1.const_mul η
    exact (h2.sub (hasDerivAt_const s (η * g' 0))).congr_deriv (by ring)
  have hcont : Continuous (fun s => g (η * s) - g 0 - η * s * g' 0) :=
    Differentiable.continuous (fun s => (hhd s).differentiableAt)
  have hcont' : Continuous (fun s => η * g' (η * s) - η * g' 0) :=
    Differentiable.continuous (fun s => (hhd2 s).differentiableAt)
  have hbdd : ∀ s, η * (g'' (η * s) * η) ≤ η ^ 2 * K := by
    intro s
    have h := hK (η * s)
    rw [abs_le] at h
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h.2)]
  have hnegbdd : ∀ s, -(η * (g'' (η * s) * η)) ≤ η ^ 2 * K := by
    intro s
    have h := hK (η * s)
    rw [abs_le] at h
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h.1)]
  have hpos := second_deriv_majorant (fun s => g (η * s) - g 0 - η * s * g' 0)
      (fun s => η * g' (η * s) - η * g' 0) (fun s => η * (g'' (η * s) * η)) (η ^ 2 * K)
      hcont hcont' hhd hhd2 hbdd
  have hneg := second_deriv_majorant (fun s => -(g (η * s) - g 0 - η * s * g' 0))
      (fun s => -(η * g' (η * s) - η * g' 0)) (fun s => -(η * (g'' (η * s) * η))) (η ^ 2 * K)
      hcont.neg hcont'.neg (fun s => (hhd s).neg) (fun s => (hhd2 s).neg) hnegbdd
  rw [abs_le]
  constructor
  · have h := hneg
    simp only [neg_sub, sub_zero, mul_zero, zero_mul, mul_one] at h
    nlinarith [h]
  · have h := hpos
    simp only [mul_one, mul_zero, zero_mul, sub_zero] at h
    nlinarith [h]

/-- **Выбор шага по значению, а не по длине.** Пусть мажоранта `g` не возрастает
на `[0, η_b]` (бисекция нашла `g′ < 0` на `[0, η_b)`), и `η_cert ∈ [0, η_b]` —
шаг квадратичной оценки, для которого доказано `g η_cert ≤ −A²/(4C)`. Тогда
`g η_b ≤ −A²/(4C)`: обрезка шага до `η_cert` (`min(η_cert, η_b)` в коде) для
гарантии убывания не нужна, когда `η_b ≥ η_cert`; она лишь укорачивает шаг. -/
theorem step_choice_by_value (g : ℝ → ℝ) (A C η_b η_cert : ℝ)
    (hanti : AntitoneOn g (Icc 0 η_b)) (hmem : η_cert ∈ Icc 0 η_b)
    (hcert : g η_cert ≤ -(A ^ 2 / (4 * C))) :
    g η_b ≤ -(A ^ 2 / (4 * C)) :=
  have hb : η_b ∈ Icc 0 η_b :=
    Set.mem_Icc.2 ⟨le_trans (Set.mem_Icc.1 hmem).1 (Set.mem_Icc.1 hmem).2, le_rfl⟩
  le_trans (hanti hmem hb (Set.mem_Icc.1 hmem).2) hcert

/-- **Схема двух точек корректна при монотонной ρ.** Если ρ на `[a, b]` монотонна
(в любую сторону), а остаток в каждой точке ограничен `ρ(η)·η²·D`, то
`max (ρ a) (ρ b)` — допустимая константа на всём отрезке: измерений в концах
достаточно. -/
theorem rho_endpoint_max_valid {a b Ds : ℝ} (hab : a ≤ b) (hD : 0 < Ds)
    (ρ r : ℝ → ℝ)
    (hmono : MonotoneOn ρ (Set.Icc a b) ∨ AntitoneOn ρ (Set.Icc a b))
    (hrem : ∀ η ∈ Set.Icc a b, |r η| ≤ ρ η * η ^ 2 * Ds) :
    ∀ η ∈ Set.Icc a b, |r η| ≤ max (ρ a) (ρ b) * η ^ 2 * Ds := by
  intro η hη
  have ha : a ∈ Set.Icc a b := Set.mem_Icc.2 ⟨le_refl a, hab⟩
  have hb : b ∈ Set.Icc a b := Set.mem_Icc.2 ⟨hab, le_refl b⟩
  have hρ : ρ η ≤ max (ρ a) (ρ b) := by
    rcases hmono with h | h
    · exact le_max_of_le_right (h hη hb hη.2)
    · exact le_max_of_le_left (h ha hη hη.1)
  calc |r η| ≤ ρ η * η ^ 2 * Ds := hrem η hη
    _ ≤ max (ρ a) (ρ b) * η ^ 2 * Ds := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hρ (mul_nonneg (sq_nonneg η) hD.le)

/-- **Без монотонности схема двух точек неверна.** Для `ρ(η) = 1 − (2η − 1)²` на
`[0, 1]` оба конца дают 0, а в середине 1: измерений в концах недостаточно. -/
theorem rho_endpoint_scheme_needs_monotone :
    ¬ ∀ η ∈ Set.Icc (0 : ℝ) 1, 1 - (2 * η - 1) ^ 2
      ≤ max (1 - (2 * (0 : ℝ) - 1) ^ 2) (1 - (2 * (1 : ℝ) - 1) ^ 2) := by
  intro h
  have := h (1 / 2 : ℝ) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  norm_num at this

/-- **Второй производной сверху достаточно на отрезке.** Если на `[0,1]` вторая
производная `f''` не превосходит `c`, то `f 1 − f 0 − f' 0 ≤ c/2`. В отличие от
`second_deriv_majorant`, граница нужна только на `[0,1]`, не на всей оси. -/
theorem second_deriv_majorant_on (f f' f'' : ℝ → ℝ) (c : ℝ)
    (hf : Continuous f) (hf' : Continuous f')
    (hfd : ∀ x, HasDerivAt f (f' x) x)
    (hf'd : ∀ x, HasDerivAt f' (f'' x) x) (hbdd : ∀ x ∈ Set.Icc 0 1, f'' x ≤ c) :
    f 1 - f 0 - f' 0 ≤ c / 2 := by
  have hk' : ∀ x, HasDerivAt (fun η => f' 0 + c * η - f' η) (c - f'' x) x := by
    intro x
    exact (((hasDerivAt_const x (f' 0)).add (hasDerivAt_const_mul c)).sub (hf'd x))
      |>.congr_deriv (by ring)
  have kcont : Continuous (fun η => f' 0 + c * η - f' η) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sub hf'
  have kmono : MonotoneOn (fun η => f' 0 + c * η - f' η) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) kcont.continuousOn
    · intro x _
      exact (hk' x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hk' x).deriv]
      have hx' : x ∈ Set.Icc 0 1 := by
        rw [interior_Icc] at hx
        exact ⟨(Set.mem_Ioo.1 hx).1.le, (Set.mem_Ioo.1 hx).2.le⟩
      linarith [hbdd x hx']
  have hk0 : (fun η => f' 0 + c * η - f' η) 0 = 0 := by simp
  have hknonneg : ∀ η ∈ Set.Icc 0 1, 0 ≤ f' 0 + c * η - f' η := by
    intro η hη
    have h := kmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) hη hη.1
    rw [hk0] at h
    exact h
  have hh' : ∀ x, HasDerivAt (fun η => f η - f 0 - η * f' 0 - c * η ^ 2 / 2)
      (f' x - f' 0 - c * x) x := by
    intro x
    have h1 : HasDerivAt (fun η => f η - f 0 - η * f' 0) (f' x - f' 0) x := by
      have ha : HasDerivAt (fun η => f η - f 0) (f' x) x :=
        ((hfd x).sub (hasDerivAt_const x (f 0))).congr_deriv (by ring)
      have hb : HasDerivAt (fun η => η * f' 0) (f' 0) x :=
        ((hasDerivAt_id x).mul_const (f' 0)).congr_deriv (by ring)
      exact (ha.sub hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun η => c * η ^ 2 / 2) (c * x) x := by
      have h3 : HasDerivAt (fun η => c * η ^ 2) (c * (2 * x)) x :=
        ((hasDerivAt_const x c).mul (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      exact (h3.div_const 2).congr_deriv (by ring)
    exact (h1.sub h2)
  have hcont : Continuous (fun η => f η - f 0 - η * f' 0 - c * η ^ 2 / 2) :=
    ((hf.sub continuous_const).sub (continuous_id.mul continuous_const)).sub
      ((continuous_const.mul (continuous_pow 2)).div_const 2)
  have hanti : ∀ η ∈ Set.Icc 0 1, f η - f 0 - η * f' 0 - c * η ^ 2 / 2 ≤ 0 := by
    have hmono : MonotoneOn (fun η => -(f η - f 0 - η * f' 0 - c * η ^ 2 / 2)) (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact hcont.neg.continuousOn
      · intro x _
        exact (((hh' x).neg).differentiableAt).differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc 0 1 := by
          rw [interior_Icc] at hx
          exact ⟨(Set.mem_Ioo.1 hx).1.le, (Set.mem_Ioo.1 hx).2.le⟩
        have hdn : HasDerivAt (fun η => -(f η - f 0 - η * f' 0 - c * η ^ 2 / 2))
            (-(f' x - f' 0 - c * x)) x := (hh' x).neg
        rw [hdn.deriv]
        have := hknonneg x hx'
        linarith
    intro η hη
    have h := hmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) hη hη.1
    have h0 : -(f 0 - f 0 - 0 * f' 0 - c * 0 ^ 2 / 2) = 0 := by ring
    have h' := h
    simp only [neg_sub] at h'
    linarith
  have h1 : f 1 - f 0 - 1 * f' 0 -
      c * 1 ^ 2 / 2 ≤ 0 := hanti 1 (Set.mem_Icc.2 ⟨by norm_num, le_rfl⟩)
  linarith


/-- **Остаток Тейлора при границе второй производной только на отрезке.** Если
Вторая производная ограничена числом `K` на `[0, η]`, `η ≥ 0`, то `|g η − g 0 − η g' 0| ≤ K η²/2`.
Это и есть структурная посылка сертификата: `ρ = K/(2D)` допустима на всём отрезке
шага, если граница второй производной проверена на этом отрезке. -/
theorem remainder_bound_of_deriv2_on (g g' g'' : ℝ → ℝ) (K η : ℝ) (hη : 0 ≤ η)
    (hgd : ∀ x, HasDerivAt g (g' x) x) (hgd2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hK : ∀ x ∈ Set.Icc 0 η, |g'' x| ≤ K) :
    |g η - g 0 - η * g' 0| ≤ K * η ^ 2 / 2 := by
  have hlin : ∀ s, HasDerivAt (fun s => η * s) η s := fun s => hasDerivAt_const_mul η
  have hhd : ∀ s, HasDerivAt (fun s => g (η * s) - g 0 - η * s * g' 0)
      (η * g' (η * s) - η * g' 0) s := by
    intro s
    have h1 : HasDerivAt (fun s => g (η * s)) (g' (η * s) * η) s :=
      HasDerivAt.comp s (hgd (η * s)) (hlin s)
    have h2 : HasDerivAt (fun s => η * s * g' 0) (η * g' 0) s :=
      ((hasDerivAt_const_mul η).mul_const (g' 0)).congr_deriv (by ring)
    exact ((h1.sub (hasDerivAt_const s (g 0))).sub h2).congr_deriv (by ring)
  have hhd2 : ∀ s, HasDerivAt (fun s => η * g' (η * s) - η * g' 0)
      (η * (g'' (η * s) * η)) s := by
    intro s
    have h1 : HasDerivAt (fun s => g' (η * s)) (g'' (η * s) * η) s :=
      HasDerivAt.comp s (hgd2 (η * s)) (hlin s)
    have h2 : HasDerivAt (fun s => η * g' (η * s)) (η * (g'' (η * s) * η)) s :=
      h1.const_mul η
    exact (h2.sub (hasDerivAt_const s (η * g' 0))).congr_deriv (by ring)
  have hcont : Continuous (fun s => g (η * s) - g 0 - η * s * g' 0) :=
    Differentiable.continuous (fun s => (hhd s).differentiableAt)
  have hcont' : Continuous (fun s => η * g' (η * s) - η * g' 0) :=
    Differentiable.continuous (fun s => (hhd2 s).differentiableAt)
  have hbdd : ∀ s ∈ Set.Icc 0 1, η * (g'' (η * s) * η) ≤ η ^ 2 * K := by
    intro s hs
    have hm : η * s ∈ Set.Icc 0 η := Set.mem_Icc.2 ⟨mul_nonneg hη (Set.mem_Icc.1 hs).1,
      mul_le_of_le_one_right hη (Set.mem_Icc.1 hs).2⟩
    have h := hK (η * s) hm
    rw [abs_le] at h
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h.2)]
  have hnegbdd : ∀ s ∈ Set.Icc 0 1, -(η * (g'' (η * s) * η)) ≤ η ^ 2 * K := by
    intro s hs
    have hm : η * s ∈ Set.Icc 0 η := Set.mem_Icc.2 ⟨mul_nonneg hη (Set.mem_Icc.1 hs).1,
      mul_le_of_le_one_right hη (Set.mem_Icc.1 hs).2⟩
    have h := hK (η * s) hm
    rw [abs_le] at h
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h.1)]
  have hpos := second_deriv_majorant_on (fun s => g (η * s) - g 0 - η * s * g' 0)
      (fun s => η * g' (η * s) - η * g' 0) (fun s => η * (g'' (η * s) * η)) (η ^ 2 * K)
      hcont hcont' hhd hhd2 hbdd
  have hneg := second_deriv_majorant_on (fun s => -(g (η * s) - g 0 - η * s * g' 0))
      (fun s => -(η * g' (η * s) - η * g' 0)) (fun s => -(η * (g'' (η * s) * η))) (η ^ 2 * K)
      hcont.neg hcont'.neg (fun s => (hhd s).neg) (fun s => (hhd2 s).neg) hnegbdd
  rw [abs_le]
  constructor
  · have h := hneg
    simp only [neg_sub, sub_zero, mul_zero, zero_mul, mul_one] at h
    nlinarith [h]
  · have h := hpos
    simp only [mul_one, mul_zero, zero_mul, sub_zero] at h
    nlinarith [h]

/-- **Остаток в одной точке не даёт границы второй производной правее неё.** Для
`g η = η³` остаток в `η₀ = 1/2` даёт `ρ̂ = 1/2`, но в точке `η = 1` остаток равен 1 и
превышает `ρ̂·η² = 1/2`: измерение в `η₀` не валидно на `[η₀, 1]`. Код расширяет скобку
правее `η₀` и потому не может опираться только на `ρ(η₀)`. -/
theorem remainder_point_insufficient_right :
    ¬ ∀ (g : ℝ → ℝ), ∀ η ∈ Set.Icc (1 / 2 : ℝ) 1, |g η - g 0 - η * deriv g 0| ≤
        (|g (1 / 2) - g 0 - (1 / 2) * deriv g 0| / ((1 / 2) ^ 2)) * η ^ 2 := by
  intro h
  have := h (fun η => η ^ 3) 1 (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  norm_num [deriv_pow, pow_succ] at this

/-- **Любого конечного набора точек недостаточно без структурной посылки.** Для
любого конечного набора `s` и точки `x ∉ s` функция `ρ(η) = ∏ u ∈ s, (η − u)²`
неотрицательна, равна нулю во всех точках набора и строго положительна в `x`.
Измерения в конечном числе точек (концы включите в `s`) не отличают её от нуля:
добавление точек гарантии не даёт, нужна посылка о виде ρ — например, граница
второй производной на отрезке (`remainder_bound_of_deriv2_on`).
Оговорка: утверждается только отсутствие гарантии от конечных измерений; не
утверждается, что такая ρ реализуется какой-либо сетью. -/
theorem rho_finite_points_insufficient (s : Finset ℝ) (x : ℝ) (hxs : x ∉ s) :
    (∀ t ∈ s, ∏ u ∈ s, (t - u) ^ 2 = 0) ∧ 0 < ∏ u ∈ s, (x - u) ^ 2 := by
  constructor
  · intro t ht
    exact Finset.prod_eq_zero ht (sq_eq_zero_iff.2 (sub_eq_zero.2 rfl))
  · refine Finset.prod_pos fun u hu => sq_pos_of_ne_zero (sub_ne_zero.2 fun h => ?_)
    apply hxs
    rw [h]
    exact hu

/-- **Разложение диапазонного члена при возмущении.** Если сдвиг логитов есть
`η·JD + rem` с `|rem| ≤ ρ·η²·D`, диапазон сдвига не превосходит `ηR + 2ρη²D`, и
квадратичный мажоризатор `range²/8` распадается на три слагаемых: диапазонный
`η²R²/8`, перекрёстный `η³RρD/2` и чисто остаточный `(ρη²D)²/2`. Тождество. -/
theorem range_majorant_cross_term (R ρ η Ds : ℝ) :
    (η * R + 2 * ρ * η ^ 2 * Ds) ^ 2 / 8
      = η ^ 2 * R ^ 2 / 8 + η ^ 3 * R * ρ * Ds / 2 + (ρ * η ^ 2 * Ds) ^ 2 / 2 := by
  ring

/-- **Члена `2ρD²η²` недостаточно при длинном шаге.** Кодный остаточный член
`2ρD²η²` не превосходит суммы перекрёстного и остаточного слагаемых, как только
`ηR ≥ 4`: диапазонный член мажоранты, вычисленный по якобиану в нуле, занижен.
Утверждение — о мажорантах: из него следует, что гарантия правее точки
измерения не выводится из посылок, а не что CE нарушает её. -/
theorem majorant_rho_term_insufficient (R ρ η Ds : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η) (hDs : 0 < Ds) (h : 4 ≤ η * R) :
    η ^ 2 * R ^ 2 / 8 + 2 * ρ * Ds * η ^ 2
      ≤ (η * R + 2 * ρ * η ^ 2 * Ds) ^ 2 / 8 := by
  rw [range_majorant_cross_term]
  have hsplit : η ^ 3 * R * ρ * Ds / 2 + (ρ * η ^ 2 * Ds) ^ 2 / 2 - 2 * ρ * Ds * η ^ 2
      = ρ * Ds * η ^ 2 * (η * R / 2 - 2) + (ρ * η ^ 2 * Ds) ^ 2 / 2 := by
    field_simp
    ring
  have h1 : 0 ≤ ρ * Ds * η ^ 2 * (η * R / 2 - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hρ.le hDs.le) (sq_nonneg η)) (by linarith)
  have h2 : 0 ≤ (ρ * η ^ 2 * Ds) ^ 2 / 2 := by positivity
  linarith

end Hagi.Model

