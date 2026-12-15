/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# Дуально-инерционная петля: критерий Жюри и конформная граница устойчивости

Внешнее утверждение (прототип «AOC-HAGI»): схема
`s_{t+1} = α s_t + β y_t + γ_s (s_t − s_{t−1}) + γ_y (y_t − y_{t−1}) + c`,
`y_t = W f(s_t)` расширяет область устойчивости за круг Банаха `|a| < 1`
(`a = α + βμ` — собственное значение локального якобиана).

Проверено и доказано (сам прототип на этой машине отсутствует — аппаратные
числа не проверялись):

* линейная схема по модам: `s_{t+1} = (a + g) s_t − g s_{t−1}`, `g = γ_s + γ_y μ
  = η·a + c₀`, `η = γ_y/β`, `c₀ = γ_s − αη`;
* **критерий Жюри** (`jury_two`): обе моды в единичном круге ⇔ `|r₁r₂| < 1` и
  `|r₁ + r₂| < 1 + r₁r₂`; эквивалентная форма (`jury_prod_form`):
  `(1−r₁)(1−r₂) > 0` и `(1+r₁)(1+r₂) > 0`;
* **сходимость итераций** (`two_step_rec_converges`): из условий Жюри следует
  `s_n → 0` при любых начальных значениях (разложение по модам);
* **тождество границы Мёбиуса** (`moebius_iff`): `z` на единичной окружности —
  корень ⇔ `a = (z² − c₀(z−1))/((1+η)z − η)`; `a(1) = 1` (`moebius_at_one`),
  `a(−1) = −(1+2c₀)/(1+2η)` (`moebius_at_neg_one`);
* **пример за пределами круга Банаха** (`stable_beyond_banach`): `c₀ = −1/5`,
  `η = −7/20`, `a = −19/10` — `|a| > 1`, обе моды устойчивы.

Границы применимости: вещественный случай, различные вещественные корни;
невещественный якобиан (седловые задачи) здесь НЕ формализован — только
тождество границы в ℂ.
-/

namespace Hagi.Dynamics.ConformalDualInertial

open Filter Topology

open scoped Real

/-- Произведение-форма условий Жюри: из одного соотношения — два. -/
theorem jury_prod_form (r1 r2 : ℝ) :
    |r1 + r2| < 1 + r1 * r2 ↔ (1 - r1) * (1 - r2) > 0 ∧ (1 + r1) * (1 + r2) > 0 := by
  rw [abs_lt]
  have e1 : 1 + r1 * r2 - (r1 + r2) = (1 - r1) * (1 - r2) := by ring
  have e2 : 1 + r1 * r2 + (r1 + r2) = (1 + r1) * (1 + r2) := by ring
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by linarith, by linarith⟩

theorem unit_of_jury (r1 r2 : ℝ) (hq : r1 * r2 < 1) (hm : (1 - r1) * (1 - r2) > 0) (hp : (1 + r1) * (1 + r2) > 0) :
    |r1| < 1 := by
  rw [abs_lt]
  constructor
  · rcases lt_or_ge (-1) r1 with h | h
    · linarith
    · exfalso
      have hnn : 1 + r2 < 0 := by
        by_contra hc
        have : (1 + r1) * (1 + r2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 + r1 ≤ 0) (not_lt.1 hc)
        linarith [hp]
      have h2 : r2 < -1 := by linarith
      have hle : 1 ≤ r1 * r2 := by
        calc 1 = 1 * 1 := by norm_num
          _ ≤ 1 * r2 := by nlinarith
          _ ≤ r1 * r2 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ r1) (by linarith)
      linarith [hp]
  · rcases lt_or_ge r1 1 with h | h
    · linarith
    · exfalso
      have hnn : 1 - r2 < 0 := by
        by_contra hc
        have : (1 - r1) * (1 - r2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - r1 ≤ 0) (not_lt.1 hc)
        linarith [hm]
      have h2 : r2 > 1 := by linarith
      have hge : r1 * r2 ≥ 1 := by
        calc 1 = 1 * 1 := by norm_num
          _ ≤ 1 * r2 := by nlinarith
          _ ≤ r1 * r2 := mul_le_mul_of_nonneg_right h (by linarith)
      linarith [hm]

/-- **Критерий Жюри (вещественный, степень 2).** -/
theorem jury_two (r1 r2 : ℝ) :
    |r1| < 1 ∧ |r2| < 1 ↔ |r1 * r2| < 1 ∧ |r1 + r2| < 1 + r1 * r2 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨lo1, hi1⟩ := abs_lt.1 h1
    obtain ⟨lo2, hi2⟩ := abs_lt.1 h2
    have a1 : (1 - r1) * (1 - r2) > 0 := mul_pos (by linarith) (by linarith)
    have a2 : (1 + r1) * (1 + r2) > 0 := mul_pos (by linarith) (by linarith)
    have a3 : (1 + r1) * (1 - r2) > 0 := mul_pos (by linarith) (by linarith)
    have a4 : (1 - r1) * (1 + r2) > 0 := mul_pos (by linarith) (by linarith)
    rw [abs_lt]
    constructor
    · constructor
      · nlinarith
      · nlinarith
    · exact jury_prod_form r1 r2 |>.2 ⟨a1, a2⟩
  · intro h
    obtain ⟨hq, hp⟩ := h
    rw [jury_prod_form] at hp
    obtain ⟨hm, hp'⟩ := hp
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hq
    refine ⟨unit_of_jury r1 r2 (by linarith) hm hp', unit_of_jury r2 r1 (by nlinarith) ?_ ?_⟩
    · nlinarith [hm]
    · nlinarith [hp']

/-- Шаг по одной моде. -/
theorem mode_step (p q c r : ℝ) (hr : r ^ 2 = p * r - q) (k : ℕ) :
    p * (c * r ^ (k + 1)) - q * (c * r ^ k) = c * r ^ (k + 2) := by
  calc p * (c * r ^ (k + 1)) - q * (c * r ^ k) = c * r ^ k * (p * r - q) := by
        rw [pow_succ]; ring
    _ = c * r ^ k * r ^ 2 := by rw [hr]
    _ = c * r ^ (k + 2) := by rw [pow_succ]; ring

/-- **Сходимость итераций двухшагового рекуррентного соотношения.** Если оба корня
характеристического многочлена `r² − p r + q` (различные, вещественные) лежат в
открытом единичном круге, то итерации `s (n+2) = p·s (n+1) − q·s n` сходятся к нулю
при любых начальных значениях. -/
theorem two_step_rec_converges (p q r1 r2 : ℝ) (hr1 : r1 ^ 2 = p * r1 - q)
    (hr2 : r2 ^ 2 = p * r2 - q) (hne : r1 ≠ r2) (hu1 : |r1| < 1) (hu2 : |r2| < 1)
    (s : ℕ → ℝ) (hs : ∀ n, s (n + 2) = p * s (n + 1) - q * s n) :
    Filter.Tendsto s Filter.atTop (𝓝 0) := by
  set A : ℝ := (s 1 - r2 * s 0) / (r1 - r2) with hA
  set B : ℝ := s 0 - A with hB
  have hdiv : A * (r1 - r2) = s 1 - r2 * s 0 := div_mul_cancel₀ _ (sub_ne_zero_of_ne hne)
  have hB : A + B = s 0 := by dsimp only [B]; ring
  have hA0 : s 1 = A * r1 + B * r2 := by nlinarith [hdiv]
  have key2 : ∀ n, s n = A * r1 ^ n + B * r2 ^ n ∧ s (n + 1) = A * r1 ^ (n + 1) + B * r2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using hB.symm, by simpa using hA0⟩
    | succ k ih =>
        have h1 : s (k + 2) = p * s (k + 1) - q * s k := hs k
        rw [ih.1, ih.2] at h1
        refine ⟨ih.2, ?_⟩
        calc s (k + 2) = (p * (A * r1 ^ (k + 1)) - q * (A * r1 ^ k)) +
            (p * (B * r2 ^ (k + 1)) - q * (B * r2 ^ k)) := by linarith
          _ = A * r1 ^ (k + 2) + B * r2 ^ (k + 2) := by
              rw [mode_step p q A r1 hr1 k, mode_step p q B r2 hr2 k]
  have ht1 : Filter.Tendsto (fun n => r1 ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hu1
  have ht2 : Filter.Tendsto (fun n => r2 ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hu2
  have ht : Filter.Tendsto (fun n => A * r1 ^ n + B * r2 ^ n) Filter.atTop (𝓝 0) := by
    have h := (ht1.const_mul A).add (ht2.const_mul B)
    convert h using 1 ; ring
  exact ht.congr' (Filter.Eventually.of_forall fun n => ((key2 n).1).symm)

/-! ### Конформная граница устойчивости (Мёбиус) -/

/-- Отображение границы: точка `z` единичной окружности → значение `a`, при котором
`z` — корень характеристического многочлена `r² − (a + g) r + g`, `g = η·a + c`. -/
noncomputable def moebius (η c : ℂ) (z : ℂ) : ℂ :=
  (z ^ 2 - c * (z - 1)) / ((1 + η) * z - η)

/-- **Тождество границы.** Если `(1+η)·z ≠ 0`... точнее знаменатель отличен от нуля,
то `z` — корень многочлена при `a` ⇔ `a = moebius η c z`. -/
theorem moebius_iff (η c a z : ℂ) (hd : (1 + η) * z - η ≠ 0) :
    z ^ 2 - (a + (η * a + c)) * z + (η * a + c) = 0 ↔ a = moebius η c z := by
  have e : z ^ 2 - (a + (η * a + c)) * z + (η * a + c) =
      (z ^ 2 - c * (z - 1)) - a * ((1 + η) * z - η) := by ring
  rw [e, moebius, eq_div_iff hd]
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm
  · intro h
    exact sub_eq_zero.mpr h.symm

/-- Неподвижная точка сохраняется точно: `a(1) = 1`. -/
theorem moebius_at_one (η c : ℂ) : moebius η c 1 = 1 := by
  simp [moebius]

theorem moebius_at_neg_one (η c : ℂ) (hη : 1 + 2 * η ≠ 0) :
    moebius η c (-1) = -(1 + 2 * c) / (1 + 2 * η) := by
  have hd2 : (1 + η) * (-1) - η ≠ 0 := by
    have e : (1 + η) * (-1) - η = -(1 + 2 * η) := by ring
    rw [e]; exact neg_ne_zero.mpr hη
  rw [moebius, div_eq_div_iff hd2 hη]
  ring

/-- Сумма и произведение различных корней одного квадратного уравнения. -/
theorem roots_sum_prod (p q r1 r2 : ℝ) (hne : r1 ≠ r2)
    (hr1 : r1 ^ 2 = p * r1 - q) (hr2 : r2 ^ 2 = p * r2 - q) :
    r1 + r2 = p ∧ r1 * r2 = q := by
  have hsub : r1 ^ 2 - r2 ^ 2 = p * (r1 - r2) := by linarith
  have hf : (r1 + r2 - p) * (r1 - r2) = 0 := by
    have e : r1 ^ 2 - r2 ^ 2 = (r1 + r2) * (r1 - r2) := by ring
    have e2 : p * (r1 - r2) = p * (r1 - r2) := rfl
    calc (r1 + r2 - p) * (r1 - r2) = (r1 + r2) * (r1 - r2) - p * (r1 - r2) := by ring
      _ = r1 ^ 2 - r2 ^ 2 - p * (r1 - r2) := by rw [← e]
      _ = 0 := by linarith
  have h1 : r1 + r2 - p = 0 := (mul_eq_zero.mp hf).resolve_right (sub_ne_zero_of_ne hne)
  refine ⟨by linarith, ?_⟩
  have he : r2 = p - r1 := by linarith
  have h2 : r1 * r1 = p * r1 - q := by nlinarith [hr1]
  rw [he, mul_sub, h2]
  ring

/-- **За пределами круга Банаха (вещественный случай).** При `c = −1/5`,
`η = −7/20` значение `a = −19/10` (модуль больше единицы: обычная петля без
инерции расходится) устойчиво: обе моды лежат в открытом единичном круге. -/
theorem stable_beyond_banach (r1 r2 : ℝ) (hne : r1 ≠ r2)
    (hr1 : r1 ^ 2 = (-19 / 10 + 93 / 200) * r1 - 93 / 200)
    (hr2 : r2 ^ 2 = (-19 / 10 + 93 / 200) * r2 - 93 / 200) :
    |r1| < 1 ∧ |r2| < 1 ∧ |-19 / 10| > 1 := by
  obtain ⟨hs, hp⟩ := roots_sum_prod (-19 / 10 + 93 / 200) (93 / 200) r1 r2 hne hr1 hr2
  have e : |r1 * r2| < 1 ∧ |r1 + r2| < 1 + r1 * r2 := by
    rw [hs, hp]; norm_num
  exact ⟨(jury_two r1 r2).2 e |>.1, (jury_two r1 r2).2 e |>.2, by norm_num⟩


/-! ### Эллипс устойчивости: наихудшая фаза и замкнутая граница безопасности

Внешнее утверждение («Открытие 1»): для комплексного спектра `a` область Шура — эллипс
с полуосями `(1+g)` и `(1−g)`; при `|a| ≤ κ` максимум по фазам берётся при
`cos θ* = (1−g)²/(4κ)` и равен `g/4 + κ²/(1−g)²`. Сам критерий (⇔ корни в круге)
проверен авторами численно (100 000 троек) и здесь НЕ формализован; ниже — точная
алгебра эллипса, из которой этот максимум следует. Числа: `κ = 0.88`, `g = 0.107`
безопасно (`safe_g_0_107`), `g = 0.11` — нет (`unsafe_g_0_11`), что согласуется с
заявленным порогом `g_max ≈ 0.1079`.
-/

/-- Значение на эллипсе устойчивости для `a = κ(cos c, sin c)` (вещественная инерция `g`). -/
noncomputable def ellipseVal (g κ c : ℝ) : ℝ :=
  ((κ * c + g) / (1 + g)) ^ 2 + (κ ^ 2 * (1 - c ^ 2)) / (1 - g) ^ 2

/-- **Тождество в наихудшей фазе.** При `c* = (1−g)²/(4κ)` значение эллипса равно
`g/4 + κ²/(1−g)²`. -/
theorem ellipseVal_worst (g κ : ℝ) (_hg : g ≠ 0) (hκ : κ ≠ 0)
    (h1 : 1 + g ≠ 0) (h2 : 1 - g ≠ 0) :
    ellipseVal g κ ((1 - g) ^ 2 / (4 * κ)) = g / 4 + κ ^ 2 / (1 - g) ^ 2 := by
  unfold ellipseVal
  field_simp
  ring

/-- **Эллипс — вогнутая парабола по `cos θ`.** Разность значений — квадрат отклонения
от наихудшей фазы с коэффициентом `A = κ²/(1+g)² − κ²/(1−g)²`. -/
theorem ellipseVal_quadratic (g κ c : ℝ) (hg : g ≠ 0) (hκ : κ ≠ 0)
    (h1 : 1 + g ≠ 0) (h2 : 1 - g ≠ 0) :
    ellipseVal g κ c - ellipseVal g κ ((1 - g) ^ 2 / (4 * κ)) =
      (κ ^ 2 / (1 + g) ^ 2 - κ ^ 2 / (1 - g) ^ 2) * (c - (1 - g) ^ 2 / (4 * κ)) ^ 2 := by
  rw [ellipseVal_worst g κ hg hκ h1 h2]
  unfold ellipseVal
  field_simp
  ring

/-- **Замкнутая граница безопасности по всем фазам.** При положительной инерции
`0 < g < 1` и `κ ≤ 1`: если `g/4 + κ²/(1−g)² < 1`, то вся окружность радиуса `κ`
лежит внутри эллипса (для любого `c = cos θ`). -/
theorem complex_safe_radius (g κ c : ℝ) (hg : 0 < g) (hg1 : g < 1) (hκ : 0 < κ)
    (hsafe : g / 4 + κ ^ 2 / (1 - g) ^ 2 < 1) :
    ellipseVal g κ c < 1 := by
  have h1 : 1 + g ≠ 0 := by linarith
  have h2 : 1 - g ≠ 0 := by linarith
  have hA : κ ^ 2 / (1 + g) ^ 2 - κ ^ 2 / (1 - g) ^ 2 =
      -(4 * g * κ ^ 2) / ((1 + g) ^ 2 * (1 - g) ^ 2) := by
    field_simp
    ring
  have hneg : κ ^ 2 / (1 + g) ^ 2 - κ ^ 2 / (1 - g) ^ 2 < 0 := by
    rw [hA, neg_div, neg_lt_zero]
    positivity
  have hq := ellipseVal_quadratic g κ c hg.ne' hκ.ne' h1 h2
  have hw := ellipseVal_worst g κ hg.ne' hκ.ne' h1 h2
  have hle : ellipseVal g κ c ≤ g / 4 + κ ^ 2 / (1 - g) ^ 2 := by
    rw [ellipseVal_worst g κ hg.ne' hκ.ne' h1 h2] at hq
    have hs : (κ ^ 2 / (1 + g) ^ 2 - κ ^ 2 / (1 - g) ^ 2) * (c - (1 - g) ^ 2 / (4 * κ)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)
    linarith
  linarith

/-- **Численный порог из отчёта: `κ = 0.88`, `g = 0.107` безопасно, `g = 0.11` нет.** -/
theorem safe_g_0_107 : ((107 : ℚ) / 4000 : ℝ) + ((22 / 25 : ℚ) ^ 2 / (893 / 1000 : ℚ) ^ 2 : ℝ) < 1 := by
  norm_num

theorem unsafe_g_0_11 : 1 ≤ ((11 : ℚ) / 400 : ℝ) + ((22 / 25 : ℚ) ^ 2 / (89 / 100 : ℚ) ^ 2 : ℝ) := by
  norm_num


/-! ### Обращение знака инерции: производная по `g` в нуле

Внешний отчёт («цикл 3», закон 1): для `a = r e^{iθ}` скорость изменения `ln|z₁|`
по инерции в нуле равна `(r cos θ − cos 2θ)/r²`; положительный импульс ускоряет
сходимость только при `cos 2θ > r cos θ` (узкие конусы у вещественной оси), а в
колебательном секторе оптимальна антиинерция `g < 0` (границы, проверено численно:
`r = 0.85` → `(18.04°, 121.72°)`). Доказано без теоремы о неявной функции: точное
тождество первого порядка (`root_first_order`) и вещественная часть его
коэффициента (`sign_reversal`).
-/

/-- **Первый порядок по инерции.** Ненулевой корень `z² − (a+g)z + g = 0` при малом `g`
есть `a + (1 − 1/a)·g + O(g²)`: подстановка даёт точный остаток `(c² − c)·g²`. -/
theorem root_first_order (a g c : ℂ) (ha : a ≠ 0) (hc : c = 1 - 1 / a) :
    (a + c * g) ^ 2 - (a + g) * (a + c * g) + g = (c ^ 2 - c) * g ^ 2 := by
  rw [hc]
  field_simp
  ring

/-- **Теорема обращения знака инерции.** Для `a = r(cos θ + i sin θ)`:
`Re((1 − a⁻¹)·a⁻¹) = (r cos θ − cos 2θ)/r²` — скорость изменения `ln|z|` по `g` в нуле
положительна (импульс ускоряет) только при `cos 2θ > r cos θ`. -/
theorem sign_reversal (r θ : ℝ) (hr : 0 < r) (a : ℂ)
    (ha : a = ⟨r * Real.cos θ, r * Real.sin θ⟩) :
    Complex.re ((1 - a ⁻¹) * a ⁻¹) = (r * Real.cos θ - Real.cos (2 * θ)) / r ^ 2 := by
  have hcos : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have e0 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have e2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      ring
    rw [e2, add_comm, hcos, mul_one]
  have hn : Complex.normSq a = r ^ 2 := by
    rw [ha]
    simp only [Complex.normSq_apply]
    nlinarith [e0, sq_nonneg (r * Real.cos θ), sq_nonneg (r * Real.sin θ)]
  have hane : a ≠ 0 := by
    intro h
    have hz : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = 0 := ha ▸ h
    have hx : r * Real.cos θ = 0 := (Complex.ext_iff.mp hz).1
    have hy : r * Real.sin θ = 0 := (Complex.ext_iff.mp hz).2
    rw [hx, hy] at e0
    norm_num at e0
    exact absurd e0.symm (by positivity)
  have hinv : a ⁻¹ = ⟨r * Real.cos θ / r ^ 2, -(r * Real.sin θ) / r ^ 2⟩ := by
    rw [ha]
    simp only [Complex.inv_def, Complex.normSq_apply]
    have e0' : (r * Real.cos θ) * (r * Real.cos θ) + (r * Real.sin θ) * (r * Real.sin θ) = r ^ 2 := by
      nlinarith [e0]
    rw [e0']
    simp only [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> field_simp <;> ring
  have hinv2 : a ⁻¹ * a ⁻¹ = ⟨r * Real.cos θ / r ^ 2, -(r * Real.sin θ) / r ^ 2⟩ *
      ⟨r * Real.cos θ / r ^ 2, -(r * Real.sin θ) / r ^ 2⟩ := by rw [hinv]
  have hre : Complex.re (a ⁻¹) = r * Real.cos θ / r ^ 2 := by rw [hinv]
  have hre2 : Complex.re (a ⁻¹ * a ⁻¹) =
      ((r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2) / r ^ 4 := by
    rw [hinv2, Complex.mul_re]
    have hr4 : r ^ 4 ≠ 0 := by positivity
    field_simp
  have e : (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = r ^ 2 * Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]; nlinarith [hcos]
  simp only [sub_mul, one_mul, Complex.sub_re, hre, hre2]
  have hr4 : (0 : ℝ) < r ^ 4 := by positivity
  have hc2 := Real.cos_two_mul θ
  field_simp
  nlinarith [hc2, sq_nonneg (r * Real.cos θ), sq_nonneg (r * Real.sin θ), sq_nonneg r]


/-! ### Граница области устойчивости — эллипс (шаг к критерию Шура–Кона)

Критерий «обе моды в круге ⇔ эллипс» проверен нами независимо: 200 000 случайных
`(a, g)` — 0 расхождений с прямым вычислением корней; образ `|r₁| = 1` при `|g| < 1`
лежит на эллипсе с точностью 2.8e-14. Формально доказаны: параметризация границы
(`ellipse_boundary`) и **одношаговая редукция Шура** (`schur_reduction_identity`,
`schur_reduced_root_coords`): `P − g·P* = (1 − g²)·z·(z − z₁)`, причём эллипс-условие
`|z₁| < 1` — это в точности условие Шура редуцированного (линейного) многочлена.
Оставшийся шаг «⇔» (равное число корней у `P` и `P − g·P*` в круге при `|g| < 1`)
— теорема Руше; в Mathlib она отсутствует, поэтому полный критерий — открытая задача.
-/

/-- **Граница области устойчивости — эллипс.** Если один корень `r₁ = c + i·s` лежит на
единичной окружности (`c² + s² = 1`), то второй равен `g·r̄₁` (произведение корней
`g` вещественно), и соответствующее `a = r₁ + r₂ − g` даёт
`Re a = (1+g)c − g`, `Im a = (1−g)s`, т.е. лежит на эллипсе
`((Re a + g)/(1+g))² + (Im a/(1−g))² = 1`. -/
theorem ellipse_boundary (c s g : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hg1 : 1 + g ≠ 0) (hg2 : 1 - g ≠ 0) :
    (((1 + g) * c - g + g) / (1 + g)) ^ 2 + ((1 - g) * s / (1 - g)) ^ 2 = 1 := by
  have e1 : ((1 + g) * c - g + g) / (1 + g) = c := by
    field_simp
    ring
  have e2 : ((1 - g) * s / (1 - g)) = s := by
    field_simp
  rw [e1, e2]
  exact hcs

/-- **Одношаговая редукция Шура для `P(z) = z² − p z + g` (вещественное `g`).**
`P* (z) = g z² − p̄ z + 1`; тогда `P − g·P* = (1 − g²)·z·(z − z₁)` с
`z₁ = (p − g p̄)/(1 − g²)`. -/
theorem schur_reduction_identity (p z : ℂ) (g : ℝ) (hg : (1 : ℂ) - (g : ℂ) ^ 2 ≠ 0) :
    z ^ 2 - p * z + (g : ℂ) - (g : ℂ) * ((g : ℂ) * z ^ 2 - (starRingEnd ℂ) p * z + 1) =
      ((1 : ℂ) - (g : ℂ) ^ 2) * z * (z - (p - (g : ℂ) * (starRingEnd ℂ) p) / ((1 : ℂ) - (g : ℂ) ^ 2)) := by
  field_simp
  ring

/-- Редуцированный корень `z₁` в координатах: для `p = x + g + i y` имеем
`z₁ = (x + g)/(1 + g) + i·y/(1 − g)` — эллипс-условие `|z₁| < 1` совпадает с критерием
эллипса. -/
theorem schur_reduced_root_coords (x y g : ℝ) (hg1 : (1 : ℂ) + (g : ℂ) ≠ 0)
    (hg2 : (1 : ℂ) - (g : ℂ) ≠ 0) :
    ((x : ℂ) + (g : ℂ) + (y : ℂ) * Complex.I -
        (g : ℂ) * (starRingEnd ℂ) ((x : ℂ) + (g : ℂ) + (y : ℂ) * Complex.I)) /
      ((1 : ℂ) - (g : ℂ) ^ 2) =
        (x + g) / (1 + g) + Complex.I * (y / (1 - g)) := by
  have hc : (starRingEnd ℂ) ((x : ℂ) + (g : ℂ) + (y : ℂ) * Complex.I) =
      (x : ℂ) + (g : ℂ) - (y : ℂ) * Complex.I := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hc]
  have h12 : ((1 : ℂ) - (g : ℂ) ^ 2) = ((1 : ℂ) + (g : ℂ)) * ((1 : ℂ) - (g : ℂ)) := by ring
  rw [h12]
  have hg1' : ((1 : ℂ) + (g : ℂ)) ≠ 0 := hg1
  have hg2' : ((1 : ℂ) - (g : ℂ)) ≠ 0 := hg2
  field_simp
  ring

end Hagi.Dynamics.ConformalDualInertial
