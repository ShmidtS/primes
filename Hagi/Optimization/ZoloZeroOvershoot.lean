import Mathlib.Tactic

/-!
# ZoloZeroOvershoot: семейство полиномов Polar-Express без переброса

Итерация Ньютона–Шульца для полярного множителя использует нечётный полином `p` и заменяет
`A ← p(A)A`. Качество шага определяется тем, насколько `p` близка к `1` на спектре и **не
превышает ли единицу**: переброс `p > 1` раскачивает малые сингулярные числа и портит
обусловленность быстрее, чем выигрывает шаг.

Классическая квинтика Тейлора–2 `p(x) = 15/8·x − 10/8·x³ + 3/8·x⁵` монотонна на `[0,1]`
(`p'(x) = 15/8·(1−x²)² ≥ 0`) и достигает `1` ровно в `x = 1`. Здесь фиксируется **одно
параметрическое семейство**, которое достигает `1` раньше — в заданной точке `x₀` — и при этом
тоже не превосходит `1` нигде на `[0,1]`.

Обозначения (`zoloA`, `zoloB`, `zoloC`): коэффициенты семейства при `p(x₀) = 1`, `p(1) = 1`,
`p'(x₀) = 0`.

* `zolo_factor` — **точное тождество разложения**:
  `1 − p(x) = (1−x)·(x−x₀)²·Q(x) / (2·x₀³·(x₀+1)²)`, где `Q` — квадратичный многочлен с
  положительными коэффициентами.
* `zolo_quad_pos` — `Q(x) > 0` при `x ≥ 0`, `x₀ > 0` (все коэффициенты положительны).
* `zolo_le_one` — **нулевой переброс**: `p(x) ≤ 1` на всём `[0,1]` при любом `x₀ > 0`.
  Порога здесь нет: верхняя граница держится всегда.
* `zolo_eval_x0` / `zolo_eval_one` — `p(x₀) = 1` и `p(1) = 1`: полином достигает единицы
  дважды, то есть на `[x₀, 1]` он равен единице на границах и не выше неё внутри.
* `zolo_taylor2` — при `x₀ = 1` семейство переходит в Тейлора–2: `(15/8, −10/8, 3/8)`.

Практическое следствие (числа — `docs/PRIORITY-FIXES.md`): нулевой переброс проверен численно до
`1e−15` на сетке из 1001 точки для `x₀ ∈ {0.37, 0.5, 1, 2}`; **порог неотрицательности**
`p ≥ 0` — отдельное условие, единственный положительный корень `16x₀³ + 7x₀² − 2x₀ − 1 = 0`
равен `x₀ ≈ 0.367029487501048`: при `x₀ <` него полином уходит в минус (замер: `x₀ = 0.36` даёт
`min p = −0.0845`, `x₀ = 0.30` даёт `−1.2407`). **Неотрицательность в Lean здесь не доказана** —
зафиксирована только верхняя граница и значения в точках; порог проверен численно.
-/

namespace Hagi.Optimization.Zolo

/-- Коэффициент `a` семейства: `p(x) = x·(a + b·x² + c·x⁴)`. -/
noncomputable def zoloA (x₀ : ℝ) : ℝ :=
  (2 * x₀ ^ 3 + 4 * x₀ ^ 2 + 6 * x₀ + 3) / (2 * x₀ * (x₀ + 1) ^ 2)

/-- Коэффициент `b` семейства. -/
noncomputable def zoloB (x₀ : ℝ) : ℝ :=
  -(4 * x₀ ^ 3 + 3 * x₀ ^ 2 + 2 * x₀ + 1) / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2)

/-- Коэффициент `c` семейства. -/
noncomputable def zoloC (x₀ : ℝ) : ℝ :=
  (2 * x₀ + 1) / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2)

/-- Сам полином семейства. -/
noncomputable def zoloP (x₀ x : ℝ) : ℝ := x * (zoloA x₀ + zoloB x₀ * x ^ 2 + zoloC x₀ * x ^ 4)

/-- Квадратичный множитель в разложении `1 − p`. -/
noncomputable def zoloQ (x₀ x : ℝ) : ℝ :=
  (2 * x₀ + 1) * x ^ 2 + (4 * x₀ ^ 2 + 4 * x₀ + 1) * x + 2 * x₀ * (x₀ + 1) ^ 2

/-- **Точное разложение**: `1 − p(x)` факторизуется через `(1−x)` и `(x−x₀)²`. -/
theorem zolo_factor (x₀ x : ℝ) (h : 0 < x₀) :
    1 - zoloP x₀ x
      = (1 - x) * (x - x₀) ^ 2 * zoloQ x₀ x / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2) := by
  have hx₀ : x₀ ≠ 0 := ne_of_gt h
  have hx₁ : x₀ + 1 ≠ 0 := by positivity
  unfold zoloP zoloA zoloB zoloC zoloQ
  field_simp
  ring

/-- Квадратичный множитель положителен при `x ≥ 0`. -/
theorem zolo_quad_pos (x₀ x : ℝ) (h₀ : 0 < x₀) (hx : 0 ≤ x) : 0 < zoloQ x₀ x := by
  unfold zoloQ
  have h1 : 0 ≤ (2 * x₀ + 1) * x ^ 2 := by positivity
  have h2 : 0 ≤ (4 * x₀ ^ 2 + 4 * x₀ + 1) * x := by positivity
  have h3 : 0 < 2 * x₀ * (x₀ + 1) ^ 2 := by positivity
  linarith

/-- **Нулевой переброс**: `p(x) ≤ 1` на всём `[0,1]` при любом `x₀ > 0`. -/
theorem zolo_le_one (x₀ x : ℝ) (h₀ : 0 < x₀) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    zoloP x₀ x ≤ 1 := by
  have hfac := zolo_factor x₀ x h₀
  have hden : 0 < 2 * x₀ ^ 3 * (x₀ + 1) ^ 2 := by positivity
  have hQ := zolo_quad_pos x₀ x h₀ hx0
  have h1x : 0 ≤ 1 - x := by linarith
  have hsq : 0 ≤ (x - x₀) ^ 2 := sq_nonneg _
  have hnum : 0 ≤ (1 - x) * (x - x₀) ^ 2 * zoloQ x₀ x :=
    mul_nonneg (mul_nonneg h1x hsq) hQ.le
  have hnn : 0 ≤ (1 - x) * (x - x₀) ^ 2 * zoloQ x₀ x / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2) :=
    div_nonneg hnum hden.le
  linarith

/-- Полином достигает единицы в точке `x₀`. -/
theorem zolo_eval_x0 (x₀ : ℝ) (h : 0 < x₀) : zoloP x₀ x₀ = 1 := by
  have hx₀ : x₀ ≠ 0 := ne_of_gt h
  have hx₁ : x₀ + 1 ≠ 0 := by positivity
  unfold zoloP zoloA zoloB zoloC
  field_simp
  ring

/-- Полином достигает единицы в правом конце: `p(1) = 1`. -/
theorem zolo_eval_one (x₀ : ℝ) (h : 0 < x₀) : zoloP x₀ 1 = 1 := by
  have hx₀ : x₀ ≠ 0 := ne_of_gt h
  have hx₁ : x₀ + 1 ≠ 0 := by positivity
  unfold zoloP zoloA zoloB zoloC
  field_simp
  ring

/-- При `x₀ = 1` семейство переходит в квинтику Тейлора–2: `(15/8, −10/8, 3/8)`. -/
theorem zolo_taylor2 :
    zoloA 1 = 15 / 8 ∧ zoloB 1 = -(10 / 8) ∧ zoloC 1 = 3 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zoloA; norm_num
  · unfold zoloB; norm_num
  · unfold zoloC; norm_num

end Hagi.Optimization.Zolo

