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

Практическое следствие (числа — `docs/THEORY-BOOK.md`): нулевой переброс проверен численно до
`1e−15` на сетке из 1001 точки для `x₀ ∈ {0.37, 0.5, 1, 2}`; **порог неотрицательности**
`p ≥ 0` — отдельное условие, единственный положительный корень `16x₀³ + 7x₀² − 2x₀ − 1 = 0`
равен `x₀ ≈ 0.367029487501048`: при `x₀ <` него полином уходит в минус (замер: `x₀ = 0.36` даёт
`min p = −0.0845`, `x₀ = 0.30` даёт `−1.2407`).

Неотрицательность теперь **доказана** (`P2-407`):
* `zolo_discriminant` — `4·a·c − b² = (16x₀³ + 7x₀² − 2x₀ − 1) / (4x₀⁶(x₀+1)²)` (дискриминант
  квадратичного по `u = x²` множителя `q(u) = a + b·u + c·u²`, `c > 0`).
* `zoloP_nonneg_of_threshold` — `16x₀³ + 7x₀² − 2x₀ − 1 ≥ 0 ⇒ p(x) ≥ 0` на `[0,1]`
  (дополнение до квадрата; при `x₀ = 1` это квинтика Тейлора–2).
* `zolo_threshold_root_exists` — порог существует и лежит в `(0.36, 0.37)` (IVT).
* `zolo_threshold_unique_pos` — он **единственный** положительный корень кубика.
* `zoloIterStep_mem` — шаг полярной итерации `σ_{k+1} = p(σ_k)`: при `x ∈ [0,1]`, `p(x) ≥ 0`
  имеем `0 ≤ p(x) ≤ 1`; `zolo_one_ge_self` — рост при Тейлоре-2 (`x₀ = 1`): `x ≤ p(x)`;
* `zoloIter` / `zoloIter_mem` / `zoloIter_one` — **промежуточные итерации** (P0.3):
  при `p ≥ 0` на `[0,1]` вся траектория `p^k(x)` лежит в `[0,1]` (переброса выше `1`
  нет ни на одном шаге), и `p^k(1) = 1`.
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


/-- **Дискриминантное тождество**: `4·a·c − b² = (16x₀³ + 7x₀² − 2x₀ − 1) / (4·x₀⁶·(x₀+1)²)`.
    Порог неотрицательности `p ≥ 0` на `[0,1]` — ровно этот кубик (`p = x·q(x²)`, `q` квадратичен
    с `c > 0`: `q ≥ 0` всюду ⟺ `4ac ≥ b²`). -/
theorem zolo_discriminant (x₀ : ℝ) (h : 0 < x₀) :
    4 * zoloA x₀ * zoloC x₀ - zoloB x₀ ^ 2
      = (16 * x₀ ^ 3 + 7 * x₀ ^ 2 - 2 * x₀ - 1) / (4 * x₀ ^ 6 * (x₀ + 1) ^ 2) := by
  have hx₀ : x₀ ≠ 0 := ne_of_gt h
  have hx₁ : x₀ + 1 ≠ 0 := by positivity
  unfold zoloA zoloB zoloC
  field_simp
  ring


/-- **Неотрицательность при пороге**: если кубик `16x₀³+7x₀²−2x₀−1 ≥ 0` (т.е. `x₀ ≥ x₀*`),
    то `p(x) ≥ 0` на всём `[0,1]`: `p = x·q(x²)`, `q(u) = a + b·u + c·u²` с `c > 0` и
    дискриминантом `4ac − b² ≥ 0` — дополнение до квадрата. -/
theorem zoloP_nonneg_of_threshold (x₀ x : ℝ) (h₀ : 0 < x₀)
    (hth : 0 ≤ 16 * x₀ ^ 3 + 7 * x₀ ^ 2 - 2 * x₀ - 1) (hx : 0 ≤ x) :
    0 ≤ zoloP x₀ x := by
  have hc : 0 < zoloC x₀ := by
    unfold zoloC
    apply div_pos (by linarith : (0:ℝ) < 2 * x₀ + 1)
    positivity
  have hdisc : 0 ≤ 4 * zoloA x₀ * zoloC x₀ - zoloB x₀ ^ 2 := by
    rw [zolo_discriminant x₀ h₀]
    exact div_nonneg hth (by positivity)
  have hcomp : zoloA x₀ + zoloB x₀ * x ^ 2 + zoloC x₀ * x ^ 4
      = zoloC x₀ * (x ^ 2 + zoloB x₀ / (2 * zoloC x₀)) ^ 2
        + (4 * zoloA x₀ * zoloC x₀ - zoloB x₀ ^ 2) / (4 * zoloC x₀) := by
    have hcne : zoloC x₀ ≠ 0 := ne_of_gt hc
    field_simp
    ring
  have hq : 0 ≤ zoloA x₀ + zoloB x₀ * x ^ 2 + zoloC x₀ * x ^ 4 := by
    rw [hcomp]
    apply add_nonneg
    · exact mul_nonneg hc.le (sq_nonneg _)
    · exact div_nonneg hdisc (by linarith)
  unfold zoloP
  exact mul_nonneg hx hq

/-- **Шаг итерации остаётся в `[0,1]`**: при `x ∈ [0,1]` и `p(x) ≥ 0`
    имеем `0 ≤ p(x) ≤ 1` (`p ≤ 1` — `zolo_le_one`, безусловно).
    Истинный шаг полярной итерации: `σ_{k+1} = p(σ_k)`. -/
theorem zoloIterStep_mem (x₀ x : ℝ) (h₀ : 0 < x₀) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hnn : 0 ≤ zoloP x₀ x) :
    0 ≤ zoloP x₀ x ∧ zoloP x₀ x ≤ 1 :=
  ⟨hnn, zolo_le_one x₀ x h₀ hx0 hx1⟩

/-- **Рост (Тейлор-2, `x₀ = 1`)**: на `[0,1]` имеем `x ≤ p(x)` — факторизация
    `p(x) − x = (x/8)(3x² − 7)(x² − 1) ≥ 0`; итерация `x ↦ p(x)` монотонно растёт к `1`. -/
theorem zolo_one_ge_self (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ zoloP 1 x := by
  have hdiff : zoloP 1 x - x = (x * (3 * x ^ 2 - 7) * (x ^ 2 - 1)) / 8 := by
    unfold zoloP
    rw [zolo_taylor2.1, zolo_taylor2.2.1, zolo_taylor2.2.2]
    ring
  have h1 : 3 * x ^ 2 - 7 ≤ 0 := by nlinarith [sq_nonneg x]
  have h2 : x ^ 2 - 1 ≤ 0 := by nlinarith
  have h3 : x * (3 * x ^ 2 - 7) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 h1
  have hprod : 0 ≤ x * (3 * x ^ 2 - 7) * (x ^ 2 - 1) :=
    mul_nonneg_of_nonpos_of_nonpos h3 h2
  have h4 : 0 ≤ (x * (3 * x ^ 2 - 7) * (x ^ 2 - 1)) / 8 :=
    div_nonneg hprod (by norm_num)
  linarith

/-- Итерация семейства: `zoloIter x₀ k x = p^k(x)`, где шаг — `y ↦ p(y)`. -/
noncomputable def zoloIter (x₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => zoloP x₀ (zoloIter x₀ k x)

/-- **Итерация остаётся в `[0,1]`** (при `p ≥ 0` на `[0,1]`):
    переброса выше `1` нет ни на одном шаге. -/
theorem zoloIter_mem (x₀ : ℝ) (h₀ : 0 < x₀)
    (hnn : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ zoloP x₀ y) :
    ∀ (k : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 →
      0 ≤ zoloIter x₀ k x ∧ zoloIter x₀ k x ≤ 1 := by
  intro k
  induction k with
  | zero => intro x hx0 hx1; exact ⟨hx0, hx1⟩
  | succ k ih =>
    intro x hx0 hx1
    have h := ih x hx0 hx1
    exact zoloIterStep_mem x₀ (zoloIter x₀ k x) h₀ h.1 h.2 (hnn _ h.1 h.2)

/-- **Неподвижная точка `x = 1`**: итерация, стартовавшая в `1`, остаётся в `1`. -/
theorem zoloIter_one (x₀ : ℝ) (h₀ : 0 < x₀) :
    ∀ k : ℕ, zoloIter x₀ k 1 = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [zoloIter, ih, zolo_eval_one x₀ h₀]

/-- **Порог `x₀*` существует**: кубик `16t³ + 7t² − 2t − 1` имеет корень в `(0.36, 0.37)` (IVT). -/
theorem zolo_threshold_root_exists :
    ∃ t : ℝ, 0.36 < t ∧ t < 0.37 ∧ 16 * t ^ 3 + 7 * t ^ 2 - 2 * t - 1 = 0 := by
  set f : ℝ → ℝ := fun t => 16 * t ^ 3 + 7 * t ^ 2 - 2 * t - 1 with hf
  have hcont : Continuous f := by
    have : f = fun t => 16 * t ^ 3 + 7 * t ^ 2 - 2 * t - 1 := hf
    rw [this]
    fun_prop
  have h1 : f 0.36 < 0 := by
    rw [hf]; norm_num
  have h2 : 0 < f 0.37 := by
    rw [hf]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0.36) (f 0.37) := ⟨by linarith, by linarith⟩
  have hiv := intermediate_value_Icc (show (0.36 : ℝ) ≤ 0.37 by norm_num)
    hcont.continuousOn hmem
  obtain ⟨c, hc, hfc⟩ := hiv
  refine ⟨c, ?_, ?_, hfc⟩
  · have : c ≠ 0.36 := by
      intro h; rw [h] at hfc; linarith
    apply lt_of_le_of_ne hc.1
    intro h; exact this h.symm
  · have : c ≠ 0.37 := by
      intro h; rw [h] at hfc; linarith
    exact lt_of_le_of_ne hc.2 this

/-- **Порог — единственный положительный корень**: любой положительный `t` с `f t = 0` лежит
    в `(0.36, 0.37)`. На `(0, 0.11]` имеем `f < 0`, а на `[0.11, ∞)` `f` строго возрастает. -/
theorem zolo_threshold_unique_pos :
    ∀ t : ℝ, 0 < t → 16 * t ^ 3 + 7 * t ^ 2 - 2 * t - 1 = 0 → 0.36 < t ∧ t < 0.37 := by
  intro t ht hf0
  have hlow : 16 * t ^ 3 + 7 * t ^ 2 - 2 * t - 1 = 0 → ¬ (t ≤ 0.11) := by
    intro _ hle
    have hbound : 16 * t ^ 3 + 7 * t ^ 2 - 2 * t - 1 ≤ 8.76 * t ^ 2 - 2 * t - 1 := by
      have h3 : 16 * t ^ 3 ≤ 16 * t ^ 2 * 0.11 := by
        have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
        have := mul_le_mul_of_nonneg_left hle ht0
        nlinarith
      linarith
    have hq : 8.76 * t ^ 2 - 2 * t - 1 ≤ 8.76 * 0.11 ^ 2 - 0 - 1 := by
      have : t ^ 2 ≤ 0.11 ^ 2 := by
        have h0 : 0 ≤ t := le_of_lt ht
        nlinarith
      nlinarith
    linarith [hf0]
  have hlo : 0.11 < t := by
    by_contra hle
    exact hlow hf0 (le_of_not_gt hle)
  -- на [0.11, ∞) f строго возрастает (f' = 48t² + 14t − 2 > 0)
  have hmono : ∀ a b : ℝ, 0.11 ≤ a → a < b → 16 * a ^ 3 + 7 * a ^ 2 - 2 * a - 1
      < 16 * b ^ 3 + 7 * b ^ 2 - 2 * b - 1 := by
    intro a b ha hab
    have hd : 0 < b - a := by linarith
    have hfact : (16 * b ^ 3 + 7 * b ^ 2 - 2 * b - 1) - (16 * a ^ 3 + 7 * a ^ 2 - 2 * a - 1)
        = (b - a) * (16 * (b ^ 2 + b * a + a ^ 2) + 7 * (b + a) - 2) := by ring
    have hpos : 0 < 16 * (b ^ 2 + b * a + a ^ 2) + 7 * (b + a) - 2 := by
      have h1 : 0 ≤ b * a := by nlinarith
      have h2 : 0.11 ^ 2 ≤ a ^ 2 := by nlinarith
      have h3 : 0 ≤ b ^ 2 := sq_nonneg b
      nlinarith
    have : 0 < (b - a) * (16 * (b ^ 2 + b * a + a ^ 2) + 7 * (b + a) - 2) := mul_pos hd hpos
    linarith
  obtain ⟨c, hc1, hc2, hc0⟩ := zolo_threshold_root_exists
  have htge : 0.11 ≤ t := le_of_lt hlo
  have heq : t = c := by
    rcases lt_trichotomy t c with hlt | heq | hgt
    · have := hmono t c htge hlt; linarith
    · exact heq
    · have := hmono c t (by linarith) hgt; linarith
  rw [heq]; exact ⟨hc1, hc2⟩

/-- При `x₀ = 1` полином неотрицателен на `[0,1]` (`p(x) ≥ x ≥ 0`). -/
theorem zolo_one_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ zoloP 1 x :=
  le_trans hx0 (zolo_one_ge_self x hx0 hx1)

/-- Итерация Тейлора–2 из `x ∈ [0,1]` монотонно растёт. -/
theorem zolo_one_monotone (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Monotone fun k => zoloIter 1 k x := by
  apply monotone_nat_of_le_succ
  intro k
  have hm := zoloIter_mem 1 one_pos (fun y hy0 hy1 => zolo_one_nonneg y hy0 hy1) k x hx0 hx1
  exact zolo_one_ge_self _ hm.1 hm.2

/-- **Сходимость итерации Тейлора–2 к 1**: из `x ∈ (0,1]` имеем `p^k(x) → 1`. -/
theorem zolo_one_tendsto (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Filter.Tendsto (fun k => zoloIter 1 k x) Filter.atTop (nhds 1) := by
  have hmem : ∀ k, 0 ≤ zoloIter 1 k x ∧ zoloIter 1 k x ≤ 1 :=
    fun k => zoloIter_mem 1 one_pos (fun y hy0 hy1 => zolo_one_nonneg y hy0 hy1) k x hx0.le hx1
  have hmono := zolo_one_monotone x hx0.le hx1
  have hbdd : BddAbove (Set.range (fun k => zoloIter 1 k x)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  set L : ℝ := ⨆ k, zoloIter 1 k x with hL
  have hLle : L ≤ 1 := ciSup_le (fun k => (hmem k).2)
  have hLge : x ≤ L := by
    have h0 : zoloIter 1 0 x = x := rfl
    rw [hL]
    have := le_ciSup hbdd 0
    simpa [h0] using this
  -- p(L) = L через непрерывность
  have hcont : Continuous fun y : ℝ => zoloP 1 y := by
    unfold zoloP
    have := zolo_taylor2
    rw [this.1, this.2.1, this.2.2]
    fun_prop
  have hpL : zoloP 1 L = L := by
    have h1 : Filter.Tendsto (fun k => zoloP 1 (zoloIter 1 k x)) Filter.atTop (nhds (zoloP 1 L)) :=
      (hcont.tendsto L).comp ht
    have hshift : Filter.Tendsto (fun k => zoloIter 1 (k + 1) x) Filter.atTop (nhds L) := by
      have := ht.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, hL] using this
    have h2 : (fun k => zoloP 1 (zoloIter 1 k x)) = fun k => zoloIter 1 (k + 1) x := by
      funext k; rfl
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hshift
  -- p(L) − L = L(3L²−7)(L²−1)/8 = 0 ⇒ L = 1
  have hfac : zoloP 1 L - L = (L * (3 * L ^ 2 - 7) * (L ^ 2 - 1)) / 8 := by
    unfold zoloP
    rw [zolo_taylor2.1, zolo_taylor2.2.1, zolo_taylor2.2.2]
    ring
  have hzero : L * (3 * L ^ 2 - 7) * (L ^ 2 - 1) = 0 := by
    have : (L * (3 * L ^ 2 - 7) * (L ^ 2 - 1)) / 8 = 0 := by linarith [hfac, hpL]
    linarith [this]
  have hLne : L ≠ 0 := by linarith
  have hLpos : 0 < L := by linarith
  have hlt : 3 * L ^ 2 - 7 < 0 := by nlinarith [sq_nonneg L, hLle]
  have hL2one : L ^ 2 - 1 = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 hLne
      · exact absurd h2 (ne_of_lt hlt)
    · exact h
  have hLeq : L = 1 := by nlinarith [hL2one, hLpos]
  rw [show L = 1 from hLeq] at ht
  exact ht

/-- **Ложная неподвижная точка при `x₀ = 1/2`**: `x* = √(5/8)` — неподвижная точка
    итерации `x ↦ p(x)`: `p(x*) = x*`, при `0 < x* < 1`. Факторизация
    `p(x) − x = (32x/9)(x² − 1)(x² − 5/8)`. -/
theorem zolo_half_factor (x : ℝ) :
    zoloP (1 / 2) x - x = (32 * x / 9) * (x ^ 2 - 1) * (x ^ 2 - 5 / 8) := by
  unfold zoloP zoloA zoloB zoloC
  norm_num
  ring

/-- **Ложная неподвижная точка при `x₀ = 1/2`**: `x* = √(5/8)` — неподвижная точка
    итерации `x ↦ p(x)`: `p(x*) = x*`, при `0 < x* < 1`. -/
theorem zolo_half_fixed :
    zoloP (1 / 2) (Real.sqrt (5 / 8)) = Real.sqrt (5 / 8) := by
  have h := zolo_half_factor (Real.sqrt (5 / 8))
  have hsq : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  rw [hsq] at h
  have hzero : (32 * Real.sqrt (5 / 8) / 9) * (5 / 8 - 1) * (5 / 8 - 5 / 8) = 0 := by ring
  linarith [h, hzero]

/-- **Итерация застревает**: из `x*` семейство `x₀ = 1/2` не движется никогда. -/
theorem zoloIter_half_fixed :
    ∀ k : ℕ, zoloIter (1 / 2) k (Real.sqrt (5 / 8)) = Real.sqrt (5 / 8) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change zoloP (1 / 2) (zoloIter (1 / 2) k (Real.sqrt (5 / 8))) = Real.sqrt (5 / 8)
    rw [ih]
    exact zolo_half_fixed

/-- `x*` строго внутри `(0,1)`. -/
theorem zolo_half_fixed_lt_one : Real.sqrt (5 / 8) < 1 := by
  have : (0 : ℝ) ≤ 5 / 8 := by norm_num
  have h : Real.sqrt (5 / 8) ^ 2 < 1 := by rw [Real.sq_sqrt this]; norm_num
  nlinarith [Real.sqrt_nonneg (5 / 8)]

theorem zolo_half_fixed_pos : 0 < Real.sqrt (5 / 8) :=
  Real.sqrt_pos.mpr (by norm_num)

/-- Производная `zoloP x₀` в точке `1` равна `a + 3b + 5c`. -/
theorem zoloP_hasDerivAt_one (x₀ : ℝ) :
    HasDerivAt (zoloP x₀) (zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀) 1 := by
  have hfun : (fun x => zoloP x₀ x)
      = fun x : ℝ => zoloA x₀ * x + zoloB x₀ * x ^ 3 + zoloC x₀ * x ^ 5 := by
    funext x
    unfold zoloP
    ring
  change HasDerivAt (fun x : ℝ => zoloP x₀ x)
    (zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀) 1
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => zoloA x₀ * x) (zoloA x₀) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (zoloA x₀)
  have h3 : HasDerivAt (fun x : ℝ => zoloB x₀ * x ^ 3) (zoloB x₀ * (3 * (1 : ℝ) ^ 2)) 1 :=
    (hasDerivAt_pow 3 (1 : ℝ)).const_mul (zoloB x₀)
  have h5 : HasDerivAt (fun x : ℝ => zoloC x₀ * x ^ 5) (zoloC x₀ * (5 * (1 : ℝ) ^ 4)) 1 :=
    (hasDerivAt_pow 5 (1 : ℝ)).const_mul (zoloC x₀)
  have h := (h1.add h3).add h5
  have h' := h
  have hfuneq : (((fun x : ℝ => zoloA x₀ * x) + fun x : ℝ => zoloB x₀ * x ^ 3)
      + fun x : ℝ => zoloC x₀ * x ^ 5)
      = fun x : ℝ => zoloA x₀ * x + zoloB x₀ * x ^ 3 + zoloC x₀ * x ^ 5 := by
    funext x; simp [Pi.add_apply]
  rw [hfuneq] at h' 
  have hval : zoloA x₀ + zoloB x₀ * (3 * 1 ^ 2) + zoloC x₀ * (5 * 1 ^ 4)
      = zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀ := by ring
  rw [hval] at h'
  exact h' 

/-- **Наклон в 1**: `p'(1) = (x₀−1)²·(x₀³+4x₀²+4x₀+1) / (x₀³(x₀+1)²) ≥ 0`,
    и равен нулю **только** при `x₀ = 1` (суперпритягивающая 1); при `x₀ ≠ 1` — `p'(1) > 0`. -/
theorem zoloP_deriv_one_sq (x₀ : ℝ) (h₀ : 0 < x₀) :
    zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀
      = (x₀ - 1) ^ 2 * (x₀ ^ 3 + 4 * x₀ ^ 2 + 4 * x₀ + 1) / (x₀ ^ 3 * (x₀ + 1) ^ 2) := by
  have hx₀ : x₀ ≠ 0 := ne_of_gt h₀
  have hx₁ : x₀ + 1 ≠ 0 := by positivity
  unfold zoloA zoloB zoloC
  field_simp
  ring

/-- При `x₀ = 1` (Тейлор–2): `p'(1) = 0` — суперпритягивающая неподвижная точка. -/
theorem zoloP_deriv_one_taylor2 :
    zoloA 1 + 3 * zoloB 1 + 5 * zoloC 1 = 0 := by
  rw [zoloP_deriv_one_sq 1 one_pos]
  norm_num

/-- При `x₀ = 1/2`: `p'(1) = 11/3 > 1` — 1 отталкивающая (итерация уходит к `√(5/8)`). -/
theorem zoloP_deriv_one_half :
    zoloA (1 / 2) + 3 * zoloB (1 / 2) + 5 * zoloC (1 / 2) = 11 / 3 := by
  rw [zoloP_deriv_one_sq (1 / 2) (by norm_num)]
  norm_num

/-- Кодовые `ZOLO_X0 = (0.38, 0.42, 0.6)`: наклон в 1 > 1 (1 отталкивающая). -/
theorem zoloP_deriv_one_code_x0 :
    1 < zoloA (38 / 100) + 3 * zoloB (38 / 100) + 5 * zoloC (38 / 100)
      ∧ 1 < zoloA (42 / 100) + 3 * zoloB (42 / 100) + 5 * zoloC (42 / 100)
      ∧ 1 < zoloA (6 / 10) + 3 * zoloB (6 / 10) + 5 * zoloC (6 / 10) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := zoloP_deriv_one_sq (38 / 100) (by norm_num)
    have : (1:ℝ) < (38/100 - 1)^2 * ((38/100)^3 + 4*(38/100)^2 + 4*(38/100) + 1)
        / ((38/100)^3 * (38/100 + 1)^2) := by norm_num
    linarith [h]
  · have h := zoloP_deriv_one_sq (42 / 100) (by norm_num)
    have : (1:ℝ) < (42/100 - 1)^2 * ((42/100)^3 + 4*(42/100)^2 + 4*(42/100) + 1)
        / ((42/100)^3 * (42/100 + 1)^2) := by norm_num
    linarith [h]
  · have h := zoloP_deriv_one_sq (6 / 10) (by norm_num)
    have : (1:ℝ) < (6/10 - 1)^2 * ((6/10)^3 + 4*(6/10)^2 + 4*(6/10) + 1)
        / ((6/10)^3 * (6/10 + 1)^2) := by norm_num
    linarith [h]

/-- **Факторизация `p(x) − x`**: `(1−x)·x·(x+1)·(4x₀³+3x₀²−(2x₀+1)x²) / (2x₀³(x₀+1)²)`. -/
theorem zoloP_sub_self_form (x₀ x : ℝ) (h₀ : 0 < x₀) :
    zoloP x₀ x - x
      = (1 - x) * x * (x + 1)
          * (4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * x ^ 2)
        / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2) := by
  have hx₀ : x₀ ≠ 0 := ne_of_gt h₀
  have hx₁ : x₀ + 1 ≠ 0 := by positivity
  unfold zoloP zoloA zoloB zoloC
  field_simp
  ring

/-- При `x₀ ≥ 1` скобка `4x₀³+3x₀²−(2x₀+1)x²` неотрицательна на `[0,1]`. -/
theorem zolo_bracket_nonneg (x₀ x : ℝ) (h : 1 ≤ x₀) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * x ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have h2 : (2 * x₀ + 1) * x ^ 2 ≤ 2 * x₀ + 1 := by
    have : 0 ≤ 2 * x₀ + 1 := by linarith
    nlinarith
  have h3 : 2 * x₀ + 1 ≤ 4 * x₀ ^ 3 + 3 * x₀ ^ 2 := by nlinarith [sq_nonneg (x₀ - 1), h]
  linarith

/-- **Рост при `x₀ ≥ 1`**: `x ≤ p(x)` на `[0,1]`. -/
theorem zolo_ge_self_of_ge_one (x₀ x : ℝ) (h : 1 ≤ x₀) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ zoloP x₀ x := by
  have h₀ : 0 < x₀ := by linarith
  have hfac := zoloP_sub_self_form x₀ x h₀
  have hbr := zolo_bracket_nonneg x₀ x h hx0 hx1
  have hden : 0 < 2 * x₀ ^ 3 * (x₀ + 1) ^ 2 := by positivity
  have hpos : 0 ≤ (1 - x) * x * (x + 1)
      * (4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * x ^ 2)
      / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2) := by
    apply div_nonneg _ hden.le
    have hx1' : 0 ≤ 1 - x := by linarith
    have hx1'' : 0 ≤ x + 1 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hx1' hx0) hx1'') hbr
  linarith [hfac]

/-- **Сходимость к 1 при `x₀ ≥ 1`**: из `x ∈ (0,1]` имеем `p^k(x) → 1`. -/
theorem zolo_ge_one_tendsto (x₀ x : ℝ) (hx0 : 1 ≤ x₀) (hx : 0 < x) (hx1 : x ≤ 1) :
    Filter.Tendsto (fun k => zoloIter x₀ k x) Filter.atTop (nhds 1) := by
  have h₀ : 0 < x₀ := by linarith
  have hmem : ∀ k, 0 ≤ zoloIter x₀ k x ∧ zoloIter x₀ k x ≤ 1 := by
    intro k
    induction k with
    | zero => exact ⟨hx.le, hx1⟩
    | succ k ih =>
      refine ⟨le_trans ih.1 (zolo_ge_self_of_ge_one x₀ _ hx0 ih.1 ih.2), ?_⟩
      exact zolo_le_one x₀ _ h₀ ih.1 ih.2
  have hmono : Monotone fun k => zoloIter x₀ k x := by
    apply monotone_nat_of_le_succ
    intro k
    exact zolo_ge_self_of_ge_one x₀ _ hx0 (hmem k).1 (hmem k).2
  have hbdd : BddAbove (Set.range (fun k => zoloIter x₀ k x)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  set L : ℝ := ⨆ k, zoloIter x₀ k x with hL
  have hLle : L ≤ 1 := ciSup_le (fun k => (hmem k).2)
  have hLge : x ≤ L := by
    have h0 : zoloIter x₀ 0 x = x := rfl
    rw [hL]
    have := le_ciSup hbdd 0
    simpa [h0] using this
  have hcont : Continuous fun y : ℝ => zoloP x₀ y := by
    unfold zoloP
    fun_prop
  have hpL : zoloP x₀ L = L := by
    have h1 : Filter.Tendsto (fun k => zoloP x₀ (zoloIter x₀ k x)) Filter.atTop
        (nhds (zoloP x₀ L)) := (hcont.tendsto L).comp ht
    have hshift : Filter.Tendsto (fun k => zoloIter x₀ (k + 1) x) Filter.atTop (nhds L) := by
      have := ht.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, hL] using this
    have h2 : (fun k => zoloP x₀ (zoloIter x₀ k x)) = fun k => zoloIter x₀ (k + 1) x := by
      funext k; rfl
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hshift
  -- из p(L) = L и факторизации: L = 1
  have hfac := zoloP_sub_self_form x₀ L h₀
  have hzero : (1 - L) * L * (L + 1)
      * (4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * L ^ 2) = 0 := by
    have hden : 0 < 2 * x₀ ^ 3 * (x₀ + 1) ^ 2 := by positivity
    have : (1 - L) * L * (L + 1)
        * (4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * L ^ 2)
        / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2) = 0 := by linarith
    exact (div_eq_zero_iff.mp this).resolve_right hden.ne'
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hL1pos : 0 < L + 1 := by linarith
  have hbr : 0 < 4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * L ^ 2 := by
    have hgt : 0 < 4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) := by nlinarith [hx0]
    have hL2 : L ^ 2 ≤ 1 := by nlinarith
    have h2x : 0 ≤ 2 * x₀ + 1 := by linarith
    have hmul : (2 * x₀ + 1) * L ^ 2 ≤ 2 * x₀ + 1 := by nlinarith [hL2, h2x]
    linarith
  have hLone : L = 1 := by
    rcases mul_eq_zero.mp hzero with ha | hb
    · rcases mul_eq_zero.mp ha with ha1 | ha2
      · rcases mul_eq_zero.mp ha1 with ha3 | ha4
        · linarith
        · exact absurd ha4 hLne
      · exact absurd ha2 (ne_of_gt hL1pos)
    · exact absurd hb (ne_of_gt hbr)
  rw [show L = 1 from hLone] at ht
  exact ht

/-- **Кубическая ошибка Тейлора–2**: `1 − p(x) = (1−x)³·(3x²+9x+8)/8`. -/
theorem zolo_one_error_cubic (x : ℝ) :
    1 - zoloP 1 x = (1 - x) ^ 3 * (3 * x ^ 2 + 9 * x + 8) / 8 := by
  unfold zoloP
  rw [zolo_taylor2.1, zolo_taylor2.2.1, zolo_taylor2.2.2]
  ring

/-- **Кубическая скорость сходимости**: на `[0,1]` ошибка `e_k = 1 − p^k(x)` даёт
    `e_{k+1} ≤ (5/2)·e_k³` (`3x²+9x+8 ≤ 20`). -/
theorem zolo_one_error_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - zoloP 1 x ≤ (5 / 2 : ℝ) * (1 - x) ^ 3 := by
  rw [zolo_one_error_cubic x]
  have hcub : 0 ≤ (1 - x) ^ 3 := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  have hq : 3 * x ^ 2 + 9 * x + 8 ≤ 20 := by nlinarith [sq_nonneg x]
  have : (1 - x) ^ 3 * (3 * x ^ 2 + 9 * x + 8) / 8 ≤ (1 - x) ^ 3 * 20 / 8 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hq hcub
  linarith [this]

/-- **Ошибка итерации кубически мала**: `1 − p^{k+1}(x) ≤ (5/2)(1 − p^k(x))³`. -/
theorem zolo_one_error_iter_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - zoloIter 1 (k + 1) x ≤ (5 / 2 : ℝ) * (1 - zoloIter 1 k x) ^ 3 := by
  have hm := zoloIter_mem 1 one_pos (fun y hy0 hy1 => zolo_one_nonneg y hy0 hy1) k x hx0 hx1
  have : zoloIter 1 (k + 1) x = zoloP 1 (zoloIter 1 k x) := rfl
  rw [this]
  exact zolo_one_error_le _ hm.1 hm.2

/-- **Квадратичное сжатие при малой ошибке**: если `1 − x ≤ 2/5`, то
    `1 − p(x) ≤ (1 − x)²` — ошибка возводится в квадрат. -/
theorem zolo_one_error_contract (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hsmall : 1 - x ≤ 2 / 5) :
    1 - zoloP 1 x ≤ (1 - x) ^ 2 := by
  have h := zolo_one_error_le x hx0 hx1
  have e0 : 0 ≤ 1 - x := by linarith
  have h3 : (5 / 2 : ℝ) * (1 - x) ^ 3 ≤ (1 - x) ^ 2 := by
    nlinarith [e0, hsmall, sq_nonneg (1 - x)]
  linarith

/-- **Ложная неподвижная точка** при `x₀ < 1`: `s = √((4x₀³+3x₀²)/(2x₀+1))` — `p(s) = s`
    (обобщение `zolo_half_fixed` на произвольный `x₀`). -/
theorem zolo_spurious_fixed (x₀ : ℝ) (h₀ : 0 < x₀) :
    zoloP x₀ (Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)))
      = Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)) := by
  set s := Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1))
  have hq : 0 ≤ (4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1) := by positivity
  have hs2 : s ^ 2 = (4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1) := Real.sq_sqrt hq
  have hbr : 4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * s ^ 2 = 0 := by
    rw [hs2]
    have h1 : 0 < 2 * x₀ + 1 := by linarith
    field_simp
    ring
  have hfac := zoloP_sub_self_form x₀ s h₀
  have hzero : (1 - s) * s * (s + 1)
      * (4 * x₀ ^ 3 + 3 * x₀ ^ 2 - (2 * x₀ + 1) * s ^ 2)
      / (2 * x₀ ^ 3 * (x₀ + 1) ^ 2) = 0 := by
    rw [hbr]; ring
  linarith [hfac, hzero]

/-- Если `x₀ < 1` и `4x₀³+3x₀² < 2x₀+1`, то ложная точка лежит в `(0,1)`. -/
theorem zolo_spurious_mem (x₀ : ℝ) (h₀ : 0 < x₀) (h : 4 * x₀ ^ 3 + 3 * x₀ ^ 2 < 2 * x₀ + 1) :
    0 < Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)) ∧
    Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)) < 1 := by
  have hq : 0 < (4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1) := by
    apply div_pos _ (by linarith)
    nlinarith [sq_pos_of_pos h₀]
  refine ⟨Real.sqrt_pos.mpr hq, ?_⟩
  rw [Real.sqrt_lt' one_pos]
  have hden : 0 < 2 * x₀ + 1 := by linarith
  rw [div_lt_iff₀ hden]
  linarith

/-- **Стагнация**: из ложной точки итерация `p^k` не выходит. -/
theorem zoloIter_spurious_fixed (x₀ : ℝ) (h₀ : 0 < x₀) (k : ℕ) :
    zoloIter x₀ k (Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)))
      = Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change zoloP x₀ (zoloIter x₀ k _) = _
    rw [ih]
    exact zolo_spurious_fixed x₀ h₀

/-- Кодовые значения `ZOLO_X0 = (19/50, 21/50, 3/5)` из `HAGI_v2/hagi/base/trunk_ops.py:307`
    все `< 1` и удовлетворяют условию ложной точки — притягивают внутрь `(0,1)`. -/
theorem zolo_code_x0_spurious :
    (4 * (19 / 50 : ℝ) ^ 3 + 3 * (19 / 50) ^ 2 < 2 * (19 / 50) + 1) ∧
    (4 * (21 / 50 : ℝ) ^ 3 + 3 * (21 / 50) ^ 2 < 2 * (21 / 50) + 1) ∧
    (4 * (3 / 5 : ℝ) ^ 3 + 3 * (3 / 5) ^ 2 < 2 * (3 / 5) + 1) := by
  norm_num

/-- **Порог Zolo**: `4x₀³+3x₀²−2x₀−1 = (x₀+1)(4x₀²−x₀−1)` — условие ложной точки
    и условие `p'(1) > 1` совпадают. -/
theorem zolo_threshold_factor (x₀ : ℝ) :
    4 * x₀ ^ 3 + 3 * x₀ ^ 2 - 2 * x₀ - 1 = (x₀ + 1) * (4 * x₀ ^ 2 - x₀ - 1) := by
  ring

/-- При `x₀ ≥ 1`: `p'(1) < 1` — единица притягивает (в отличие от `x₀ < 0.64`, где `p'(1) > 1`). -/
theorem zolo_deriv_one_lt_one_of_one_le (x₀ : ℝ) (h : 1 ≤ x₀) :
    zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀ < 1 := by
  have h₀ : 0 < x₀ := by linarith
  have hsq := zoloP_deriv_one_sq x₀ h₀
  have hden : 0 < x₀ ^ 3 * (x₀ + 1) ^ 2 := by positivity
  -- num = (x₀−1)²(x₀³+4x₀²+4x₀+1); den − num = (x₀+1)(4x₀²−x₀−1)
  have hd : x₀ ^ 3 * (x₀ + 1) ^ 2
      - (x₀ - 1) ^ 2 * (x₀ ^ 3 + 4 * x₀ ^ 2 + 4 * x₀ + 1)
      = (x₀ + 1) * (4 * x₀ ^ 2 - x₀ - 1) := by ring
  have hpos : 0 < (x₀ + 1) * (4 * x₀ ^ 2 - x₀ - 1) := by
    have h1 : 0 < x₀ + 1 := by linarith
    have h2 : 0 < 4 * x₀ ^ 2 - x₀ - 1 := by nlinarith
    exact mul_pos h1 h2
  have hlt : (x₀ - 1) ^ 2 * (x₀ ^ 3 + 4 * x₀ ^ 2 + 4 * x₀ + 1)
      < x₀ ^ 3 * (x₀ + 1) ^ 2 := by linarith
  rw [hsq, div_lt_one hden]
  exact hlt

/-- Ниже порога: `x₀ < (1+√17)/8` ⇒ `p'(1) > 1` (единица отталкивающая). -/
theorem zolo_deriv_one_gt_one_of_lt (x₀ : ℝ) (h₀ : 0 < x₀)
    (h : 4 * x₀ ^ 2 - x₀ - 1 < 0) :
    1 < zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀ := by
  have hsq := zoloP_deriv_one_sq x₀ h₀
  have hden : 0 < x₀ ^ 3 * (x₀ + 1) ^ 2 := by positivity
  have hd : x₀ ^ 3 * (x₀ + 1) ^ 2
      - (x₀ - 1) ^ 2 * (x₀ ^ 3 + 4 * x₀ ^ 2 + 4 * x₀ + 1)
      = (x₀ + 1) * (4 * x₀ ^ 2 - x₀ - 1) := by ring
  have hneg : (x₀ + 1) * (4 * x₀ ^ 2 - x₀ - 1) < 0 := by
    have h1 : 0 < x₀ + 1 := by linarith
    nlinarith
  have hlt : x₀ ^ 3 * (x₀ + 1) ^ 2
      < (x₀ - 1) ^ 2 * (x₀ ^ 3 + 4 * x₀ ^ 2 + 4 * x₀ + 1) := by linarith
  rw [hsq, one_lt_div hden]
  exact hlt

/-- **Корень порога**: `x₀* = (1 + √17)/8` — граница между «сходится к 1» и «ложная точка». -/
theorem zolo_threshold_root :
    4 * ((1 + Real.sqrt 17) / 8) ^ 2 - (1 + Real.sqrt 17) / 8 - 1 = 0 := by
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h : ((1 + Real.sqrt 17) / 8) ^ 2 = (1 + 2 * Real.sqrt 17 + 17) / 64 := by
    rw [div_pow, add_sq, hsq]; norm_num
  rw [h]; ring

/-- Граница `x₀* > 0`. -/
theorem zolo_threshold_root_pos : 0 < (1 + Real.sqrt 17) / 8 := by
  have : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- **Фаза порога**: `0 < x₀ < x₀*` ⇒ `p'(1) > 1` и есть ложная точка в `(0,1)`. -/
theorem zolo_below_threshold (x₀ : ℝ) (h₀ : 0 < x₀) (h : x₀ < (1 + Real.sqrt 17) / 8) :
    1 < zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀ ∧
    0 < Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)) ∧
    Real.sqrt ((4 * x₀ ^ 3 + 3 * x₀ ^ 2) / (2 * x₀ + 1)) < 1 := by
  have hq : 4 * x₀ ^ 2 - x₀ - 1 < 0 := by
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    set r₂ := (1 + Real.sqrt 17) / 8
    set r₁ := (1 - Real.sqrt 17) / 8
    have hs17 : (1:ℝ) < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17, hsq]
    have hr1 : r₁ < 0 := by simp only [r₁]; linarith
    have hfac : 4 * x₀ ^ 2 - x₀ - 1 = 4 * (x₀ - r₂) * (x₀ - r₁) := by
      simp only [r₁, r₂]; field_simp; nlinarith [hsq]
    rw [hfac]
    have h1 : x₀ - r₂ < 0 := by linarith
    have h2 : 0 < x₀ - r₁ := by linarith
    nlinarith
  have hcond : 4 * x₀ ^ 3 + 3 * x₀ ^ 2 < 2 * x₀ + 1 := by
    have := zolo_threshold_factor x₀
    nlinarith [h₀]
  exact ⟨zolo_deriv_one_gt_one_of_lt x₀ h₀ hq, zolo_spurious_mem x₀ h₀ hcond⟩

/-- Грамова карта шага Тейлора–2: `m(x) = x·q(x)²`, `q(t) = 15/8 − (5/4)t + (3/8)t²`
    (то же, что `p(√x)²` при `p = zoloP 1`). -/
noncomputable def gramMap (x : ℝ) : ℝ :=
  x * (15 / 8 - (5 / 4) * x + (3 / 8) * x ^ 2) ^ 2

/-- `m(x) = p(√x)²`. -/
theorem gramMap_eq_sq (x : ℝ) (h : 0 ≤ x) :
    gramMap x = (zoloP 1 (Real.sqrt x)) ^ 2 := by
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt h
  unfold gramMap zoloP zoloA zoloB zoloC
  rw [← hs]
  norm_num
  ring

/-- `m(0) = 0`. -/
theorem gramMap_zero : gramMap 0 = 0 := by
  simp [gramMap]

/-- Из `x ∈ [0,1]` — `m(x) ≤ 1` (нет переброса). -/
theorem gramMap_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : gramMap x ≤ 1 := by
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  have hp := zolo_le_one 1 (Real.sqrt x) one_pos hs0 hs1
  rw [gramMap_eq_sq x h0]
  have h2 : (zoloP 1 (Real.sqrt x)) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (zolo_one_nonneg (Real.sqrt x) hs0 hs1) hp 2
  simpa using h2

/-- **Итерация грамовой карты**: `m^k(x) = p^k(√x)²`. -/
theorem gramMap_iter_eq (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    (gramMap^[k]) x = (zoloIter 1 k (Real.sqrt x)) ^ 2 := by
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, zoloIter]; rw [Real.sq_sqrt h0]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, gramMap_eq_sq _ (sq_nonneg _)]
    have hmem := zoloIter_mem 1 one_pos
      (fun y hy0 hy1 => zolo_one_nonneg y hy0 hy1) k (Real.sqrt x) hs0 hs1
    rw [Real.sqrt_sq hmem.1]
    rfl

/-- **Предел грамовой итерации**: при `x ∈ (0,1]` — `m^k(x) → 1`. -/
theorem gramMap_iter_tendsto (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) :
    Filter.Tendsto (fun k => (gramMap^[k]) x) Filter.atTop (nhds 1) := by
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr h0
  have h := zolo_one_tendsto (Real.sqrt x) hspos hs1
  have h2 : Filter.Tendsto (fun k => (zoloIter 1 k (Real.sqrt x)) ^ 2)
      Filter.atTop (nhds (1 ^ 2)) := h.pow 2
  have hrew : (fun k => (gramMap^[k]) x)
      = fun k => (zoloIter 1 k (Real.sqrt x)) ^ 2 := by
    funext k; exact gramMap_iter_eq x h0.le h1 k
  simpa [hrew] using h2

/-- `p'(1) = 0` **только** при `x₀ = 1` (единственная суперпритягивающая точка семейства). -/
theorem zoloP_deriv_one_eq_zero_iff (x₀ : ℝ) (h₀ : 0 < x₀) :
    zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀ = 0 ↔ x₀ = 1 := by
  rw [zoloP_deriv_one_sq x₀ h₀, div_eq_zero_iff]
  have hden : x₀ ^ 3 * (x₀ + 1) ^ 2 ≠ 0 := by positivity
  have hc : 0 < x₀ ^ 3 + 4 * x₀ ^ 2 + 4 * x₀ + 1 := by positivity
  constructor
  · rintro (h | h)
    · have h2 : (x₀ - 1) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h with h1 | h1
        · exact h1
        · exact absurd h1 (ne_of_gt hc)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      linarith
    · exact absurd h hden
  · intro h; subst h; simp

/-- При `x₀ ≥ 1`: `0 ≤ p'(1) < 1` (единица притягивает; равенство `p'(1) = 0` — только `x₀ = 1`). -/
theorem zolo_deriv_one_mem (x₀ : ℝ) (h : 1 ≤ x₀) :
    0 ≤ zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀
      ∧ zoloA x₀ + 3 * zoloB x₀ + 5 * zoloC x₀ < 1 := by
  have h₀ : 0 < x₀ := by linarith
  refine ⟨?_, zolo_deriv_one_lt_one_of_one_le x₀ h⟩
  rw [zoloP_deriv_one_sq x₀ h₀]
  have hden : 0 < x₀ ^ 3 * (x₀ + 1) ^ 2 := by positivity
  have hc : 0 < x₀ ^ 3 + 4 * x₀ ^ 2 + 4 * x₀ + 1 := by positivity
  exact div_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt hc)) (le_of_lt hden)


end Hagi.Optimization.Zolo

