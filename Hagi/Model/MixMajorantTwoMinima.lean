/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# MixMajorantTwoMinima — min-мажоранта шага имеет два локальных минимума

`certified_step` (HAGI_v2) минимизирует `g(η) = Σ_b min(f_b(η), h_b(η)) + 2η²ρD²`,
где `f_b` — ветвь Беннетта, `h_b(η) = −ηA_b + Q_bη²` — квадратичная ветвь, и ищет
корень `g′` бисекцией на `[0, η_cert]`, допуская, что корень единственный
(THEORY_ALIGNMENT: «единственность корня min-мажоранты с якорным членом — допущение,
теоремой не покрыто»).

Здесь доказано, что допущение неверно. Если ветви склеены в `η₁` (слева меньше `f`,
справа меньше `h`) и минимум `h` лежит правее склейки, то `min(f, h)` строго убывает
на `[η₁, A/(2Q)]` (`right_branch_decreases`) и её значение в `A/(2Q)` строго меньше
значения в склейке (`right_min_below_glue`). Вместе с корнем `f′` левее склейки это
даёт два локальных минимума; численный пример с круглыми константами:
`A = 1/5`, `V = 1/10`, `M = 5/2`, `Q = 1/10` — минимумы в `η₁ ≈ 0.717` (`g ≈ −0.092`)
и в `η = 1` (`g = −0.1`), потеря 8 % гарантируемого убывания.
-/

namespace Hagi.Model.MixMajorantTwoMinima

open Real

/-- **Правый минимум min-мажоранты строго ниже значения в склейке.** Пусть ветви
`f` и `h(η) = −A·η + Q·η²` склеены в `η₁` (`f η₁ = h η₁`), `A, Q > 0`, и минимум
квадратичной ветви `η* = A/(2Q)` лежит правее склейки. Тогда
`min(f,h)(η*) = h(η*) < h(η₁)`: у мажоранты есть стационарная точка `η*` правее
склейки со значением строго меньше, чем в склейке. Вместе с корнем `f′` левее
склейки это даёт два локальных минимума. -/
theorem right_min_below_glue {f : ℝ → ℝ} {A Q η₁ : ℝ} (hA : 0 < A) (hQ : 0 < Q)
    (hglue : f η₁ = -A * η₁ + Q * η₁ ^ 2) (hord : η₁ < A / (2 * Q)) :
    min (f (A / (2 * Q))) (-A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2)
      < min (f η₁) (-A * η₁ + Q * η₁ ^ 2) := by
  have hstar : -A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2 = -(A ^ 2) / (4 * Q) := by
    field_simp
    ring
  have hdiff : (-(A ^ 2) / (4 * Q)) < -A * η₁ + Q * η₁ ^ 2 := by
    have hne : η₁ - A / (2 * Q) ≠ 0 := sub_ne_zero.2 (ne_of_lt hord)
    have hpos : 0 < Q * (η₁ - A / (2 * Q)) ^ 2 := mul_pos hQ (sq_pos_of_ne_zero hne)
    have key : -A * η₁ + Q * η₁ ^ 2 - (-(A ^ 2) / (4 * Q)) = Q * (η₁ - A / (2 * Q)) ^ 2 := by
      field_simp
      ring
    linarith
  rw [hglue, hstar, min_self]
  apply min_lt_iff.2
  exact Or.inr hdiff
/-- **Правая ветвь убывает до своего минимума.** Если правее склейки `η₁` меньше
квадратичная ветвь `h(η) = −A·η + Q·η²` (`A, Q > 0`), а в склейке `h η₁ ≤ f η₁`,
то `min(f, h)` строго убывает на `[η₁, A/(2Q)]`. Вместе с возрастанием левой
ветви (корень `f′` левее склейки) это даёт у мажоранты **два локальных минимума**:
бисекция по знаку производной может сойтись к левому, а не к глобальному. -/
theorem right_branch_decreases {f : ℝ → ℝ} {A Q η₁ : ℝ} (hA : 0 < A) (hQ : 0 < Q)
    (hless : ∀ η, η₁ < η → -A * η + Q * η ^ 2 < f η)
    (hglue : -A * η₁ + Q * η₁ ^ 2 ≤ f η₁)
    {x y : ℝ} (hx : η₁ ≤ x) (hxy : x < y) (hymax : y ≤ A / (2 * Q)) :
    min (f y) (-A * y + Q * y ^ 2) < min (f x) (-A * x + Q * x ^ 2) := by
  have hy1 : η₁ < y := lt_of_le_of_lt hx hxy
  have hfy : -A * y + Q * y ^ 2 < f y := hless y hy1
  have hmin_y : min (f y) (-A * y + Q * y ^ 2) = -A * y + Q * y ^ 2 := min_eq_right hfy.le
  have hxs : x < A / (2 * Q) := lt_of_lt_of_le hxy hymax
  have h1 : Q * (x + y) < A := by
    have h2 : x + y < 2 * (A / (2 * Q)) := by linarith
    calc Q * (x + y) < Q * (2 * (A / (2 * Q))) := mul_lt_mul_of_pos_left h2 hQ
      _ = A := by field_simp
  have hdec : -A * y + Q * y ^ 2 < -A * x + Q * x ^ 2 := by
    have hkey : (-A * x + Q * x ^ 2) - (-A * y + Q * y ^ 2) = (y - x) * (A - Q * (x + y)) := by ring
    have hpos : 0 < (y - x) * (A - Q * (x + y)) := mul_pos (sub_pos.2 hxy) (sub_pos.2 h1)
    linarith
  have hmin_x : -A * y + Q * y ^ 2 < min (f x) (-A * x + Q * x ^ 2) := by
    by_cases hc : x = η₁
    · subst hc
      exact (lt_min_iff).2 ⟨by linarith, hdec⟩
    · have hx1 : η₁ < x := lt_of_le_of_ne hx (Ne.symm hc)
      have : -A * x + Q * x ^ 2 < f x := hless x hx1
      rw [min_eq_right this.le]
      exact hdec
  rw [hmin_y]
  exact hmin_x
/-- **Гарантия по значению для процедуры «сетка + локальный спуск».** Пусть `s` —
непустой конечный набор узлов, `b` — лучший узел (`g b ≤ g x` для всех узлов `x`),
и процедура вернула `e` со значением не выше `g b` (шаг 3 из 21v: сравнить
результат локального спуска с лучшим узлом и взять меньшее). Тогда результат
не хуже любого узла сетки. -/
theorem grid_value_guarantee {g : ℝ → ℝ} {s : Finset ℝ} {b : ℝ} (_hb : b ∈ s)
    (hbest : ∀ x ∈ s, g b ≤ g x) (e : ℝ) (h : g e ≤ g b) : ∀ x ∈ s, g e ≤ g x := by
  intro x hx
  exact le_trans h (hbest x hx)
/-- **Точность, когда глобальный минимум лежит на сетке:** если `b` — лучший узел и
`g b` не превосходит `g η` для всех `η`, то процедура возвращает глобально
оптимальное значение. -/
theorem grid_exact_on_node {g : ℝ → ℝ} {s : Finset ℝ} {b : ℝ} (_hb : b ∈ s)
    (_hbest : ∀ x ∈ s, g b ≤ g x) (hstar : ∀ η, g b ≤ g η) (e : ℝ) (h : g e ≤ g b) :
    ∀ η, g e ≤ g η := fun η => le_trans h (hstar η)

/-- **Минимум липшицевых ветвей липшицев** (с константой `max K₁ K₂`): излом
в точке склейки не портит оценку. Прямое следствие `LipschitzWith.min`. -/
theorem mix_lipschitz {f h : ℝ → ℝ} {Kf Kh : NNReal} (hf : LipschitzWith Kf f)
    (hh : LipschitzWith Kh h) : LipschitzWith (max Kf Kh) fun η => min (f η) (h η) :=
  hf.min hh
/-- **Оценка сетки для липшицевой мажоранты:** если `g` `K`-липшицева и точка `x`
отстоит от `η*` не более чем на половину шага сетки `s/2` (`s ≥ 0`), то
`g x ≤ g η* + K·s/2`: лучший узел сетки проигрывает глобальному минимуму
не более `K·s/2`. -/
theorem grid_lipschitz_bound {g : ℝ → ℝ} {K : NNReal} {s es x : ℝ} (_hs : 0 ≤ s)
    (hg : LipschitzWith K g) (hnear : |x - es| ≤ s / 2) :
    g x ≤ g es + (K : ℝ) * s / 2 := by
  have hdist : dist (g x) (g es) ≤ K * dist x es := (lipschitzWith_iff_dist_le_mul.1 hg) x es
  rw [Real.dist_eq, Real.dist_eq] at hdist
  have : g x - g es ≤ (K : ℝ) * (s / 2) := by
    calc g x - g es ≤ |g x - g es| := le_abs_self _
      _ ≤ (↑K : ℝ) * |x - es| := by exact_mod_cast hdist
      _ ≤ (K : ℝ) * (s / 2) := mul_le_mul_of_nonneg_left hnear K.2
  linarith

/-- **Глобальный минимум min-мажоранты — минимум двух ветвей, без сетки и бисекции.**
Пусть `h(η) = −Aη + Qη²` (`Q > 0`) с глобальным минимумом в `η_h = A/(2Q)`,
`η_f` — аргминимум `f` на рассматриваемой области (`∀η, f η_f ≤ f η`). Тогда
`g(η) = min(f η, h η)` для любого `η` не меньше `min(g η_f, g η_h)`: достаточно
сравнить **два** кандидата. Бисекция по знаку `g′` (предполагающая унимодальность)
может сойтись к левому минимуму (`right_branch_decreases`) — эта теорема даёт
точную замену: выбор из двух ветвей. -/
theorem two_branch_min {f : ℝ → ℝ} {A Q ef : ℝ} (hQ : 0 < Q)
    (hf : ∀ η, f ef ≤ f η) :
    ∀ η, min (min (f ef) (-A * ef + Q * ef ^ 2))
        (min (f (A / (2 * Q))) (-A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2))
      ≤ min (f η) (-A * η + Q * η ^ 2) := by
  intro η
  have hh : -A ^ 2 / (4 * Q) ≤ -A * η + Q * η ^ 2 := by
    have h1 : 0 ≤ Q * (η - A / (2 * Q)) ^ 2 := mul_nonneg hQ.le (sq_nonneg _)
    have h2 : -A * η + Q * η ^ 2 - -A ^ 2 / (4 * Q) = Q * (η - A / (2 * Q)) ^ 2 := by
      field_simp
      ring
    linarith
  have hstar : -A ^ 2 / (4 * Q) = -A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2 := by
    field_simp
    ring
  have hlef : min (min (f ef) (-A * ef + Q * ef ^ 2))
        (min (f (A / (2 * Q))) (-A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2)) ≤ f η :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (hf η))
  have hleh : min (min (f ef) (-A * ef + Q * ef ^ 2))
        (min (f (A / (2 * Q))) (-A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2))
      ≤ -A * η + Q * η ^ 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (le_of_eq hstar.symm) hh))
  refine le_min ?_ ?_
  · exact hlef
  · exact hleh

/-- **Квадратичная ветвь убывает до своего минимума:** `x ≤ y ≤ A/(2Q)` ⇒
`h(y) ≤ h(x)` для `h(η) = −Aη + Qη²` (неотрицательность `x` не нужна). -/
theorem quad_branch_antitone {A Q x y : ℝ} (hQ : 0 < Q) (hxy : x ≤ y)
    (hy : y ≤ A / (2 * Q)) : -A * y + Q * y ^ 2 ≤ -A * x + Q * x ^ 2 := by
  have hy2 : Q * (2 * y) ≤ A := by
    have h1 : y * (2 * Q) ≤ A := (le_div_iff₀ (show (0:ℝ) < 2 * Q by linarith)).1 hy
    have h2 : Q * (2 * y) = y * (2 * Q) := by ring
    rw [h2]
    exact h1
  have hq : Q * (x + y) ≤ A := by
    calc Q * (x + y) ≤ Q * (2 * y) := by
          have h2 : x + y ≤ 2 * y := by linarith
          exact mul_le_mul_of_nonneg_left h2 hQ.le
      _ ≤ A := hy2
  have hdiff : (-A * x + Q * x ^ 2) - (-A * y + Q * y ^ 2) = (y - x) * (A - Q * (x + y)) := by
    ring
  have hpos : 0 ≤ (y - x) * (A - Q * (x + y)) := mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hq)
  linarith

/-- **Квадратичная ветвь не меньше своего глобального минимума** в `A/(2Q)`. -/
theorem quad_branch_ge_min {A Q η : ℝ} (hQ : 0 < Q) :
    -A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2 ≤ -A * η + Q * η ^ 2 := by
  have h1 : 0 ≤ Q * (η - A / (2 * Q)) ^ 2 := mul_nonneg hQ.le (sq_nonneg _)
  have h2 : -A * η + Q * η ^ 2 - -A ^ 2 / (4 * Q) = Q * (η - A / (2 * Q)) ^ 2 := by
    field_simp
    ring
  have hstar : -A * (A / (2 * Q)) + Q * (A / (2 * Q)) ^ 2 = -A ^ 2 / (4 * Q) := by
    field_simp
    ring
  rw [hstar]
  linarith

/-- **Ограниченная версия с клипом (как в коде: `η_Q ← min η_Q η_cert`).** На
допустимой области `[0, c]` глобальный минимум `min(f, h)` — минимум двух
кандидатов: `ef` (лучший локальный спуск по `f` на области) и клипутый явный
минимум квадратичной ветви `min (A/(2Q)) c`. Клип безопасен в обоих случаях:
если `c ≤ A/(2Q)`, то `e_Q = c ≥ η` и `h` убывает; если `A/(2Q) ≤ c`, то
`e_Q = A/(2Q)` — глобальный минимум `h`. -/
theorem two_branch_min_clipped {f : ℝ → ℝ} {A Q ef c : ℝ} (hQ : 0 < Q)
    (hf : ∀ η ∈ Set.Icc 0 c, f ef ≤ f η) (η : ℝ) (hη : η ∈ Set.Icc 0 c) :
    min (min (f ef) (-A * ef + Q * ef ^ 2))
      (min (f (min (A / (2 * Q)) c))
        (-A * (min (A / (2 * Q)) c) + Q * (min (A / (2 * Q)) c) ^ 2))
      ≤ min (f η) (-A * η + Q * η ^ 2) := by
  have hηc : η ≤ c := hη.2
  have hle1 : min (min (f ef) (-A * ef + Q * ef ^ 2))
      (min (f (min (A / (2 * Q)) c))
        (-A * (min (A / (2 * Q)) c) + Q * (min (A / (2 * Q)) c) ^ 2)) ≤ f η :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (hf η hη))
  have hle2 : min (min (f ef) (-A * ef + Q * ef ^ 2))
      (min (f (min (A / (2 * Q)) c))
        (-A * (min (A / (2 * Q)) c) + Q * (min (A / (2 * Q)) c) ^ 2))
      ≤ -A * η + Q * η ^ 2 := by
    refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    rcases le_total c (A / (2 * Q)) with h | h
    · rw [min_eq_right h]
      exact quad_branch_antitone hQ hηc h
    · rw [min_eq_left h]
      exact le_trans (quad_branch_ge_min hQ (η := η)) le_rfl
  exact le_min hle1 hle2

end Hagi.Model.MixMajorantTwoMinima
