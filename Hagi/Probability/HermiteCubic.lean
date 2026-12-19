import Mathlib.Tactic

/-!
# Кубическая интерполяция Эрмита на `[0, 1]`: базисные функции

Ядро доказательства KM-KL (трёхточечный мажорант через кубический интерполянт
Эрмита–Лагранжа): для `f` с данными `f(0), f'(0), f(1), f'(1)` интерполянт

`p(x) = f(0)·h₀₀(x) + f'(0)·h₁₀(x) + f(1)·h₀₁(x) + f'(1)·h₁₁(x)`

с базисом `h₀₀ = 2x³ − 3x² + 1`, `h₁₀ = x³ − 2x² + x`,
`h₀₁ = −2x³ + 3x²`, `h₁₁ = x³ − x²` воспроизводит значения и производные в узлах.
Единственность: разность двух таких многочленов имеет степень ≤ 3 и двойные корни
в `0` и в `1`; ключевая лемма — `c·x²(x−1)²` имеет степень ≤ 3 только при `c = 0`
(делимость разности на `x²(x−1)²`, т.е. теорема Ролля, здесь не формализована).

Формализовано: условия интерполяции (значения и производные в `0` и `1`) и ключевая
лемма единственности.
-/

namespace Hagi.Probability.HermiteCubic

/-- Базис Эрмита: значение в `0`. -/
def h00 (x : ℝ) : ℝ := 2 * x ^ 3 - 3 * x ^ 2 + 1

/-- Базис Эрмита: производная в `0`. -/
def h10 (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2 + x

/-- Базис Эрмита: значение в `1`. -/
def h01 (x : ℝ) : ℝ := -2 * x ^ 3 + 3 * x ^ 2

/-- Базис Эрмита: производная в `1`. -/
def h11 (x : ℝ) : ℝ := x ^ 3 - x ^ 2

/-- Интерполянт Эрмита по данным `(y₀, d₀, y₁, d₁)`. -/
def interp (y₀ d₀ y₁ d₁ : ℝ) (x : ℝ) : ℝ :=
  y₀ * h00 x + d₀ * h10 x + y₁ * h01 x + d₁ * h11 x

theorem h00_deriv (x : ℝ) : HasDerivAt h00 (6 * x ^ 2 - 6 * x) x := by
  unfold h00
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    convert (hasDerivAt_id x).pow 3 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  convert (h3.const_mul 2).sub (h2.const_mul 3) |>.add_const 1 using 1 <;> (try (funext y <;> simp)) <;> ring

theorem h10_deriv (x : ℝ) : HasDerivAt h10 (3 * x ^ 2 - 4 * x + 1) x := by
  unfold h10
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    convert (hasDerivAt_id x).pow 3 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  convert (h3.sub (h2.const_mul 2)).add (hasDerivAt_id x) using 1 <;> (try (funext y <;> simp)) <;> ring

theorem h01_deriv (x : ℝ) : HasDerivAt h01 (-6 * x ^ 2 + 6 * x) x := by
  unfold h01
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    convert (hasDerivAt_id x).pow 3 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  convert (h3.const_mul (-2)).add (h2.const_mul 3) using 1 <;> (try (funext y <;> simp)) <;> ring

theorem h11_deriv (x : ℝ) : HasDerivAt h11 (3 * x ^ 2 - 2 * x) x := by
  unfold h11
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    convert (hasDerivAt_id x).pow 3 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> (try (ext y <;> simp [Pi.pow_apply, Function.id_def] <;> ring)) <;> (try (simp [Pi.pow_apply, Function.id_def] <;> ring))
  convert h3.sub (h2) using 1 <;> (try (funext y <;> simp)) <;> ring

/-- Интерполянт воспроизводит значение и производную в `0`: `p(0) = y₀`, `p'(0) = d₀`. -/
theorem interp_zero (y₀ d₀ y₁ d₁ : ℝ) :
    interp y₀ d₀ y₁ d₁ 0 = y₀ ∧ HasDerivAt (interp y₀ d₀ y₁ d₁) d₀ 0 := by
  constructor
  · simp [interp, h00, h10, h01, h11]
  · have h := ((hasDerivAt_const 0 y₀).mul (h00_deriv 0)).add
      ((hasDerivAt_const 0 d₀).mul (h10_deriv 0)) |>.add
      ((hasDerivAt_const 0 y₁).mul (h01_deriv 0)) |>.add
      ((hasDerivAt_const 0 d₁).mul (h11_deriv 0))
    unfold interp
    convert h using 1 <;> simp [h00, h10, h01, h11] <;> ring

/-- Интерполянт воспроизводит значение и производную в `1`: `p(1) = y₁`, `p'(1) = d₁`. -/
theorem interp_one (y₀ d₀ y₁ d₁ : ℝ) :
    interp y₀ d₀ y₁ d₁ 1 = y₁ ∧ HasDerivAt (interp y₀ d₀ y₁ d₁) d₁ 1 := by
  constructor
  · simp [interp, h00, h10, h01, h11]; ring
  · have h := ((hasDerivAt_const 1 y₀).mul (h00_deriv 1)).add
      ((hasDerivAt_const 1 d₀).mul (h10_deriv 1)) |>.add
      ((hasDerivAt_const 1 y₁).mul (h01_deriv 1)) |>.add
      ((hasDerivAt_const 1 d₁).mul (h11_deriv 1))
    unfold interp
    convert h using 1 <;> simp [h00, h10, h01, h11] <;> ring

/-- Единственность интерполянта (ключевая лемма): многочлен вида `c·x²(x−1)²`
(двойные корни в `0` и в `1`) имеет степень ≤ 3 только при `c = 0`. -/
theorem mul_x_sq_one_sub_sq_degree_le_three_iff (c : ℝ)
    (h : ((Polynomial.C c : Polynomial ℝ) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2)).natDegree ≤ 3) :
    c = 0 := by
  have hx : (((Polynomial.X : Polynomial ℝ) ^ 2 * (Polynomial.X - 1) ^ 2))
      = Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by ring
  have h4 : ((Polynomial.C c : Polynomial ℝ) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2)).coeff 4 = c := by
    rw [hx]
    simp [Polynomial.coeff_X_pow]
  have h0 : ((Polynomial.C c : Polynomial ℝ) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2)).coeff 4 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  linarith

end Hagi.Probability.HermiteCubic
