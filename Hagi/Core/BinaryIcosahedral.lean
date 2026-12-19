import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Бинарная икосаэдрическая группа `2I`: скалярные произведения и золотое сечение

HAGI v11.0: проекция 240 корней `E₈` на 4D-подпространство `H₄` даёт две концентрические
600-ячейки с отношением радиусов `φ = (1+√5)/2` (замер `1.61803426`, ошибка `2.7e-7`);
внутренняя оболочка — косинусы `2I`: `±1, ±0.809, ±0.5, ±0.309, 0`.

Здесь формализовано точное тождество, лежащее в основе этих косинусов:
`cos(2π/5) = (√5 − 1)/4 = 1/(2φ)`. Численные результаты `v11.0` (84% zero-shot,
«слепое» `φ̂ = 1.61853`, `E₈`-элемент Кокстера порядка 30) не формализуются.
-/

namespace Hagi.Core.BinaryIcosahedral

/-- `cos(2π/5) = (√5 − 1)/4 = 1/(2φ)` — скалярное произведение соседних вершин 2I. -/
theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h := Real.cos_pi_div_five
  have h2 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  rw [h2, h]
  have hs : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [hs]

/-- То же в форме золотого сечения: `cos(2π/5) = 1/(2φ)`, `φ = (1+√5)/2`. -/
theorem cos_two_pi_div_five_eq_one_div_two_phi :
    Real.cos (2 * Real.pi / 5) = 1 / (2 * ((1 + Real.sqrt 5) / 2)) := by
  rw [cos_two_pi_div_five]
  have hs : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0:ℝ) < 1 + Real.sqrt 5 := by positivity
  field_simp
  nlinarith [hs]

end Hagi.Core.BinaryIcosahedral
