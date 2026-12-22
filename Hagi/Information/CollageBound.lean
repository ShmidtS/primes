/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open scoped BigOperators
open Matrix

namespace Hagi.Information.CollageBound
/-!
# Теорема о коллаже (Барнсли) и сигнатура Минковского
-/

/-- **Граница коллажа.** Если `T` — `s`-сжатие (`s < 1`) с неподвижной точкой `x*`, то для любой
точки `y`: `dist y x* ≤ dist y (T y) / (1 − s)` — ошибка аттрактора ≤ ошибка коллажа `/(1−s)`. -/
theorem collage_bound {X : Type} [MetricSpace X] (T : X → X) (xstar y : X)
    (hs : ∀ a b, dist (T a) (T b) ≤ s * dist a b) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hfix : T xstar = xstar) :
    dist y xstar ≤ dist y (T y) / (1 - s) := by
  have key : dist (T y) xstar ≤ s * dist y xstar := by
    calc dist (T y) xstar = dist (T y) (T xstar) := by rw [hfix]
      _ ≤ s * dist y xstar := hs y xstar
  have tri : dist y xstar ≤ dist y (T y) + dist (T y) xstar := dist_triangle _ _ _
  have hs1' : (0 : ℝ) < 1 - s := by linarith
  apply (le_div_iff₀ hs1').2
  linarith [tri, key]

/-- **Определитель Грама в сигнатуре `(2,1)`.** Для матрицы `M` (столбцы — векторы) и
`η = diag(1,1,−1)`: `det (Mᵀ η M) = −(det M)² ≤ 0`; `det M ≠ 0` ⇒ строго `< 0` — критерий
гиперболичности (сигнатура `(+,+,−)` выведена из знака `det G`). -/
theorem gram_minkowski_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Mᵀ * Matrix.diagonal (fun i : Fin 3 => if i = 2 then (-1 : ℝ) else 1) * M).det
      = -(M.det) ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hd : (Matrix.diagonal (fun i : Fin 3 => if i = 2 then (-1 : ℝ) else 1)).det = -1 := by
    rw [Matrix.det_diagonal]
    rw [Fin.prod_univ_three]; norm_num
  rw [hd]
  ring

end Hagi.Information.CollageBound
