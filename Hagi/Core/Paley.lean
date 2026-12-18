import Hagi.Core.Hadamard

/-!
# Матрица Пэли `W(14, 13)`: точное тернарное ортогональное вращение вне `2^k`

Матрица конференций Пэли для `q = 13`: `W_{ij} = χ(j − i)` (характер Лежандра
по модулю 13) вне диагонали, `0` на диагонали, последняя строка `+1`, последний
столбец `−1`. Тогда `W Wᵀ = 13 • 1` (значит `W / √13` ортогональна), и все
элементы лежат в `{-1, 0, 1}` — вращение без единого умножения.

Зачем: `hadamardOrthonormal` существует только для ширин `2^k`; для не-степеней
двойки паддинг до `next_pow2(d)` раздувает модель на `+0.5…1.9 бит/вес`.
`W(14, 13)` — первый член семейства `q ≡ 1 (mod 4)` (`13, 17, 29, 37, …`),
дающего точные вращения на ширинах `14, 18, 30, 38, …`.
-/

namespace Hagi.Core.Paley

/-- Матрица конференций Пэли `W(14, 13)`. -/
def paleyW14 : Matrix (Fin 14) (Fin 14) ℤ :=
![    ![0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1],
    ![1, 0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1],
    ![-1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1],
    ![1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1],
    ![1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1, -1],
    ![-1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1],
    ![-1, -1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1],
    ![-1, -1, -1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1],
    ![-1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1],
    ![1, -1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1, 1, -1],
    ![1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1, -1],
    ![-1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1],
    ![1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 0, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]]

/-- **`W Wᵀ = 13 • 1`:** строки попарно ортогональны и имеют квадрат нормы 13. -/
theorem paleyW14_mul_transpose : paleyW14 * Matrix.transpose paleyW14 = 13 • 1 := by
  decide

/-- Нормированная `W / √13` ортогональна (правая обратная к транспонированной). -/
theorem paleyW14_orthonormal :
    (Real.sqrt 13)⁻¹ • (paleyW14.map (algebraMap ℤ ℝ))
      * Matrix.transpose ((Real.sqrt 13)⁻¹ • (paleyW14.map (algebraMap ℤ ℝ))) = 1 := by
  have hP : (paleyW14.map (algebraMap ℤ ℝ)) * Matrix.transpose (paleyW14.map (algebraMap ℤ ℝ))
      = (13 : ℝ) • 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, paleyW14_mul_transpose]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp
  have hs : (Real.sqrt 13 * Real.sqrt 13 : ℝ) = 13 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)]
  have key : ∀ (c : ℝ) (M : Matrix (Fin 14) (Fin 14) ℝ),
      c • M * Matrix.transpose (c • M) = (c * c) • (M * Matrix.transpose M) := by
    intro c M
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key, hP, smul_smul]
  generalize hc : (Real.sqrt 13 : ℝ) = c at hs
  have hc0 : c ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have h1 : c⁻¹ * c⁻¹ * 13 = 1 := by field_simp; nlinarith [hs]
  rw [h1, one_smul]

end Hagi.Core.Paley
