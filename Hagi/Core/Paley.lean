import Hagi.Core.Hadamard
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Матрицы Пэли вне `2^k`: точные тернарные ортогональные вращения

* `paleyW14` — матрица конференций Пэли `W(14, 13)`: `W_{ij} = χ(j − i)` (характер
  Лежандра по модулю 13) вне диагонали, `0` на диагонали, последняя строка `+1`,
  последний столбец `−1`; `W Wᵀ = 13 • 1`.
* `hadamard12` — матрица Адамара `H₁₂` (`q = 11`): `H Hᵀ = 12 • 1`, элементы `±1`.

Обе доказаны ядром (`decide`). Общая лемма `scaled_orthonormal_of_smul_transpose`:
для целочисленной `A` с `A Aᵀ = n • 1`, `n > 0`, нормированная `(√n)⁻¹ • A`
ортогональна.

Зачем: `hadamardOrthonormal` существует только для ширин `2^k`; для не-степеней
двойки паддинг до `next_pow2(d)` раздувает модель на `+0.5…1.9 бит/вес`.
Семейство Пэли даёт точные вращения на ширинах `q + 1`.
-/

namespace Hagi.Core.Paley

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Общий факт: нормировка ортогональной-по-строкам целочисленной матрицы.** -/
theorem scaled_orthonormal_of_smul_transpose (A : Matrix n n ℤ) (w : ℕ) (hw : 0 < w)
    (hA : A * Matrix.transpose A = (w : ℤ) • 1) :
    (Real.sqrt (w : ℝ))⁻¹ • (A.map (algebraMap ℤ ℝ))
      * Matrix.transpose ((Real.sqrt (w : ℝ))⁻¹ • (A.map (algebraMap ℤ ℝ))) = 1 := by
  have hP : (A.map (algebraMap ℤ ℝ)) * Matrix.transpose (A.map (algebraMap ℤ ℝ))
      = (w : ℝ) • 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hA]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp
  have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw.le
  have hs : (Real.sqrt (w : ℝ) * Real.sqrt (w : ℝ) : ℝ) = (w : ℝ) := by
    rw [← pow_two, Real.sq_sqrt hwR]
  have key : ∀ (c : ℝ) (M : Matrix n n ℝ),
      c • M * Matrix.transpose (c • M) = (c * c) • (M * Matrix.transpose M) := by
    intro c M
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key, hP, smul_smul]
  generalize hc : (Real.sqrt (w : ℝ)) = c at hs
  have hwR0 : (w : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hw)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at hs
    exact hwR0 (by linarith)
  have h1 : c⁻¹ * c⁻¹ * (w : ℝ) = 1 := by rw [← hs]; field_simp
  rw [h1, one_smul]

/-- Матрица конференций Пэли `W(14, 13)`. -/
def paleyW14 : Matrix (Fin 14) (Fin 14) ℤ :=
![    ![0,1,-1,1,1,-1,-1,-1,-1,1,1,-1,1,-1],
    ![1,0,1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1],
    ![-1,1,0,1,-1,1,1,-1,-1,-1,-1,1,1,-1],
    ![1,-1,1,0,1,-1,1,1,-1,-1,-1,-1,1,-1],
    ![1,1,-1,1,0,1,-1,1,1,-1,-1,-1,-1,-1],
    ![-1,1,1,-1,1,0,1,-1,1,1,-1,-1,-1,-1],
    ![-1,-1,1,1,-1,1,0,1,-1,1,1,-1,-1,-1],
    ![-1,-1,-1,1,1,-1,1,0,1,-1,1,1,-1,-1],
    ![-1,-1,-1,-1,1,1,-1,1,0,1,-1,1,1,-1],
    ![1,-1,-1,-1,-1,1,1,-1,1,0,1,-1,1,-1],
    ![1,1,-1,-1,-1,-1,1,1,-1,1,0,1,-1,-1],
    ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,0,1,-1],
    ![1,-1,1,1,-1,-1,-1,-1,1,1,-1,1,0,-1],
    ![1,1,1,1,1,1,1,1,1,1,1,1,1,0]]

/-- **`W Wᵀ = 13 • 1`:** строки попарно ортогональны и имеют квадрат нормы 13. -/
theorem paleyW14_mul_transpose : paleyW14 * Matrix.transpose paleyW14 = 13 • 1 := by
  decide

/-- Нормированная `W / √13` ортогональна. -/
theorem paleyW14_orthonormal :
    (Real.sqrt 13)⁻¹ • (paleyW14.map (algebraMap ℤ ℝ))
      * Matrix.transpose ((Real.sqrt 13)⁻¹ • (paleyW14.map (algebraMap ℤ ℝ))) = 1 :=
  scaled_orthonormal_of_smul_transpose paleyW14 13 (by norm_num) paleyW14_mul_transpose

/-- Точная матрица Адамара `H₁₂` (Пэли, `q = 11`), элементы `±1`. -/
def hadamard12 : Matrix (Fin 12) (Fin 12) ℤ :=
![    ![1,1,1,1,1,1,1,1,1,1,1,1],
    ![1,-1,1,1,-1,-1,-1,-1,-1,1,1,1],
    ![1,-1,1,-1,1,-1,1,-1,1,1,-1,-1],
    ![1,1,-1,1,1,-1,-1,-1,1,-1,1,-1],
    ![1,1,1,1,-1,-1,1,1,-1,-1,-1,-1],
    ![1,-1,1,-1,-1,1,-1,1,1,-1,1,-1],
    ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1],
    ![1,1,-1,-1,-1,1,1,-1,-1,1,1,-1],
    ![1,1,1,-1,1,1,-1,-1,-1,-1,-1,1],
    ![1,-1,-1,-1,1,-1,1,1,-1,-1,1,1],
    ![1,1,-1,-1,-1,-1,-1,1,1,1,-1,1],
    ![1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]]

/-- **`H Hᵀ = 12 • 1`.** -/
theorem hadamard12_mul_transpose : hadamard12 * Matrix.transpose hadamard12 = 12 • 1 := by
  decide

/-- Нормированная `H / √12` ортогональна. -/
theorem hadamard12_orthonormal :
    (Real.sqrt 12)⁻¹ • (hadamard12.map (algebraMap ℤ ℝ))
      * Matrix.transpose ((Real.sqrt 12)⁻¹ • (hadamard12.map (algebraMap ℤ ℝ))) = 1 :=
  scaled_orthonormal_of_smul_transpose hadamard12 12 (by norm_num) hadamard12_mul_transpose

/-- **Любая вещественная матрица Адамара — ортонормальное вращение после нормировки
`1/√n`.** `Matrix.IsHadamard` (Mathlib: `A Aᴴ = n • 1`, элементы обратимы) над `ℝ` —
это `A Aᵀ = n • 1`; умножение на `(√n)⁻¹` даёт `Q Qᵀ = 1`. Мост: конструкции Палея
Type I/II (formal-papers `PaperLib/.../Hadamard/Paley.lean`, ширины `q + 1` и `2(q+1)`)
и `hadamard12` сразу дают сертифицированные вращения на не-степенях двойки. -/
theorem isHadamard_orthonormal_of_real {A : Matrix n n ℝ} (hA : A.IsHadamard)
    (hn : 0 < Fintype.card n) :
    (Real.sqrt (Fintype.card n : ℝ))⁻¹ • A
      * Matrix.transpose ((Real.sqrt (Fintype.card n : ℝ))⁻¹ • A) = 1 := by
  have hAT : A * Matrix.transpose A = (Fintype.card n : ℝ) • 1 := by
    have h := hA.mul_conjTranspose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hnn : 0 ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn.le
  have hs : (Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (Fintype.card n : ℝ) : ℝ)
      = (Fintype.card n : ℝ) := by rw [← pow_two, Real.sq_sqrt hnn]
  have key : ∀ (c : ℝ) (M : Matrix n n ℝ),
      c • M * Matrix.transpose (c • M) = (c * c) • (M * Matrix.transpose M) := by
    intro c M
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  have hpos : 0 < Real.sqrt (Fintype.card n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hcs : (Real.sqrt (Fintype.card n : ℝ))⁻¹ * (Real.sqrt (Fintype.card n : ℝ))⁻¹
      * (Fintype.card n : ℝ) = 1 := by
    calc (Real.sqrt (Fintype.card n : ℝ))⁻¹ * (Real.sqrt (Fintype.card n : ℝ))⁻¹
          * (Fintype.card n : ℝ)
        = (Real.sqrt (Fintype.card n : ℝ))⁻¹ * (Real.sqrt (Fintype.card n : ℝ))⁻¹
          * (Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (Fintype.card n : ℝ)) := by rw [hs]
      _ = ((Real.sqrt (Fintype.card n : ℝ))⁻¹ * Real.sqrt (Fintype.card n : ℝ))
          * ((Real.sqrt (Fintype.card n : ℝ))⁻¹ * Real.sqrt (Fintype.card n : ℝ)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
  rw [key, hAT]
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← mul_assoc, hcs, one_mul]

end Hagi.Core.Paley
