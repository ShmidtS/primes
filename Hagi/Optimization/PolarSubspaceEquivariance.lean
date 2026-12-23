import Mathlib.Tactic
namespace Hagi.Optimization.PolarSubspaceEquivariance
open Matrix

variable {D r : Type} [Fintype D] [Fintype r] [DecidableEq D] [DecidableEq r]

omit [DecidableEq D] in
/-- **Грамм-квадрат в базисе:** `(Q_A Z Q_C)(Q_A Z Q_C)ᵀ = Q_A (Z Zᵀ) Q_Aᵀ` при
ортонормальных строках `Q_C` (`Q_CQ_Cᵀ = 1`). -/
theorem gram_right_in_basis (QA : Matrix D r ℝ) (QC : Matrix r D ℝ) (Z : Matrix r r ℝ)
    (hC : QC * Matrix.transpose QC = 1) :
    (QA * Z * QC) * Matrix.transpose (QA * Z * QC)
        = QA * (Z * Matrix.transpose Z) * Matrix.transpose QA := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc QA * Z * QC * (Matrix.transpose QC * (Matrix.transpose Z * Matrix.transpose QA))
      = QA * (Z * (QC * Matrix.transpose QC) * (Matrix.transpose Z * Matrix.transpose QA)) := by
        simp only [Matrix.mul_assoc]
    _ = QA * (Z * (Matrix.transpose Z * Matrix.transpose QA)) := by rw [hC, Matrix.mul_one]
    _ = QA * (Z * Matrix.transpose Z) * Matrix.transpose QA := by simp only [Matrix.mul_assoc]

omit [DecidableEq D] in
/-- **Первый Грамм-куб в базисе:** `G Gᵀ G = Q_A (Z Zᵀ Z) Q_C` для `G = Q_A Z Q_C`. -/
theorem gram_cube_in_basis (QA : Matrix D r ℝ) (QC : Matrix r D ℝ) (Z : Matrix r r ℝ)
    (hA : Matrix.transpose QA * QA = 1) (hC : QC * Matrix.transpose QC = 1) :
    (QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
      = QA * (Z * Matrix.transpose Z * Z) * QC := by
  rw [← Matrix.mul_assoc, gram_right_in_basis QA QC Z hC]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.transpose QA) QA (Z * QC), hA, Matrix.one_mul]

omit [DecidableEq D] in
/-- **Обратный Грамм в базисе:** `Gᵀ G = Q_Cᵀ (Zᵀ Z) Q_C` при ортонормальных столбцах `Q_A`. -/
theorem gram_left_in_basis (QA : Matrix D r ℝ) (QC : Matrix r D ℝ) (Z : Matrix r r ℝ)
    (hA : Matrix.transpose QA * QA = 1) :
    Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
      = Matrix.transpose QC * (Matrix.transpose Z * Z) * QC := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.transpose QA) QA (Z * QC), hA, Matrix.one_mul]

omit [DecidableEq D] in
/-- **Эквивариантность шага Ньютона–Шульца по ортонормальным базисам.** Для
`step X = aX + b·X XᵀX + c·X(XᵀX)²` и `G = Q_A Z Q_C`: `step G = Q_A · step Z · Q_C`.
Полярный фактор `G = dHᵀX` считается точно в ядре `r×r` вместо `D×D`
(числа: `3D³ → 3r³`, `296×` при `D = 40, r = 6`). -/
theorem ns_step_equivariant (QA : Matrix D r ℝ) (QC : Matrix r D ℝ) (Z : Matrix r r ℝ)
    (a b c : ℝ) (hA : Matrix.transpose QA * QA = 1) (hC : QC * Matrix.transpose QC = 1) :
    a • (QA * Z * QC) + b • ((QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC))
      + c • ((QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
            * Matrix.transpose (QA * Z * QC) * (QA * Z * QC))
      = QA * (a • Z + b • (Z * Matrix.transpose Z * Z)
            + c • (Z * Matrix.transpose Z * Z * Matrix.transpose Z * Z)) * QC := by
  have hR2 := gram_cube_in_basis QA QC Z hA hC
  have hL := gram_left_in_basis QA QC Z hA
  have hR3 : (QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
        * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
      = QA * (Z * Matrix.transpose Z * Z * Matrix.transpose Z * Z) * QC := by
    calc (QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
          * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
        = ((QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC))
            * (Matrix.transpose (QA * Z * QC) * (QA * Z * QC)) := by
          simp only [Matrix.mul_assoc]
      _ = (QA * (Z * Matrix.transpose Z * Z) * QC)
            * (Matrix.transpose (QA * Z * QC) * (QA * Z * QC)) := by rw [hR2]
      _ = (QA * (Z * Matrix.transpose Z * Z) * QC)
            * (Matrix.transpose QC * (Matrix.transpose Z * Z) * QC) := by rw [hL]
      _ = QA * ((Z * Matrix.transpose Z * Z) * (QC * Matrix.transpose QC)
            * (Matrix.transpose Z * Z)) * QC := by
          simp only [Matrix.mul_assoc]
      _ = QA * (Z * Matrix.transpose Z * Z * Matrix.transpose Z * Z) * QC := by
          rw [hC, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hR3, hR2]
  simp only [Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, Matrix.mul_assoc]

variable {rA rC : Type} [Fintype rA] [Fintype rC] [DecidableEq rA] [DecidableEq rC]

omit [DecidableEq D] in
/-- **Прямоугольное ядро (`rA ≠ rC`, C-движок дополняет нулями):** для `Z : rA×rC`,
`Q_A : D×rA` с ортонормальными столбцами, `Q_C : rC×D` с ортонормальными строками
шаг `X ↦ aX + b·XXᵀX + c·X(XᵀX)²` эквивариантен: `step (Q_A Z Q_C) = Q_A·step Z·Q_C`.
Паддинг нулеми до `r×r` в коде корректен именно поэтому: у дополненной `Q_A` нулевой
столбец и посылка ортонормальности нарушена, но носитель `step Z` остаётся в `rA×rC`. -/
theorem ns_step_equivariant_rect (QA : Matrix D rA ℝ) (QC : Matrix rC D ℝ) (Z : Matrix rA rC ℝ)
    (a b c : ℝ) (hA : Matrix.transpose QA * QA = 1) (hC : QC * Matrix.transpose QC = 1) :
    a • (QA * Z * QC) + b • ((QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC))
      + c • ((QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
            * Matrix.transpose (QA * Z * QC) * (QA * Z * QC))
      = QA * (a • Z + b • (Z * Matrix.transpose Z * Z)
            + c • (Z * Matrix.transpose Z * Z * Matrix.transpose Z * Z)) * QC := by
  have hR : (QA * Z * QC) * Matrix.transpose (QA * Z * QC)
      = QA * (Z * Matrix.transpose Z) * Matrix.transpose QA := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (QC) (Matrix.transpose QC)
        (Matrix.transpose Z * Matrix.transpose QA), hC, Matrix.one_mul]
  have hL : Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
      = Matrix.transpose QC * (Matrix.transpose Z * Z) * QC := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.transpose QA) QA (Z * QC), hA, Matrix.one_mul]
  have hR2 : (QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
      = QA * (Z * Matrix.transpose Z * Z) * QC := by
    rw [← Matrix.mul_assoc, hR]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.transpose QA) QA (Z * QC), hA, Matrix.one_mul]
  have hR3 : (QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
        * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
      = QA * (Z * Matrix.transpose Z * Z * Matrix.transpose Z * Z) * QC := by
    calc (QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
          * Matrix.transpose (QA * Z * QC) * (QA * Z * QC)
        = ((QA * Z * QC) * Matrix.transpose (QA * Z * QC) * (QA * Z * QC))
            * (Matrix.transpose (QA * Z * QC) * (QA * Z * QC)) := by
          simp only [Matrix.mul_assoc]
      _ = (QA * (Z * Matrix.transpose Z * Z) * QC)
            * (Matrix.transpose (QA * Z * QC) * (QA * Z * QC)) := by rw [hR2]
      _ = (QA * (Z * Matrix.transpose Z * Z) * QC)
            * (Matrix.transpose QC * (Matrix.transpose Z * Z) * QC) := by rw [hL]
      _ = QA * ((Z * Matrix.transpose Z * Z) * (QC * Matrix.transpose QC)
            * (Matrix.transpose Z * Z)) * QC := by
          simp only [Matrix.mul_assoc]
      _ = QA * (Z * Matrix.transpose Z * Z * Matrix.transpose Z * Z) * QC := by
          rw [hC, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hR3, hR2]
  simp only [Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end Hagi.Optimization.PolarSubspaceEquivariance
