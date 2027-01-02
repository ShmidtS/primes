import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed
namespace Hagi.Optimization.PolarSubspaceEquivariance
open Matrix
open scoped Matrix.Norms.Frobenius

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

/-- Разность кубических членов `X Xᵀ X` липшицева: `≤ (‖G‖²+‖G‖‖S‖+‖S‖²)‖G−S‖`. -/
theorem norm_cubic_diff (G S : Matrix D D ℝ) :
    ‖G * Matrix.transpose G * G - S * Matrix.transpose S * S‖
      ≤ (‖G‖ ^ 2 + ‖G‖ * ‖S‖ + ‖S‖ ^ 2) * ‖G - S‖ := by
  have hdecomp : G * Matrix.transpose G * G - S * Matrix.transpose S * S
      = (G - S) * Matrix.transpose G * G
        + S * Matrix.transpose (G - S) * G
        + S * Matrix.transpose S * (G - S) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
    abel
  rw [hdecomp]
  have ht : ‖Matrix.transpose (G - S)‖ = ‖G - S‖ := Matrix.frobenius_norm_transpose _
  have h1 : ‖(G - S) * Matrix.transpose G * G‖ ≤ ‖G - S‖ * ‖G‖ ^ 2 := by
    calc ‖(G - S) * Matrix.transpose G * G‖
        ≤ ‖(G - S) * Matrix.transpose G‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ (‖G - S‖ * ‖Matrix.transpose G‖) * ‖G‖ := by
          gcongr; exact norm_mul_le _ _
      _ = ‖G - S‖ * ‖G‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose G]; ring
  have h2 : ‖S * Matrix.transpose (G - S) * G‖ ≤ ‖S‖ * ‖G - S‖ * ‖G‖ := by
    calc ‖S * Matrix.transpose (G - S) * G‖
        ≤ ‖S * Matrix.transpose (G - S)‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ (‖S‖ * ‖Matrix.transpose (G - S)‖) * ‖G‖ := by
          gcongr; exact norm_mul_le _ _
      _ = ‖S‖ * ‖G - S‖ * ‖G‖ := by rw [ht]
  have h3 : ‖S * Matrix.transpose S * (G - S)‖ ≤ ‖S‖ ^ 2 * ‖G - S‖ := by
    calc ‖S * Matrix.transpose S * (G - S)‖
        ≤ ‖S * Matrix.transpose S‖ * ‖G - S‖ := norm_mul_le _ _
      _ ≤ (‖S‖ * ‖Matrix.transpose S‖) * ‖G - S‖ := by
          gcongr; exact norm_mul_le _ _
      _ = ‖S‖ ^ 2 * ‖G - S‖ := by rw [Matrix.frobenius_norm_transpose]; ring
  calc ‖(G - S) * Matrix.transpose G * G + S * Matrix.transpose (G - S) * G
          + S * Matrix.transpose S * (G - S)‖
      ≤ ‖(G - S) * Matrix.transpose G * G + S * Matrix.transpose (G - S) * G‖
          + ‖S * Matrix.transpose S * (G - S)‖ := norm_add_le _ _
    _ ≤ (‖(G - S) * Matrix.transpose G * G‖ + ‖S * Matrix.transpose (G - S) * G‖)
          + ‖S * Matrix.transpose S * (G - S)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (‖G - S‖ * ‖G‖ ^ 2 + ‖S‖ * ‖G - S‖ * ‖G‖)
          + ‖S‖ ^ 2 * ‖G - S‖ := by
        gcongr
    _ = (‖G‖ ^ 2 + ‖G‖ * ‖S‖ + ‖S‖ ^ 2) * ‖G - S‖ := by ring

/-- Разность квинтических членов `X Xᵀ X Xᵀ X` липшицева (грубая оценка через `R = ‖G‖+‖S‖`). -/
theorem norm_quintic_diff (G S : Matrix D D ℝ) :
    ‖G * Matrix.transpose G * G * Matrix.transpose G * G
        - S * Matrix.transpose S * S * Matrix.transpose S * S‖
      ≤ 3 * (‖G‖ + ‖S‖) ^ 4 * ‖G - S‖ := by
  set A : Matrix D D ℝ := G * Matrix.transpose G with hA
  set B : Matrix D D ℝ := S * Matrix.transpose S with hB
  have hQ : G * Matrix.transpose G * G * Matrix.transpose G * G = A * A * G := by
    rw [hA]; simp only [Matrix.mul_assoc]
  have hQs : S * Matrix.transpose S * S * Matrix.transpose S * S = B * B * S := by
    rw [hB]; simp only [Matrix.mul_assoc]
  have hdec : A * A * G - B * B * S = A * A * (G - S) + (A * A - B * B) * S := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hQ, hQs, hdec]
  have hAn : ‖A‖ ≤ ‖G‖ ^ 2 := by
    calc ‖A‖ ≤ ‖G‖ * ‖Matrix.transpose G‖ := norm_mul_le _ _
      _ = ‖G‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose]; ring
  have hsq : ‖A * A * (G - S)‖ ≤ ‖G‖ ^ 4 * ‖G - S‖ := by
    calc ‖A * A * (G - S)‖ ≤ ‖A * A‖ * ‖G - S‖ := norm_mul_le _ _
      _ ≤ (‖A‖ * ‖A‖) * ‖G - S‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (‖G‖ ^ 2 * ‖G‖ ^ 2) * ‖G - S‖ := by gcongr
      _ = ‖G‖ ^ 4 * ‖G - S‖ := by ring
  have hAB : ‖A - B‖ ≤ (‖G‖ + ‖S‖) * ‖G - S‖ := by
    have hABdec : A - B = G * Matrix.transpose (G - S) + (G - S) * Matrix.transpose S := by
      rw [hA, hB, Matrix.transpose_sub]
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hABdec]
    calc ‖G * Matrix.transpose (G - S) + (G - S) * Matrix.transpose S‖
        ≤ ‖G * Matrix.transpose (G - S)‖ + ‖(G - S) * Matrix.transpose S‖ :=
          norm_add_le _ _
      _ ≤ ‖G‖ * ‖G - S‖ + ‖G - S‖ * ‖S‖ := by
          gcongr
          · calc ‖G * Matrix.transpose (G - S)‖ ≤ ‖G‖ * ‖Matrix.transpose (G - S)‖ :=
              norm_mul_le _ _
              _ = ‖G‖ * ‖G - S‖ := by rw [Matrix.frobenius_norm_transpose]
          · calc ‖(G - S) * Matrix.transpose S‖ ≤ ‖G - S‖ * ‖Matrix.transpose S‖ :=
              norm_mul_le _ _
              _ = ‖G - S‖ * ‖S‖ := by rw [Matrix.frobenius_norm_transpose]
      _ = (‖G‖ + ‖S‖) * ‖G - S‖ := by ring
  have hAB2 : ‖A * A - B * B‖
      ≤ ((‖G‖ + ‖S‖) * ‖G‖ ^ 2 + ‖S‖ ^ 2 * (‖G‖ + ‖S‖)) * ‖G - S‖ :=
        by
    have hdec2 : A * A - B * B = A * (A - B) + (A - B) * B := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hdec2]
    have hBn : ‖B‖ ≤ ‖S‖ ^ 2 := by
      calc ‖B‖ ≤ ‖S‖ * ‖Matrix.transpose S‖ := norm_mul_le _ _
        _ = ‖S‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose]; ring
    calc ‖A * (A - B) + (A - B) * B‖
        ≤ ‖A * (A - B)‖ + ‖(A - B) * B‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖A - B‖ + ‖A - B‖ * ‖B‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ ≤ ‖G‖ ^ 2 * ((‖G‖ + ‖S‖) * ‖G - S‖)
          + ((‖G‖ + ‖S‖) * ‖G - S‖) * ‖S‖ ^ 2 := by
          gcongr
      _ = ((‖G‖ + ‖S‖) * ‖G‖ ^ 2 + ‖S‖ ^ 2 * (‖G‖ + ‖S‖)) * ‖G - S‖ :=
          by ring
  calc ‖A * A * (G - S) + (A * A - B * B) * S‖
      ≤ ‖A * A * (G - S)‖ + ‖(A * A - B * B) * S‖ := norm_add_le _ _
    _ ≤ ‖G‖ ^ 4 * ‖G - S‖
          + ‖A * A - B * B‖ * ‖S‖ := by
        gcongr; exact norm_mul_le _ _
    _ ≤ ‖G‖ ^ 4 * ‖G - S‖
          + (((‖G‖ + ‖S‖) * ‖G‖ ^ 2 + ‖S‖ ^ 2 * (‖G‖ + ‖S‖))
              * ‖G - S‖) * ‖S‖ := by
        gcongr
    _ ≤ 3 * (‖G‖ + ‖S‖) ^ 4 * ‖G - S‖ := by
        have hR : 0 ≤ ‖G‖ + ‖S‖ := by positivity
        have hG : ‖G‖ ≤ ‖G‖ + ‖S‖ := by linarith [norm_nonneg S]
        have hS : ‖S‖ ≤ ‖G‖ + ‖S‖ := by linarith [norm_nonneg G]
        have hD : 0 ≤ ‖G - S‖ := norm_nonneg _
        have hg2 : ‖G‖ ^ 2 ≤ (‖G‖ + ‖S‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg G) hG 2
        have hs2 : ‖S‖ ^ 2 ≤ (‖G‖ + ‖S‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg S) hS 2
        have hg4 : ‖G‖ ^ 4 ≤ (‖G‖ + ‖S‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg G) hG 4
        have hmid : ((‖G‖ + ‖S‖) * ‖G‖ ^ 2
              + ‖S‖ ^ 2 * (‖G‖ + ‖S‖)) * ‖S‖
            ≤ 2 * (‖G‖ + ‖S‖) ^ 4 := by
          have e1 : (‖G‖ + ‖S‖) * ‖G‖ ^ 2 ≤ (‖G‖ + ‖S‖) ^ 3 := by nlinarith
          have e2 : ‖S‖ ^ 2 * (‖G‖ + ‖S‖) ≤ (‖G‖ + ‖S‖) ^ 3 := by nlinarith
          have e3 : (‖G‖ + ‖S‖) ^ 3 + (‖G‖ + ‖S‖) ^ 3
              ≤ 2 * (‖G‖ + ‖S‖) ^ 3 := by linarith
          nlinarith [e1, e2, hS]
        nlinarith [hg4, hmid, hD]

/-- Шаг Ньютона–Шульца как функция квадратной матрицы:
`a•X + b•(XXᵀX) + c•(XXᵀXXᵀX)`. -/
noncomputable def nsStep {m : Type} [Fintype m] [DecidableEq m] (a b c : ℝ)
    (X : Matrix m m ℝ) : Matrix m m ℝ :=
  a • X + b • (X * Matrix.transpose X * X)
    + c • (X * Matrix.transpose X * X * Matrix.transpose X * X)

/-- **Липшицевость шага NS** (грубая, через `R = ‖G‖+‖S‖`):
`‖nsStep G − nsStep S‖ ≤ (|a| + |b|R² + 3|c|R⁴)·‖G−S‖`. -/
theorem norm_nsStep_diff (a b c : ℝ) (G S : Matrix D D ℝ) :
    ‖nsStep a b c G - nsStep a b c S‖
      ≤ (|a| + |b| * (‖G‖ + ‖S‖) ^ 2 + 3 * |c| * (‖G‖ + ‖S‖) ^ 4) * ‖G - S‖ :=
        by
  have hdec : nsStep a b c G - nsStep a b c S
      = a • (G - S)
        + b • (G * Matrix.transpose G * G - S * Matrix.transpose S * S)
        + c • (G * Matrix.transpose G * G * Matrix.transpose G * G
            - S * Matrix.transpose S * S * Matrix.transpose S * S) := by
    simp only [nsStep]
    rw [smul_sub, smul_sub, smul_sub]
    abel
  rw [hdec]
  have h1 : ‖a • (G - S)‖ ≤ |a| * ‖G - S‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖b • (G * Matrix.transpose G * G - S * Matrix.transpose S * S)‖
      ≤ |b| * ((‖G‖ ^ 2 + ‖G‖ * ‖S‖ + ‖S‖ ^ 2) * ‖G - S‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_cubic_diff G S) (abs_nonneg b)
  have h3 : ‖c • (G * Matrix.transpose G * G * Matrix.transpose G * G
        - S * Matrix.transpose S * S * Matrix.transpose S * S)‖
      ≤ |c| * (3 * (‖G‖ + ‖S‖) ^ 4 * ‖G - S‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_quintic_diff G S) (abs_nonneg c)
  calc ‖a • (G - S)
        + b • (G * Matrix.transpose G * G - S * Matrix.transpose S * S)
        + c • (G * Matrix.transpose G * G * Matrix.transpose G * G
            - S * Matrix.transpose S * S * Matrix.transpose S * S)‖
      ≤ ‖a • (G - S) + b • (G * Matrix.transpose G * G - S * Matrix.transpose S * S)‖
          + ‖c • (G * Matrix.transpose G * G * Matrix.transpose G * G
              - S * Matrix.transpose S * S * Matrix.transpose S * S)‖ := norm_add_le _ _
    _ ≤ (‖a • (G - S)‖
          + ‖b • (G * Matrix.transpose G * G - S * Matrix.transpose S * S)‖)
          + ‖c • (G * Matrix.transpose G * G * Matrix.transpose G * G
              - S * Matrix.transpose S * S * Matrix.transpose S * S)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ |a| * ‖G - S‖ + |b| * ((‖G‖ ^ 2 + ‖G‖ * ‖S‖ + ‖S‖ ^ 2) * ‖G - S‖)
          + |c| * (3 * (‖G‖ + ‖S‖) ^ 4 * ‖G - S‖) := by gcongr
    _ ≤ (|a| + |b| * (‖G‖ + ‖S‖) ^ 2 + 3 * |c| * (‖G‖ + ‖S‖) ^ 4) * ‖G - S‖ :=
        by
        have h12 : ‖G‖ ^ 2 + ‖G‖ * ‖S‖ + ‖S‖ ^ 2 ≤ (‖G‖ + ‖S‖) ^ 2 := by
          nlinarith [sq_nonneg (‖G‖ - ‖S‖), norm_nonneg G, norm_nonneg S]
        have hD : 0 ≤ ‖G - S‖ := norm_nonneg _
        have hmul : (‖G‖ ^ 2 + ‖G‖ * ‖S‖ + ‖S‖ ^ 2) * ‖G - S‖
            ≤ (‖G‖ + ‖S‖) ^ 2 * ‖G - S‖ := mul_le_mul_of_nonneg_right h12 hD
        have hb : |b| * ((‖G‖ ^ 2 + ‖G‖ * ‖S‖ + ‖S‖ ^ 2) * ‖G - S‖)
            ≤ |b| * ((‖G‖ + ‖S‖) ^ 2 * ‖G - S‖) :=
              mul_le_mul_of_nonneg_left hmul (abs_nonneg b)
        linarith [hb]

/-- **Приближённый скеч (v6)**: если `G = Q_A Z Q_C + E` с `‖E‖ ≤ ε` (ортонормальные
`Q_A`, `Q_C`), то шаг NS в ядре корректен с точностью до `(|a| + |b|R² + 3|c|R⁴)·ε`,
где `R = ‖G‖ + ‖Q_A Z Q_C‖` (точное равенство — `ns_step_equivariant`). -/
theorem ns_step_approx_sketch (QA : Matrix D r ℝ) (QC : Matrix r D ℝ) (Z : Matrix r r ℝ)
    (G : Matrix D D ℝ) (a b c ε : ℝ)
    (hA : Matrix.transpose QA * QA = 1) (hC : QC * Matrix.transpose QC = 1)
    (hsk : ‖G - QA * Z * QC‖ ≤ ε) :
    ‖nsStep a b c G - QA * nsStep a b c Z * QC‖
      ≤ (|a| + |b| * (‖G‖ + ‖QA * Z * QC‖) ^ 2
          + 3 * |c| * (‖G‖ + ‖QA * Z * QC‖) ^ 4) * ε := by
  have heq : nsStep a b c (QA * Z * QC) = QA * nsStep a b c Z * QC := by
    simp only [nsStep]
    exact ns_step_equivariant QA QC Z a b c hA hC
  rw [← heq]
  have hL := norm_nsStep_diff a b c G (QA * Z * QC)
  have hcoef : 0 ≤ |a| + |b| * (‖G‖ + ‖QA * Z * QC‖) ^ 2
      + 3 * |c| * (‖G‖ + ‖QA * Z * QC‖) ^ 4 := by
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c
    have h1 : 0 ≤ (‖G‖ + ‖QA * Z * QC‖) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (‖G‖ + ‖QA * Z * QC‖) ^ 4 := by positivity
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, h1, h2]
  exact le_trans hL (mul_le_mul_of_nonneg_left hsk hcoef)

/-- **F1 (v5): эквивариантность шага NS по тонким QR-факторам** `G = Q_R Z Q_Hᵀ`. -/
theorem ns_step_equivariant_qr (QR QH : Matrix D rA ℝ) (Z : Matrix rA rA ℝ) (a b c : ℝ)
    (hR : Matrix.transpose QR * QR = 1) (hH : Matrix.transpose QH * QH = 1) :
    nsStep a b c (QR * Z * Matrix.transpose QH)
      = QR * nsStep a b c Z * Matrix.transpose QH := by
  simp only [nsStep]
  exact ns_step_equivariant_rect QR (Matrix.transpose QH) Z a b c hR (by
    rw [Matrix.transpose_transpose]; exact hH)

omit [DecidableEq D] in
/-- **F1 (v5): `dv = −Q_R (Z_O C_H)`** — `Q_Hᵀ Q_H = 1`, поэтому `O Hᵀ = Q_R Z_O C_H`. -/
theorem qr_collapse_dv (QR QH : Matrix D rA ℝ) (ZO CH : Matrix rA rA ℝ)
    (hH : Matrix.transpose QH * QH = 1) :
    (QR * ZO * Matrix.transpose QH) * (QH * CH) = QR * ZO * CH := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.transpose QH) QH CH, hH, Matrix.one_mul]

/-- **F1 (v5): точный QR-коллапс** — при `G = Q_R (C_R C_Hᵀ) Q_Hᵀ` шаг считается на ядре
`T×T` и поднимается обратно; градиент по `H` — тоже без транспонирования `C_H`. -/
theorem qr_collapse_exact (QR QH : Matrix D rA ℝ) (CR CH : Matrix rA rA ℝ) (a b c : ℝ)
    (hR : Matrix.transpose QR * QR = 1) (hH : Matrix.transpose QH * QH = 1) :
    nsStep a b c (QR * (CR * Matrix.transpose CH) * Matrix.transpose QH)
        = QR * nsStep a b c (CR * Matrix.transpose CH) * Matrix.transpose QH
      ∧ (QR * nsStep a b c (CR * Matrix.transpose CH) * Matrix.transpose QH) * (QH * CH)
        = QR * (nsStep a b c (CR * Matrix.transpose CH) * CH) := by
  refine ⟨ns_step_equivariant_qr QR QH _ a b c hR hH, ?_⟩
  simpa only [Matrix.mul_assoc] using qr_collapse_dv QR QH _ CH hH

/-- **Приближённый QR-коллапс (F1 + HMT-эскиз)**: если `G = Q_R Z Q_Hᵀ + E` с `‖E‖ ≤ ε`
(ортогональные факторы), то шаг NS в ядре корректен с точностью
`(|a| + |b|R² + 3|c|R⁴)·ε`, `R = ‖G‖ + ‖Q_R Z Q_Hᵀ‖`. Мост: `ns_step_equivariant_qr`
(точный коллапс, P2-458) + `norm_nsStep_diff` (липшицевость, P2-457). -/
theorem ns_step_approx_qr (QR QH : Matrix D rA ℝ) (Z : Matrix rA rA ℝ) (G : Matrix D D ℝ)
    (a b c ε : ℝ)
    (hR : Matrix.transpose QR * QR = 1) (hH : Matrix.transpose QH * QH = 1)
    (hsk : ‖G - QR * Z * Matrix.transpose QH‖ ≤ ε) :
    ‖nsStep a b c G - QR * nsStep a b c Z * Matrix.transpose QH‖
      ≤ (|a| + |b| * (‖G‖ + ‖QR * Z * Matrix.transpose QH‖) ^ 2
          + 3 * |c| * (‖G‖ + ‖QR * Z * Matrix.transpose QH‖) ^ 4) * ε := by
  have heq : nsStep a b c (QR * Z * Matrix.transpose QH)
      = QR * nsStep a b c Z * Matrix.transpose QH :=
    ns_step_equivariant_qr QR QH Z a b c hR hH
  rw [← heq]
  have hL := norm_nsStep_diff a b c G (QR * Z * Matrix.transpose QH)
  have hcoef : 0 ≤ |a| + |b| * (‖G‖ + ‖QR * Z * Matrix.transpose QH‖) ^ 2
      + 3 * |c| * (‖G‖ + ‖QR * Z * Matrix.transpose QH‖) ^ 4 := by
    have h1 : 0 ≤ (‖G‖ + ‖QR * Z * Matrix.transpose QH‖) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (‖G‖ + ‖QR * Z * Matrix.transpose QH‖) ^ 4 := by positivity
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, h1, h2]
  exact le_trans hL (mul_le_mul_of_nonneg_left hsk hcoef)

end Hagi.Optimization.PolarSubspaceEquivariance
