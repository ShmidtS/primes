import Mathlib.Tactic
import Hagi.Optimization.NewtonSchulzCompose

/-!
# LowRankPolar — факторизованный PolarExpress для низкоранговых градиентов

Градиент первого слоя на батче `B`: `G = Σ_b g_b ⊗ x_b = A Bᵀ`, `A : m×r`, `B : n×r`,
`r ≤ B ≪ min(m,n)`; то же для LoRA / волокон / ранг-`r` обновлений. Тонкое QR:
`A = Q_A R_A`, `B = Q_B R_B` (`Q_Aᵀ Q_A = 1`, `Q_Bᵀ Q_B = 1`). Тогда

`G = Q_A C Q_Bᵀ`, `C = R_A R_Bᵀ : r×r`,

и любой нечётный матричный полином `p5Mat a b c X = aX + b X(XᵀX) + c X(XᵀX)²`
**эквивариантен изометриям** (`p5Mat_isometry`), значит и вся цепочка (`p5MatChain_isometry`).

Следовательно PolarExpress на `m×n` матрице ранга `r` эквивалентен (бит-в-бит в точной
арифметике) PolarExpress на ядре `r×r` + два тонких умножения. Стоимость: вместо
`k·O(mn(m+n))` — `O(r²(m+n)) + k·O(r³)`. Для `m = n = 512, r = 32, k = 10`:
`8.05e9 → 2.08e7` FLOPs (×386); для `4096` — > 20000×.
-/

namespace Hagi.Optimization.NewtonSchulzCompose

open Matrix

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n] [DecidableEq r]

/-- Правая грамм-матрица `Q_A C Q_Bᵀ` сворачивается к `Q_B (Cᵀ C) Q_Bᵀ`. -/
theorem gramR_isometry (QA : Matrix m r ℝ) (QB : Matrix n r ℝ) (C : Matrix r r ℝ)
    (hA : QAᵀ * QA = 1) (hB : QBᵀ * QB = 1) :
    (QA * C * QBᵀ)ᵀ * (QA * C * QBᵀ) = QB * (Cᵀ * C) * QBᵀ := by
  have hT : (QA * C * QBᵀ)ᵀ = QB * Cᵀ * QAᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hT]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc QAᵀ QA, hA, Matrix.one_mul]

/-- `Q_A C Q_Bᵀ · Q_B P Q_Bᵀ = Q_A (C P) Q_Bᵀ` (сокращение внутренних изометрий). -/
theorem mul_isometry (QA : Matrix m r ℝ) (QB : Matrix n r ℝ) (C P : Matrix r r ℝ)
    (hB : QBᵀ * QB = 1) :
    (QA * C * QBᵀ) * (QB * P * QBᵀ) = QA * (C * P) * QBᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc QBᵀ QB, hB, Matrix.one_mul]

/-- **Эквивариантность одного шага NS изометриям**:
`p5Mat a b c (Q_A C Q_Bᵀ) = Q_A · p5Mat a b c C · Q_Bᵀ`. -/
theorem p5Mat_isometry (a b c : ℝ) (QA : Matrix m r ℝ) (QB : Matrix n r ℝ) (C : Matrix r r ℝ)
    (hA : QAᵀ * QA = 1) (hB : QBᵀ * QB = 1) :
    p5Mat a b c (QA * C * QBᵀ) = QA * p5Mat a b c C * QBᵀ := by
  have hgram : (QA * C * QBᵀ)ᵀ * (QA * C * QBᵀ) = QB * (Cᵀ * C) * QBᵀ :=
    gramR_isometry QA QB C hA hB
  have hX1 : (QA * C * QBᵀ) * ((QA * C * QBᵀ)ᵀ * (QA * C * QBᵀ))
      = QA * (C * (Cᵀ * C)) * QBᵀ := by
    rw [hgram]; exact mul_isometry QA QB C (Cᵀ * C) hB
  have hX2 : (QA * C * QBᵀ) * ((QA * C * QBᵀ)ᵀ * (QA * C * QBᵀ))
        * ((QA * C * QBᵀ)ᵀ * (QA * C * QBᵀ))
      = QA * (C * (Cᵀ * C) * (Cᵀ * C)) * QBᵀ := by
    rw [hgram]
    rw [mul_isometry QA QB C (Cᵀ * C) hB, mul_isometry QA QB (C * (Cᵀ * C)) (Cᵀ * C) hB]
  unfold p5Mat
  rw [hgram]
  rw [mul_isometry QA QB C (Cᵀ * C) hB, mul_isometry QA QB (C * (Cᵀ * C)) (Cᵀ * C) hB]
  have hsmul : ∀ (k : ℝ) (P : Matrix r r ℝ), k • (QA * P * QBᵀ) = QA * (k • P) * QBᵀ := by
    intro k P
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [hsmul a C, hsmul b (C * (Cᵀ * C)), hsmul c (C * (Cᵀ * C) * (Cᵀ * C))]
  simp only [Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.mul_add]

/-- **Эквивариантность всей цепочки** (PolarExpress / Table 3 / любой `p5MatChain`). -/
theorem p5MatChain_isometry (steps : List (ℝ × ℝ × ℝ)) (QA : Matrix m r ℝ)
    (QB : Matrix n r ℝ) (hA : QAᵀ * QA = 1) (hB : QBᵀ * QB = 1) :
    ∀ C : Matrix r r ℝ,
      p5MatChain steps (QA * C * QBᵀ) = QA * p5MatChain steps C * QBᵀ := by
  induction steps with
  | nil => intro C; simp [p5MatChain]
  | cons abc rest ih =>
    obtain ⟨a, b, c⟩ := abc
    intro C
    have h1 : p5MatChain ((a, b, c) :: rest) (QA * C * QBᵀ)
        = p5MatChain rest (p5Mat a b c (QA * C * QBᵀ)) := rfl
    have h2 : p5MatChain ((a, b, c) :: rest) C = p5MatChain rest (p5Mat a b c C) := rfl
    rw [h1, h2, p5Mat_isometry a b c QA QB C hA hB, ih (p5Mat a b c C)]

end Hagi.Optimization.NewtonSchulzCompose
