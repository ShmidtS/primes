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
    (hA : QAᵀ * QA = 1) (_hB : QBᵀ * QB = 1) :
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

/-- `frobSq M = trace (Mᵀ M)`. -/
lemma frobSq_eq_trace' {m n : ℕ} [DecidableEq (Fin m)] [DecidableEq (Fin n)]
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i, ∑ j, M i j ^ 2) = (Mᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diag_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `frobSq M = trace (M Mᵀ)`. -/
lemma frobSq_eq_trace'' {m n : ℕ} [DecidableEq (Fin m)] [DecidableEq (Fin n)]
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i, ∑ j, M i j ^ 2) = (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Frobenius-норма инвариантна под изометрией:** для `QᵀQ = 1` `frobSq (Q C Qᵀ) = frobSq C`. -/
theorem frobSq_isometry {m r : ℕ} [DecidableEq (Fin m)] [DecidableEq (Fin r)]
    (Q : Matrix (Fin m) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) (C : Matrix (Fin r) (Fin r) ℝ) :
    (∑ i, ∑ j, (Q * C * Qᵀ) i j ^ 2) = ∑ i, ∑ j, C i j ^ 2 := by
  rw [frobSq_eq_trace']
  have h1 : (Q * C * Qᵀ)ᵀ * (Q * C * Qᵀ) = Q * (Cᵀ * C) * Qᵀ := by
    calc (Q * C * Qᵀ)ᵀ * (Q * C * Qᵀ) = (Q * Cᵀ) * (Qᵀ * Q) * C * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Q * (Cᵀ * C) * Qᵀ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (Q * (Cᵀ * C)) Qᵀ, ← Matrix.mul_assoc, hQ, Matrix.one_mul,
    ← frobSq_eq_trace']

/-- **Левая изометрия:** `frobSq (QA X) = frobSq X` при `QAᵀQA = 1`. -/
theorem frobSq_left_isometry {m r n : ℕ} [DecidableEq (Fin m)] [DecidableEq (Fin r)]
    [DecidableEq (Fin n)] (QA : Matrix (Fin m) (Fin r) ℝ) (hA : QAᵀ * QA = 1)
    (X : Matrix (Fin r) (Fin n) ℝ) :
    (∑ i, ∑ j, (QA * X) i j ^ 2) = ∑ i, ∑ j, X i j ^ 2 := by
  rw [frobSq_eq_trace']
  have h2 : (QA * X)ᵀ * (QA * X) = Xᵀ * (QAᵀ * QA) * X := by
    calc (QA * X)ᵀ * (QA * X) = Xᵀ * QAᵀ * QA * X := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Xᵀ * (QAᵀ * QA) * X := by simp only [Matrix.mul_assoc]
  rw [h2, hA, Matrix.mul_one, ← frobSq_eq_trace']

/-- **Правая изометрия:** `frobSq (X QBᵀ) = frobSq X` при `QBᵀQB = 1`. -/
theorem frobSq_right_isometry {m r n : ℕ} [DecidableEq (Fin m)] [DecidableEq (Fin r)]
    [DecidableEq (Fin n)] (QB : Matrix (Fin n) (Fin r) ℝ) (hB : QBᵀ * QB = 1)
    (X : Matrix (Fin m) (Fin r) ℝ) :
    (∑ i, ∑ j, (X * QBᵀ) i j ^ 2) = ∑ i, ∑ j, X i j ^ 2 := by
  rw [frobSq_eq_trace'']
  have h2 : (X * QBᵀ) * (X * QBᵀ)ᵀ = X * Xᵀ := by
    calc (X * QBᵀ) * (X * QBᵀ)ᵀ = X * (QBᵀ * QB) * Xᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = X * Xᵀ := by rw [hB, Matrix.mul_one]
  rw [h2, ← frobSq_eq_trace'']


/-- **Перенос Table 3 на QR-ядро:** `frobSq (p5MatChain steps (QA C QBᵀ)) = frobSq (p5MatChain steps C)`
— все frob-сертификаты Table3MatrixCert применимы к ядру `C` размерности `r` без
препятствия нулевых собственных значений (малоранговые/прямоугольные градиенты). -/
theorem frobSq_chain_isometry (steps : List (ℝ × ℝ × ℝ)) (m r n : ℕ) [DecidableEq (Fin m)]
    [DecidableEq (Fin r)] [DecidableEq (Fin n)] (QA : Matrix (Fin m) (Fin r) ℝ)
    (QB : Matrix (Fin n) (Fin r) ℝ) (hA : QAᵀ * QA = 1) (hB : QBᵀ * QB = 1)
    (C : Matrix (Fin r) (Fin r) ℝ) :
    (∑ i, ∑ j, p5MatChain steps (QA * C * QBᵀ) i j ^ 2)
      = ∑ i, ∑ j, p5MatChain steps C i j ^ 2 := by
  rw [p5MatChain_isometry steps QA QB hA hB C]
  have hr : (∑ i, ∑ j, (QA * p5MatChain steps C * QBᵀ) i j ^ 2)
      = ∑ i, ∑ j, (QA * p5MatChain steps C) i j ^ 2 := by
    have := frobSq_right_isometry (m := m) (r := r) (n := n) QB hB (QA * p5MatChain steps C)
    simpa [Matrix.mul_assoc] using this
  rw [hr, frobSq_left_isometry QA hA]


section ThinFlops

/-- **Порог переключения на тонкий полярный шаг (FLOPs).** Плотный Newton–Schulz на `m×n`:
`k` итераций по `c·m·n·s` FLOPs (`s = min(m,n)`). Тонкий путь: тонкий SVD `a·m·n·r` плюс
`k` итераций на ядре `b·r³`; `frobSq_chain_isometry` переносит все сертификаты на ядро.
Если `r ≤ s`, `r ≤ m·n` и `a·r + k·b·r² ≤ c·k·s`, тонкий путь не дороже плотного. -/
theorem thin_polar_flops_le (a b c k m n r s : ℝ) (_ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hk : 0 < k) (hmn : 0 < m) (hn : 0 < n) (_hr : 0 ≤ r) (_hs : 0 < s) (_hrs : r ≤ s)
    (hrmn : r ≤ m * n) (hswitch : a * r + k * b * r ^ 2 ≤ c * k * s) :
    a * m * n * r + k * b * r ^ 3 ≤ k * c * m * n * s := by
  have h1 : a * m * n * r = (m * n) * (a * r) := by ring
  have h2 : k * b * r ^ 3 = (m * n) * (k * b * r ^ 2) - (m * n - r) * (k * b * r ^ 2) := by
    have : r ^ 3 = r * r ^ 2 := by ring
    rw [this]
    have hkb : k * b * (r * r ^ 2) = (k * b * r ^ 2) * r := by ring
    rw [hkb]
    nlinarith
  rw [h1, h2]
  have hnn : 0 ≤ (m * n - r) * (k * b * r ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hrmn) (mul_nonneg (mul_nonneg hk.le hb.le) (sq_nonneg _))
  calc (m * n) * (a * r) + ((m * n) * (k * b * r ^ 2) - (m * n - r) * (k * b * r ^ 2))
      ≤ (m * n) * (a * r) + (m * n) * (k * b * r ^ 2) := by linarith
    _ = (m * n) * (a * r + k * b * r ^ 2) := by ring
    _ ≤ (m * n) * (c * k * s) := mul_le_mul_of_nonneg_left hswitch (by positivity)
    _ = k * c * m * n * s := by ring

/-- **Выигрыш по FLOPs при малом ранге:** если обе части порога не превосходят четверти
плотной стоимости, тонкий путь стоит не более половины плотного. -/
theorem thin_polar_halves_flops (a b c k m n r s : ℝ) (_ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hk : 0 < k) (hmn : 0 < m) (hn : 0 < n) (_hr : 0 ≤ r) (_hs : 0 < s) (_hrs : r ≤ s)
    (hrmn : r ≤ m * n) (hr1 : a * r ≤ c * k * s / 4) (hr2 : k * b * r ^ 2 ≤ c * k * s / 4) :
    a * m * n * r + k * b * r ^ 3 ≤ (k * c * m * n * s) / 2 := by
  have hswitch : a * r + k * b * r ^ 2 ≤ c * k * s / 2 := by linarith
  have h1 : a * m * n * r = (m * n) * (a * r) := by ring
  have h2 : k * b * r ^ 3 = (m * n) * (k * b * r ^ 2) - (m * n - r) * (k * b * r ^ 2) := by
    have hr3 : r ^ 3 = r * r ^ 2 := by ring
    have hkb : k * b * (r * r ^ 2) = (k * b * r ^ 2) * r := by ring
    rw [hr3, hkb]; nlinarith
  rw [h1, h2]
  have hnn : 0 ≤ (m * n - r) * (k * b * r ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hrmn) (mul_nonneg (mul_nonneg hk.le hb.le) (sq_nonneg _))
  calc (m * n) * (a * r) + ((m * n) * (k * b * r ^ 2) - (m * n - r) * (k * b * r ^ 2))
      ≤ (m * n) * (a * r) + (m * n) * (k * b * r ^ 2) := by linarith
    _ = (m * n) * (a * r + k * b * r ^ 2) := by ring
    _ ≤ (m * n) * (c * k * s / 2) := mul_le_mul_of_nonneg_left hswitch (by positivity)
    _ = (k * c * m * n * s) / 2 := by ring

end ThinFlops

end Hagi.Optimization.NewtonSchulzCompose
