/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Hagi.External.Flywheel.FrobeniusNorm

/-!
# Общая нижняя граница Эккарта–Юнга по Фробениусу

Для любой цели `B` ранга не выше `k` ошибка по Фробениусу относительно `A` не меньше
квадрата хвоста сингулярных значений `A`:

`∑ i, (truncatedSingularValues_tail A k i)^2 ≤ ‖A - B‖^2`.

Это парная НИЖНЯЯ граница для утверждения оптимальности `eckart_young_frobenius`:
поскольку ошибка самого усечённого SVD — в точности хвостовая сумма
(`frobenius_error_truncatedSVD`), оптимальность `truncatedSVD` равносильна тому,
что эта нижняя граница хвостовой суммы выполняется для каждого приближения ранга `k`.

## Литература

[1] Eckart, C. & Young, G. (1936). The approximation of one matrix by
    another of lower rank. Psychometrika 1(3), 211–218.

-/

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder


namespace Hagi.External.Flywheel.Matrix.FrobeniusNorm

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Общая нижняя граница Эккарта–Юнга (в форме хвостовой суммы): любая матрица `B`
с `B.rank ≤ k` оставляет ошибку по Фробениусу не меньше квадрата хвоста
сингулярных значений `A`. Полностью закрывает пробел ранга один
из `truncatedSVD_rank1_identity`. -/
theorem eckart_young_lower_bound (A : Matrix n n ℂ) (k : ℕ)
    (B : Matrix n n ℂ) (hB : B.rank ≤ k) :
    ∑ i, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 ≤ ‖A - B‖^2 := by
  have h_opt := eckart_young_frobenius A k B hB
  have h_err := frobenius_error_truncatedSVD A k
  calc ∑ i, (Matrix.SVD.truncatedSingularValues_tail A k i)^2
      = ‖A - Matrix.SVD.truncatedSVD A k‖^2 := h_err.symm
    _ ≤ ‖A - B‖^2 := by
      nlinarith [h_opt, norm_nonneg (A - B),
        norm_nonneg (A - Matrix.SVD.truncatedSVD A k)]

/-- **Кроссовер «квантование против усечения ранга»** (`P2-308`).

Пусть `Q` — приближение `A` (например, поэлементное квантование) с ошибкой `E`:
`‖A − Q‖ = E`. Если хвостовая энергия сингулярных значений за рангом `k` **больше** `E²`,
то **никакая** матрица ранга `≤ k` не может быть ближе к `A`, чем `Q`:
`‖A − B‖ > ‖A − Q‖` для всех `B` с `B.rank ≤ k`.

Это точная формулировка измеренного правила (`P2-304`, `P2-305`): для тензоров с
**плоским** спектром (emb: эффективный ранг 56.7 %, W_loc: 41.0 %) хвост за
доступным рангом превышает ошибку int8, поэтому усечение ранга **проигрывает**
квантованию; для **круто падающего** спектра (как W_gq/hk) хвост мал и факторизация
выигрывает. Квантование всегда даёт `E` порядка шага решётки, а усечение обязано
выбросить всю хвостовую энергию целиком. -/
theorem quantization_beats_truncation_of_tail_gt (A Q B : Matrix n n ℂ) (k : ℕ)
    (hB : B.rank ≤ k)
    (hE : ‖A - Q‖^2 < ∑ i, (Matrix.SVD.truncatedSingularValues_tail A k i)^2) :
    ‖A - Q‖ < ‖A - B‖ := by
  have hlow := eckart_young_lower_bound A k B hB
  have hsq : ‖A - Q‖^2 < ‖A - B‖^2 := lt_of_lt_of_le hE hlow
  -- из `q² < b²` и `q, b ≥ 0` следует `q < b`
  have hq : (0 : ℝ) ≤ ‖A - Q‖ := norm_nonneg _
  have hb : (0 : ℝ) ≤ ‖A - B‖ := norm_nonneg _
  nlinarith [hsq, hq, hb]

/-- **Контрапозиция: усечение выигрывает только при малом хвосте.** Если
`‖A − B‖ ≤ ‖A − Q‖` для некоторой `B` ранга `≤ k`, то хвостовая энергия не превосходит
квадрата ошибки `Q` — то есть факторизация возможна лишь там, где спектр падает
достаточно круто. -/
theorem tail_le_of_truncation_no_worse (A Q B : Matrix n n ℂ) (k : ℕ)
    (hB : B.rank ≤ k) (hle : ‖A - B‖ ≤ ‖A - Q‖) :
    ∑ i, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 ≤ ‖A - Q‖^2 := by
  have hlow := eckart_young_lower_bound A k B hB
  calc ∑ i, (Matrix.SVD.truncatedSingularValues_tail A k i)^2
      ≤ ‖A - B‖^2 := hlow
    _ ≤ ‖A - Q‖^2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end Hagi.External.Flywheel.Matrix.FrobeniusNorm
