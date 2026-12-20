/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Hagi.Core.Hadamard
import Hagi.Runtime.TernaryExact
import Hagi.Model.CEGroupedScale
set_option linter.style.openClassical false

/-!
# Мост «некогерентность Адамара ↔ тернарное квантование»

По мотивам QuIP# (Theorem 4.1, квантование через некогерентность) этот
модуль формализует МАТЕМАТИКУ, а не статью: как μ-некогерентность
выхода преобразования Адамара убивает хвост тернарного насыщения и как
ортогональность `H` оставляет логиты в точности инвариантными
до квантования.

Замечание о честности (закреплено `hadamard_not_universally_incoherent`):
матрица Адамара НЕ подавляет универсально ∞-норму — есть
векторы с `‖Hx‖∞ = ‖x‖₂` (эффективное μ = √d > 1). μ-некогерентность
здесь всегда ПОСЫЛКА, никогда не заключение из одной лишь
структуры Адамара.
-/

open scoped Matrix Classical
open Hagi.Core Hagi.Runtime Hagi.Model Hagi.Model.CEGroupedScale

namespace Hagi.Contracts.HadamardTernaryBridge

private theorem card_finPi_zmod (k : ℕ) :
    Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  simp

/-- Образ Адамара `H x`, переиндексированный на `Fin (2 ^ k)`, чтобы
был применим тернарный носитель с индексацией по `Fin n`
(`satTail`, разложение ошибки `qTern`). Переиндексация —
произвольная, но фиксированная биекция; утверждения `satTail = 0`
ниже не зависят от переиндексации (фильтр пуст). -/
noncomputable def hadamardImage {k : ℕ} (x : (Fin k → ZMod 2) → ℝ) :
    Fin (2 ^ k) → ℝ :=
  fun i => (hadamardOrthonormal k *ᵥ x)
    ((Fintype.equivFinOfCardEq (card_finPi_zmod k)).symm i)

/-! ## Теорема 1: μ-некогерентность убивает хвост насыщения -/

/-- **Теорема 1 (форма посылки).** Если `‖x‖₂ ≤ s·√d` (где `d = 2^k`,
`s > 0`) и выход преобразования μ-некогерентен с `0 ≤ μ ≤ 1`,
т.е. `‖Hx‖∞ ≤ μ·‖x‖₂/√d`, то каждая координата `Hx` лежит в
тернарном диапазоне `|y| ≤ 3s/2`, поэтому хвост насыщения
переиндексированного образа исчезает. Оценка μ-некогерентности — ПОСЫЛКА:
матрица Адамара не подавляет универсально ∞-норму (см.
`hadamard_not_universally_incoherent`). -/
theorem hadamard_satTail_zero_of_l2_bound {k : ℕ} (s μ : ℝ)
    (x : (Fin k → ZMod 2) → ℝ) (hs : 0 < s) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1)
    (hl2 : Real.sqrt (∑ i, x i * x i) ≤ s * Real.sqrt ((2 : ℝ) ^ k))
    (hinc : ∀ j, |(hadamardOrthonormal k *ᵥ x) j| ≤
      μ * Real.sqrt (∑ i, x i * x i) / Real.sqrt ((2 : ℝ) ^ k)) :
    (∀ j, ternInRange s ((hadamardOrthonormal k *ᵥ x) j))
      ∧ satTail s (hadamardImage x) = 0 := by
  have hdpos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)
  have hall : ∀ j, ternInRange s ((hadamardOrthonormal k *ᵥ x) j) := by
    intro j
    have h1 := hinc j
    have h2 : μ * Real.sqrt (∑ i, x i * x i) / Real.sqrt ((2 : ℝ) ^ k) ≤ s := by
      have hc : (μ / Real.sqrt ((2 : ℝ) ^ k)) * (s * Real.sqrt ((2 : ℝ) ^ k)) = s * μ := by
        field_simp
      have hμn : 0 ≤ μ / Real.sqrt ((2 : ℝ) ^ k) := div_nonneg hμ0 hdpos.le
      calc μ * Real.sqrt (∑ i, x i * x i) / Real.sqrt ((2 : ℝ) ^ k)
          = (μ / Real.sqrt ((2 : ℝ) ^ k)) * Real.sqrt (∑ i, x i * x i) := by ring
        _ ≤ (μ / Real.sqrt ((2 : ℝ) ^ k)) * (s * Real.sqrt ((2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left hl2 hμn
        _ = s * μ := hc
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left hμ (le_of_lt hs)
        _ = s := by ring
    have h3 : |(hadamardOrthonormal k *ᵥ x) j| ≤ s := le_trans h1 h2
    unfold ternInRange
    calc |(hadamardOrthonormal k *ᵥ x) j| ≤ s := h3
      _ ≤ 3 * s / 2 := by linarith
  refine ⟨hall, ?_⟩
  unfold satTail
  rw [Finset.sum_eq_zero]
  intro i hi
  have hin : ternInRange s (hadamardImage x i) :=
    hall ((Fintype.equivFinOfCardEq (card_finPi_zmod k)).symm i)
  exact absurd hin (Finset.mem_filter.mp hi).2

/-- **Теорема 1, количественная половина.** При тех же посылках
полная квадратичная ошибка квантования тернарного квантователя на
образе Адамара не превосходит `d · (s/2)²` с `d = 2^k`: чистое
округление на полшага, без члена насыщения. -/
theorem hadamard_quant_error_le_of_l2_bound {k : ℕ} (s μ : ℝ)
    (x : (Fin k → ZMod 2) → ℝ) (hs : 0 < s) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1)
    (hl2 : Real.sqrt (∑ i, x i * x i) ≤ s * Real.sqrt ((2 : ℝ) ^ k))
    (hinc : ∀ j, |(hadamardOrthonormal k *ᵥ x) j| ≤
      μ * Real.sqrt (∑ i, x i * x i) / Real.sqrt ((2 : ℝ) ^ k)) :
    ∑ i, (hadamardImage x i - qTern s (hadamardImage x i)) ^ 2
      ≤ (2 ^ k : ℝ) * (s / 2) ^ 2 := by
  have h1 := (hadamard_satTail_zero_of_l2_bound s μ x hs hμ0 hμ hl2 hinc).2
  have h2 := ternary_split_le s hs (hadamardImage x)
  rw [h1] at h2
  simpa using h2

/-! ## Общий вспомогательный результат -/

/-- Если каждая координата лежит в тернарном диапазоне, хвост насыщения
равен нулю (отдельно выделенное утверждение; используется редукцией штрафа). -/
theorem satTail_eq_zero_of_forall_ternInRange {n : ℕ} (s : ℝ) (w : Fin n → ℝ)
    (hall : ∀ i, ternInRange s (w i)) : satTail s w = 0 := by
  unfold satTail
  rw [Finset.sum_eq_zero]
  intro i hi
  exact absurd (hall i) (Finset.mem_filter.mp hi).2

/-! ## Отрицательный пример: универсальной некогерентности нет -/

/-- **Закреплённый контрпример (отрицание универсальности).** Матрица
Адамара НЕ подавляет универсально ∞-норму: при `k = 1` у
постоянного вектора `x = (2, 2)` первая координата преобразования
`4/√2 = 2√2 ≈ 2.83`, тогда как `‖x‖₂ = 2√2`, т.е. `‖Hx‖∞ = ‖x‖₂`
(эффективное μ = √d = √2 > 1). При тернарном масштабе `s = 1` координата
`2√2 > 3/2` насыщается: `¬ternInRange 1 (H x 0)`, поэтому без посылок
μ/l² хвост насыщения ненулевой. -/
theorem hadamard_not_universally_incoherent : ¬ ternInRange 1
    ((hadamardOrthonormal 1 *ᵥ (fun _ : Fin 1 → ZMod 2 => (2 : ℝ)))
      (fun _ => (0 : ZMod 2))) := by
  have hval : ((hadamardOrthonormal 1 *ᵥ (fun _ : Fin 1 → ZMod 2 => (2 : ℝ)))
      (fun _ => (0 : ZMod 2))) = 4 / Real.sqrt 2 := by
    unfold hadamardOrthonormal hadamardReal Matrix.mulVec
    simp [dotProduct, sylvester, chi2, Fin.isValue]
    field_simp
    norm_num
  have hgt : (3 : ℝ) * 1 / 2 < 4 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)]
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have habs : |4 / Real.sqrt 2| = 4 / Real.sqrt 2 := abs_of_nonneg (by positivity)
  unfold ternInRange
  rw [hval, habs]
  exact not_le.mpr hgt

/-! ## Теорема 2: инвариантность логитов и редукция штрафа -/

/-- Ортонормальная матрица Сильвестра симметрична: `Hᵀ = H`. -/
theorem hadamardOrthonormal_transpose (k : ℕ) :
    (hadamardOrthonormal k)ᵀ = hadamardOrthonormal k := by
  unfold hadamardOrthonormal hadamardReal
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, sylvester_apply]
  rw [congrArg chi2 (Finset.sum_congr rfl fun l _ => mul_comm (j l) (i l))]

/-- **Теорема 2, часть (a): логиты инвариантны до квантования.**
Для любой матрицы весов `W` умножение входа слева на
ортонормальную `H` и последующая компенсация весов (`W·Hᵀ`) оставляет
каждый логит неизменным: `(W·Hᵀ) *ᵥ (H *ᵥ x) = W *ᵥ x`. Это чистая
ассоциативность матриц плюс `Hᵀ·H = 1` (симметрия + ортонормальность);
квантования ещё не было — после квантования `H x` тождество
становится приближённым, с оценкой ошибки из теоремы 1. -/
theorem hadamard_logits_invariance_mulVec {k : ℕ} {m : Type} [Fintype m]
    (W : Matrix m (Fin k → ZMod 2) ℝ)
    (x : (Fin k → ZMod 2) → ℝ) :
    (W * (hadamardOrthonormal k)ᵀ) *ᵥ (hadamardOrthonormal k *ᵥ x)
      = W *ᵥ x := by
  have hassoc : ((W * (hadamardOrthonormal k)ᵀ) *ᵥ (hadamardOrthonormal k *ᵥ x))
      = ((W * (hadamardOrthonormal k)ᵀ) * hadamardOrthonormal k) *ᵥ x := by
    simp
  have hsymm := hadamardOrthonormal_transpose k
  have hHT : (hadamardOrthonormal k)ᵀ * hadamardOrthonormal k = 1 := by
    have h2 := hadamardOrthonormal_mul_transpose (k := k)
    rw [hsymm] at h2
    rw [hsymm]
    exact h2
  rw [hassoc, Matrix.mul_assoc W, hHT, Matrix.mul_one]

/-- **Теорема 2, часть (b): редукция штрафа.** Если каждый сырой вес
блока лежит в тернарном диапазоне на диадическом уровне блока, хвост
насыщения внутри `groupStructuralPenalty` исчезает, а сертифицированный
локальный функционал `blockPenalty` (минимум наблюдаемой и структурной
ветвей) не превосходит чистый член округления в диапазоне
`2 · featureAbsSum X · √5 · lvl / 2`. -/
theorem blockPenalty_le_of_all_ternInRange {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : DyadicScaleCode)
    (hall : ∀ i, ternInRange (dyadicLevel k) (blockWeights e w g i)) :
    blockPenalty e X w g k
      ≤ 2 * featureAbsSum X * Real.sqrt 5 * dyadicLevel k / 2 := by
  have hs0 : satTail (dyadicLevel k) (blockWeights e w g) = 0 :=
    satTail_eq_zero_of_forall_ternInRange _ _ hall
  have hred : groupStructuralPenalty e X w g k
      = 2 * featureAbsSum X * Real.sqrt 5 * dyadicLevel k / 2 := by
    unfold groupStructuralPenalty
    rw [hs0, add_zero]
    have hpos : 0 < dyadicLevel k := dyadicLevel_pos k
    have h5 : Real.sqrt (5 * (dyadicLevel k / 2) ^ 2)
        = Real.sqrt 5 * dyadicLevel k / 2 := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 5), Real.sqrt_sq_eq_abs,
        abs_of_pos (by linarith : 0 < dyadicLevel k / 2)]
      ring
    rw [h5]
    ring
  unfold blockPenalty
  rw [hred]
  exact min_le_right _ _

/-- **Теорема 2 (объединённый мост).** При посылках теоремы 1 для
источника `x` (размерность `2^kk`, масштаб `s = dyadicLevel k`) блок, сырые
веса которого являются образом Адамара `x`, имеет каждый вес
в тернарном диапазоне (теорема 1 поточечно), поэтому сертифицированный
локальный функционал сводится к чистой оценке округления, а логиты,
вычисленные с компенсированными весами `W·Hᵀ` на `H x`, равны исходным `W *ᵥ x`
точно, до квантования. -/
theorem hadamard_ce_blockPenalty_reduction {kk G : ℕ} {V : Type} [Fintype V]
    (μ : ℝ) (x : (Fin kk → ZMod 2) → ℝ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1)
    (k : DyadicScaleCode)
    (hl2 : Real.sqrt (∑ i, x i * x i)
      ≤ dyadicLevel k * Real.sqrt ((2 : ℝ) ^ kk))
    (hinc : ∀ j, |(hadamardOrthonormal kk *ᵥ x) j| ≤
      μ * Real.sqrt (∑ i, x i * x i) / Real.sqrt ((2 : ℝ) ^ kk))
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (π : Fin 5 → (Fin kk → ZMod 2))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (hwt : blockWeights e w g = fun i => (hadamardOrthonormal kk *ᵥ x) (π i))
    (W : Matrix V (Fin kk → ZMod 2) ℝ) :
    (W * (hadamardOrthonormal kk)ᵀ) *ᵥ (hadamardOrthonormal kk *ᵥ x) = W *ᵥ x
      ∧ blockPenalty e X w g k
        ≤ 2 * featureAbsSum X * Real.sqrt 5 * dyadicLevel k / 2 := by
  refine ⟨hadamard_logits_invariance_mulVec W x, ?_⟩
  have hall : ∀ i, ternInRange (dyadicLevel k) (blockWeights e w g i) := by
    intro i
    rw [hwt]
    exact (hadamard_satTail_zero_of_l2_bound (dyadicLevel k) μ x
      (dyadicLevel_pos k) hμ0 hμ hl2 hinc).1 (π i)
  exact blockPenalty_le_of_all_ternInRange e X w g k hall

/-- **Безусловное исчезновение хвоста насыщения.** Для любой вещественной
ортогональной матрицы `A` и шага `s > 0`: если `‖x‖₂ ≤ 3s/2`, то ВСЕ координаты
образа `A *ᵥ x` лежат в тернарном диапазоне и хвост насыщения равен нулю.
В отличие от `hadamard_satTail_zero_of_l2_bound`, посылка μ-некогерентности
здесь не нужна: её роль играет неравенство Коши–Буняковского (`abs_mulVec_le_norm`).
Цена — порог `3s/2` вместо `s·√d`: это тривиальная некогерентность `μ = 1`. -/
theorem satTail_zero_of_norm_le {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A * Aᵀ = 1) (s : ℝ) (_hs : 0 < s)
    (x : m → ℝ) (hx : Real.sqrt (∑ j, x j * x j) ≤ 3 * s / 2) :
    ∀ i, ternInRange s ((A *ᵥ x) i) := by
  intro i
  unfold ternInRange
  exact (abs_mulVec_le_norm A hA x i).trans hx

/-- Специализация для ортонормированного преобразования Адамара: хвост
насыщения образа `H x` равен нулю, как только `‖x‖₂ ≤ 3s/2`. -/
theorem hadamard_satTail_zero_of_norm_le {k : ℕ} (s : ℝ) (hs : 0 < s)
    (x : (Fin k → ZMod 2) → ℝ) (hx : Real.sqrt (∑ j, x j * x j) ≤ 3 * s / 2) :
    (∀ j, ternInRange s ((hadamardOrthonormal k *ᵥ x) j))
      ∧ satTail s (hadamardImage x) = 0 := by
  have hall := satTail_zero_of_norm_le (hadamardOrthonormal k) hadamardOrthonormal_mul_transpose s hs x hx
  refine ⟨fun j => hall j, ?_⟩
  exact satTail_eq_zero_of_forall_ternInRange s (hadamardImage x)
    (fun i => hall
      ((Fintype.equivFinOfCardEq (card_finPi_zmod k)).symm i))

/-- **Второй момент ошибки равномерного квантователя — `s²/12`.** Ошибка
округления до ближайшего узла сетки с шагом `s` равномерна на ячейке
`[-s/2, s/2]`; её второй момент (на единицу длины ячейки) равен `s²/12`.
Это точное среднее (не худший случай `s²/4` из `gridQ_error`): данные, для
которых ошибка округления равномерна по ячейке, теряют ровно `s²/12` на
координату независимо от распределения — вращение Адамара меняет лишь долю
координат, попадающих в клиппинг, а не эту величину. -/
theorem uniform_quant_second_moment (s : ℝ) (hs : 0 < s) :
    (∫ t in (-s / 2)..(s / 2), t ^ 2) / s = s ^ 2 / 12 := by
  rw [integral_pow]
  have h2 : (2 : ℝ) + 1 ≠ 0 := by norm_num
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  field_simp
  ring_nf

end Hagi.Contracts.HadamardTernaryBridge
