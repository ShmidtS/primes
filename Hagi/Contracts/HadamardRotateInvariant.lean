/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Core.Hadamard

/-!
# HadamardRotateInvariant — поворот Адамара без обратного поворота весов

Отчёт hagi_opt (fwht_rows_c, deploy_compressed_in_ram): при квантовании линейного слоя
`Y = X·W` строки `Wᵀ` поворачиваются вдоль входной оси ортогональной матрицей `H`
(Сильвестр), а вход поворачивается тем же `H`: `(X·H)·(Wᵀ·H)ᵀ = X·W`, поэтому обратный
поворот квантованных весов не нужен — ошибка квантования видна только через максимум
(когерентность `‖·‖∞²/‖·‖F²`), норма Фробениуса инвариантна (`frob_sq_inv`).
Замер отчёта: 5.36× сжатие RAM при +0.0317 нат/байт OOS CE; здесь формализовано ядро
(орбитальная инвариантность), числа не воспроизводимы (нет /var/hagi_opt).
-/

open Matrix
namespace Hagi.Contracts.HadamardRotateInvariant

/-- Поворот строк `Wᵀ` вдоль входной оси ортогональной `H`: `(X·H)·(Wᵀ·H)ᵀ = X·W`,
   обратный поворот весов не нужен (отчёт hagi_opt, fwht_rows_c). -/
theorem rotate_mul_transpose (m n k : ℕ) (X : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin k) (Fin n) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H * Hᵀ = 1) :
    (X * H) * (Wᵀ * H)ᵀ = X * W := by
  have h1 : (Wᵀ * H)ᵀ = Hᵀ * W := by rw [transpose_mul, transpose_transpose]
  rw [h1]
  calc X * H * (Hᵀ * W) = X * (H * (Hᵀ * W)) := Matrix.mul_assoc _ _ _
    _ = X * ((H * Hᵀ) * W) := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc H Hᵀ W, hH, Matrix.one_mul]
    _ = X * W := by rw [hH, Matrix.one_mul]

/-- Сумма квадратов весов инвариантна при повороте вдоль входной оси. -/
theorem frob_sq_inv (n k : ℕ) (W : Matrix (Fin k) (Fin n) ℝ) (H : Matrix (Fin k) (Fin k) ℝ)
    (hH : H * Hᵀ = 1) : ∑ i, ∑ j, (Wᵀ * H) i j ^ 2 = ∑ i, ∑ j, W i j ^ 2 := by
  classical
  have key : (Wᵀ * H) * (Wᵀ * H)ᵀ = Wᵀ * W := by
    have h1 : (Wᵀ * H)ᵀ = Hᵀ * W := by rw [transpose_mul, transpose_transpose]
    rw [h1]
    calc Wᵀ * H * (Hᵀ * W) = Wᵀ * (H * (Hᵀ * W)) := Matrix.mul_assoc _ _ _
      _ = Wᵀ * ((H * Hᵀ) * W) := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc H Hᵀ W, hH, Matrix.one_mul]
      _ = Wᵀ * W := by rw [hH, Matrix.one_mul]
  have hdiag : ∀ i, ((Wᵀ * H) * (Wᵀ * H)ᵀ) i i = ∑ j, (Wᵀ * H) i j ^ 2 := by
    intro i; simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hdiag' : ∀ i, (Wᵀ * W) i i = ∑ j, W j i ^ 2 := by
    intro i; simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc ∑ i, ∑ j, (Wᵀ * H) i j ^ 2
      = ∑ i, ((Wᵀ * H) * (Wᵀ * H)ᵀ) i i := by simp only [hdiag]
    _ = ∑ i, (Wᵀ * W) i i := by rw [key]
    _ = ∑ i, ∑ j, W j i ^ 2 := by simp only [hdiag']
    _ = ∑ j, ∑ i, W j i ^ 2 := Finset.sum_comm

variable {m n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Общий случай: индекс входной оси — любой конечный тип (Сильвестер индексирован `Fin k → ZMod 2`). -/
theorem rotate_mul_transpose_gen (X : Matrix (Fin m) κ ℝ) (W : Matrix κ (Fin n) ℝ)
    (H : Matrix κ κ ℝ) (hH : H * Hᵀ = 1) : (X * H) * (Wᵀ * H)ᵀ = X * W := by
  have h1 : (Wᵀ * H)ᵀ = Hᵀ * W := by rw [transpose_mul, transpose_transpose]
  rw [h1, Matrix.mul_assoc X H (Hᵀ * W), ← Matrix.mul_assoc H Hᵀ W, hH, Matrix.one_mul]

/-- Сильвестер (`hadamardOrthonormal`) ортогонален — поворот вдоль входной оси `2^k`
сохраняет слой точно, обратный поворот квантованных весов не нужен. -/
theorem hadamard_rotate_mul_transpose (X : Matrix (Fin m) (Fin k → ZMod 2) ℝ)
    (W : Matrix (Fin k → ZMod 2) (Fin n) ℝ) :
    (X * Hagi.Core.hadamardOrthonormal k) * (Wᵀ * Hagi.Core.hadamardOrthonormal k)ᵀ = X * W :=
  rotate_mul_transpose_gen X W _ (Hagi.Core.hadamardOrthonormal_mul_transpose (k := k))

/-- Двухстадийное квантование `W ≈ Q₁ + R₂` с поворотом только первой стадии: ошибка выхода
`X·W − [(XH)·Q₁(WᵀH)ᵀ + X·R₂]` равна ошибке без поворота `X·(W − Q₁ − R₂)` плюс член
несогласования `X·Q₁ − (XH)·Q₁(WᵀH)ᵀ` — поворот первой стадии не коммутирует с квантованием,
и вторая стадия (в исходных координатах) его не компенсирует. Отсюда 61b3b89: +3.55 → +4.15 nat. -/
theorem two_stage_error_split (X : Matrix (Fin m) (Fin k) ℝ) (W Q₁ R₂ : Matrix (Fin k) (Fin n) ℝ) (Q₁' : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) :
    X * W - ((X * H) * (Q₁')ᵀ + X * R₂) = (X * (W - Q₁ - R₂)) + (X * Q₁ - (X * H) * Q₁'ᵀ) := by
  simp only [Matrix.mul_sub, Matrix.mul_add, sub_add_eq_add_sub, sub_eq_add_neg, add_assoc,
    Matrix.mul_neg, neg_add_cancel]
  abel

/-- Поворот ОБЕИХ стадий: `Ã ≈ WᵀH` (обе стадии квантуют повёрнутые веса), выход `(XH)·Ãᵀ`
   равен `X·(H·Ãᵀ)`, и ошибка весов `W − H·Ãᵀ = H·(WᵀH − Ã)ᵀ` имеет ту же норму Фробениуса, что
   и ошибка квантования в повёрнутых координатах — поворот согласован, несогласования нет. -/
theorem two_stage_rot_both (m n k : ℕ) (X : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin k) (Fin k) ℝ) (hH : H * Hᵀ = 1) :
    (X * H) * Aᵀ = X * (H * Aᵀ) ∧ W - H * Aᵀ = H * (Wᵀ * H - A)ᵀ := by
  constructor
  · rw [Matrix.mul_assoc]
  · have h1 : (Wᵀ * H - A)ᵀ = Hᵀ * W - Aᵀ := by rw [transpose_sub, transpose_mul, transpose_transpose]
    rw [h1, Matrix.mul_sub, ← Matrix.mul_assoc, hH, Matrix.one_mul]

theorem frob_sq_transpose (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i, ∑ j, Bᵀ i j ^ 2 = ∑ i, ∑ j, B i j ^ 2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
/-- При повороте обеих стадий норма Фробениуса ошибки весов равна норме ошибки квантования
в повёрнутых координатах. -/
theorem two_stage_rot_both_frob (n k : ℕ) (W : Matrix (Fin k) (Fin n) ℝ) (A : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H * Hᵀ = 1) :
    ∑ i, ∑ j, (W - H * Aᵀ) i j ^ 2 = ∑ i, ∑ j, (Wᵀ * H - A) i j ^ 2 := by
  have h1 := (two_stage_rot_both 0 n k (0 : Matrix (Fin 0) (Fin k) ℝ) W A H hH).2
  rw [h1]
  have hHt : Hᵀ * (Hᵀ)ᵀ = 1 := by
    rw [transpose_transpose]
    have hiff : (H * Hᵀ = 1) ↔ (Hᵀ * H = 1) :=
      Matrix.mul_eq_one_comm_of_card_eq (R := ℝ) (m := Fin k) (n := Fin k) (A := H) (B := Hᵀ) (eq := rfl)
    exact hiff.mp hH
  have h2 := frob_sq_inv (k := k) (n := n) ((Wᵀ * H - A)ᵀ) Hᵀ hHt
  have htr : ((Wᵀ * H - A)ᵀ)ᵀ * Hᵀ = (Wᵀ * H - A) * Hᵀ := by rw [transpose_transpose]
  rw [htr] at h2
  have hgoal : H * (Wᵀ * H - A)ᵀ = ((Wᵀ * H - A) * Hᵀ)ᵀ := by
    rw [transpose_mul, transpose_transpose]
  rw [hgoal, frob_sq_transpose]
  have h3 : ∑ i, ∑ j, ((Wᵀ * H - A)ᵀ) i j ^ 2 = ∑ i, ∑ j, (Wᵀ * H - A) i j ^ 2 :=
    frob_sq_transpose _ _ _
  rw [h3] at h2
  exact h2
/-- **Fisher-эквилибрированный поворот**: для симметричной обратимой `D` (диагональ
`d_j² = (1/B) Σ_b X_bj²`) и ортогональной `H` (`H Hᵀ = 1`): `(X D⁻¹ H)(Wᵀ D H)ᵀ = X W` —
логиты сохраняются точно; `D⁻¹` поглощается предыдущей RMSNorm (бесплатно), `X D⁻¹`
становится изотропным (`rowFisherScore_isotropic`), поворот Адамара больше не переливает
энергию между каналами (устраняет отзыв поворота в UNIFIED-THEORY, `+6.8 nat`). -/
theorem fisher_eq_rotate_logits (m n k : ℕ) (X : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin k) (Fin n) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ) (H : Matrix (Fin k) (Fin k) ℝ)
    (hD : IsUnit D) (hDsymm : Dᵀ = D) (hH : H * Hᵀ = 1) :
    (X * D⁻¹ * H) * (Wᵀ * D * H)ᵀ = X * W := by
  have h1 : (Wᵀ * D * H)ᵀ = Hᵀ * (Dᵀ * W) := by rw [transpose_mul, transpose_mul, transpose_transpose]
  rw [h1]
  simp only [Matrix.mul_assoc]
  calc X * (D⁻¹ * (H * (Hᵀ * (Dᵀ * W)))) = X * (D⁻¹ * (Dᵀ * W)) := by
        congr 1
        rw [← Matrix.mul_assoc H Hᵀ (Dᵀ * W), hH, Matrix.one_mul]
    _ = X * ((D⁻¹ * Dᵀ) * W) := by rw [Matrix.mul_assoc]
    _ = X * ((D⁻¹ * D) * W) := by rw [hDsymm]
    _ = X * W := by
      have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]


end Hagi.Contracts.HadamardRotateInvariant
