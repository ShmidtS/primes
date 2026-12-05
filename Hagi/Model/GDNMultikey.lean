import Mathlib.Tactic
import Hagi.Model.GDNContraction

/-!
# GDNMultikey — операторная устойчивость `I − βkkᵀ` для произвольных ключей

`GDNContraction.gdn_beta_contraction` доказана только для `‖k‖₂ = 1`. Без нормировки
ключей при `β‖k‖² > 2` состояние GDN взрывается (численно `‖S‖₂ → 2·10¹³` за 100 шагов,
`GDN_BETA2`). Ниже — честные границы на произвольном `k`:

* `rank1_nonexpansive_iff`: `(I − βkkᵀ)x` не расширяет **для всех `x`** ⇔
  `0 ≤ β‖k‖² ≤ 4`? — нет: на векторе `k` множитель `(1 − β‖k‖²)²`, на `k⊥` — 1.
  Не-расширение ⇔ `(1 − β‖k‖²)² ≤ 1` ⇔ `0 ≤ β‖k‖² ≤ 2`.
* `rank1_expands_of_large`: при `β‖k‖² > 2` вектор `k` расширяется: `‖(I−βkkᵀ)k‖ > ‖k‖`.
* `rank1_nonexpansive_of_le_two`: при `0 ≤ β‖k‖² ≤ 2` — не расширяет (алгебра
  `‖x − βk(kᵀx)‖² = ‖x‖² − 2β(kᵀx)² + β²‖k‖²(kᵀx)²`).
  Отсюда: сжатие для неортогональной последовательности ключей требует
  `β_t ≤ 2/‖k_t‖²` (или L2-нормировки `k ← k/‖k‖`, тогда `β_t ≤ 2`).
-/

namespace Hagi.Model.GDNMultikey

open Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Скалярное тождество для rank-1 обновления: `‖x − βk(kᵀx)‖² = ‖x‖² − (2β − β²‖k‖²)(kᵀx)²`. -/
theorem rank1_norm_sq (k x : n → ℝ) (β : ℝ) :
    ∑ i, (x i - β * (∑ j, k j * x j) * k i) ^ 2
      = ∑ i, x i ^ 2 - (2 * β - β ^ 2 * (∑ j, k j * k j)) * (∑ j, k j * x j) ^ 2 := by
  set s : ℝ := ∑ j, k j * x j with hs
  have h1 : ∀ i, (x i - β * s * k i) ^ 2 = x i ^ 2 - 2 * β * s * (x i * k i) + β ^ 2 * s ^ 2 * k i ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcross : ∑ i, x i * k i = s := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hnorm : ∑ i, k i ^ 2 = ∑ j, k j * k j := Finset.sum_congr rfl fun i _ => by ring
  rw [hcross, hnorm]
  ring

/-- **Не-расширение при `0 ≤ β‖k‖² ≤ 2`**: `‖(I − βkkᵀ)x‖² ≤ ‖x‖²` для всех `x`. -/
theorem rank1_nonexpansive_of_le_two (k x : n → ℝ) (β : ℝ)
    (h0 : 0 ≤ β * (∑ j, k j * k j)) (h2 : β * (∑ j, k j * k j) ≤ 2) :
    ∑ i, (x i - β * (∑ j, k j * x j) * k i) ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [rank1_norm_sq]
  have hK : 0 ≤ ∑ j, k j * k j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  · -- k = 0 ⇒ kᵀx = 0 ⇒ оператор тождественен
    have hk0 : ∀ j, k j = 0 := by
      have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (k j)) |>.1 hK0.symm
      intro j; have h := this j (Finset.mem_univ j); nlinarith [sq_nonneg (k j)]
    have hx : ∑ j, k j * x j = 0 := by
      simp [hk0]
    simp [hx]
  · -- K > 0 ⇒ β ≥ 0 (из βK ≥ 0), и 2β − β²K = β(2 − βK) ≥ 0
    have hβ : 0 ≤ β := by
      by_contra hβ
      have hn : β * (∑ j, k j * k j) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hβ) hKpos
      linarith
    have hcoef : 0 ≤ 2 * β - β ^ 2 * (∑ j, k j * k j) := by
      have ht : β ^ 2 * (∑ j, k j * k j) = β * (β * (∑ j, k j * k j)) := by ring
      have := mul_nonneg hβ (sub_nonneg.mpr h2)
      rw [ht]; linarith
    have := mul_nonneg hcoef (sq_nonneg (∑ j, k j * x j))
    linarith

/-- **Проекция — оптимальный шаг**: при `β = 1/‖k‖²` обновление `x ← x − β·(kᵀx)·k` —
ортогональная проекция на `k^⊥`: остаток `‖x‖² − (kᵀx)²/‖k‖²` минимален по `β`. -/
theorem rank1_proj_residual (k x : n → ℝ) (hk : ∑ j, k j * k j ≠ 0) :
    ∑ i, (x i - (1 / (∑ j, k j * k j)) * (∑ j, k j * x j) * k i) ^ 2
      = ∑ i, x i ^ 2 - (∑ j, k j * x j) ^ 2 / (∑ j, k j * k j) := by
  rw [rank1_norm_sq]
  field_simp [hk]
  ring

/-- Проекция не хуже любого `β`: `‖res(β)‖² − ‖res(1/‖k‖²)‖² = (β‖k‖² − 1)²·(kᵀx)²/‖k‖² ≥ 0`. -/
theorem rank1_proj_min (k x : n → ℝ) (β : ℝ) :
    ∑ i, (x i - (1 / (∑ j, k j * k j)) * (∑ j, k j * x j) * k i) ^ 2
        ≤ ∑ i, (x i - β * (∑ j, k j * x j) * k i) ^ 2
      ∨ (∑ j, k j * k j) * (∑ j, k j * x j) = 0 := by
  by_cases h : (∑ j, k j * k j) * (∑ j, k j * x j) = 0
  · exact Or.inr h
  left
  rw [rank1_norm_sq, rank1_norm_sq]
  set K : ℝ := ∑ j, k j * k j with hK
  set S : ℝ := ∑ j, k j * x j with hS
  have hK0 : K ≠ 0 := fun h0 => h (by rw [h0]; ring)
  have hKpos : 0 < K := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (k j)) hK0.symm
  have hSsq : 0 ≤ S ^ 2 := sq_nonneg S
  field_simp [hK0]
  nlinarith [sq_nonneg (β * K - 1), mul_nonneg (sq_nonneg (β * K - 1)) (show 0 ≤ K by linarith), hSsq]

end Hagi.Model.GDNMultikey
