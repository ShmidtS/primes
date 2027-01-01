/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/

import Hagi.Math.MarkovTowerBounds

/-!
# MarkovTowerSchedule — расписания и произведения для башни ядер (P2-389)

Третья часть распила `FreedmanMarkov`: оценки произведений с затуханием
(`prod_one_sub_le_exp`), степенные расписания (`rpow_third_step`,
`sum_pow_two_thirds_lower*`), переносы по `Ico`, `prod_schedule*`.
-/

namespace Hagi.Math

open Hagi.Math

/-- **Произведение с затуханием.** Для `x_i ∈ [0,1]`: `Π_{i<k}(1 − x_i) ≤ exp(−Σ_{i<k} x_i)`. -/
theorem prod_one_sub_le_exp {k : ℕ} (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (∏ i ∈ Finset.range k, (1 - x i)) ≤ Real.exp (-∑ i ∈ Finset.range k, x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 : 0 ≤ ∏ i ∈ Finset.range k, (1 - x i) := by
        exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hx i).2)
      have h2 : 1 - x k ≤ Real.exp (-(x k)) := by
        have := Real.add_one_le_exp (-x k)
        linarith [this]
      calc (∏ i ∈ Finset.range k, (1 - x i)) * (1 - x k)
          ≤ Real.exp (-∑ i ∈ Finset.range k, x i) * (1 - x k) :=
            mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hx k).2)
        _ ≤ Real.exp (-∑ i ∈ Finset.range k, x i) * Real.exp (-(x k)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp (-(∑ i ∈ Finset.range k, x i + x k)) := by rw [← Real.exp_add]; ring_nf

/-- **Шаг вогнутости кубического корня.** При `a ≥ 1`:
`(a+1)^(1/3) ≤ a^(1/3) + 1/(3·a^(2/3))`. -/
theorem rpow_third_step {a : ℝ} (ha : 1 ≤ a) :
    (a + 1) ^ ((1 : ℝ) / 3) ≤ a ^ ((1 : ℝ) / 3) + 1 / (3 * a ^ ((2 : ℝ) / 3)) := by
  have ha0 : 0 < a := by linarith
  set u : ℝ := a ^ ((1 : ℝ) / 3) with hu
  set v : ℝ := a ^ ((2 : ℝ) / 3) with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos ha0 _
  have hv0 : 0 < v := Real.rpow_pos_of_pos ha0 _
  have hu3 : u ^ 3 = a := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    norm_num
  have hv3 : v ^ 3 = a ^ 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    norm_num
  have huv : u * u = v := by
    rw [hu, hv, ← Real.rpow_add ha0]
    norm_num
  have hw0 : 0 < (a + 1) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hw3 : ((a + 1) ^ ((1 : ℝ) / 3)) ^ 3 = a + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hcub : ((a + 1) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (u + 1 / (3 * v)) ^ 3 := by
    rw [hw3]
    have hkey : (u + 1 / (3 * v)) ^ 3 = a + 1 + u / (3 * v ^ 2) + 1 / (27 * v ^ 3) := by
      field_simp
      nlinarith [huv, hu3, mul_pos hu0 hu0]
    rw [hkey]
    have hnn : 0 ≤ u / (3 * v ^ 2) + 1 / (27 * v ^ 3) := by positivity
    linarith
  by_contra h
  have hlt := pow_lt_pow_left₀ (not_le.mp h) (by positivity) (by decide : (3 : ℕ) ≠ 0)
  linarith

/-- **Телескоп для расписания.** `Σ_{i<k}(i+2)^(−2/3) ≥ 3·((k+2)^(1/3) − 2^(1/3))`. -/
theorem sum_pow_two_thirds_lower (k : ℕ) :
    (∑ i ∈ Finset.range k, ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))
      ≥ 3 * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by
        rw [← Nat.cast_one]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k + 1))
      have hstep := rpow_third_step (a := (k : ℝ) + 2) hk1
      have hneg : ((k : ℝ) + 2) ^ (-((2 : ℝ) / 3)) = 1 / (3 * ((k : ℝ) + 2) ^ ((2 : ℝ) / 3)) * 3 := by
        rw [Real.rpow_neg (by linarith), one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
      have hpos : 0 < ((k : ℝ) + 2) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
      have hcast : (((k + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3) = ((k : ℝ) + 2 + 1) ^ ((1 : ℝ) / 3) := by
        push_cast
        ring_nf
      rw [hcast, hneg]
      linarith

/-- **Затухание расписания.** При `0 ≤ c ≤ 2^(2/3)`:
`Π_{i<k}(1 − c·(i+2)^(−2/3)) ≤ exp(−3c·((k+2)^(1/3) − 2^(1/3)))`. -/
theorem prod_schedule_le_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ (2 : ℝ) ^ ((2 : ℝ) / 3)) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))))
      ≤ Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (2 : ℝ) ^ ((1 : ℝ) / 3))) := by
  have hx : ∀ i : ℕ, 0 ≤ c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)) ∧ c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)) ≤ 1 := by
    intro i
    constructor
    · exact mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _)
    · calc c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))
        ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (by positivity) _)
        _ ≤ 1 := by
          have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
          have hle : (2 : ℝ) / ((i : ℝ) + 2) ≤ 1 := by
            rw [div_le_one hi2]
            exact_mod_cast Nat.le_add_left 2 i
          calc (2 : ℝ) ^ ((2 : ℝ) / 3) * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))
              = ((2 : ℝ) / ((i : ℝ) + 2)) ^ ((2 : ℝ) / 3) := by
                rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity), ← one_div, div_eq_mul_inv]
                ring
            _ ≤ (1 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
            _ = 1 := Real.one_rpow _
  have h := @prod_one_sub_le_exp k (fun i => c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) hx
  have hs := sum_pow_two_thirds_lower k
  have hs' := mul_le_mul_of_nonneg_left hs hc0
  rw [Finset.mul_sum] at hs'
  refine le_trans h ?_
  have hmono : Real.exp (-∑ i ∈ Finset.range k, c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))
      ≤ Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (2 : ℝ) ^ ((1 : ℝ) / 3))) := by
    apply Real.exp_le_exp.mpr
    have heq : (-3 : ℝ) * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (2 : ℝ) ^ ((1 : ℝ) / 3))
        = -(c * (3 * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (2 : ℝ) ^ ((1 : ℝ) / 3)))) := by ring
    rw [heq]
    linarith
  exact hmono

/-- **Телескоп для расписания со сдвигом.** При `1 ≤ t`:
`Σ_{j<m}(t+j)^(−2/3) ≥ 3·((t+m)^(1/3) − t^(1/3))`. -/
theorem sum_pow_two_thirds_lower_shift (t : ℕ) (ht : 1 ≤ t) (m : ℕ) :
    (∑ j ∈ Finset.range m, ((t : ℝ) + (j : ℝ)) ^ (-((2 : ℝ) / 3)))
      ≥ 3 * (((t : ℝ) + (m : ℝ)) ^ ((1 : ℝ) / 3) - (t : ℝ) ^ ((1 : ℝ) / 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (1 : ℝ) ≤ (t : ℝ) + (m : ℝ) := by
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        linarith
      have hstep := rpow_third_step (a := (t : ℝ) + (m : ℝ)) hk1
      have hneg : ((t : ℝ) + (m : ℝ)) ^ (-((2 : ℝ) / 3))
          = 1 / (3 * ((t : ℝ) + (m : ℝ)) ^ ((2 : ℝ) / 3)) * 3 := by
        rw [Real.rpow_neg (by linarith), one_div, mul_inv_rev, mul_assoc,
          inv_mul_cancel₀ (by norm_num), mul_one]
      have hpos : 0 < ((t : ℝ) + (m : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
      have hcast : ((t : ℝ) + ((m + 1 : ℕ) : ℝ)) = (t : ℝ) + (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, hneg]
      linarith

/-- `Ico a b` — сдвиг `range (b − a)` (сумма). -/
theorem sum_Ico_eq_range_add (a b : ℕ) (f : ℕ → ℝ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, f i) = ∑ j ∈ Finset.range (b - a), f (a + j) := by
  have hIco : (Finset.Ico a b : Finset ℕ) = (Finset.range (b - a)).image (a + ·) := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x - a, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hIco, Finset.sum_image (fun x _ y _ h => add_left_cancel h)]

/-- `Ico a b` — сдвиг `range (b − a)` (произведение). -/
theorem prod_Ico_eq_range_add (a b : ℕ) (f : ℕ → ℝ) (hab : a ≤ b) :
    (∏ i ∈ Finset.Ico a b, f i) = ∏ j ∈ Finset.range (b - a), f (a + j) := by
  have hIco : (Finset.Ico a b : Finset ℕ) = (Finset.range (b - a)).image (a + ·) := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x - a, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hIco, Finset.prod_image (fun x _ y _ h => add_left_cancel h)]

/-- **Затухание расписания на отрезке.** При `0 ≤ c ≤ 2^(2/3)`, `a ≤ b`:
`Π_{a ≤ i < b}(1 − c·(i+2)^(−2/3)) ≤ exp(−3c·((b+2)^(1/3) − (a+2)^(1/3)))`. -/
theorem prod_schedule_Ico_le_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ (2 : ℝ) ^ ((2 : ℝ) / 3))
    (a b : ℕ) (hab : a ≤ b) :
    (∏ i ∈ Finset.Ico a b, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))))
      ≤ Real.exp (-3 * c * (((b : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((a : ℝ) + 2) ^ ((1 : ℝ) / 3))) := by
  -- функция отрезка
  set f : ℕ → ℝ := fun i => c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)) with hf
  have hx : ∀ i : ℕ, 0 ≤ f i ∧ f i ≤ 1 := by
    intro i
    constructor
    · exact mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _)
    · refine le_trans (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (by positivity) _)) ?_
      have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hle : (2 : ℝ) / ((i : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hi2]
        exact_mod_cast Nat.le_add_left 2 i
      calc (2 : ℝ) ^ ((2 : ℝ) / 3) * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))
          = ((2 : ℝ) / ((i : ℝ) + 2)) ^ ((2 : ℝ) / 3) := by
            rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity),
              ← one_div, div_eq_mul_inv]
            ring
        _ ≤ (1 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 1 := Real.one_rpow _
  -- ключ: произведение ≤ exp(−Σ f)
  have hkey := prod_one_sub_le_exp (k := b - a) (x := fun j => f (a + j)) (hx := fun j => hx (a + j))
  have hsum := sum_Ico_eq_range_add a b f hab
  have hprod := prod_Ico_eq_range_add a b (fun i => 1 - f i) hab
  rw [← hsum, ← hprod] at hkey
  -- нижняя оценка суммы
  have hs := sum_pow_two_thirds_lower_shift (a + 2) (by omega) (b - a)
  have hab' : ((a + 2 : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) = (b : ℝ) + 2 := by
    push_cast
    rw [Nat.cast_sub hab]
    ring
  rw [hab'] at hs
  have ha2 : ((a + 2 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
  rw [ha2] at hs
  -- Σ_{Ico} f = c · Σ (i+2)^(−2/3)
  have e : (∑ i ∈ Finset.Ico a b, f i)
      = c * (∑ i ∈ Finset.Ico a b, ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) := by
    rw [hf]
    rw [Finset.mul_sum]
  have ha2' : (((a + 2 : ℕ) : ℝ)) = ((a : ℝ) + 2) := ha2
  have hsIco : (∑ i ∈ Finset.Ico a b, ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))
      ≥ 3 * (((b : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((a : ℝ) + 2) ^ ((1 : ℝ) / 3)) := by
    have hc : ∀ j : ℕ, (((a + j : ℕ) : ℝ) + 2) = ((a + 2 : ℕ) : ℝ) + (j : ℝ) := by
      intro j
      push_cast
      ring
    calc (∑ i ∈ Finset.Ico a b, ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))
        = ∑ j ∈ Finset.range (b - a), (((a + j : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)) :=
          sum_Ico_eq_range_add a b (fun i => ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) hab
      _ = ∑ j ∈ Finset.range (b - a), (((a : ℝ) + 2) + (j : ℝ)) ^ (-((2 : ℝ) / 3)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hc j, ha2]
      _ ≥ 3 * (((b : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((a : ℝ) + 2) ^ ((1 : ℝ) / 3)) := hs
  have hs' := mul_le_mul_of_nonneg_left hsIco hc0
  have hs'' : c * (∑ i ∈ Finset.Ico a b, ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))
      ≥ c * (3 * (((b : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((a : ℝ) + 2) ^ ((1 : ℝ) / 3))) := hs'
  rw [← e] at hs''
  -- монотонность экспоненты
  have hmono : Real.exp (-∑ i ∈ Finset.Ico a b, f i)
      ≤ Real.exp (-3 * c * (((b : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((a : ℝ) + 2) ^ ((1 : ℝ) / 3))) := by
    apply Real.exp_le_exp.mpr
    have he : (-3 : ℝ) * c * (((b : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((a : ℝ) + 2) ^ ((1 : ℝ) / 3))
        = -(c * (3 * (((b : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((a : ℝ) + 2) ^ ((1 : ℝ) / 3)))) := by ring
    rw [he]
    linarith
  have hprod' : (∏ i ∈ Finset.Ico a b, (1 - f i)) = ∏ i ∈ Finset.Ico a b, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) := by
    rw [hf]
  rw [← hprod'] at hkey
  exact le_trans hkey hmono
/-- **Сумма с затуханием.** Если каждый шаг `S (i+1) − S i` (при `i < k`) переносит
вес `≥ u` (`u ≤ c·ΔS`), то `Σ_{j<k} exp(−c(S k − S j)) ≤ 1/(1 − e^{−u})` — равномерно
по `k`. -/
theorem decay_step_sum_bound (S : ℕ → ℝ) (c u : ℝ) (hc : 0 < c) (hu : 0 < u)
    (k : ℕ) (hstep : ∀ i, i < k → u ≤ c * (S (i + 1) - S i)) :
    (∑ j ∈ Finset.range k, Real.exp (-c * (S k - S j)))
      ≤ 1 / (1 - Real.exp (-u)) := by
  have he1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-u) := by linarith
  have hB : (1 - Real.exp (-u)) * (1 / (1 - Real.exp (-u))) = 1 := by
    rw [mul_div_cancel₀ _ hd.ne']
  have hB2 : Real.exp (-u) * (1 / (1 - Real.exp (-u))) + Real.exp (-u)
      ≤ 1 / (1 - Real.exp (-u)) := by
    have h1 : Real.exp (-u) * (1 / (1 - Real.exp (-u))) = Real.exp (-u) / (1 - Real.exp (-u)) :=
      mul_one_div _ _
    nlinarith
  -- индукция по `m`: утверждение для `k = m + 1`
  have main : ∀ m : ℕ, (∀ i, i < m + 1 → u ≤ c * (S (i + 1) - S i))
      → (∑ j ∈ Finset.range (m + 1), Real.exp (-c * (S (m + 1) - S j)))
      ≤ 1 / (1 - Real.exp (-u)) := by
    intro m
    induction m with
    | zero =>
        intro hstep'
        rw [Nat.zero_add]
        simp only [Finset.range_one, Finset.sum_singleton]
        have h0 := hstep' 0 (by omega)
        have hB' : 1 / (1 - Real.exp (-u)) - Real.exp (-u) * (1 / (1 - Real.exp (-u))) = 1 := by
          calc _ = (1 - Real.exp (-u)) * (1 - Real.exp (-u))⁻¹ := by ring
            _ = 1 := by rw [← one_div]; exact hB
        calc Real.exp (-c * (S (0 + 1) - S 0)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / (1 - Real.exp (-u)) := by
            have heB : 0 ≤ Real.exp (-u) * (1 / (1 - Real.exp (-u))) :=
              mul_nonneg (Real.exp_pos _).le (by positivity)
            linarith
    | succ m ih =>
        intro hstep'
        rw [Finset.sum_range_succ]
        have hk : u ≤ c * (S (m + 1 + 1) - S (m + 1)) := hstep' (m + 1) (by omega)
        have ih' := ih (fun i hi => hstep' i (by omega))
        have hterm : ∀ j ∈ Finset.range (m + 1),
            Real.exp (-c * (S (m + 1 + 1) - S j))
              = Real.exp (-c * (S (m + 1) - S j)) * Real.exp (-c * (S (m + 1 + 1) - S (m + 1))) := by
          intro j _
          rw [← Real.exp_add]
          congr 1
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        have hlast : Real.exp (-c * (S (m + 1 + 1) - S (m + 1))) ≤ Real.exp (-u) :=
          Real.exp_le_exp.mpr (by linarith)
        have hA : (∑ j ∈ Finset.range (m + 1), Real.exp (-c * (S (m + 1) - S j)))
            * Real.exp (-c * (S (m + 1 + 1) - S (m + 1)))
            ≤ (1 / (1 - Real.exp (-u))) * Real.exp (-u) := by
          calc (∑ j ∈ Finset.range (m + 1), Real.exp (-c * (S (m + 1) - S j)))
              * Real.exp (-c * (S (m + 1 + 1) - S (m + 1)))
              ≤ (∑ j ∈ Finset.range (m + 1), Real.exp (-c * (S (m + 1) - S j))) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
                  (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le))
            _ ≤ (1 / (1 - Real.exp (-u))) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right ih' (Real.exp_pos _).le
        have hcomm : (1 / (1 - Real.exp (-u))) * Real.exp (-u)
            = Real.exp (-u) * (1 / (1 - Real.exp (-u))) := mul_comm _ _
        linarith
  by_cases hk0 : k = 0
  · subst k; simp [hu.le]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact main m hstep

/-- **Нижняя граница шага кубического корня.** При `1 ≤ a`:
`(a+1)^(1/3) − a^(1/3) ≥ 1/(3·(a+1)^(2/3))` (разность кубов). -/
theorem rpow_third_step_lower {a : ℝ} (ha : 1 ≤ a) :
    1 / (3 * (a + 1) ^ ((2 : ℝ) / 3)) ≤ (a + 1) ^ ((1 : ℝ) / 3) - a ^ ((1 : ℝ) / 3) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  set X := (a + 1) ^ ((1 : ℝ) / 3) with hX
  set Y := a ^ ((1 : ℝ) / 3) with hY
  have hy0 : 0 ≤ Y := Real.rpow_nonneg ha0.le _
  have hX0 : 0 ≤ X := Real.rpow_nonneg ha1.le _
  have hxy : Y ≤ X := Real.rpow_le_rpow ha0.le (by linarith) (by norm_num)
  have hx3 : X ^ (3 : ℕ) = a + 1 := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul ha1.le]
    norm_num
  have hy3 : Y ^ (3 : ℕ) = a := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    norm_num
  have hx2 : X ^ (2 : ℕ) = (a + 1) ^ ((2 : ℝ) / 3) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul ha1.le]
    norm_num
  have hkey : (X - Y) * (X ^ (2 : ℕ) + X * Y + Y ^ (2 : ℕ)) = 1 := by
    have h : ∀ x y : ℝ, x ^ (3 : ℕ) - y ^ (3 : ℕ)
        = (x - y) * (x ^ (2 : ℕ) + x * y + y ^ (2 : ℕ)) := fun x y => by ring
    rw [← h, hx3, hy3]
    ring
  have hle : X ^ (2 : ℕ) + X * Y + Y ^ (2 : ℕ) ≤ 3 * X ^ (2 : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left hxy hy0,
      mul_le_mul hxy le_rfl hy0 hX0, sq_nonneg (X - Y)]
  have hd : 0 < X - Y := by
    have h : a ^ ((1 : ℝ) / 3) < (a + 1) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow ha0.le (by linarith) (by norm_num)
    linarith [h]
  rw [div_le_iff₀ (by positivity : 0 < 3 * (a + 1) ^ ((2 : ℝ) / 3)), ← hx2]
  nlinarith

/-- **Сумма с затуханием для расписания.** `S i = (i+2)^(1/3)`, `u = c/(3·(K+3)^(2/3))`:
при `k ≤ K` имеем `Σ_{j<k} exp(−c(S k − S j)) ≤ 1/(1 − e^{−u})` — равномерная по `k ≤ K`
оценка (ряд сравним с геометрическим). -/
theorem decay_step_sum_bound_schedule {c : ℝ} (hc : 0 < c) (K k : ℕ) (hk : k ≤ K) :
    (∑ j ∈ Finset.range k,
        Real.exp (-c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))))
      ≤ 1 / (1 - Real.exp (-c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3)))) := by
  have hstep : ∀ i : ℕ, i < k → c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3))
      ≤ c * ((((((i + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((i : ℝ) + 2) ^ ((1 : ℝ) / 3)))) := by
    intro i hi'
    have hi : (1 : ℝ) ≤ (i : ℝ) + 2 := by
      have : (1 : ℕ) ≤ i + 2 := by omega
      exact_mod_cast this
    have h1 := rpow_third_step_lower (a := (i : ℝ) + 2) hi
    have hK : ((i : ℝ) + 3) ^ ((2 : ℝ) / 3) ≤ ((K : ℝ) + 3) ^ ((2 : ℝ) / 3) := by
      apply Real.rpow_le_rpow (by positivity)
      · exact_mod_cast (by omega : i + 3 ≤ K + 3)
      · norm_num
    have h2 : 1 / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3))
        ≤ 1 / (3 * ((i : ℝ) + 3) ^ ((2 : ℝ) / 3)) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact mul_le_mul_of_nonneg_left hK (by norm_num)
    have h1' : 1 / (3 * ((i : ℝ) + 3) ^ ((2 : ℝ) / 3))
        ≤ ((i : ℝ) + 3) ^ ((1 : ℝ) / 3) - ((i : ℝ) + 2) ^ ((1 : ℝ) / 3) := by
      convert h1 using 1 <;> ring
    have key := mul_le_mul_of_nonneg_left (le_trans h2 h1') hc.le
    have hcdiv : c * (1 / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3)))
        = c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3)) := by rw [div_eq_mul_inv]; ring
    rw [hcdiv] at key
    push_cast
    convert key using 1 <;> ring
  have h := decay_step_sum_bound (fun i => ((i : ℝ) + 2) ^ ((1 : ℝ) / 3)) c
    (c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3))) hc (by positivity) k hstep
  have hu : -(c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3))) = -c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3)) := by
    ring
  rw [hu] at h
  convert h using 1 <;> simp <;> push_cast <;> ring
/-- **Шаг расписания.** `S i = (i+2)^(1/3)`: при `i < K`
`c/(3(K+3)^(2/3)) ≤ c·(S(i+1) − S i)`. -/
theorem schedule_step_lower {c : ℝ} (hc : 0 < c) (K i : ℕ) (hi : i < K) :
    c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3))
      ≤ c * ((((i : ℝ) + 3) ^ ((1 : ℝ) / 3)) - (((i : ℝ) + 2) ^ ((1 : ℝ) / 3))) := by
  have h1 : (1 : ℝ) ≤ (i : ℝ) + 2 := by
    have : (1 : ℕ) ≤ i + 2 := by omega
    exact_mod_cast this
  have hstep := rpow_third_step_lower (a := (i : ℝ) + 2) h1
  have hK : ((i : ℝ) + 3) ^ ((2 : ℝ) / 3) ≤ ((K : ℝ) + 3) ^ ((2 : ℝ) / 3) := by
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast (by omega : i + 3 ≤ K + 3)
    · norm_num
  have h2 : 1 / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3))
      ≤ 1 / (3 * ((i : ℝ) + 3) ^ ((2 : ℝ) / 3)) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_left hK (by norm_num)
  have h1' : 1 / (3 * ((i : ℝ) + 3) ^ ((2 : ℝ) / 3))
      ≤ ((i : ℝ) + 3) ^ ((1 : ℝ) / 3) - ((i : ℝ) + 2) ^ ((1 : ℝ) / 3) := by
    convert hstep using 1 <;> ring
  have key := mul_le_mul_of_nonneg_left (le_trans h2 h1') hc.le
  have hcdiv : c * (1 / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3)))
      = c / (3 * ((K : ℝ) + 3) ^ ((2 : ℝ) / 3)) := by rw [div_eq_mul_inv]; ring
  rw [hcdiv] at key
  exact key

/-- **Константа геометрического ряда.** `1/(1 − e^{−u}) ≤ 1 + 1/u` при `u > 0`. -/
theorem geom_sum_const_le (u : ℝ) (hu : 0 < u) :
    1 / (1 - Real.exp (-u)) ≤ 1 + 1 / u := by
  have he : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
  have h1 : 1 - (Real.exp u)⁻¹ = (Real.exp u - 1) / Real.exp u := by
    rw [div_eq_mul_inv]
    field_simp
  have h3 : 0 < Real.exp u - 1 := by
    have := Real.add_one_le_exp u
    linarith
  have h4 : Real.exp u / (Real.exp u - 1) = 1 + 1 / (Real.exp u - 1) := by
    rw [div_eq_iff h3.ne']
    field_simp
    ring
  rw [he, h1, one_div_div, h4]
  refine add_le_add le_rfl ?_
  apply one_div_le_one_div_of_le hu
  have := Real.add_one_le_exp u
  linarith

/-- **Окно с убывающими весами.** Если `w` не возрастает и шаги `S` на окне
`[m, m + d)` переносят вес `≥ u`, то
`Σ_{m ≤ j < m+d} w j · exp(−c(S(m+d) − S j)) ≤ w m /(1 − e^{−u})`. -/
theorem decay_step_sum_window (S : ℕ → ℝ) (w : ℕ → ℝ) (c u : ℝ) (hc : 0 < c) (hu : 0 < u)
    (hw : ∀ i, 0 ≤ w i) (hmono : ∀ i j : ℕ, i ≤ j → w j ≤ w i) (m d : ℕ)
    (hstep : ∀ i, m ≤ i → i < m + d → u ≤ c * (S (i + 1) - S i)) :
    (∑ j ∈ Finset.Ico m (m + d), (w j * Real.exp (-c * (S (m + d) - S j))))
      ≤ w m / (1 - Real.exp (-u)) := by
  have hstep' : ∀ i, i < d → u ≤ c * ((fun i => S (m + i)) (i + 1) - (fun i => S (m + i)) i) := by
    intro i hi
    exact hstep (m + i) (Nat.le_add_right m i) (by omega)
  have key := decay_step_sum_bound (fun i => S (m + i)) c u hc hu d hstep'
  have hw0 : 0 ≤ w m := hw m
  have hIco : (∑ j ∈ Finset.Ico m (m + d), (w j * Real.exp (-c * (S (m + d) - S j))))
      = ∑ i ∈ Finset.range (m + d - m), w (m + i) * Real.exp (-c * (S (m + d) - S (m + i))) :=
    sum_Ico_eq_range_add m (m + d) (fun j => w j * Real.exp (-c * (S (m + d) - S j)))
      (Nat.le_add_right m d)
  rw [hIco, Nat.add_sub_cancel_left]
  calc (∑ i ∈ Finset.range d, w (m + i) * Real.exp (-c * (S (m + d) - S (m + i))))
      ≤ ∑ i ∈ Finset.range d, w m * Real.exp (-c * (S (m + d) - S (m + i))) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hmono m (m + i) (Nat.le_add_right m i))
          (Real.exp_pos _).le
    _ = w m * ∑ i ∈ Finset.range d, Real.exp (-c * (S (m + d) - S (m + i))) := (Finset.mul_sum _ _ _).symm
    _ ≤ w m * (1 / (1 - Real.exp (-u))) := mul_le_mul_of_nonneg_left key hw0
    _ = w m / (1 - Real.exp (-u)) := mul_one_div _ _

/-- **Окно расписания.** Вклад окна `[m, m + d)` с убывающими весами:
`Σ_{m ≤ j < m+d} w j·exp(−c(S(m+d) − S j)) ≤ w m·(1 + 3·(m+d+3)^(2/3)/c)`. -/
theorem decay_window_schedule {c : ℝ} (hc : 0 < c) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmono : ∀ i j : ℕ, i ≤ j → w j ≤ w i) (m d : ℕ) :
    (∑ j ∈ Finset.Ico m (m + d), (w j
        * Real.exp (-c * (((((m + d : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))))
      ≤ w m * (1 + 3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c) := by
  have hu : 0 < c / (3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)) := by positivity
  have hstep : ∀ i, m ≤ i → i < m + d →
      c / (3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3))
        ≤ c * (((((i + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((i : ℝ) + 2) ^ ((1 : ℝ) / 3))) := by
    intro i _ hi
    have h := schedule_step_lower hc (m + d) i hi
    convert h using 1 <;> push_cast <;> ring
  have key := decay_step_sum_window (fun i => ((i : ℝ) + 2) ^ ((1 : ℝ) / 3)) w c
    (c / (3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3))) hc hu hw hmono m d hstep
  have hconst := geom_sum_const_le _ hu
  have hw0 : 0 ≤ w m := hw m
  have huinv : 1 / (c / (3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)))
      = 3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c := by
    rw [one_div_div]
  calc (∑ j ∈ Finset.Ico m (m + d), (w j
        * Real.exp (-c * (((((m + d : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))))
      ≤ w m / (1 - Real.exp (-(c / (3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3))))) := key
    _ = w m * (1 / (1 - Real.exp (-(c / (3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)))))) :=
        (mul_one_div _ _).symm
    _ ≤ w m * (1 + 1 / (c / (3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)))) :=
        mul_le_mul_of_nonneg_left hconst hw0
    _ = w m * (1 + 3 * (((m + d : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c) := by rw [huinv]

/-- **Разбиение диапазона.** `Σ_{j<k} f j = Σ_{j<m} f j + Σ_{m ≤ j < k} f j` при `m ≤ k`. -/
theorem sum_range_split_Ico (m k : ℕ) (h : m ≤ k) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range k, (f j)) = (∑ j ∈ Finset.Ico 0 m, (f j)) + ∑ j ∈ Finset.Ico m k, (f j) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_union]
  · congr 1
    exact (Finset.Ico_union_Ico_eq_Ico (a := 0) (b := m) (c := k) (by omega) h).symm
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_Ico] at ha hb
    omega

/-- **Полная сумма с убывающими весами (общий вид).** `S m ≤ S k`, шаги окна `[m, k)`
переносят вес `≥ u`: `Σ_{j<k} w j·exp(−c(S k − S j)) ≤ w 0·m·exp(−c(S k − S m)) + w m/(1 − e^{−u})`. -/
theorem decay_split (S : ℕ → ℝ) (w : ℕ → ℝ) (c u : ℝ) (hc : 0 < c) (hu : 0 < u)
    (hw : ∀ i, 0 ≤ w i) (hmono : ∀ i j : ℕ, i ≤ j → w j ≤ w i) (m k : ℕ) (hmk : m ≤ k)
    (hSj : ∀ j, j ≤ m → S j ≤ S m)
    (hstep : ∀ i, m ≤ i → i < k → u ≤ c * (S (i + 1) - S i)) :
    (∑ j ∈ Finset.range k, (w j * Real.exp (-c * (S k - S j))))
      ≤ w 0 * (m : ℝ) * Real.exp (-c * (S k - S m)) + w m / (1 - Real.exp (-u)) := by
  have hcard : (Finset.Ico 0 m : Finset ℕ).card = m := by rw [← Finset.range_eq_Ico, Finset.card_range]
  have hfar : (∑ j ∈ Finset.Ico 0 m, (w j * Real.exp (-c * (S k - S j))))
      ≤ w 0 * (m : ℝ) * Real.exp (-c * (S k - S m)) := by
    calc (∑ j ∈ Finset.Ico 0 m, (w j * Real.exp (-c * (S k - S j))))
        ≤ ∑ j ∈ Finset.Ico 0 m, (w 0 * Real.exp (-c * (S k - S m))) := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_Ico] at hj
          have h1 : S k - S m ≤ S k - S j := sub_le_sub_left (hSj j (Nat.le_of_lt hj.2)) (S k)
          have hexp : Real.exp (-c * (S k - S j)) ≤ Real.exp (-c * (S k - S m)) :=
            Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h1 hc.le])
          exact le_trans (mul_le_mul_of_nonneg_right (hmono 0 j (Nat.zero_le j)) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hexp (hw 0))
      _ = w 0 * (m : ℝ) * Real.exp (-c * (S k - S m)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast
          ring
  have hnear : (∑ j ∈ Finset.Ico m k, (w j * Real.exp (-c * (S k - S j))))
      ≤ w m / (1 - Real.exp (-u)) := by
    have h := decay_step_sum_window S w c u hc hu hw hmono m (k - m)
      (fun i hi1 hi2 => hstep i hi1 (by
        rw [Nat.add_sub_cancel' hmk] at hi2
        exact hi2))
    rw [Nat.add_sub_cancel' hmk] at h
    exact h
  have hsplit := sum_range_split_Ico m k hmk (fun j => w j * Real.exp (-c * (S k - S j)))
  rw [hsplit]
  exact add_le_add hfar hnear

/-- **Полная сумма с убывающими весами (расписание).** `S i = (i+2)^(1/3)`, `m ≤ k`:
`Σ_{j<k} w j·exp(−c(S k − S j)) ≤ w 0·m·exp(−c(S k − S m)) + w m·(1 + 3(k+3)^(2/3)/c)`. -/
theorem decay_split_schedule {c : ℝ} (hc : 0 < c) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmono : ∀ i j : ℕ, i ≤ j → w j ≤ w i) (m k : ℕ) (hmk : m ≤ k) :
    (∑ j ∈ Finset.range k, (w j
        * Real.exp (-c * ((((k : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))))
      ≤ w 0 * (m : ℝ) * Real.exp (-c * ((((k : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3) - (((m : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)))
        + w m * (1 + 3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c)) := by
  have hu : 0 < c / (3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)) := by positivity
  have hS : ∀ i j : ℕ, i ≤ j →
      (((i : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3) ≤ (((j : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3) :=
    fun i j h => Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : i + 2 ≤ j + 2)) (by norm_num)
  have h := decay_split (fun i => (((i : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) w c
    (c / (3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3))) hc hu hw hmono m k hmk
    (fun j hj => hS j m hj)
    (fun i _ hi => by
      have h := schedule_step_lower hc k i hi
      convert h using 1 <;> push_cast <;> ring)
  have hconst := geom_sum_const_le _ hu
  have huinv : 1 / (c / (3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)))
      = 3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c := by
    rw [one_div_div]
  refine le_trans h (add_le_add le_rfl ?_)
  calc w m / (1 - Real.exp (-(c / (3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)))))
      = w m * (1 / (1 - Real.exp (-(c / (3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)))))) :=
        (mul_one_div _ _).symm
    _ ≤ w m * (1 + 1 / (c / (3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3)))) :=
        mul_le_mul_of_nonneg_left hconst (hw m)
    _ = w m * (1 + 3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c) := by rw [huinv]
/-- `c·a^(−2/3) ≤ 1` при `c ≤ 2^(2/3)`, `2 ≤ a`. -/
theorem c_rpow_neg_two_thirds_le_one {c a : ℝ} (hc : c ≤ (2 : ℝ) ^ ((2 : ℝ) / 3)) (ha : (2 : ℝ) ≤ a) :
    c * a ^ (-((2 : ℝ) / 3)) ≤ 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  refine le_trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ha0.le _)) ?_
  calc (2 : ℝ) ^ ((2 : ℝ) / 3) * a ^ (-((2 : ℝ) / 3))
      = ((2 : ℝ) / a) ^ ((2 : ℝ) / 3) := by
        rw [Real.div_rpow (by norm_num) ha0.le, Real.rpow_neg ha0.le, ← one_div, div_eq_mul_inv]
        ring
    _ ≤ (1 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) (div_le_one ha0 |>.mpr ha) (by norm_num)
    _ = 1 := Real.one_rpow _

/-- **Член расписания.** При `0 < c ≤ 2^(2/3)`, `j < k`, `C j ≥ 0`:
`Π_{j < i < k}(1 − c(i+2)^(−2/3))·C j ≤ C j·e·exp(−3c(S k − S j))`, `S i = (i+2)^(1/3)`
(сдвиг на один шаг стоит множитель `≤ e`, т.к. `3c(S_{j+1} − S_j) ≤ c(j+2)^(−2/3) ≤ 1`). -/
theorem geom_rec_schedule_term {c : ℝ} (hc : 0 < c) (hc1 : c ≤ (2 : ℝ) ^ ((2 : ℝ) / 3))
    (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (j k : ℕ) (hjk : j < k) :
    (∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * C j
      ≤ C j * (Real.exp 1 * Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - ((((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))))) := by
  have hprod := prod_schedule_Ico_le_exp hc.le hc1 (j + 1) k (Nat.succ_le_of_lt hjk)
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 2 := by
    have : (1 : ℕ) ≤ j + 2 := by omega
    exact_mod_cast this
  have hstepU := rpow_third_step (a := (j : ℝ) + 2) h1
  have hB1 : ((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) = (((j : ℝ) + 2 + 1) ^ ((1 : ℝ) / 3)) := by
    push_cast
    congr 1
    ring
  have hB1le : ((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3))
      ≤ (((j : ℝ) + 2) ^ ((1 : ℝ) / 3)) + 1 / (3 * ((j : ℝ) + 2) ^ ((2 : ℝ) / 3)) := by
    rw [hB1]
    exact hstepU
  have hsmall := c_rpow_neg_two_thirds_le_one hc1 (a := (j : ℝ) + 2) (by norm_num)
  have heq : 3 * c * (1 / (3 * ((j : ℝ) + 2) ^ ((2 : ℝ) / 3)))
      = c * ((j : ℝ) + 2) ^ (-((2 : ℝ) / 3)) := by
    rw [Real.rpow_neg (le_of_lt (by positivity : (0 : ℝ) < (j : ℝ) + 2)), one_div]
    field_simp
  have hfac : 3 * c * (((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))) ≤ 1 := by
    have hB1' : (((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))
        ≤ 1 / (3 * ((j : ℝ) + 2) ^ ((2 : ℝ) / 3)) := by
      have h := sub_le_sub_right hB1le (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))
      rw [add_sub_cancel_left] at h
      exact h
    have h := mul_le_mul_of_nonneg_left hB1' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hc.le)
    rw [heq] at h
    linarith
  have hexp : Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - ((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3))))
      ≤ Real.exp 1 * Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))) := by
    have hsplit : -3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - ((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)))
        = (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))
          + 3 * c * (((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))) := by
      ring
    rw [hsplit, Real.exp_add]
    calc Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))
        * Real.exp (3 * c * (((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))
      ≤ Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfac) (Real.exp_pos _).le
      _ = Real.exp 1 * Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))) :=
          mul_comm _ _
  have hprod0 : 0 ≤ ∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) := by
    apply Finset.prod_nonneg
    intro i _
    exact sub_nonneg.mpr (c_rpow_neg_two_thirds_le_one hc1 (a := (i : ℝ) + 2) (by norm_num))
  calc (∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * C j
      ≤ Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - ((((j + 1 : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)))) * C j :=
        mul_le_mul_of_nonneg_right hprod (hC j)
    _ ≤ (Real.exp 1 * Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))) * C j :=
        mul_le_mul_of_nonneg_right hexp (hC j)
    _ = C j * (Real.exp 1 * Real.exp (-3 * c * ((((k : ℝ) + 2) ^ ((1 : ℝ) / 3)) - (((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))) :=
        by ring

set_option maxHeartbeats 1600000 in
/-- **Сумма по расписанию.** При `0 < c ≤ 2^(2/3)`, `m ≤ k`, `C ≥ 0` не возрастает:
`Σ_{j<k} Π_{j<i<k}(1 − c(i+2)^(−2/3))·C j ≤ e·(C 0·m·exp(−3c(S k − S m)) + C m·(1 + (k+3)^(2/3)/c))`.
Вместе с `geom_rec_bound_prod`: `V k ≤ P k·V 0 + O(1)·(…)` — вклад старых шагов
ограничен константой·`C m·k^(2/3)` при `m ~ k/2` и экспоненциально малым хвостом. -/
theorem geom_rec_schedule_sum {c : ℝ} (hc : 0 < c) (hc1 : c ≤ (2 : ℝ) ^ ((2 : ℝ) / 3))
    (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (hmono : ∀ i j : ℕ, i ≤ j → C j ≤ C i) (m k : ℕ) (hmk : m ≤ k) :
    (∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * C j))
      ≤ Real.exp 1 * (C 0 * (m : ℝ) * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (((m : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3))) + C m * (1 + (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c)) := by
  have hterm : ∀ j ∈ Finset.range k,
      ((∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * C j)
        ≤ C j * (Real.exp 1 * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    exact geom_rec_schedule_term hc hc1 C hC j k hj
  have h1 : (∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * C j))
      ≤ ∑ j ∈ Finset.range k, (C j * (Real.exp 1 * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))) :=
    Finset.sum_le_sum hterm
  have h2 : (∑ j ∈ Finset.range k, (C j * (Real.exp 1 * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((j : ℝ) + 2) ^ ((1 : ℝ) / 3))))))
      = Real.exp 1 * ∑ j ∈ Finset.range k, (C j * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h3 := decay_split_schedule (c := 3 * c) (by positivity) C hC hmono m k hmk
  have huinv : 3 * (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / (3 * c) = (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c := by
    field_simp
  rw [huinv] at h3
  rw [h2] at h1
  have h3' : (∑ j ∈ Finset.range k, (C j * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))))
      ≤ C 0 * (m : ℝ) * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (((m : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3)))
        + C m * (1 + (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c) := by
    convert h3 using 1 <;> ring
  calc (∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * C j))
      ≤ Real.exp 1 * ∑ j ∈ Finset.range k, (C j * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - ((j : ℝ) + 2) ^ ((1 : ℝ) / 3)))) := h1
    _ ≤ Real.exp 1 * (C 0 * (m : ℝ) * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (((m : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3))) + C m * (1 + (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c)) :=
        mul_le_mul_of_nonneg_left h3' (Real.exp_pos _).le
set_option maxHeartbeats 1600000 in
/-- **Рекурсия с расписанием.** `V (k+1) ≤ (1 − c(k+2)^(−2/3))·V k + C k`, `0 < c ≤ 2^(2/3)`,
`V 0 ≥ 0`, `C ≥ 0` не возрастает, `m ≤ k`:
`V k ≤ P_k·V 0 + e·(C 0·m·e^{−3c(S_k − S_m)} + C m·(1 + (k+3)^(2/3)/c))`, `P_k = Π_{i<k}(1 − c(i+2)^(−2/3))`. -/
theorem geom_rec_schedule_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ (2 : ℝ) ^ ((2 : ℝ) / 3))
    (V C : ℕ → ℝ) (hV0 : 0 ≤ V 0) (hC : ∀ i, 0 ≤ C i) (hmono : ∀ i j : ℕ, i ≤ j → C j ≤ C i)
    (m k : ℕ) (hmk : m ≤ k)
    (hstep : ∀ k, V (k + 1) ≤ (1 - c * (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) * V k + C k) :
    V k ≤ (∏ i ∈ Finset.range k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * V 0
      + Real.exp 1 * (C 0 * (m : ℝ) * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (((m : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3))) + C m * (1 + (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c)) := by
  have hρ : ∀ i : ℕ, 0 ≤ (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) :=
    fun i => sub_nonneg.mpr (c_rpow_neg_two_thirds_le_one hc1 (a := (i : ℝ) + 2) (by norm_num))
  have h := geom_rec_bound_prod (fun i => 1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) V C hρ
    (fun k => by
      have hk := hstep k
      push_cast at hk
      exact hk) k
  have hs := geom_rec_schedule_sum hc hc1 C hC hmono m k hmk
  refine le_trans h ?_
  have hP : 0 ≤ ∏ i ∈ Finset.range k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3))) :=
    Finset.prod_nonneg (fun i _ => hρ i)
  calc (∏ i ∈ Finset.range k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * V 0
        + ∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ico (j + 1) k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * C j)
      ≤ (∏ i ∈ Finset.range k, (1 - c * ((i : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * V 0
        + Real.exp 1 * (C 0 * (m : ℝ) * Real.exp (-3 * c * (((k : ℝ) + 2) ^ ((1 : ℝ) / 3) - (((m : ℕ) : ℝ) + 2) ^ ((1 : ℝ) / 3))) + C m * (1 + (((k : ℕ) : ℝ) + 3) ^ ((2 : ℝ) / 3) / c)) :=
          add_le_add le_rfl hs
/-- **Убывание обратного куба.** `x^{−2/3} − (x+1)^{−2/3} ≤ (2/3)·(x^{−2/3})²` при `1 ≤ x`
(разность квадратов + верхняя оценка шага кубического корня). -/
theorem rpow_neg_two_thirds_step_le {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-((2 : ℝ) / 3)) - (x + 1) ^ (-((2 : ℝ) / 3)) ≤ (2 / 3 : ℝ) * (x ^ (-((2 : ℝ) / 3))) ^ (2 : ℕ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 0 < x + 1 := by linarith
  set q := x ^ ((1 : ℝ) / 3) with hqdef
  set p := (x + 1) ^ ((1 : ℝ) / 3) with hpdef
  have hq : 0 < q := Real.rpow_pos_of_pos hx0 _
  have hp : 0 < p := Real.rpow_pos_of_pos hx1 _
  have hq2 : q ^ (2 : ℕ) = x ^ ((2 : ℝ) / 3) := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hp2 : p ^ (2 : ℕ) = (x + 1) ^ ((2 : ℝ) / 3) := by
    rw [hpdef, ← Real.rpow_natCast, ← Real.rpow_mul hx1.le]
    norm_num
  have hxq : x ^ (-((2 : ℝ) / 3)) = 1 / q ^ (2 : ℕ) := by
    rw [eq_div_iff (pow_ne_zero 2 hq.ne')]
    rw [hq2, ← Real.rpow_add hx0]
    norm_num
  have hxp : (x + 1) ^ (-((2 : ℝ) / 3)) = 1 / p ^ (2 : ℕ) := by
    rw [eq_div_iff (pow_ne_zero 2 hp.ne')]
    rw [hp2, ← Real.rpow_add hx1]
    norm_num
  have hstep := rpow_third_step (a := x) hx
  rw [← hqdef, ← hpdef, ← hq2] at hstep
  have h1 : 1 ≤ p := le_trans (le_of_eq (Real.one_rpow _).symm)
    (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hqp : q ≤ p := Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  rw [hxq, hxp]
  have hdiff : 1 / q ^ (2 : ℕ) - 1 / p ^ (2 : ℕ) = (p - q) * (p + q) / (p ^ (2 : ℕ) * q ^ (2 : ℕ)) := by
    field_simp
    ring
  rw [hdiff]
  calc (p - q) * (p + q) / (p ^ (2 : ℕ) * q ^ (2 : ℕ))
      ≤ ((1 / (3 * q ^ (2 : ℕ))) * (p + q)) / (p ^ (2 : ℕ) * q ^ (2 : ℕ)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
          (by positivity)
    _ ≤ ((1 / (3 * q ^ (2 : ℕ))) * (2 * p)) / (p ^ (2 : ℕ) * q ^ (2 : ℕ)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (by positivity)
    _ = 2 / (3 * p * q ^ (4 : ℕ)) := by
        field_simp
    _ ≤ 2 / (3 * q ^ (4 : ℕ)) := by
        have he : 2 / (3 * p * q ^ (4 : ℕ)) = (2 / (3 * q ^ (4 : ℕ))) / p := by
          field_simp
        rw [he]
        exact div_le_self (by positivity) h1
    _ = (2 / 3 : ℝ) * (1 / q ^ (2 : ℕ)) ^ (2 : ℕ) := by
        field_simp

/-- **Рекурсия со степенной скоростью (общий вид).** Если `u_k` убывает с
`u_k − u_{k+1} ≤ (2/3)·u_k²`, `0 < u_k`, `c·u_k ≤ 1`, `C_k ≤ B·u_k²`, `c > 2/3`, то
`V_k ≤ P_k·V_0 + (B/(c − 2/3))·u_k`, `P_k = Π_{i<k}(1 − c·u_i)` — чистая `O(u_k)`
без разбиения на окна (при `(c − 2/3)·u_0² ≤ u_1` для базы). -/
theorem geom_rec_power_bound (u : ℕ → ℝ) (c B : ℝ) (hc : 2 / 3 < c) (hB : 0 ≤ B)
    (hu : ∀ k, 0 < u k) (hu1 : ∀ k, c * u k ≤ 1)
    (hdrop : ∀ k, u k - u (k + 1) ≤ (2 / 3 : ℝ) * (u k) ^ (2 : ℕ))
    (hbase : (c - 2 / 3 : ℝ) * (u 0) ^ (2 : ℕ) ≤ u 1)
    (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (hstep : ∀ k, V (k + 1) ≤ (1 - c * u k) * V k + B * (u k) ^ (2 : ℕ)) (k : ℕ) :
    V k ≤ (∏ i ∈ Finset.range k, (1 - c * u i)) * V 0 + (B / (c - 2 / 3 : ℝ)) * u k := by
  have hA : 0 ≤ B / (c - 2 / 3 : ℝ) := div_nonneg hB (by linarith)
  have hne : (c - 2 / 3 : ℝ) ≠ 0 := by linarith
  have hkey : B / (c - 2 / 3 : ℝ) * (c - 2 / 3 : ℝ) = B := div_mul_cancel₀ B hne
  have hfac : ∀ k, 0 ≤ 1 - c * u k := fun k => sub_nonneg.mpr (hu1 k)
  have main : ∀ m : ℕ,
      V (m + 1) ≤ (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0 + (B / (c - 2 / 3 : ℝ)) * u (m + 1) := by
    intro m
    induction m with
    | zero =>
        have h0 := hstep 0
        have e1 : (∏ i ∈ Finset.range (0 + 1), (1 - c * u i)) = 1 - c * u 0 := by simp
        rw [e1]
        refine le_trans h0 ?_
        have hB1 : B * (u 0) ^ (2 : ℕ)
            = (B / (c - 2 / 3 : ℝ)) * ((c - 2 / 3 : ℝ) * (u 0) ^ (2 : ℕ)) := by
          calc B * (u 0) ^ (2 : ℕ)
              = ((B / (c - 2 / 3 : ℝ)) * (c - 2 / 3 : ℝ)) * (u 0) ^ (2 : ℕ) := by rw [hkey]
            _ = _ := by ring
        rw [hB1]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase hA)
    | succ m ih =>
        have hs := hstep (m + 1)
        have hP : (∏ i ∈ Finset.range (m + 1 + 1), (1 - c * u i))
            = (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * (1 - c * u (m + 1)) := by
          rw [Finset.prod_range_succ]
        rw [hP]
        have h1 : (1 - c * u (m + 1)) * V (m + 1)
            ≤ (1 - c * u (m + 1)) * ((∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1)) :=
            mul_le_mul_of_nonneg_left ih (hfac (m + 1))
        have h2 : (1 - c * u (m + 1)) * ((∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1)) + B * (u (m + 1)) ^ (2 : ℕ)
            = (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0 * (1 - c * u (m + 1))
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1)
              - (B / (c - 2 / 3 : ℝ)) * ((2 / 3 : ℝ) * (u (m + 1)) ^ (2 : ℕ)) := by
            have hB' : B * (u (m + 1)) ^ (2 : ℕ)
                = (B / (c - 2 / 3 : ℝ)) * ((c - 2 / 3 : ℝ) * (u (m + 1)) ^ (2 : ℕ)) := by
              calc B * (u (m + 1)) ^ (2 : ℕ)
                  = ((B / (c - 2 / 3 : ℝ)) * (c - 2 / 3 : ℝ)) * (u (m + 1)) ^ (2 : ℕ) := by rw [hkey]
                _ = (B / (c - 2 / 3 : ℝ)) * ((c - 2 / 3 : ℝ) * (u (m + 1)) ^ (2 : ℕ)) := by ring
            rw [hB']
            ring
        have h3 : (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0 * (1 - c * u (m + 1))
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1)
              - (B / (c - 2 / 3 : ℝ)) * ((2 / 3 : ℝ) * (u (m + 1)) ^ (2 : ℕ))
            ≤ (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * (1 - c * u (m + 1)) * V 0
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1 + 1) := by
            have hcomm : (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0 * (1 - c * u (m + 1))
                = (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * (1 - c * u (m + 1)) * V 0 := by ring
            rw [hcomm]
            have hd := hdrop (m + 1)
            have hmul := mul_le_mul_of_nonneg_left hd hA
            nlinarith [hmul]
        calc V (m + 1 + 1) ≤ (1 - c * u (m + 1)) * V (m + 1) + B * (u (m + 1)) ^ (2 : ℕ) := hs
          _ ≤ (1 - c * u (m + 1)) * ((∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1)) + B * (u (m + 1)) ^ (2 : ℕ) :=
              add_le_add h1 le_rfl
          _ = (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * V 0 * (1 - c * u (m + 1))
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1)
              - (B / (c - 2 / 3 : ℝ)) * ((2 / 3 : ℝ) * (u (m + 1)) ^ (2 : ℕ)) := h2
          _ ≤ (∏ i ∈ Finset.range (m + 1), (1 - c * u i)) * (1 - c * u (m + 1)) * V 0
              + (B / (c - 2 / 3 : ℝ)) * u (m + 1 + 1) := h3
  by_cases hk0 : k = 0
  · subst k
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    linarith [mul_nonneg hA (hu 0).le]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact main m

set_option maxHeartbeats 1600000 in
/-- **Скорость STORM при расписании.** Для `V(k+1) ≤ (1 − c(k+2)^(−2/3))·V k + B·(k+2)^(−4/3)`,
`2/3 < c ≤ 2^(2/3)`, `B ≥ 0`, `V ≥ 0`: `V_k ≤ P_k·V_0 + (B/(c − 2/3))·(k+2)^(−2/3)` —
чистая `O(k^{−2/3})`-оценка без разбиения на окна и без переходного режима. -/
theorem geom_rec_schedule_power_bound {c B : ℝ} (hc : 2 / 3 < c) (hc1 : c ≤ (2 : ℝ) ^ ((2 : ℝ) / 3))
    (hB : 0 ≤ B) (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (hstep : ∀ k, V (k + 1) ≤ (1 - c * (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) * V k + B * ((((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) ^ (2 : ℕ)) (k : ℕ) :
    V k ≤ (∏ i ∈ Finset.range k, (1 - c * (((i : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)))) * V 0 + (B / (c - 2 / 3 : ℝ)) * (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)) := by
  have hu : ∀ k, 0 < (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)) := fun k => Real.rpow_pos_of_pos (by positivity) _
  have hu1 : ∀ k, c * (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)) ≤ 1 :=
    fun k => c_rpow_neg_two_thirds_le_one hc1 (by exact_mod_cast (Nat.le_add_left 2 k))
  have hdrop : ∀ k, (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)) - (((k + 1 : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)) ≤ (2 / 3 : ℝ) * ((((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) ^ (2 : ℕ) := by
    intro k
    have h := rpow_neg_two_thirds_step_le (x := ((k : ℕ) : ℝ) + 2) (by exact_mod_cast (show (1 : ℕ) ≤ k + 2 by omega))
    convert h using 1 <;> push_cast <;> ring
  have hbase : (c - 2 / 3 : ℝ) * ((((0 : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) ^ (2 : ℕ)
      ≤ (((1 : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3)) := by
    have e2 : (((2 : ℝ)) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have e3 : (((3 : ℝ)) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have e4 : (((2 : ℝ)) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpow := pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3))
      (by positivity : (0 : ℝ) ≤ 5 / 3) (by norm_num : (3 : ℕ) ≠ 0)
    have t1 : ((2 : ℝ)) ^ ((2 : ℝ) / 3) ≤ 5 / 3 := by
      apply hpow.mp
      rw [e2]
      norm_num
    have hc' : c - 2 / 3 ≤ 1 := by linarith
    have hpow2 := pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3)) (by norm_num : (3 : ℕ) ≠ 0)
    have hle : ((3 : ℝ)) ^ ((2 : ℝ) / 3) ≤ ((2 : ℝ)) ^ ((4 : ℝ) / 3) := by
      apply hpow2.mp
      rw [e3, e4]
      norm_num
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    rw [show ((1 : ℝ) + 2) = ((3 : ℝ)) from by norm_num]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-((2 : ℝ) / 3) * ((2 : ℕ) : ℝ)) = (-((4 : ℝ) / 3)) from by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← one_div, ← one_div]
    calc (c - 2 / 3 : ℝ) * (1 / ((2 : ℝ)) ^ ((4 : ℝ) / 3))
        ≤ (1 : ℝ) * (1 / ((2 : ℝ)) ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ ≤ 1 / ((3 : ℝ)) ^ ((2 : ℝ) / 3) := by
          rw [one_mul]
          exact one_div_le_one_div_of_le (by positivity) hle

  have hs : ∀ k, V (k + 1) ≤ (1 - c * (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) * V k + B * ((((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) ^ (2 : ℕ) := by
    intro k
    convert hstep k using 1 <;> ring
  exact geom_rec_power_bound (fun k => (((k : ℕ) : ℝ) + 2) ^ (-((2 : ℝ) / 3))) c B hc hB hu hu1 hdrop hbase V hV hs k
-- Строки шире 100: утверждение дословно повторяет форму `storm_rate_bound` (атомы pmfMean).
set_option maxHeartbeats 1600000 in
set_option linter.style.longLine false in
/-- **Явная скорость STORM при равномерной границе смещения.** Если `D j ≤ D` при всех `j`,
то `∃ k < K`: `E‖∇f(W_k)‖² ≤ (A + K·E₀)/K + (1+1/γ)·((1+γ')σ² + (1+1/γ')β²D²)/(1−ρ)`,
`ρ = (1+γ)(1−β)² < 1`. Уровень `O(A/K + E₀ + σ²/(β²K) + β D²)` — компромисс шума и
смещения по `β` (Cutkosky–Orabona). -/
theorem storm_rate_uniform {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (gNew gOld : α → Fin n → ℝ) (W : (k : ℕ) → (Fin k → α) → Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (grad : (Fin n → ℝ) → Fin n → ℝ) (L η fstar β γ γ' σ D : ℝ)
    (d₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hw : ∀ (k : ℕ) (s : Fin k → α) (a : α),
      W (k + 1) (Fin.cons a s) = W k s - η • stormHist gNew gOld β d₀ k s)
    (hL : 0 ≤ L) (hη : 0 < η) (hLη : L * η ≤ 1)
    (hsm : ∀ (w v : Fin n → ℝ), f (w - η • v) ≤ f w - η * (∑ i, grad w i * v i)
      + (L * η ^ 2 / 2) * (∑ i, (v i) ^ 2))
    (hmin : ∀ w, fstar ≤ f w)
    (hγ : 0 < γ) (hγ' : 0 < γ') (hσ : 0 ≤ σ) (hρ : (1 + γ) * (1 - β) ^ 2 < 1)
    (hz : ∀ (j : ℕ) (s : Fin j → α), pmfMean (κ j s) (fun a => ∑ i,
        ((gNew a - (1 - β) • gOld a) i - pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)) ^ 2) ≤ σ ^ 2)
    (hb : ∀ (j : ℕ) (s : Fin j → α) (a : α), ∑ i, (pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)
        + ((1 - β) • grad (W j s) - grad (W (j + 1) (Fin.cons a s))) i) ^ 2 ≤ (β * D) ^ 2)
    {K : ℕ} (hK : 0 < K) :
    ∃ k < K, pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2)
      ≤ ((((pmfMean (T 0) (fun x => f (W 0 x)) - fstar) / (η / 2)) + ((K : ℝ) * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2))) / (K : ℝ)) + ((1 + 1 / γ) * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D) ^ 2) / (1 - (1 + γ) * (1 - β) ^ 2)) := by
  classical
  have hb' : ∀ (j : ℕ) (s : Fin j → α) (a : α), ∑ i, (pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)
        + ((1 - β) • grad (W j s) - grad (W (j + 1) (Fin.cons a s))) i) ^ 2 ≤ (β * (fun _ => D) j) ^ 2 := hb
  have h := storm_rate_bound T κ gNew gOld W f grad L η fstar β γ γ' σ (fun _ => D) d₀
    hT hw hL hη hLη hsm hmin hγ hγ' hσ hρ hz hb' hK
  obtain ⟨k, hk, hle⟩ := h
  refine ⟨k, hk, ?_⟩
  have hsum : ∑ j ∈ Finset.range K, ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * (fun _ => D) j) ^ 2)
      = (K : ℝ) * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D) ^ 2) := by
    rw [show (∑ j ∈ Finset.range K, ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * (fun _ => D) j) ^ 2))
        = ∑ _j ∈ Finset.range K, ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D) ^ 2) from
      Finset.sum_congr rfl (fun j _ => rfl)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  rw [hsum] at hle
  calc pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2)
      ≤ ((((pmfMean (T 0) (fun x => f (W 0 x)) - fstar) / (η / 2)) + ((K : ℝ) * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)) + ((1 + 1 / γ) * ((K : ℝ) * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D) ^ 2)) / (1 - (1 + γ) * (1 - β) ^ 2))) / (K : ℝ)) := hle
    _ = ((((pmfMean (T 0) (fun x => f (W 0 x)) - fstar) / (η / 2)) + ((K : ℝ) * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2))) / (K : ℝ)) + ((1 + 1 / γ) * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D) ^ 2) / (1 - (1 + γ) * (1 - β) ^ 2)) := by
          field_simp
/-- Оптимальный постоянный β для члена смещения `β²D²/(1−ρ)`,
`ρ = (1+γ)(1−β)²`: минимум при `β* = γ/(1+γ)` и равен `γ/(1+γ)`.
Следствие: при постоянном β граница `storm_rate_uniform` имеет пол
`E₀ + C·γ/(1+γ)·D²`, не зависящий от K — сходимость требует расписания β_k → 0. -/
theorem bias_term_min_const_beta (γ β : ℝ) (hγ : 0 < γ)
    (hρ : (1 + γ) * (1 - β) ^ 2 < 1) :
    γ / (1 + γ) ≤ β ^ 2 / (1 - (1 + γ) * (1 - β) ^ 2) := by
  have ha : 0 < 1 + γ := by linarith
  have hden : 0 < 1 - (1 + γ) * (1 - β) ^ 2 := by linarith
  have hid : (1 + γ) * β ^ 2 + (1 + γ) * γ * (1 - β) ^ 2 - γ
      = ((1 + γ) * β - γ) ^ 2 := by ring
  have hk : γ * (1 - (1 + γ) * (1 - β) ^ 2) ≤ (1 + γ) * β ^ 2 := by
    have hn : 0 ≤ ((1 + γ) * β - γ) ^ 2 := sq_nonneg _
    linarith
  rw [le_div_iff₀ hden]
  have e3 : (1 + γ) * β ^ 2 / (1 + γ) = β ^ 2 := by field_simp
  calc γ / (1 + γ) * (1 - (1 + γ) * (1 - β) ^ 2)
      = γ * (1 - (1 + γ) * (1 - β) ^ 2) / (1 + γ) := by ring
    _ ≤ (1 + γ) * β ^ 2 / (1 + γ) := by
      apply (div_le_div_iff₀ ha ha).2
      have := mul_le_mul_of_nonneg_right hk ha.le
      nlinarith
    _ = β ^ 2 := e3

/-- Значение в точке минимума: `β*²/(1−(1+γ)(1−β*)²) = γ/(1+γ)`. -/
theorem bias_term_at_opt (γ : ℝ) (hγ : 0 < γ) :
    (γ / (1 + γ)) ^ 2 / (1 - (1 + γ) * (1 - γ / (1 + γ)) ^ 2) = γ / (1 + γ) := by
  have ha : 1 + γ ≠ 0 := by linarith
  have hg : γ ≠ 0 := by linarith
  field_simp
  have : 1 + γ - (1 + γ - γ) ^ 2 = γ := by ring
  rw [this, div_self hg]

end Hagi.Math
