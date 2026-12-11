/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.RademacherKhinchin

/-!
# RademacherQuadratic — среднее, второй момент и дисперсия квадратичной формы

Синтез V13, B.6. Для `Q(c) = ΣᵢΣⱼ b_ij·σᵢ(c)σⱼ(c)` по равномерному Радемахеру
`c : Fin k → ZMod 2`:

* `quadForm_mean` — `E[Q] = Σᵢ b_ii` (след);
* `quadForm_second` — точный второй момент `E[Q²] = Σ b_ij b_lm·[пары]`;
* `quad_sum_A/B/C/D` — слагаемые разбиения на пары (внутренние);
* `quadForm_var_le` — **`Var(Q) ≤ 2·ΣᵢΣⱼ b_ij²`** (= `2·tr(BᵀB) = 2‖B‖²_F`);
  внутри доказательства: `Var = Σ b_ij² + Σ b_ij b_ji − 2Σ b_ii²`;
* `quadForm_var_exact` — точная формула: `Var = Σ b_ij² + Σ b_ij·b_ji − 2Σ b_ii²`
  (для симметричной `B` — `2Σ_{i≠j} b_ij²`).

Следствие для оценки кривизны `v ↦ vᵀAv` по Радемахеру: шумовая дисперсия
ограничена следом `A²`, а не размерностью.

-/

open scoped BigOperators
open Finset

namespace Hagi.Probability

/-- Квадратичная форма Радемахера `Q(c) = ΣᵢΣⱼ b_ij·σᵢ(c)σⱼ(c)`. -/
noncomputable def quadForm {k : ℕ} (b : Fin k → Fin k → ℝ) (c : Fin k → ZMod 2) : ℝ :=
  ∑ i, ∑ j, b i j * sgnc c i * sgnc c j
/-- Сумма по `c` проносится через две суммы. -/
theorem swap2 {k : ℕ} (G : (Fin k → ZMod 2) → Fin k → Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, ∑ i, ∑ j, G c i j) = ∑ i, ∑ j, ∑ c : Fin k → ZMod 2, G c i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
/-- **Среднее квадратичной формы — след:** `E[Q] = Σᵢ b_ii`. -/
theorem quadForm_mean {k : ℕ} (b : Fin k → Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, quadForm b c) / (2 : ℝ) ^ k = ∑ i, b i i := by
  unfold quadForm
  have hstep : ∀ c : Fin k → ZMod 2, (∑ i, ∑ j, b i j * sgnc c i * sgnc c j)
      = ∑ i, ∑ j, b i j * (sgnc c i * sgnc c j) := by
    intro c; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hstep, swap2, Finset.sum_div]
  have e : ∀ i j : Fin k, (∑ c : Fin k → ZMod 2, b i j * (sgnc c i * sgnc c j)) / (2 : ℝ) ^ k
      = (if i = j then b i i else 0) := by
    intro i j
    rw [← Finset.mul_sum, sum_sgnc_mul_sgnc]
    by_cases h : i = j
    · rw [mul_div_assoc, ite_eq_left h, ← h, div_self (by positivity), ite_eq_left rfl, mul_one]
    · rw [ite_eq_right h, mul_zero, zero_div, ite_eq_right h]
  simp only [← Finset.sum_div, e, Finset.sum_ite_eq']
  have e2 : ∀ i : Fin k, (∑ j, if i = j then b i i else 0) = b i i := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro j _ hj; exact ite_eq_right hj.symm
    · intro h; exact absurd (Finset.mem_univ i) h
  simp only [e2]
/-- Произведение двух двойных сумм — четырёхкратная сумма. -/
theorem mul_sum_sum {k : ℕ} (f g : Fin k → Fin k → ℝ) :
    (∑ i, ∑ j, f i j) * (∑ l, ∑ m, g l m)
      = ∑ i, ∑ j, ∑ l, ∑ m, f i j * g l m := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _

/-- **Второй момент квадратичной формы:** `E[Q²] = Σ b_ij b_lm·[пары]`. -/
theorem quadForm_second {k : ℕ} (hk : k ≠ 0) (b : Fin k → Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, quadForm b c * quadForm b c) / (2 : ℝ) ^ k
      = ∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
          (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0) := by
  have hstep : ∀ c : Fin k → ZMod 2, quadForm b c * quadForm b c
      = ∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
          (sgnc c i * sgnc c j * sgnc c l * sgnc c m) := by
    intro c
    unfold quadForm
    rw [mul_sum_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl (fun c _ => hstep c), swap3]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  have e : (∑ c : Fin k → ZMod 2, (b i j * b l m) *
      (sgnc c i * sgnc c j * sgnc c l * sgnc c m))
      = (b i j * b l m) *
        (∑ c : Fin k → ZMod 2, sgnc c i * sgnc c j * sgnc c l * sgnc c m) :=
    (Finset.mul_sum _ _ _).symm
  rw [← Finset.sum_div, e, mul_div_assoc]
  congr 1
  exact avg_sgnc_four i j l m hk

/-! ### Оценка дисперсии -/

theorem ite_and_mul (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1:ℝ) else 0) = (if p then (1:ℝ) else 0) * (if q then (1:ℝ) else 0) := by
  by_cases h1 : p <;> by_cases h2 : q <;> simp [h1, h2]

theorem sum_ite_mul_right {k : ℕ} (a : Fin k) (f : Fin k → ℝ) :
    ∑ m, f m * (if a = m then (1:ℝ) else 0) = f a := by
  have h : ∀ m, f m * (if a = m then (1:ℝ) else 0) = if a = m then f m else 0 := by
    intro m; split <;> simp
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  exact (Finset.sum_ite_eq univ a f).trans (by simp)

theorem sum_ite_mul_left {k : ℕ} (a : Fin k) (f : Fin k → ℝ) :
    ∑ j, (if a = j then (1:ℝ) else 0) * f j = f a := by
  have h : ∀ j, (if a = j then (1:ℝ) else 0) * f j = if a = j then f j else 0 := by
    intro j; split <;> simp
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  exact (Finset.sum_ite_eq univ a f).trans (by simp)

variable {k : ℕ} (b : Fin k → Fin k → ℝ)

theorem quad_sum_A (i l : Fin k) :
    (∑ j, ∑ m, (b i j * b l m) * (if i = j ∧ l = m then (1:ℝ) else 0)) = b i i * b l l := by
  have e1 : ∀ j m : Fin k, (b i j * b l m) * (if i = j ∧ l = m then (1:ℝ) else 0)
      = (if i = j then (1:ℝ) else 0) * b i j * (b l m * (if l = m then (1:ℝ) else 0)) := by
    intro j m; rw [ite_and_mul]; ring
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun m _ => e1 j m)),
    Finset.sum_congr rfl (fun j _ => by rw [← Finset.mul_sum, sum_ite_mul_right]),
    Finset.sum_congr rfl (fun j _ => by rw [mul_assoc]), sum_ite_mul_left]

theorem quad_sum_B (i j : Fin k) :
    (∑ l, ∑ m, (b i j * b l m) * (if i = l ∧ j = m then (1:ℝ) else 0)) = b i j * b i j := by
  have e1 : ∀ l m : Fin k, (b i j * b l m) * (if i = l ∧ j = m then (1:ℝ) else 0)
      = (if i = l then (1:ℝ) else 0) * b i j * (b l m * (if j = m then (1:ℝ) else 0)) := by
    intro l m; rw [ite_and_mul]; ring
  rw [Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => e1 l m)),
    Finset.sum_congr rfl (fun l _ => by rw [← Finset.mul_sum, sum_ite_mul_right]),
    Finset.sum_congr rfl (fun l _ => by rw [mul_assoc]), sum_ite_mul_left]

theorem quad_sum_C (i j : Fin k) :
    (∑ l, ∑ m, (b i j * b l m) * (if i = m ∧ j = l then (1:ℝ) else 0)) = b i j * b j i := by
  have e1 : ∀ l m : Fin k, (b i j * b l m) * (if i = m ∧ j = l then (1:ℝ) else 0)
      = (if j = l then (1:ℝ) else 0) * b i j * (b l m * (if i = m then (1:ℝ) else 0)) := by
    intro l m; rw [ite_and_mul]; ring
  rw [Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => e1 l m)),
    Finset.sum_congr rfl (fun l _ => by rw [← Finset.mul_sum, sum_ite_mul_right]),
    Finset.sum_congr rfl (fun l _ => by rw [mul_assoc]), sum_ite_mul_left]

theorem quad_sum_D (i : Fin k) :
    (∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)) = b i i * b i i := by
  have e0 : ∀ j l m : Fin k, (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)
      = (if i = j then (1:ℝ) else 0) * ((if j = l then (1:ℝ) else 0)
        * (if l = m then (1:ℝ) else 0)) := by
    intro j l m; rw [ite_and_mul, ite_and_mul]
  have e1 : ∀ j l m : Fin k, (b i j * b l m) *
        ((if i = j then (1:ℝ) else 0) * ((if j = l then (1:ℝ) else 0)
        * (if l = m then (1:ℝ) else 0)))
      = ((if i = j then (1:ℝ) else 0) * b i j * (if j = l then (1:ℝ) else 0))
        * (b l m * (if l = m then (1:ℝ) else 0)) := by
    intro j l m; ring
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun m _ => by rw [e0, e1])))]
  have e2 : ∀ j l : Fin k,
      (∑ m, ((if i = j then (1:ℝ) else 0) * b i j * (if j = l then (1:ℝ) else 0))
        * (b l m * (if l = m then (1:ℝ) else 0)))
      = (if i = j then (1:ℝ) else 0) * b i j * ((if j = l then (1:ℝ) else 0) * b l l) := by
    intro j l
    rw [← Finset.mul_sum, sum_ite_mul_right]
    ring
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => e2 j l))]
  have e3 : ∀ j : Fin k,
      (∑ l, (if i = j then (1:ℝ) else 0) * b i j * ((if j = l then (1:ℝ) else 0) * b l l))
      = (if i = j then (1:ℝ) else 0) * b i j * (b j j * (1:ℝ)) := by
    intro j
    have h : ∀ l, (if i = j then (1:ℝ) else 0) * b i j
        * ((if j = l then (1:ℝ) else 0) * b l l)
        = (if j = l then (1:ℝ) else 0) * (b i j * (b l l * (if i = j then (1:ℝ) else 0))) := by
      intro l; ring
    rw [Finset.sum_congr rfl (fun l _ => h l), sum_ite_mul_left j]
    ring
  rw [Finset.sum_congr rfl (fun j _ => e3 j)]
  have e4 : ∀ j, (if i = j then (1:ℝ) else 0) * b i j * (b j j * (1:ℝ))
      = (if i = j then (1:ℝ) else 0) * (b i j * (b j j * (1:ℝ))) := by
    intro j; ring
  rw [Finset.sum_congr rfl (fun j _ => e4 j), sum_ite_mul_left i]
  ring

/-- **Точная дисперсия квадратичной формы Радемахера.**
`Var(Q) = ΣᵢΣⱼ b_ij² + ΣᵢΣⱼ b_ij·b_ji − 2Σᵢ b_ii²`. Для симметричной `B`
(в частности, для `v ↦ vᵀAv`): `Var = 2·Σ_{i≠j} b_ij²`. -/
theorem quadForm_var_exact {k : ℕ} (hk : k ≠ 0) (b : Fin k → Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, quadForm b c * quadForm b c) / (2 : ℝ) ^ k
        - (∑ i, b i i) * (∑ i, b i i)
      = (∑ i, ∑ j, b i j * b i j) + (∑ i, ∑ j, b i j * b j i) - 2 * ∑ i, b i i * b i i := by
  have hsecond := quadForm_second hk b
  rw [hsecond]
  have hsplit : ∀ i j l m : Fin k, (b i j * b l m) *
        (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0)
      = (b i j * b l m) * (if i = j ∧ l = m then (1:ℝ) else 0)
        + (b i j * b l m) * (if i = l ∧ j = m then (1:ℝ) else 0)
        + (b i j * b l m) * (if i = m ∧ j = l then (1:ℝ) else 0)
        - 2 * ((b i j * b l m) * (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)) := by
    intro i j l m
    have h := pair_indicator i j l m
    rw [show (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0)
        = (if i = j ∧ l = m then (1:ℝ) else 0)
          + (if i = l ∧ j = m then (1:ℝ) else 0)
          + (if i = m ∧ j = l then (1:ℝ) else 0)
          - 2 * (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0) from by linarith]
    ring_nf
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => hsplit i j l m))))]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hA : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = j ∧ l = m then (1:ℝ) else 0)) = ∑ i, b i i * ∑ l, b l l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => quad_sum_A b i l
  have hB : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = l ∧ j = m then (1:ℝ) else 0)) = ∑ i, ∑ j, b i j * b i j := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => quad_sum_B b i j
  have hC : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = m ∧ j = l then (1:ℝ) else 0)) = ∑ i, ∑ j, b i j * b j i := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => quad_sum_C b i j
  have hD : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)) = ∑ i, b i i * b i i := by
    exact Finset.sum_congr rfl fun i _ => quad_sum_D b i
  rw [hA, hB, hC, hD]
  have hDnn : 0 ≤ ∑ i, b i i * b i i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (b i i)
  have hsymm : (∑ i, ∑ j, b j i * b j i) = ∑ i, ∑ j, b i j * b i j := by
    rw [Finset.sum_comm]
  have hCle : (∑ i, ∑ j, b i j * b j i) ≤ (∑ i, ∑ j, b i j * b i j) := by
    have h1 : ∀ i j : Fin k, b i j * b j i + b i j * b j i ≤ b i j * b i j + b j i * b j i := by
      intro i j; nlinarith [sq_nonneg (b i j - b j i)]
    have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 i j))
    have hsplit2 : (∑ i, ∑ j, (b i j * b j i + b i j * b j i))
        = (∑ i, ∑ j, b i j * b j i) + (∑ i, ∑ j, b i j * b j i) := by
      simp only [Finset.sum_add_distrib]
    have hsplit3 : (∑ i, ∑ j, (b i j * b i j + b j i * b j i))
        = (∑ i, ∑ j, b i j * b i j) + (∑ i, ∑ j, b j i * b j i) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit2, hsplit3] at h2
    linarith
  rw [← Finset.sum_mul]
  linarith

/-- **Дисперсия квадратичной формы Радемахера.** Для любой матрицы `b`:
`E[Q²] − E[Q]² ≤ 2·ΣᵢΣⱼ b_ij²` (то есть `≤ 2·tr(BᵀB) = 2‖B‖²_F`).
Следствие для `v ↦ vᵀAv` (симметричной части `A`): оценка кривизны по
Радемахеру не раздувается с размером сверх следа `A²`. Точно:
`Var = Σ_{ij} b_ij² + Σ_{ij} b_ij b_ji − 2Σᵢ b_ii²` (внутри доказательства). -/
theorem quadForm_var_le {k : ℕ} (hk : k ≠ 0) (b : Fin k → Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, quadForm b c * quadForm b c) / (2 : ℝ) ^ k
        - (∑ i, b i i) * (∑ i, b i i) ≤ 2 * ∑ i, ∑ j, b i j * b i j := by
  have hsecond := quadForm_second hk b
  rw [hsecond]
  have hsplit : ∀ i j l m : Fin k, (b i j * b l m) *
        (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0)
      = (b i j * b l m) * (if i = j ∧ l = m then (1:ℝ) else 0)
        + (b i j * b l m) * (if i = l ∧ j = m then (1:ℝ) else 0)
        + (b i j * b l m) * (if i = m ∧ j = l then (1:ℝ) else 0)
        - 2 * ((b i j * b l m) * (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)) := by
    intro i j l m
    have h := pair_indicator i j l m
    rw [show (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0)
        = (if i = j ∧ l = m then (1:ℝ) else 0)
          + (if i = l ∧ j = m then (1:ℝ) else 0)
          + (if i = m ∧ j = l then (1:ℝ) else 0)
          - 2 * (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0) from by linarith]
    ring_nf
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => hsplit i j l m))))]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hA : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = j ∧ l = m then (1:ℝ) else 0)) = ∑ i, b i i * ∑ l, b l l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => quad_sum_A b i l
  have hB : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = l ∧ j = m then (1:ℝ) else 0)) = ∑ i, ∑ j, b i j * b i j := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => quad_sum_B b i j
  have hC : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = m ∧ j = l then (1:ℝ) else 0)) = ∑ i, ∑ j, b i j * b j i := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => quad_sum_C b i j
  have hD : (∑ i, ∑ j, ∑ l, ∑ m, (b i j * b l m) *
        (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)) = ∑ i, b i i * b i i := by
    exact Finset.sum_congr rfl fun i _ => quad_sum_D b i
  rw [hA, hB, hC, hD]
  have hDnn : 0 ≤ ∑ i, b i i * b i i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (b i i)
  have hsymm : (∑ i, ∑ j, b j i * b j i) = ∑ i, ∑ j, b i j * b i j := by
    rw [Finset.sum_comm]
  have hCle : (∑ i, ∑ j, b i j * b j i) ≤ (∑ i, ∑ j, b i j * b i j) := by
    have h1 : ∀ i j : Fin k, b i j * b j i + b i j * b j i ≤ b i j * b i j + b j i * b j i := by
      intro i j; nlinarith [sq_nonneg (b i j - b j i)]
    have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 i j))
    have hsplit2 : (∑ i, ∑ j, (b i j * b j i + b i j * b j i))
        = (∑ i, ∑ j, b i j * b j i) + (∑ i, ∑ j, b i j * b j i) := by
      simp only [Finset.sum_add_distrib]
    have hsplit3 : (∑ i, ∑ j, (b i j * b i j + b j i * b j i))
        = (∑ i, ∑ j, b i j * b i j) + (∑ i, ∑ j, b j i * b j i) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit2, hsplit3] at h2
    linarith
  rw [← Finset.sum_mul]
  linarith

end Hagi.Probability
