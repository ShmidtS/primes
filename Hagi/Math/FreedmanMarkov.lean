/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/

import Mathlib
import Hagi.Math.FreedmanPmfMean

/-!
# PmfMean — конечные ожидания PMF

Перенесено дословно (доказательства не изменены) из openai/math,
OAI.Combinatorics.TriangleRemoval.Probability.FiniteMean в словарь Hagi. Ядро
конечного ожидания для неравенства Фридмана для цепей Маркова
(MarkovFreedman): pmfMean и его алгебра
(add/sub/mono/sq/Markov/bind/map/uniform), без недоказанных мест в
источнике, 0 здесь.
-/


/-!
# MarkovFreedman — полное дискретное неоднородное по времени
неравенство Фридмана

Перенесено дословно (доказательства не изменены) из openai/math,
OAI.Combinatorics.TriangleRemoval.Probability.MarkovLaw. На конечной
неоднородной по времени цепи Маркова (начальное: PMF α, ядра
K: ℕ → α → PMF α) с процессом X, предсказуемым счётчиком
дисперсии V и равномерной границей шага c:

* `pmfMean_exp_le` — компенсированная граница производящей функции моментов
  (ядро одного шага: шаги с отрицательным средним и ограниченной дисперсией);
* `markovMean_potential_le` — распространение супермартингала
  вдоль закона цепи;
* `markovMean_exp_compensated_le` — экспоненциальный потенциал является
  супермартингалом при компенсированных условиях;
* `pmfMean_compensated_tail` — хвост для одного момента времени;
* `finite_freedman` — ФОРМА ДЛЯ ЛЮБОГО МОМЕНТА ВРЕМЕНИ:
  P[∃j≤k: X_j ≥ r ∧ V_j ≤ v] ≤ exp(−r²/(4(v + c·r))) —
  измерено относительно конечного закона цепи; граница
  равномерна по времени в обычном смысле (для любого момента остановки ≤ k
  тем же рассуждением в этот момент).

полное доказательство, как в источнике; аксиомы стандартные.
-/

namespace Hagi.Math

open Hagi.Math

section
open scoped BigOperators Topology
open Filter

theorem pmfMean_exp_le {α : Type*} [Fintype α] (p : PMF α)
    (X : α → ℝ) (c v lam : ℝ) (hlam : 0 ≤ lam) (hclam : lam * c ≤ 1)
    (hbounded : ∀ a ∈ p.support, |X a| ≤ c)
    (hmean : pmfMean p X ≤ 0) (hvar : pmfMean p (fun a => X a ^ 2) ≤ v) :
    pmfMean p (fun a => Real.exp (lam * X a)) ≤ Real.exp (lam ^ 2 * v) := by
  have hpt (a : α) (ha : a ∈ p.support) :
      Real.exp (lam * X a) ≤ 1 + lam * X a + lam ^ 2 * X a ^ 2 := by
    have hb : |lam * X a| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hlam]
      exact (mul_le_mul_of_nonneg_left (hbounded a ha) hlam).trans hclam
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hb)).2
    nlinarith
  calc
    _ ≤ pmfMean p (fun a => (1 + lam * X a) + lam ^ 2 * X a ^ 2) :=
      pmfMean_mono p hpt
    _ = 1 + lam * pmfMean p X + lam ^ 2 * pmfMean p (fun a => X a ^ 2) := by
      rw [pmfMean_add, pmfMean_add, pmfMean_const, pmfMean_const_mul,
        pmfMean_const_mul]
    _ ≤ 1 + lam ^ 2 * v := by
      have hs := mul_le_mul_of_nonneg_left hmean hlam
      have hv := mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)
      nlinarith
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (lam ^ 2 * v)

noncomputable def markovLaw {α : Type*} (initial : PMF α) (K : ℕ → α → PMF α) : ℕ → PMF α
  | 0 => initial
  | k + 1 => (markovLaw initial K k).bind (K k)

theorem markovMean_potential_le {α : Type*} [Fintype α]
    (initial : PMF α) (K : ℕ → α → PMF α) (Z : ℕ → α → ℝ)
    (hstep : ∀ k a, a ∈ (markovLaw initial K k).support →
      pmfMean (K k a) (Z (k + 1)) ≤ Z k a) (k : ℕ) :
    pmfMean (markovLaw initial K k) (Z k) ≤ pmfMean initial (Z 0) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [markovLaw, pmfMean_bind]
    exact (pmfMean_mono _ (hstep k)).trans ih

theorem markovMean_exp_compensated_le {α : Type*} [Fintype α]
    (initial : PMF α) (K : ℕ → α → PMF α)
    (X V incrementVar : ℕ → α → ℝ) (c lam : ℝ)
    (hlam : 0 ≤ lam) (hclam : lam * c ≤ 1)
    (hbounded : ∀ k a, a ∈ (markovLaw initial K k).support →
      ∀ b ∈ (K k a).support, |X (k + 1) b - X k a| ≤ c)
    (hmean : ∀ k a, a ∈ (markovLaw initial K k).support →
      pmfMean (K k a) (fun b => X (k + 1) b - X k a) ≤ 0)
    (hvar : ∀ k a, a ∈ (markovLaw initial K k).support →
      pmfMean (K k a) (fun b => (X (k + 1) b - X k a) ^ 2) ≤ incrementVar k a)
    (hcounter : ∀ k a, a ∈ (markovLaw initial K k).support →
      ∀ b ∈ (K k a).support, V (k + 1) b = V k a + incrementVar k a)
    (k : ℕ) :
    pmfMean (markovLaw initial K k)
      (fun a => Real.exp (lam * X k a - lam ^ 2 * V k a)) ≤
      pmfMean initial (fun a => Real.exp (lam * X 0 a - lam ^ 2 * V 0 a)) := by
  apply markovMean_potential_le initial K
    (fun k a => Real.exp (lam * X k a - lam ^ 2 * V k a))
  intro j a ha
  have hmgf := pmfMean_exp_le (K j a) (fun b => X (j + 1) b - X j a)
    c (incrementVar j a) lam hlam hclam (hbounded j a ha) (hmean j a ha) (hvar j a ha)
  have heq : pmfMean (K j a) (fun b => Real.exp (lam * X (j + 1) b - lam ^ 2 * V (j + 1) b)) =
      Real.exp (lam * X j a - lam ^ 2 * V j a - lam ^ 2 * incrementVar j a) *
        pmfMean (K j a) (fun b => Real.exp (lam * (X (j + 1) b - X j a))) := by
    rw [← pmfMean_const_mul]
    apply pmfMean_congr
    intro b hb
    rw [hcounter j a ha b hb, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  calc
    _ ≤ Real.exp (lam * X j a - lam ^ 2 * V j a - lam ^ 2 * incrementVar j a) *
        Real.exp (lam ^ 2 * incrementVar j a) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem pmfMean_compensated_tail {α : Type*} [Fintype α] (p : PMF α)
    (X V : α → ℝ) (lam r v : ℝ) (hlam : 0 ≤ lam)
    (hmgf : pmfMean p (fun a => Real.exp (lam * X a - lam ^ 2 * V a)) ≤ 1) :
    pmfMean p (fun a => if r ≤ X a ∧ V a ≤ v then 1 else 0) ≤
      Real.exp (-lam * r + lam ^ 2 * v) := by
  classical
  have hevent (a : α) :
      (if r ≤ X a ∧ V a ≤ v then (1 : ℝ) else 0) ≤
        Real.exp (lam * X a - lam ^ 2 * V a) * Real.exp (-lam * r + lam ^ 2 * v) := by
    split_ifs with ha
    · rw [← Real.exp_add, Real.one_le_exp_iff]
      have hx := mul_le_mul_of_nonneg_left ha.1 hlam
      have hv := mul_le_mul_of_nonneg_left ha.2 (sq_nonneg lam)
      linarith
    · positivity
  calc
    _ ≤ pmfMean p (fun a =>
        Real.exp (lam * X a - lam ^ 2 * V a) * Real.exp (-lam * r + lam ^ 2 * v)) :=
      pmfMean_mono p (fun a _ => hevent a)
    _ = pmfMean p (fun a => Real.exp (lam * X a - lam ^ 2 * V a)) *
        Real.exp (-lam * r + lam ^ 2 * v) := pmfMean_mul_const _ _ _
    _ ≤ 1 * Real.exp (-lam * r + lam ^ 2 * v) :=
      mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = _ := one_mul _

theorem finite_freedman {α : Type*} [Fintype α]
    (initial : PMF α) (K : ℕ → α → PMF α)
    (X V incrementVar : ℕ → α → ℝ) (c : ℝ) (hc : 0 < c)
    (hinitial : ∀ a ∈ initial.support, X 0 a ≤ 0 ∧ 0 ≤ V 0 a)
    (hbounded : ∀ k a, a ∈ (markovLaw initial K k).support →
      ∀ b ∈ (K k a).support, |X (k + 1) b - X k a| ≤ c)
    (hmean : ∀ k a, a ∈ (markovLaw initial K k).support →
      pmfMean (K k a) (fun b => X (k + 1) b - X k a) ≤ 0)
    (hvar : ∀ k a, a ∈ (markovLaw initial K k).support →
      pmfMean (K k a) (fun b => (X (k + 1) b - X k a) ^ 2) ≤ incrementVar k a)
    (hcounter : ∀ k a, a ∈ (markovLaw initial K k).support →
      ∀ b ∈ (K k a).support, V (k + 1) b = V k a + incrementVar k a)
    (k : ℕ) (r v : ℝ) (hr : 0 < r) (hv : 0 ≤ v) :
    pmfMean (markovLaw initial K k)
      (fun a => if r ≤ X k a ∧ V k a ≤ v then 1 else 0) ≤
      Real.exp (-r ^ 2 / (4 * (v + c * r))) := by
  classical
  let A : ℝ := v + c * r
  have hA : 0 < A := by dsimp [A]; positivity
  let lam : ℝ := r / (2 * A)
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have hclam : lam * c ≤ 1 := by
    dsimp [lam]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mpr
    dsimp [A]
    nlinarith [mul_pos hc hr]
  have hmgf := markovMean_exp_compensated_le initial K X V incrementVar c lam hlam hclam
    hbounded hmean hvar hcounter k
  have hi : pmfMean initial (fun a => Real.exp (lam * X 0 a - lam ^ 2 * V 0 a)) ≤ 1 := by
    rw [← pmfMean_const initial 1]
    apply pmfMean_mono
    intro a ha
    apply Real.exp_le_one_iff.mpr
    obtain ⟨hx, hv⟩ := hinitial a ha
    have hx' := mul_le_mul_of_nonneg_left hx hlam
    have hv' := mul_nonneg (sq_nonneg lam) hv
    linarith
  have hhalf : lam * v ≤ r / 2 := by
    dsimp [lam]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mpr
    dsimp [A]
    nlinarith [mul_nonneg hc.le (sq_nonneg r)]
  have hexponent : -lam * r + lam ^ 2 * v ≤ -r ^ 2 / (4 * (v + c * r)) := by
    have hmul := mul_le_mul_of_nonneg_left hhalf hlam
    calc
      _ ≤ -lam * r / 2 := by nlinarith
      _ = _ := by
        dsimp [lam]
        change -(r / (2 * A)) * r / 2 = -r ^ 2 / (4 * A)
        field_simp
        ring
  exact (pmfMean_compensated_tail _ (X k) (V k) lam r v hlam (hmgf.trans hi)).trans
    (Real.exp_le_exp.mpr hexponent)


end

/-- Линейность `pmfMean` по конечной сумме с постоянными коэффициентами:
`E[Σ_i e_i·z_i] = Σ_i e_i·E[z_i]`. -/
theorem pmfMean_weighted_sum {α : Type} [Fintype α] {n : ℕ} (p : PMF α)
    (e : Fin n → ℝ) (z : α → Fin n → ℝ) :
    pmfMean p (fun a => ∑ i, e i * z a i) = ∑ i, e i * pmfMean p (fun a => z a i) := by
  classical
  simp only [pmfMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun a _ => by ring)

/-- Один шаг квадратичной рекурсии: если шум `z` центрирован покоординатно
(`E[z i] = 0`), то перекрёстный член исчезает и
`E‖(1−β)e + z‖² = (1−β)²‖e‖² + E‖z‖²` (евклидов квадрат, покоординатно). -/
theorem pmfMean_sq_rec {α : Type} [Fintype α] {n : ℕ} (p : PMF α) (β : ℝ)
    (e : Fin n → ℝ) (z : α → Fin n → ℝ)
    (hz : ∀ i, pmfMean p (fun a => z a i) = 0) :
    pmfMean p (fun a => ∑ i, (((1 - β) • e + z a) i) ^ 2) =
      (1 - β) ^ 2 * (∑ i, (e i) ^ 2) + pmfMean p (fun a => ∑ i, (z a i) ^ 2) := by
  classical
  have hpt : ∀ a : α, ∑ i, (((1 - β) • e + z a) i) ^ 2 =
      (1 - β) ^ 2 * (∑ i, (e i) ^ 2) + 2 * ((1 - β) * ∑ i, e i * z a i) + ∑ i, (z a i) ^ 2 := by
    intro a
    have hterm : ∀ i, (((1 - β) • e + z a) i) ^ 2 =
        (1 - β) ^ 2 * (e i) ^ 2 + 2 * ((1 - β) * (e i * z a i)) + (z a i) ^ 2 := by
      intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  have hcross : pmfMean p (fun a => 2 * ((1 - β) * ∑ i, e i * z a i)) = 0 := by
    have h := pmfMean_weighted_sum p e z
    have hz0 : pmfMean p (fun a => ∑ i, e i * z a i) = 0 := by rw [h]; simp [hz]
    have hmul := pmfMean_const_mul p (2 * (1 - β)) (fun a => ∑ i, e i * z a i)
    rw [hz0] at hmul
    rw [show (fun a : α => 2 * ((1 - β) * ∑ i, e i * z a i))
        = (fun a => (2 * (1 - β)) * ∑ i, e i * z a i) from funext fun a => by ring]
    simpa using hmul
  have hsplit : pmfMean p (fun a => ∑ i, (((1 - β) • e + z a) i) ^ 2) =
      pmfMean p (fun a => (1 - β) ^ 2 * (∑ i, (e i) ^ 2))
      + pmfMean p (fun a => 2 * ((1 - β) * ∑ i, e i * z a i))
      + pmfMean p (fun a => ∑ i, (z a i) ^ 2) := by
    have he : (fun a => ∑ i, (((1 - β) • e + z a) i) ^ 2)
        = (fun a => (1 - β) ^ 2 * (∑ i, (e i) ^ 2) + 2 * ((1 - β) * ∑ i, e i * z a i)
            + ∑ i, (z a i) ^ 2) := funext hpt
    rw [he, pmfMean_add, pmfMean_add]
  rw [hsplit, hcross, add_zero, pmfMean_const]

/-- Ошибка момента по траектории iid-шума `z`: новейший шум — голова `Fin.cons a s`;
`e_{k+1} = (1−β)•e_k + z a`, `e_0 = e₀`. -/
def errT {α : Type} {n : ℕ} (z : α → Fin n → ℝ) (β : ℝ) (e₀ : Fin n → ℝ) :
    (k : ℕ) → (Fin k → α) → Fin n → ℝ
  | 0, _ => e₀
  | k + 1, x => (1 - β) • errT z β e₀ k (x ∘ Fin.succ) + z (x 0)

/-- Разложение квадрата без предположений о центрировании:
`E‖c•u + v‖² = c²·E‖u‖² + E‖v‖² + 2c·E[Σ_i u_i v_i]`. -/
theorem pmfMean_sq_split {α : Type} [Fintype α] {n : ℕ} (p : PMF α) (c : ℝ)
    (u v : α → Fin n → ℝ) :
    pmfMean p (fun b => ∑ i, ((c • u b + v b) i) ^ 2) =
      c ^ 2 * pmfMean p (fun b => ∑ i, (u b i) ^ 2) + pmfMean p (fun b => ∑ i, (v b i) ^ 2)
        + 2 * c * pmfMean p (fun b => ∑ i, u b i * v b i) := by
  classical
  have hpt : ∀ b : α, ∑ i, ((c • u b + v b) i) ^ 2 =
      c ^ 2 * (∑ i, (u b i) ^ 2) + (∑ i, (v b i) ^ 2) + 2 * c * (∑ i, u b i * v b i) := by
    intro b
    have hterm : ∀ i, ((c • u b + v b) i) ^ 2 =
        c ^ 2 * (u b i) ^ 2 + (v b i) ^ 2 + 2 * c * (u b i * v b i) := by
      intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  have he : (fun b => ∑ i, ((c • u b + v b) i) ^ 2)
      = (fun b => c ^ 2 * (∑ i, (u b i) ^ 2) + (∑ i, (v b i) ^ 2) + 2 * c * (∑ i, u b i * v b i)) :=
    funext hpt
  rw [he, pmfMean_add, pmfMean_add]
  simp only [← pmfMean_mul_const, ← pmfMean_const_mul]

/-- Шаг башни для квадрата ошибки: при центрированном iid-шуме
`E‖e_{k+1}‖² = (1−β)²·E‖e_k‖² + E‖z‖²`. -/
theorem pmfMean_errT_sq_succ {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (q : PMF α)
    (z : α → Fin n → ℝ) (β : ℝ) (e₀ : Fin n → ℝ)
    (hz : ∀ i, pmfMean q (fun a => z a i) = 0) (k : ℕ) :
    pmfMean (piter q (k + 1)) (fun x => ∑ i, errT z β e₀ (k + 1) x i ^ 2) =
      (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, errT z β e₀ k s i ^ 2)
        + pmfMean q (fun a => ∑ i, z a i ^ 2) := by
  classical
  have key : ∀ E : (Fin k → α) → Fin n → ℝ,
      (∀ (a : α) (s : Fin k → α), errT z β e₀ (k + 1) (Fin.cons a s) = (1 - β) • E s + z a) →
      pmfMean (piter q (k + 1)) (fun x => ∑ i, errT z β e₀ (k + 1) x i ^ 2) =
        (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, E s i ^ 2)
          + pmfMean q (fun a => ∑ i, z a i ^ 2) := by
    intro E hdef
    rw [pmfMean_piter_succ q k (fun x => ∑ i, errT z β e₀ (k + 1) x i ^ 2)]
    have hsp : ∀ a : α, pmfMean (piter q k) (fun s => ∑ i, errT z β e₀ (k + 1) (Fin.cons a s) i ^ 2)
        = (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, E s i ^ 2) + ∑ i, (z a i) ^ 2
          + 2 * (1 - β) * pmfMean (piter q k) (fun s => ∑ i, E s i * z a i) := by
      intro a
      have hE : pmfMean (piter q k) (fun s => ∑ i, errT z β e₀ (k + 1) (Fin.cons a s) i ^ 2)
          = pmfMean (piter q k) (fun s => ∑ i, (((1 - β) • E s + z a) i) ^ 2) :=
        congrArg _ (funext fun s => by rw [hdef a s])
      rw [hE, pmfMean_sq_split]
      have hinner : pmfMean (piter q k) (fun s => ∑ i, E s i * z a i)
          = ∑ i, z a i * pmfMean (piter q k) (fun s => E s i) := by
        have hw := pmfMean_weighted_sum (piter q k) (fun i => z a i) (fun s i => E s i)
        have hzswap : (fun s : Fin k → α => ∑ i, z a i * E s i)
            = (fun s => ∑ i, E s i * z a i) :=
          funext fun s => Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hzswap] at hw
        exact hw
      rw [hinner, pmfMean_const]
    have hcross : pmfMean q (fun a => 2 * (1 - β)
        * pmfMean (piter q k) (fun s => ∑ i, E s i * z a i)) = 0 := by
      have hM : ∀ a : α, pmfMean (piter q k) (fun s => ∑ i, E s i * z a i)
          = ∑ i, (fun i => pmfMean (piter q k) (fun s => E s i)) i * z a i := by
        intro a
        have hw := pmfMean_weighted_sum (piter q k) (fun i => z a i) (fun s i => E s i)
        have hzswap : (fun s : Fin k → α => ∑ i, z a i * E s i)
            = (fun s => ∑ i, E s i * z a i) :=
          funext fun s => Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hzswap] at hw
        rw [hw]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hgoal : (fun a : α => 2 * (1 - β) * pmfMean (piter q k) (fun s => ∑ i, E s i * z a i))
          = (fun a => ∑ i, (2 * (1 - β) * pmfMean (piter q k) (fun s => E s i)) * z a i) := by
        funext a
        rw [hM a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hgoal, pmfMean_weighted_sum]
      simp only [hz, mul_zero, Finset.sum_const_zero]
    have h1 : pmfMean q (fun a => pmfMean (piter q k)
        (fun s => ∑ i, errT z β e₀ (k + 1) (Fin.cons a s) i ^ 2))
        = pmfMean q (fun a => (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, E s i ^ 2)
            + ∑ i, (z a i) ^ 2
            + 2 * (1 - β) * pmfMean (piter q k) (fun s => ∑ i, E s i * z a i)) :=
      congrArg _ (funext hsp)
    calc pmfMean q (fun a => pmfMean (piter q k)
          (fun s => ∑ i, errT z β e₀ (k + 1) (Fin.cons a s) i ^ 2))
        = pmfMean q (fun a => (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, E s i ^ 2)
            + ∑ i, (z a i) ^ 2
            + 2 * (1 - β) * pmfMean (piter q k) (fun s => ∑ i, E s i * z a i)) := h1
      _ = pmfMean q (fun a => (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, E s i ^ 2)
            + ∑ i, (z a i) ^ 2)
          + pmfMean q (fun a => 2 * (1 - β)
              * pmfMean (piter q k) (fun s => ∑ i, E s i * z a i)) :=
            pmfMean_add q _ _
      _ = (pmfMean q (fun a => (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, E s i ^ 2))
            + pmfMean q (fun a => ∑ i, (z a i) ^ 2))
          + pmfMean q (fun a => 2 * (1 - β)
              * pmfMean (piter q k) (fun s => ∑ i, E s i * z a i)) := by
            rw [pmfMean_add]
      _ = (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, E s i ^ 2)
          + pmfMean q (fun a => ∑ i, (z a i) ^ 2) := by
            rw [hcross, add_zero, pmfMean_const]
  exact key (errT z β e₀ k) (fun a s => by simp [errT])

/-- Сдвиг геометрической суммы: `r·Σ_{j<k} r^j + 1 = Σ_{j<k+1} r^j`. -/
theorem geom_one_shift (r : ℝ) (k : ℕ) :
    r * ∑ j ∈ Finset.range k, r ^ j + 1 = ∑ j ∈ Finset.range (k + 1), r ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [Finset.sum_range_succ] at ih ⊢
      rw [mul_add, pow_succ]
      linarith [ih]

/-- Квадратичная скорость по башне iid-шума: при центрированном шуме
`E‖e_k‖² = (1−β)^{2k}‖e₀‖² + E‖z‖²·Σ_{j<k} (1−β)^{2j}`. -/
theorem pmfMean_errT_sq {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (q : PMF α)
    (z : α → Fin n → ℝ) (β : ℝ) (e₀ : Fin n → ℝ)
    (hz : ∀ i, pmfMean q (fun a => z a i) = 0) (k : ℕ) :
    pmfMean (piter q k) (fun x => ∑ i, errT z β e₀ k x i ^ 2) =
      (1 - β) ^ (2 * k) * (∑ i, (e₀ i) ^ 2)
        + pmfMean q (fun a => ∑ i, z a i ^ 2) * ∑ j ∈ Finset.range k, (1 - β) ^ (2 * j) := by
  induction k with
  | zero =>
      unfold pmfMean
      simp only [piter, PMF.pure_apply, errT]
      have hsub : ∀ a : Fin 0 → α, a = Fin.elim0 := fun a => Subsingleton.elim a _
      simp [hsub]
  | succ k ih =>
      rw [pmfMean_errT_sq_succ q z β e₀ hz k, ih]
      have hs := geom_one_shift ((1 - β) ^ 2) k
      have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 - β) ^ 2) ^ j
          = ∑ j ∈ Finset.range m, (1 - β) ^ (2 * j) := fun m =>
        Finset.sum_congr rfl fun j _ => by rw [pow_mul]
      rw [hsum k, hsum (k + 1)] at hs
      have hpow : (1 - β) ^ 2 * (1 - β) ^ (2 * k) = (1 - β) ^ (2 * (k + 1)) := by
        rw [← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]
      rw [mul_add]
      have h1 : (1 - β) ^ 2 * ((1 - β) ^ (2 * k) * ∑ i, (e₀ i) ^ 2)
          = (1 - β) ^ (2 * (k + 1)) * ∑ i, (e₀ i) ^ 2 := by rw [← mul_assoc, hpow]
      have h2 : (1 - β) ^ 2 * (pmfMean q (fun a => ∑ i, z a i ^ 2)
            * ∑ j ∈ Finset.range k, (1 - β) ^ (2 * j))
          = pmfMean q (fun a => ∑ i, z a i ^ 2)
            * ((1 - β) ^ 2 * ∑ j ∈ Finset.range k, (1 - β) ^ (2 * j)) := by ring
      rw [h1, h2, ← hs, mul_add]
      ring

/-- Ошибка момента с аддитивным детерминированным дрейфом `d` (сдвиг истинного
градиента между шагами): `e_{k+1} = (1−β)•e_k + z a + d`. -/
def errD {α : Type} {n : ℕ} (z : α → Fin n → ℝ) (d : Fin n → ℝ) (β : ℝ) (e₀ : Fin n → ℝ) :
    (k : ℕ) → (Fin k → α) → Fin n → ℝ
  | 0, _ => e₀
  | k + 1, x => (1 - β) • errD z d β e₀ k (x ∘ Fin.succ) + z (x 0) + d

/-- Юнг + Йенсен (чистая алгебра): если `Σ m_i² ≤ M`, `γ > 0`, `0 ≤ β ≤ 1`, то
`2(1−β)·Σ d_i m_i ≤ γ(1−β)·M + (1−β)·‖d‖²/γ`. -/
theorem young_jensen_coord {n : ℕ} (m d : Fin n → ℝ) (M γ β : ℝ)
    (hJ : ∑ i, (m i) ^ 2 ≤ M) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    2 * (1 - β) * ∑ i, d i * m i ≤ γ * (1 - β) * M + (1 - β) * ((∑ i, (d i) ^ 2) / γ) := by
  have hyoung : ∀ i, 2 * d i * m i ≤ γ * (m i) ^ 2 + (d i) ^ 2 / γ := by
    intro i
    have h : 0 ≤ (γ * m i - d i) ^ 2 / γ := by positivity
    have hexp : (γ * m i - d i) ^ 2 / γ = γ * (m i) ^ 2 - 2 * d i * m i + (d i) ^ 2 / γ := by
      field_simp
      ring
    rw [hexp] at h
    linarith
  have hyoungsum : 2 * ∑ i, d i * m i ≤ γ * ∑ i, (m i) ^ 2 + (∑ i, (d i) ^ 2) / γ := by
    have h : (∑ i, 2 * d i * m i) ≤ ∑ i, (γ * (m i) ^ 2 + (d i) ^ 2 / γ) :=
      Finset.sum_le_sum fun i _ => hyoung i
    have hsplit : (∑ i, (γ * (m i) ^ 2 + (d i) ^ 2 / γ))
        = γ * ∑ i, (m i) ^ 2 + (∑ i, (d i) ^ 2) / γ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_div]
    rw [hsplit] at h
    have h2 : (∑ i, 2 * d i * m i) = 2 * ∑ i, d i * m i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h
    exact h
  have hβnn : 0 ≤ 1 - β := by linarith
  have hJ' : (1 - β) * (γ * ∑ i, (m i) ^ 2) ≤ (1 - β) * (γ * M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hγ.le) hβnn
  have hd0 : 0 ≤ ∑ i, (d i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlast : (1 - β) * ((∑ i, (d i) ^ 2) / γ) ≤ (1 - β) * ((∑ i, (d i) ^ 2) / γ) := le_rfl
  calc 2 * (1 - β) * ∑ i, d i * m i = (1 - β) * (2 * ∑ i, d i * m i) := by ring
    _ ≤ (1 - β) * (γ * ∑ i, (m i) ^ 2 + (∑ i, (d i) ^ 2) / γ) :=
      mul_le_mul_of_nonneg_left hyoungsum hβnn
    _ = (1 - β) * (γ * ∑ i, (m i) ^ 2) + (1 - β) * ((∑ i, (d i) ^ 2) / γ) := by ring
    _ ≤ (1 - β) * (γ * M) + (1 - β) * ((∑ i, (d i) ^ 2) / γ) := add_le_add hJ' le_rfl
    _ = γ * (1 - β) * M + (1 - β) * ((∑ i, (d i) ^ 2) / γ) := by ring


/-- Разложение ошибки с дрейфом на одной истории (точное тождество, без центрирования):
`E_s‖(1−β)•E s + z a + d‖² = (1−β)²·E_s‖E‖² + ‖z a‖² + 2(1−β)·Σ_i z a i·m_i
+ ‖d‖² + 2·Σ_i d i·((1−β)·m_i + z a i)`, где `m_i = E_s[E s i]`. -/
theorem pmfMean_sq_expand_drift {α : Type} [Fintype α] {k n : ℕ} (p : PMF (Fin k → α))
    (E : (Fin k → α) → Fin n → ℝ) (z : α → Fin n → ℝ) (a : α) (d : Fin n → ℝ) (β : ℝ) :
    pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a + d) i) ^ 2) =
      (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) + ∑ i, (z a i) ^ 2
        + 2 * (1 - β) * ∑ i, z a i * pmfMean p (fun s => E s i)
        + ∑ i, (d i) ^ 2
        + 2 * ∑ i, d i * ((1 - β) * pmfMean p (fun s => E s i) + z a i) := by
  classical
  have hid : pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a) i) ^ 2)
      = (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) + ∑ i, (z a i) ^ 2
        + 2 * (1 - β) * ∑ i, z a i * pmfMean p (fun s => E s i) := by
    rw [pmfMean_sq_split p (1 - β) E (fun _ => z a)]
    have hcz : pmfMean p (fun s => ∑ i, z a i ^ 2) = ∑ i, (z a i) ^ 2 := pmfMean_const _ _
    have hw := pmfMean_weighted_sum p (fun i => z a i) (fun s i => E s i)
    have hzswap : (fun s : Fin k → α => ∑ i, z a i * E s i) = (fun s => ∑ i, E s i * z a i) :=
      funext fun s => Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hzswap] at hw
    rw [hcz, hw]
  have hsplit : pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a + d) i) ^ 2)
      = pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a) i) ^ 2) + ∑ i, (d i) ^ 2
        + 2 * pmfMean p (fun s => ∑ i, ((1 - β) • E s + z a) i * d i) := by
    simpa only [one_pow, one_mul, one_smul, mul_one, pmfMean_const] using
      pmfMean_sq_split p 1 (fun s : Fin k → α => (1 - β) • E s + z a) (fun _ => d)
  have hinner : pmfMean p (fun s => ∑ i, ((1 - β) • E s + z a) i * d i)
      = ∑ i, d i * ((1 - β) * pmfMean p (fun s => E s i) + z a i) := by
    have hw := pmfMean_weighted_sum p (fun i => d i) (fun s i => ((1 - β) • E s + z a) i)
    have hzswap : (fun s : Fin k → α => ∑ i, d i * ((1 - β) • E s + z a) i)
        = (fun s => ∑ i, ((1 - β) • E s + z a) i * d i) :=
      funext fun s => Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hzswap] at hw
    rw [hw]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pmfMean_add, pmfMean_const,
        ← pmfMean_const_mul]
  rw [hsplit, hid, hinner]

/-- Шаг с дрейфом — усреднение по атому: центрирование по `q` убивает оба
перекрёстных члена с шумом, остаётся `2(1−β)·Σ_i d_i·E[e_k i]`. -/
theorem errD_step_avg {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (q : PMF α)
    (p : PMF (Fin k → α))
    (E : (Fin k → α) → Fin n → ℝ) (z : α → Fin n → ℝ) (d : Fin n → ℝ) (β : ℝ)
    (hz : ∀ i, pmfMean q (fun a => z a i) = 0) :
    pmfMean q (fun a => pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a + d) i) ^ 2)) =
      (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) + pmfMean q (fun a => ∑ i, (z a i) ^ 2)
        + ∑ i, (d i) ^ 2
        + 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) := by
  classical
  -- пять слагаемых как именованные функции от a
  set U : α → ℝ := fun a => (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) with hU
  set V : α → ℝ := fun a => ∑ i, (z a i) ^ 2 with hV
  set W : α → ℝ := fun a => 2 * (1 - β) * ∑ i, z a i * pmfMean p (fun s => E s i) with hW
  set Dd : α → ℝ := fun _ => ∑ i, (d i) ^ 2 with hD
  set X : α → ℝ := fun a => 2 * ∑ i, d i * ((1 - β) * pmfMean p (fun s => E s i) + z a i) with hX
  have hex : ∀ a : α, pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a + d) i) ^ 2)
      = ((U a + V a) + W a) + Dd a + X a := fun a => pmfMean_sq_expand_drift p E z a d β
  -- линейность, один явный шаг за раз
  have hlin1 : pmfMean q (fun a => ((U a + V a) + W a) + Dd a + X a)
      = pmfMean q (fun a => (U a + V a) + W a + Dd a) + pmfMean q X :=
    pmfMean_add q (fun a => (U a + V a) + W a + Dd a) X
  have hlin2 : pmfMean q (fun a => (U a + V a) + W a + Dd a)
      = pmfMean q (fun a => (U a + V a) + W a) + pmfMean q Dd :=
    pmfMean_add q (fun a => (U a + V a) + W a) Dd
  have hlin3 : pmfMean q (fun a => (U a + V a) + W a)
      = pmfMean q (fun a => U a + V a) + pmfMean q W :=
    pmfMean_add q (fun a => U a + V a) W
  have hlin4 : pmfMean q (fun a => U a + V a) = pmfMean q U + pmfMean q V :=
    pmfMean_add q U V
  rw [show (fun a => pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a + d) i) ^ 2))
      = (fun a => ((U a + V a) + W a) + Dd a + X a) from funext hex]
  rw [hlin1, hlin2, hlin3, hlin4]
  have hU' : pmfMean q U = (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) := pmfMean_const _ _
  have hD' : pmfMean q Dd = ∑ i, (d i) ^ 2 := pmfMean_const _ _
  have hW' : pmfMean q W = 0 := by
    have hw : pmfMean q (fun a => ∑ i, (2 * (1 - β) * pmfMean p (fun s => E s i)) * z a i) = 0 := by
      rw [pmfMean_weighted_sum]
      simp only [hz, mul_zero, Finset.sum_const_zero]
    have heq : W = (fun a => ∑ i, (2 * (1 - β) * pmfMean p (fun s => E s i)) * z a i) := by
      funext a
      show 2 * (1 - β) * ∑ i, z a i * pmfMean p (fun s => E s i) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact hw
  have hX' : pmfMean q X = 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) := by
    have hsplit : X = (fun a => 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i)
        + 2 * ∑ i, d i * z a i) := by
      funext a
      symm
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, hX]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, pmfMean_add q _ _, pmfMean_const_mul q (2 * (1 - β)) _, pmfMean_const]
    have hcross : pmfMean q (fun a => 2 * ∑ i, d i * z a i) = 0 := by
      have hw : pmfMean q (fun a => ∑ i, (2 * d i) * z a i) = 0 := by
        rw [pmfMean_weighted_sum]
        simp only [hz, mul_zero, Finset.sum_const_zero]
      have heq : (fun a => 2 * ∑ i, d i * z a i) = (fun a => ∑ i, (2 * d i) * z a i) := by
        funext a
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]
      exact hw
    rw [hcross, add_zero]
  rw [hU', hD', hW', hX']
  ring

/-- Шаг с дрейфом (неравенство Юнга с параметром `γ > 0`):
`E‖e_{k+1}‖² ≤ (1+γ)(1−β)²·E‖e_k‖² + E‖z‖² + (1+1/γ)‖d‖²` (при `0 ≤ β ≤ 1`). -/
theorem errD_step_bound {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (q : PMF α)
    (p : PMF (Fin k → α))
    (E : (Fin k → α) → Fin n → ℝ) (z : α → Fin n → ℝ) (d : Fin n → ℝ) (β γ : ℝ)
    (hz : ∀ i, pmfMean q (fun a => z a i) = 0) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    pmfMean q (fun a => pmfMean p (fun s => ∑ i, (((1 - β) • E s + z a + d) i) ^ 2)) ≤
      (1 + γ) * (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)
        + pmfMean q (fun a => ∑ i, (z a i) ^ 2) + (1 + 1 / γ) * ∑ i, (d i) ^ 2 := by
  classical
  have hJ : ∑ i, (pmfMean p (fun s => E s i)) ^ 2 ≤ pmfMean p (fun s => ∑ i, (E s i) ^ 2) := by
    have hw := pmfMean_weighted_sum p (fun _ : Fin n => (1 : ℝ)) (fun s i => (E s i) ^ 2)
    simp only [one_mul] at hw
    have hle : (∑ i, (pmfMean p (fun s => E s i)) ^ 2)
        ≤ ∑ i, pmfMean p (fun s => (E s i) ^ 2) := Finset.sum_le_sum fun i _ => pmfMean_sq_le _ _
    rw [← hw] at hle
    exact hle
  have hJ' : ∑ i, ((1 - β) * pmfMean p (fun s => E s i)) ^ 2
      ≤ (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) := by
    have hscale : ∀ i, ((1 - β) * pmfMean p (fun s => E s i)) ^ 2
        = (1 - β) ^ 2 * (pmfMean p (fun s => E s i)) ^ 2 := fun i => by ring
    simp only [hscale]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hJ (sq_nonneg (1 - β))
  have hyj := young_jensen_coord (fun i => (1 - β) * pmfMean p (fun s => E s i)) d
    ((1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)) γ 0 hJ' hγ (by norm_num) (by norm_num)
  have hyj' : 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i)
      ≤ γ * ((1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)) + (∑ i, (d i) ^ 2) / γ := by
    have heq : 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i)
        = 2 * ∑ i, d i * ((1 - β) * pmfMean p (fun s => E s i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    convert hyj using 1 <;> ring
  rw [errD_step_avg q p E z d β hz]
  set M : ℝ := pmfMean p (fun s => ∑ i, (E s i) ^ 2) with hM
  set Ez : ℝ := pmfMean q (fun a => ∑ i, (z a i) ^ 2) with hEz
  set D : ℝ := ∑ i, (d i) ^ 2 with hD
  set T : ℝ := 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) with hT
  have hM0 : 0 ≤ M := pmfMean_nonneg p (fun s _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hγ0 : 0 ≤ γ := hγ.le
  have h1 : γ * ((1 - β) ^ 2 * M) = γ * (1 - β) ^ 2 * M := by ring
  have h2 : (1 + γ) * (1 - β) ^ 2 * M = (1 - β) ^ 2 * M + γ * (1 - β) ^ 2 * M := by ring
  have h3 : (1 + 1 / γ) * D = D + D / γ := by ring
  rw [h1] at hyj'
  rw [h2, h3]
  linarith [hyj']

/-- Квадратичная скорость с дрейфом: при центрированном iid-шуме и постоянном сдвиге `d`
`E‖e_k‖² ≤ ρ^k·‖e₀‖² + C·Σ_{j<k} ρ^j`, где `ρ = (1+γ)(1−β)²`, `C = E‖z‖² + (1+1/γ)‖d‖²`. -/
theorem pmfMean_errD_sq_bound {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (q : PMF α)
    (z : α → Fin n → ℝ) (d : Fin n → ℝ) (β γ : ℝ) (e₀ : Fin n → ℝ)
    (hz : ∀ i, pmfMean q (fun a => z a i) = 0) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (k : ℕ) :
    pmfMean (piter q k) (fun x => ∑ i, errD z d β e₀ k x i ^ 2) ≤
      ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (e₀ i) ^ 2)
        + (pmfMean q (fun a => ∑ i, z a i ^ 2) + (1 + 1 / γ) * ∑ i, (d i) ^ 2)
          * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ j := by
  classical
  set ρ : ℝ := (1 + γ) * (1 - β) ^ 2 with hρ
  set C : ℝ := pmfMean q (fun a => ∑ i, z a i ^ 2) + (1 + 1 / γ) * ∑ i, (d i) ^ 2 with hC
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) (sq_nonneg _)
  induction k with
  | zero =>
      unfold pmfMean
      simp only [piter, PMF.pure_apply, errD]
      have hsub : ∀ a : Fin 0 → α, a = Fin.elim0 := fun a => Subsingleton.elim a _
      simp [hsub]
  | succ k ih =>
      rw [pmfMean_piter_succ q k (fun x => ∑ i, errD z d β e₀ (k + 1) x i ^ 2)]
      have hE : (fun a : α => pmfMean (piter q k)
          (fun s => ∑ i, errD z d β e₀ (k + 1) (Fin.cons a s) i ^ 2))
          = (fun a => pmfMean (piter q k)
            (fun s => ∑ i, (((1 - β) • errD z d β e₀ k s + z a + d) i) ^ 2)) := by
        funext a
        exact congrArg _ (funext fun s => by rw [show errD z d β e₀ (k + 1) (Fin.cons a s)
          = (1 - β) • errD z d β e₀ k s + z a + d from by simp [errD]])
      rw [hE]
      have hs := geom_one_shift ρ k
      have hmono : ρ * pmfMean (piter q k) (fun s => ∑ i, errD z d β e₀ k s i ^ 2)
          ≤ ρ * (ρ ^ k * (∑ i, (e₀ i) ^ 2) + C * ∑ j ∈ Finset.range k, ρ ^ j) :=
        mul_le_mul_of_nonneg_left ih hρ0
      apply le_trans (errD_step_bound q (piter q k) (errD z d β e₀ k) z d β γ hz hγ hβ0 hβ1)
      have hR : (1 + γ) * (1 - β) ^ 2 * pmfMean (piter q k) (fun s => ∑ i, errD z d β e₀ k s i ^ 2)
          + pmfMean q (fun a => ∑ i, z a i ^ 2) + (1 + 1 / γ) * ∑ i, (d i) ^ 2
          = ρ * pmfMean (piter q k) (fun s => ∑ i, errD z d β e₀ k s i ^ 2) + C := by
        rw [hρ, hC]; ring
      rw [hR, ← hs]
      have hpow : ρ * ρ ^ k * (∑ i, (e₀ i) ^ 2) = ρ ^ (k + 1) * (∑ i, (e₀ i) ^ 2) := by
        rw [show ρ * ρ ^ k = ρ ^ k * ρ from mul_comm _ _, ← pow_succ]
      have hd : C * (ρ * ∑ j ∈ Finset.range k, ρ ^ j + 1)
          = ρ * (C * ∑ j ∈ Finset.range k, ρ ^ j) + C := by ring
      rw [hd]
      have hsplit : ρ * (ρ ^ k * (∑ i, (e₀ i) ^ 2) + C * ∑ j ∈ Finset.range k, ρ ^ j)
          = ρ * ρ ^ k * (∑ i, (e₀ i) ^ 2) + ρ * (C * ∑ j ∈ Finset.range k, ρ ^ j) := by ring
      rw [hsplit, hpow] at hmono
      linarith [hmono]

/-- **Условный дрейф (шум зависит от истории).** Шум `z a s` на шаге зависит от
истории `s`; центрирование условное: `E_a[z a s i] = 0` для каждой истории `s`.
Тогда усреднение по атому даёт то же разложение, что и в iid-случае:
`E_s‖e_{k+1}‖² = (1−β)²E_s‖E‖² + E_s‖z‖² + ‖d‖² + 2(1−β)Σ d_i E_s[E i]`,
где средняя мощность шума берётся по `s`. -/
theorem errD_step_avg_cond {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (q : PMF α)
    {S : Type} [Fintype S] (p : PMF S)
    (E : S → Fin n → ℝ) (z : α → S → Fin n → ℝ) (d : Fin n → ℝ) (β : ℝ)
    (hz : ∀ (s : S) (i : Fin n), pmfMean q (fun a => z a s i) = 0) :
    pmfMean p (fun s => pmfMean q (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)) =
      (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)
        + pmfMean p (fun s => pmfMean q (fun a => ∑ i, (z a s i) ^ 2))
        + ∑ i, (d i) ^ 2
        + 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) := by
  classical
  -- pointwise in s
  have hex : ∀ (s : S), pmfMean q (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)
      = ((1 - β) ^ 2 * (∑ i, (E s i) ^ 2) + pmfMean q (fun a => ∑ i, (z a s i) ^ 2))
        + ∑ i, (d i) ^ 2 + 2 * (1 - β) * ∑ i, d i * (E s i) := by
    intro s
    have h1 : pmfMean q (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)
        = pmfMean q (fun a => ∑ i, (((1 - β) • E s + z a s) i) ^ 2) + ∑ i, (d i) ^ 2
          + 2 * pmfMean q (fun a => ∑ i, ((1 - β) • E s + z a s) i * d i) := by
      simpa only [one_pow, one_mul, one_smul, mul_one, pmfMean_const] using
        pmfMean_sq_split q 1 (fun a => (1 - β) • E s + z a s) (fun _ => d)
    have h2 : pmfMean q (fun a => ∑ i, (((1 - β) • E s + z a s) i) ^ 2)
        = (1 - β) ^ 2 * (∑ i, (E s i) ^ 2) + pmfMean q (fun a => ∑ i, (z a s i) ^ 2)
          + 2 * (1 - β) * pmfMean q (fun a => ∑ i, (E s i) * z a s i) := by
      have h := pmfMean_sq_split q (1 - β) (fun _ => E s) (fun a => z a s)
      simp only [pmfMean_const] at h
      exact h
    have hz1 : pmfMean q (fun a => ∑ i, (E s i) * z a s i) = 0 := by
      rw [pmfMean_weighted_sum]
      simp only [hz s, mul_zero, Finset.sum_const_zero]
    have hz2 : pmfMean q (fun a => ∑ i, ((1 - β) • E s + z a s) i * d i)
        = 2 * 0 + ∑ i, (1 - β) * (E s i) * d i := by
      have hw := pmfMean_weighted_sum q (fun i => d i) (fun a i => ((1 - β) • E s + z a s) i)
      have hzswap : (fun a : α => ∑ i, d i * ((1 - β) • E s + z a s) i)
          = (fun a => ∑ i, ((1 - β) • E s + z a s) i * d i) :=
        funext fun a => Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hzswap] at hw
      have hlin : ∀ i, pmfMean q (fun a => ((1 - β) • E s + z a s) i)
          = (1 - β) * E s i := by
        intro i
        have hz' : pmfMean q (fun a => z a s i) = 0 := hz s i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pmfMean_add, hz', add_zero]
        rw [show (fun a : α => (1 - β) * E s i) = (fun _ => (1 - β) * E s i) from rfl, pmfMean_const]
      rw [hw]
      simp only [hlin]
      simp only [two_mul, zero_add]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, hz1, mul_zero, add_zero, hz2]
    have hT : (∑ i, (1 - β) * E s i * d i) = (1 - β) * ∑ i, d i * E s i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [two_mul, zero_add, hT]
    ring
  -- собрать по s с именованными слагаемыми
  set U : S → ℝ := fun s => (1 - β) ^ 2 * (∑ i, (E s i) ^ 2) with hU
  set V : S → ℝ := fun s => pmfMean q (fun a => ∑ i, (z a s i) ^ 2) with hV
  set W : S → ℝ := fun _ => ∑ i, (d i) ^ 2 with hW
  set X : S → ℝ := fun s => 2 * (1 - β) * ∑ i, d i * (E s i) with hX
  have he : (fun s => pmfMean q (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2))
      = (fun s => ((U s + V s) + W s) + X s) := funext hex
  rw [he, pmfMean_add p (fun s => (U s + V s) + W s) X,
    pmfMean_add p (fun s => U s + V s) W, pmfMean_add p U V]
  have hU' : pmfMean p U = (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) :=
    pmfMean_const_mul p ((1 - β) ^ 2) (fun s => ∑ i, (E s i) ^ 2)
  have hW' : pmfMean p W = ∑ i, (d i) ^ 2 := pmfMean_const p (∑ i, (d i) ^ 2)
  have hX' : pmfMean p X = 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) := by
    have hx : X = (fun s => ∑ i, (2 * (1 - β) * d i) * (E s i)) := by
      funext s
      show 2 * (1 - β) * ∑ i, d i * (E s i) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hx, pmfMean_weighted_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hU', hW', hX']

/-- **Граница шага с условным шумом (Юнг, параметр `γ > 0`).** При условном
центрировании и `0 ≤ β ≤ 1`:
`E‖e_{k+1}‖² ≤ (1+γ)(1−β)²·E‖E‖² + E_s‖z‖² + (1+1/γ)‖d‖²`,
где `E_s‖z‖²` — средняя по историям мощность шума. -/
theorem errD_step_bound_cond {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (q : PMF α)
    {S : Type} [Fintype S] (p : PMF S)
    (E : S → Fin n → ℝ) (z : α → S → Fin n → ℝ) (d : Fin n → ℝ) (β γ : ℝ)
    (hz : ∀ (s : S) (i : Fin n), pmfMean q (fun a => z a s i) = 0)
    (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    pmfMean p (fun s => pmfMean q (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)) ≤
      (1 + γ) * (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)
        + pmfMean p (fun s => pmfMean q (fun a => ∑ i, (z a s i) ^ 2))
        + (1 + 1 / γ) * ∑ i, (d i) ^ 2 := by
  classical
  have hJ : ∑ i, (pmfMean p (fun s => E s i)) ^ 2 ≤ pmfMean p (fun s => ∑ i, (E s i) ^ 2) := by
    have hw := pmfMean_weighted_sum p (fun _ : Fin n => (1 : ℝ)) (fun s i => (E s i) ^ 2)
    simp only [one_mul] at hw
    have hle : (∑ i, (pmfMean p (fun s => E s i)) ^ 2)
        ≤ ∑ i, pmfMean p (fun s => (E s i) ^ 2) := Finset.sum_le_sum fun i _ => pmfMean_sq_le _ _
    rw [← hw] at hle
    exact hle
  have hJ' : ∑ i, ((1 - β) * pmfMean p (fun s => E s i)) ^ 2
      ≤ (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) := by
    have hscale : ∀ i, ((1 - β) * pmfMean p (fun s => E s i)) ^ 2
        = (1 - β) ^ 2 * (pmfMean p (fun s => E s i)) ^ 2 := fun i => by ring
    simp only [hscale]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hJ (sq_nonneg (1 - β))
  have hyj := young_jensen_coord (fun i => (1 - β) * pmfMean p (fun s => E s i)) d
    ((1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)) γ 0 hJ' hγ (by norm_num) (by norm_num)
  have hyj' : 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i)
      ≤ γ * ((1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)) + (∑ i, (d i) ^ 2) / γ := by
    have heq : 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i)
        = 2 * ∑ i, d i * ((1 - β) * pmfMean p (fun s => E s i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    convert hyj using 1 <;> ring
  rw [errD_step_avg_cond q p E z d β hz]
  set M : ℝ := pmfMean p (fun s => ∑ i, (E s i) ^ 2) with hM
  set Ez : ℝ := pmfMean p (fun s => pmfMean q (fun a => ∑ i, (z a s i) ^ 2)) with hEz
  set D : ℝ := ∑ i, (d i) ^ 2 with hD
  set T : ℝ := 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) with hT
  have hγ0 : 0 ≤ γ := hγ.le
  have h1 : γ * ((1 - β) ^ 2 * M) = γ * (1 - β) ^ 2 * M := by ring
  have h2 : (1 + γ) * (1 - β) ^ 2 * M = (1 - β) ^ 2 * M + γ * (1 - β) ^ 2 * M := by ring
  have h3 : (1 + 1 / γ) * D = D + D / γ := by ring
  rw [h1] at hyj'
  rw [h2, h3]
  linarith [hyj']

/-- **Шаг башни (общая форма).** Усреднение по `Tn.bind (κ · map f)` равно
усреднению по истории условного среднего. Типы произвольные — `Fin.cons`-версия
получается подстановкой (на зависимом типе `Fin n → α` сам statement вызывает
whnf-таймаут, поэтому общая форма вынесена отдельно). -/
theorem tower_step_gen {S α S' : Type} [Fintype S] [Fintype α] [Fintype S']
    (Tn : PMF S) (κ : S → PMF α) (f : α → S → S') (F : S' → ℝ) :
    pmfMean (Tn.bind (fun s => PMF.map (fun a => f a s) (κ s))) F
      = pmfMean Tn (fun s => pmfMean (κ s) (fun a => F (f a s))) := by
  rw [pmfMean_bind]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm : pmfMean (PMF.map (fun a => f a s) (κ s)) F = pmfMean (κ s) (fun a => F (f a s)) :=
    pmfMean_map (κ s) (fun a => f a s) F
  dsimp only
  rw [hm]

/-- **Шаг ядровой башни** (условная маргинализация): `Tnext = Tn.bind (κ · cons)`
равносильно усреднению по истории `s` условного среднего по следующему атому. -/
theorem tower_step {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (Tn : PMF (Fin n → α)) (Tnext : PMF (Fin (n + 1) → α)) (κ : (Fin n → α) → PMF α)
    (hT : Tnext = Tn.bind (fun s => PMF.map (fun a => Fin.cons a s) (κ s)))
    (F : (Fin (n + 1) → α) → ℝ) :
    pmfMean Tnext F = pmfMean Tn (fun s => pmfMean (κ s) (fun a => F (Fin.cons a s))) := by
  rw [hT]
  exact @tower_step_gen (Fin n → α) α (Fin (n + 1) → α) _ _ _ Tn κ (fun a s => Fin.cons a s) F

/-- **Геометрическая рекурсия.** Если `V (k+1) ≤ ρ·V k + C` при `ρ ≥ 0`, `C ≥ 0`,
то `V k ≤ ρ^k·V 0 + C·Σ_{j<k} ρ^j`. Чистая индукция; вероятностные башни
(iid и ядровая) — её частные случаи. -/
theorem geom_rec_bound (ρ C : ℝ) (V : ℕ → ℝ) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hstep : ∀ k, V (k + 1) ≤ ρ * V k + C) (k : ℕ) :
    V k ≤ ρ ^ k * V 0 + C * ∑ j ∈ Finset.range k, ρ ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs := geom_one_shift ρ k
      calc V (k + 1) ≤ ρ * V k + C := hstep k
        _ ≤ ρ * (ρ ^ k * V 0 + C * ∑ j ∈ Finset.range k, ρ ^ j) + C :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ) le_rfl
        _ = ρ ^ (k + 1) * V 0 + C * ∑ j ∈ Finset.range (k + 1), ρ ^ j := by
          have hR : C * ∑ j ∈ Finset.range (k + 1), ρ ^ j
              = ρ * (C * ∑ j ∈ Finset.range k, ρ ^ j) + C := by rw [← hs]; ring
          have hsplit : ρ * (ρ ^ k * V 0 + C * ∑ j ∈ Finset.range k, ρ ^ j)
              = ρ * ρ ^ k * V 0 + ρ * (C * ∑ j ∈ Finset.range k, ρ ^ j) := by ring
          have hpow : ρ * ρ ^ k * V 0 = ρ ^ (k + 1) * V 0 := by
            rw [show ρ * ρ ^ k = ρ ^ k * ρ from mul_comm _ _, ← pow_succ]
          rw [hR, hsplit, hpow]
          ring

/-- Ядровые версии: шум центрирован относительно ядра `q s`, зависящего от истории `s`. -/
theorem errD_step_avg_kernel {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    {S : Type} [Fintype S] (p : PMF S) (q : S → PMF α)
    (E : S → Fin n → ℝ) (z : α → S → Fin n → ℝ) (d : Fin n → ℝ) (β : ℝ)
    (hz : ∀ (s : S) (i : Fin n), pmfMean (q s) (fun a => z a s i) = 0) :
    pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)) =
      (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)
        + pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (z a s i) ^ 2))
        + ∑ i, (d i) ^ 2
        + 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) := by
  classical
  -- pointwise in s
  have hex : ∀ (s : S), pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)
      = ((1 - β) ^ 2 * (∑ i, (E s i) ^ 2) + pmfMean (q s) (fun a => ∑ i, (z a s i) ^ 2))
        + ∑ i, (d i) ^ 2 + 2 * (1 - β) * ∑ i, d i * (E s i) := by
    intro s
    have h1 : pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)
        = pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + z a s) i) ^ 2) + ∑ i, (d i) ^ 2
          + 2 * pmfMean (q s) (fun a => ∑ i, ((1 - β) • E s + z a s) i * d i) := by
      simpa only [one_pow, one_mul, one_smul, mul_one, pmfMean_const] using
        pmfMean_sq_split (q s) 1 (fun a => (1 - β) • E s + z a s) (fun _ => d)
    have h2 : pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + z a s) i) ^ 2)
        = (1 - β) ^ 2 * (∑ i, (E s i) ^ 2) + pmfMean (q s) (fun a => ∑ i, (z a s i) ^ 2)
          + 2 * (1 - β) * pmfMean (q s) (fun a => ∑ i, (E s i) * z a s i) := by
      have h := pmfMean_sq_split (q s) (1 - β) (fun _ => E s) (fun a => z a s)
      simp only [pmfMean_const] at h
      exact h
    have hz1 : pmfMean (q s) (fun a => ∑ i, (E s i) * z a s i) = 0 := by
      rw [pmfMean_weighted_sum]
      simp only [hz s, mul_zero, Finset.sum_const_zero]
    have hz2 : pmfMean (q s) (fun a => ∑ i, ((1 - β) • E s + z a s) i * d i)
        = 2 * 0 + ∑ i, (1 - β) * (E s i) * d i := by
      have hw := pmfMean_weighted_sum (q s) (fun i => d i) (fun a i => ((1 - β) • E s + z a s) i)
      have hzswap : (fun a : α => ∑ i, d i * ((1 - β) • E s + z a s) i)
          = (fun a => ∑ i, ((1 - β) • E s + z a s) i * d i) :=
        funext fun a => Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hzswap] at hw
      have hlin : ∀ i, pmfMean (q s) (fun a => ((1 - β) • E s + z a s) i)
          = (1 - β) * E s i := by
        intro i
        have hz' : pmfMean (q s) (fun a => z a s i) = 0 := hz s i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pmfMean_add, hz', add_zero]
        rw [show (fun a : α => (1 - β) * E s i) = (fun _ => (1 - β) * E s i) from rfl, pmfMean_const]
      rw [hw]
      simp only [hlin]
      simp only [two_mul, zero_add]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, hz1, mul_zero, add_zero, hz2]
    have hT : (∑ i, (1 - β) * E s i * d i) = (1 - β) * ∑ i, d i * E s i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [two_mul, zero_add, hT]
    ring
  -- собрать по s с именованными слагаемыми
  set U : S → ℝ := fun s => (1 - β) ^ 2 * (∑ i, (E s i) ^ 2) with hU
  set V : S → ℝ := fun s => pmfMean (q s) (fun a => ∑ i, (z a s i) ^ 2) with hV
  set W : S → ℝ := fun _ => ∑ i, (d i) ^ 2 with hW
  set X : S → ℝ := fun s => 2 * (1 - β) * ∑ i, d i * (E s i) with hX
  have he : (fun s => pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2))
      = (fun s => ((U s + V s) + W s) + X s) := funext hex
  rw [he, pmfMean_add p (fun s => (U s + V s) + W s) X,
    pmfMean_add p (fun s => U s + V s) W, pmfMean_add p U V]
  have hU' : pmfMean p U = (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) :=
    pmfMean_const_mul p ((1 - β) ^ 2) (fun s => ∑ i, (E s i) ^ 2)
  have hW' : pmfMean p W = ∑ i, (d i) ^ 2 := pmfMean_const p (∑ i, (d i) ^ 2)
  have hX' : pmfMean p X = 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) := by
    have hx : X = (fun s => ∑ i, (2 * (1 - β) * d i) * (E s i)) := by
      funext s
      show 2 * (1 - β) * ∑ i, d i * (E s i) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hx, pmfMean_weighted_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hU', hW', hX']


theorem errD_step_bound_kernel {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    {S : Type} [Fintype S] (p : PMF S) (q : S → PMF α)
    (E : S → Fin n → ℝ) (z : α → S → Fin n → ℝ) (d : Fin n → ℝ) (β γ : ℝ)
    (hz : ∀ (s : S) (i : Fin n), pmfMean (q s) (fun a => z a s i) = 0)
    (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + z a s + d) i) ^ 2)) ≤
      (1 + γ) * (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)
        + pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (z a s i) ^ 2))
        + (1 + 1 / γ) * ∑ i, (d i) ^ 2 := by
  classical
  have hJ : ∑ i, (pmfMean p (fun s => E s i)) ^ 2 ≤ pmfMean p (fun s => ∑ i, (E s i) ^ 2) := by
    have hw := pmfMean_weighted_sum p (fun _ : Fin n => (1 : ℝ)) (fun s i => (E s i) ^ 2)
    simp only [one_mul] at hw
    have hle : (∑ i, (pmfMean p (fun s => E s i)) ^ 2)
        ≤ ∑ i, pmfMean p (fun s => (E s i) ^ 2) := Finset.sum_le_sum fun i _ => pmfMean_sq_le _ _
    rw [← hw] at hle
    exact hle
  have hJ' : ∑ i, ((1 - β) * pmfMean p (fun s => E s i)) ^ 2
      ≤ (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2) := by
    have hscale : ∀ i, ((1 - β) * pmfMean p (fun s => E s i)) ^ 2
        = (1 - β) ^ 2 * (pmfMean p (fun s => E s i)) ^ 2 := fun i => by ring
    simp only [hscale]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hJ (sq_nonneg (1 - β))
  have hyj := young_jensen_coord (fun i => (1 - β) * pmfMean p (fun s => E s i)) d
    ((1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)) γ 0 hJ' hγ (by norm_num) (by norm_num)
  have hyj' : 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i)
      ≤ γ * ((1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)) + (∑ i, (d i) ^ 2) / γ := by
    have heq : 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i)
        = 2 * ∑ i, d i * ((1 - β) * pmfMean p (fun s => E s i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    convert hyj using 1 <;> ring
  rw [errD_step_avg_kernel p q E z d β hz]
  set M : ℝ := pmfMean p (fun s => ∑ i, (E s i) ^ 2) with hM
  set Ez : ℝ := pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (z a s i) ^ 2)) with hEz
  set D : ℝ := ∑ i, (d i) ^ 2 with hD
  set T : ℝ := 2 * (1 - β) * ∑ i, d i * pmfMean p (fun s => E s i) with hT
  have hγ0 : 0 ≤ γ := hγ.le
  have h1 : γ * ((1 - β) ^ 2 * M) = γ * (1 - β) ^ 2 * M := by ring
  have h2 : (1 + γ) * (1 - β) ^ 2 * M = (1 - β) ^ 2 * M + γ * (1 - β) ^ 2 * M := by ring
  have h3 : (1 + 1 / γ) * D = D + D / γ := by ring
  rw [h1] at hyj'
  rw [h2, h3]
  linarith [hyj']

/-- Ошибка момента в ядровой башне: шум на шаге `k+1` — `z (x 0) k (x ∘ succ)`,
зависит от истории `x ∘ succ`. -/
def errK {α : Type} {n : ℕ} (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : Fin n → ℝ)
    (β : ℝ) (e₀ : Fin n → ℝ) : (k : ℕ) → (Fin k → α) → Fin n → ℝ
  | 0, _ => e₀
  | k + 1, x => (1 - β) • errK z d β e₀ k (x ∘ Fin.succ) + z (x 0) k (x ∘ Fin.succ) + d

/-- **Многошаговая условная башня.** При условном центрировании `E_a[z a k s i] = 0`
и равномерной границе мощности `E_a‖z a k s‖² ≤ σ²`:
`E‖e_k‖² ≤ ρ^k‖e₀‖² + (σ² + (1+1/γ)‖d‖²)·Σρ^j`, `ρ = (1+γ)(1−β)²`. -/
theorem kernel_tower_bound {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : Fin n → ℝ) (β γ σ : ℝ) (e₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hz : ∀ (k : ℕ) (s : Fin k → α) (i : Fin n), pmfMean (κ k s) (fun a => z a k s i) = 0)
    (hσ : ∀ (k : ℕ) (s : Fin k → α), pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2) ≤ σ ^ 2)
    (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ) :
    pmfMean (T k) (fun x => ∑ i, (errK z d β e₀ k x i) ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (e₀ i) ^ 2)
        + (σ ^ 2 + (1 + 1 / γ) * ∑ i, (d i) ^ 2) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ j := by
  classical
  set ρ : ℝ := (1 + γ) * (1 - β) ^ 2 with hρ
  set C : ℝ := σ ^ 2 + (1 + 1 / γ) * ∑ i, (d i) ^ 2 with hC
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) (sq_nonneg _)
  have hC0 : 0 ≤ C := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- the step: V (k+1) ≤ ρ V k + C
  have hstep : ∀ k, pmfMean (T (k + 1)) (fun x => ∑ i, (errK z d β e₀ (k + 1) x i) ^ 2)
      ≤ ρ * pmfMean (T k) (fun s => ∑ i, (errK z d β e₀ k s i) ^ 2) + C := by
    intro k
    -- переписать ошибку на шаге k+1 через её определение
    have hdef : ∀ (a : α) (s : Fin k → α), errK z d β e₀ (k + 1) (Fin.cons a s)
        = (1 - β) • errK z d β e₀ k s + z a k s + d := by
      intro a s
      simp only [errK, Fin.cons_zero, Fin.cons_comp_succ]
    -- tower step
    rw [hT k]
    rw [show pmfMean ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
          (fun x => ∑ i, (errK z d β e₀ (k + 1) x i) ^ 2)
        = pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => ∑ i, (errK z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2)) from
      tower_step k (T k) ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s))) (κ k) rfl _]
    have hexp : (fun s : Fin k → α => pmfMean (κ k s) (fun a => ∑ i, (errK z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2))
        = (fun s => pmfMean (κ k s) (fun a => ∑ i, (((1 - β) • errK z d β e₀ k s + z a k s + d) i) ^ 2)) := by
      funext s
      exact congrArg _ (funext fun a => by rw [hdef a s])
    rw [hexp]
    have hb := errD_step_bound_kernel (T k) (κ k) (errK z d β e₀ k) (fun a s => z a k s) d β γ (fun s i => hz k s i) hγ hβ0 hβ1
    rw [add_assoc] at hb
    -- ограничить мощность шума через σ²
    have hnoise : pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2)) ≤ σ ^ 2 := by
      have hle : ∀ s ∈ (T k).support,
          (fun s => pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2)) s ≤ (fun _ => σ ^ 2) s :=
        fun s _ => hσ k s
      have hm := pmfMean_mono (T k) hle
      rw [pmfMean_const] at hm
      exact hm
    linarith
  have hV0 : pmfMean (T 0) (fun x => ∑ i, (errK z d β e₀ 0 x i) ^ 2) = ∑ i, (e₀ i) ^ 2 := by
    have he : (fun x : Fin 0 → α => ∑ i, (errK z d β e₀ 0 x i) ^ 2) = (fun _ => ∑ i, (e₀ i) ^ 2) := by
      funext x
      simp [errK]
    rw [he, pmfMean_const]
  have hmain := geom_rec_bound ρ C (fun k => pmfMean (T k) (fun x => ∑ i, (errK z d β e₀ k x i) ^ 2)) hρ0 hC0 hstep k
  rw [hV0] at hmain
  exact hmain

/-- sup-норма координат в квадрате не превосходит суммы квадратов. -/
theorem sup_sq_le_sum_sq {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, (x i) ^ 2 := by
  have hnn : 0 ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : (‖x‖) ^ 2 ≤ (Real.sqrt (∑ i, (x i) ^ 2)) ^ 2 := by
    rw [sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have h1 : (x i) ^ 2 ≤ ∑ j, (x j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.le_sqrt (norm_nonneg _) hnn]
    simpa using h1
  nlinarith [Real.sq_sqrt hnn]

/-- **Многошаговая условная башня, sup-норма.** Та же граница, что и `kernel_tower_bound`,
но для квадрата sup-нормы ошибки (координатный максимум). -/
theorem kernel_tower_bound_sup {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : Fin n → ℝ) (β γ σ : ℝ) (e₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hz : ∀ (k : ℕ) (s : Fin k → α) (i : Fin n), pmfMean (κ k s) (fun a => z a k s i) = 0)
    (hσ : ∀ (k : ℕ) (s : Fin k → α), pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2) ≤ σ ^ 2)
    (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ) :
    pmfMean (T k) (fun x => ‖errK z d β e₀ k x‖ ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (e₀ i) ^ 2)
        + (σ ^ 2 + (1 + 1 / γ) * ∑ i, (d i) ^ 2) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ j := by
  have hm := pmfMean_mono (T k) (f := fun x => ‖errK z d β e₀ k x‖ ^ 2)
    (g := fun x => ∑ i, (errK z d β e₀ k x i) ^ 2)
    (fun x _ => sup_sq_le_sum_sq _)
  exact le_trans hm (kernel_tower_bound T κ z d β γ σ e₀ hT hz hσ hγ hβ0 hβ1 k)

end Hagi.Math
