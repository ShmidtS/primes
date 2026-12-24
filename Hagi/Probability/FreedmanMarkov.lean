/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/

import Hagi.Probability.Azuma
import Mathlib
import Hagi.Probability.Freedman

/-!
# PmfMean — конечные ожидания PMF

Перенесено дословно (доказательства не изменены) из openai/math,
OAI.Combinatorics.TriangleRemoval.Probability.FiniteMean в словарь Hagi. Ядро
конечного ожидания для неравенства Фридмана для цепей Маркова
(MarkovFreedman): pmfMean и его алгебра
(add/sub/mono/sq/Markov/bind/map/uniform), без недоказанных мест в
источнике, 0 здесь.
-/

namespace Hagi.Probability

open Filter
open scoped BigOperators Topology

noncomputable def pmfMean {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * f a

theorem pmf_weight_sum {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have h : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [h, ENNReal.toReal_one]

/-- Матожидание под произведением двух конечных PMF (с возвращением): `E_{(a,b)} f = Σ_a Σ_b p a · q b · f (a,b)`. -/
theorem pmfMean_pair {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (q : PMF β)
    (f : α × β → ℝ) :
    pmfMean (p.bind (fun a => PMF.map (fun b => (a, b)) q)) f
      = ∑ a, ∑ b, (p a).toReal * (q b).toReal * f (a, b) := by
  classical
  unfold pmfMean
  have hval : ∀ x : α × β, (p.bind (fun a => PMF.map (fun b => (a, b)) q)) x
      = p x.1 * q x.2 := by
    intro x
    simp only [PMF.bind_apply, PMF.map_apply, Finset.mul_sum,
      tsum_eq_sum (fun b hb => absurd (Finset.mem_univ b) hb)]
    rw [Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem x.2 (Finset.mem_univ _)]
      · simp
      · intro i _ hi; rw [if_neg (show ¬ x = (x.1, i) from fun e => hi (congrArg Prod.snd e).symm), mul_zero]
    · intro a _ ha
      rw [Finset.sum_eq_zero]
      intro i _
      rw [if_neg (show ¬ x = (a, i) from fun e => ha (congrArg Prod.fst e).symm), mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => by rw [hval x]), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only
  rw [ENNReal.toReal_mul, mul_assoc]

/-- Независимость двух выборок: центрированная ковариация iid-пары равна нулю. -/
theorem pmfMean_pair_centered {α : Type} [Fintype α] (p : PMF α) (h : α → ℝ)
    (m : ℝ) (hm : pmfMean p h = m) :
    pmfMean (p.bind (fun a => PMF.map (fun b => (a, b)) p)) (fun x => (h x.1 - m) * (h x.2 - m))
      = 0 := by
  classical
  have hm' : ∑ a, (p a).toReal * h a = m := hm
  have hzero : ∑ a, (p a).toReal * (h a - m) = 0 := by
    have hs := pmf_weight_sum p
    rw [Finset.sum_congr rfl (fun a _ => mul_sub _ _ _), Finset.sum_sub_distrib, hm',
      ← Finset.sum_mul, hs, one_mul, sub_self]
  rw [pmfMean_pair]
  simp only
  have hterm : ∀ a b : α, (p a).toReal * (p b).toReal * ((h a - m) * (h b - m))
      = ((p a).toReal * (h a - m)) * ((p b).toReal * (h b - m)) := fun a b => by ring
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b)),
    ← Finset.sum_mul_sum, hzero, zero_mul]

/-- Маргинал произведения: первая координата `p ⊗ p` распределена как `p`. -/
theorem pmfMean_pair_fst {α : Type} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfMean (p.bind (fun a => PMF.map (fun b => (a, b)) p)) (fun x => f x.1) = pmfMean p f := by
  classical
  rw [pmfMean_pair]
  unfold pmfMean
  simp only
  have ht : ∀ a b : α, (p a).toReal * (p b).toReal * f a
      = ((p a).toReal * f a) * (p b).toReal := fun a b => by ring
  simp only [ht]
  rw [Finset.sum_congr rfl (fun a _ => by rw [← Finset.mul_sum, show ∑ b, (p b).toReal = 1 from pmf_weight_sum p, mul_one])]
/-- Дисперсия среднего двух iid-выборок равна половине дисперсии одной выборки. -/
theorem pmfMean_pair_avg_var {α : Type} [Fintype α] (p : PMF α) (h : α → ℝ) (m : ℝ)
    (hm : pmfMean p h = m) :
    pmfMean (p.bind (fun a => PMF.map (fun b => (a, b)) p))
        (fun x => (((h x.1 - m) + (h x.2 - m)) / 2) ^ 2)
      = pmfMean p (fun a => (h a - m) ^ 2) / 2 := by
  classical
  have hc : pmfMean (p.bind (fun a => PMF.map (fun b => (a, b)) p))
      (fun x => (h x.1 - m) * (h x.2 - m)) = 0 := pmfMean_pair_centered p h m hm
  rw [pmfMean_pair] at hc ⊢
  simp only at hc ⊢
  unfold pmfMean
  have hkey : ∀ a b : α, (((h a - m) + (h b - m)) / (2 : ℝ)) ^ 2
      = (h a - m) ^ 2 / (2 : ℝ) ^ 2 + (h a - m) * (h b - m) / (2 : ℝ)
        + (h b - m) ^ 2 / (2 : ℝ) ^ 2 := fun a b => by ring
  simp only [hkey, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ b, (p a).toReal * (p b).toReal * ((h a - m) ^ 2 / (2 : ℝ) ^ 2)
      = (∑ a, (p a).toReal * ((h a - m) ^ 2 / (2 : ℝ) ^ 2)) * (∑ b, (p b).toReal) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  have e2 : ∑ a, ∑ b, (p a).toReal * (p b).toReal * ((h b - m) ^ 2 / (2 : ℝ) ^ 2)
      = (∑ a, (p a).toReal) * (∑ b, (p b).toReal * ((h b - m) ^ 2 / (2 : ℝ) ^ 2)) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  have e3 : ∑ a, ∑ b, (p a).toReal * (p b).toReal * ((h a - m) * (h b - m) / (2 : ℝ)) = 0 := by
    have hdd : ∀ a b : α, (p a).toReal * (p b).toReal * ((h a - m) * (h b - m) / (2 : ℝ))
        = ((p a).toReal * (p b).toReal * ((h a - m) * (h b - m))) / (2 : ℝ) := fun a b => by ring
    simp only [hdd, ← Finset.sum_div]
    rw [show (∑ a, ∑ b, (p a).toReal * (p b).toReal * ((h a - m) * (h b - m))) = 0 from hc, zero_div]
  rw [e1, e2, e3, pmf_weight_sum, mul_one, one_mul, add_zero]
  have hd : ∀ a : α, (p a).toReal * ((h a - m) ^ 2 / (2 : ℝ) ^ 2)
      = ((p a).toReal * (h a - m) ^ 2) / (2 : ℝ) ^ 2 := fun a => by ring
  simp only [hd, ← Finset.sum_div]
  rw [← add_div]
  ring

open scoped InnerProductSpace in
/-- Векторная версия: дисперсия среднего двух iid-векторных выборок равна половине
дисперсии одной выборки (среднее `m` задано проекциями). -/
theorem pmfMean_pair_avg_var_vec {α E : Type} [Fintype α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : PMF α) (g : α → E) (m : E)
    (hm : ∀ u : E, pmfMean p (fun a => ⟪u, g a⟫_ℝ) = ⟪u, m⟫_ℝ) :
    pmfMean (p.bind (fun a => PMF.map (fun b => (a, b)) p))
        (fun x => ‖(1 / (2 : ℝ)) • ((g x.1 - m) + (g x.2 - m))‖ ^ 2)
      = pmfMean p (fun a => ‖g a - m‖ ^ 2) / 2 := by
  classical
  have hzero' : ∑ a, (p a).toReal • (g a - m) = 0 := by
    have hW' := hm (∑ a, (p a).toReal • (g a - m))
    unfold pmfMean at hW'
    simp only [] at hW'
    have hsplit : ∑ a, (p a).toReal * ⟪(∑ a, (p a).toReal • (g a - m)), g a - m⟫_ℝ
        = ∑ a, (p a).toReal * ⟪(∑ a, (p a).toReal • (g a - m)), g a⟫_ℝ
          - ⟪(∑ a, (p a).toReal • (g a - m)), m⟫_ℝ := by
      rw [Finset.sum_congr rfl (fun a _ => by rw [inner_sub_right, mul_sub]),
        Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_weight_sum, one_mul]
    have hself : ∑ a, (p a).toReal * ⟪(∑ a, (p a).toReal • (g a - m)), g a - m⟫_ℝ
        = ‖(∑ a, (p a).toReal • (g a - m))‖ ^ 2 := by
      simp only [← real_inner_smul_right, ← inner_sum, real_inner_self_eq_norm_sq]
    have hz0 : (∑ a, (p a).toReal * ⟪(∑ a, (p a).toReal • (g a - m)), g a⟫_ℝ
        - ⟪(∑ a, (p a).toReal • (g a - m)), m⟫_ℝ) = 0 := sub_eq_zero.mpr hW'
    have hz : ‖(∑ a, (p a).toReal • (g a - m))‖ ^ 2 = 0 :=
      hself.symm.trans (hsplit.trans hz0)
    have := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact this
  have hkey : ∀ a b : α, ‖(1 / (2 : ℝ)) • ((g a - m) + (g b - m))‖ ^ 2
      = ‖g a - m‖ ^ 2 / (2 : ℝ) ^ 2 + ⟪g a - m, g b - m⟫_ℝ / (2 : ℝ)
        + ‖g b - m‖ ^ 2 / (2 : ℝ) ^ 2 := by
    intro a b
    rw [norm_smul, one_div, Real.norm_eq_abs, abs_inv, abs_of_pos, mul_pow, norm_add_sq_real]
    · norm_num
      ring
    · norm_num
  rw [pmfMean_pair]
  unfold pmfMean
  simp only
  simp only [hkey, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ b, (p a).toReal * (p b).toReal * (‖g a - m‖ ^ 2 / (2 : ℝ) ^ 2)
      = (∑ a, (p a).toReal * (‖g a - m‖ ^ 2 / (2 : ℝ) ^ 2)) * (∑ b, (p b).toReal) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  have e2 : ∑ a, ∑ b, (p a).toReal * (p b).toReal * (‖g b - m‖ ^ 2 / (2 : ℝ) ^ 2)
      = (∑ a, (p a).toReal) * (∑ b, (p b).toReal * (‖g b - m‖ ^ 2 / (2 : ℝ) ^ 2)) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  have e3 : ∑ a, ∑ b, (p a).toReal * (p b).toReal * (⟪g a - m, g b - m⟫_ℝ / (2 : ℝ)) = 0 := by
    have hdd : ∀ a b : α, (p a).toReal * (p b).toReal * (⟪g a - m, g b - m⟫_ℝ / (2 : ℝ))
        = ⟪(p a).toReal • (g a - m), (p b).toReal • (g b - m)⟫_ℝ / (2 : ℝ) := by
      intro a b
      rw [real_inner_smul_left, real_inner_smul_right, mul_div_assoc]
      ring
    simp only [hdd, ← Finset.sum_div, ← inner_sum, hzero']
    simp
  rw [e1, e2, e3, pmf_weight_sum, mul_one, one_mul, add_zero]
  have hd : ∀ a : α, (p a).toReal * (‖g a - m‖ ^ 2 / (2 : ℝ) ^ 2)
      = ((p a).toReal * ‖g a - m‖ ^ 2) / (2 : ℝ) ^ 2 := fun a => by ring
  simp only [hd, ← Finset.sum_div]
  rw [← add_div]
  ring

open scoped ENNReal in
/-- Итерированное (с возвращением) произведение конечного PMF: закон `n` iid-выборок. -/
noncomputable def piter {α : Type} (p : PMF α) : (n : ℕ) → PMF (Fin n → α)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (piter p n).bind (fun f => PMF.map (fun a => Fin.cons a f) p)
theorem piter_apply {α : Type} [Fintype α] (p : PMF α) (n : ℕ) (g : Fin (n + 1) → α) :
    piter p (n + 1) g = piter p n (fun i => g i.succ) * p (g 0) := by
  classical
  have heta : Fin.cons (g 0) (fun i => g i.succ) = g := by
    funext i
    cases i using Fin.cases <;> simp
  simp only [piter, PMF.bind_apply, PMF.map_apply,
    tsum_eq_sum (fun b hb => absurd (Finset.mem_univ b) hb)]
  rw [Finset.sum_eq_single (fun i => g i.succ)]
  · rw [Finset.sum_eq_single (g 0)]
    · rw [if_pos heta.symm]
    · intro a _ ha
      exact if_neg (fun e => ha (by simpa using congrFun e 0 |>.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro f _ hf
    rw [Finset.sum_eq_zero, mul_zero]
    intro a _
    exact if_neg (fun e => hf (funext (fun i => by rw [congrFun e i.succ]; rfl)))
  · intro h; exact absurd (Finset.mem_univ _) h
/-- Матожидание под `n`-кратным произведением: `Σ_g (∏ p(g i)).toReal · F g`. -/
theorem pmfMean_piter {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (F : (Fin n → α) → ℝ) :
    pmfMean (piter p n) F
      = ∑ g, (∏ i, (p (g i)).toReal) * F g := by
  classical
  induction n with
  | zero =>
    have hd : (default : Fin 0 → α) = Fin.elim0 := Subsingleton.elim _ _
    simp [piter, pmfMean, hd]
  | succ n ih =>
    unfold pmfMean at ih ⊢
    rw [Finset.sum_congr rfl (fun g _ => by rw [piter_apply, ENNReal.toReal_mul])]
    let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
      { toFun := fun x => Fin.cons x.1 x.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun x => by
          ext i
          · rfl
          · rfl
        right_inv := fun g => by
          funext i
          cases i using Fin.cases <;> simp }
    have hto : ∀ x : α × (Fin n → α), e x = Fin.cons x.1 x.2 := fun x => rfl
    have hfrom : ∀ g : Fin (n + 1) → α, e.symm g = (g 0, fun i => g i.succ) := fun g => rfl
    rw [Fintype.sum_equiv e.symm
      (fun g => ((piter p n) fun i => g i.succ).toReal * (p (g 0)).toReal * F g)
      (fun x => ((piter p n) x.2).toReal * (p x.1).toReal * F (Fin.cons x.1 x.2))]
    rw [Fintype.sum_prod_type, Fintype.sum_equiv e.symm
      (fun g => (∏ i, (p (g i)).toReal) * F g)
      (fun x => ((p x.1).toReal * ∏ i, (p (x.2 i)).toReal) * F (Fin.cons x.1 x.2))]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      change ∑ f, ((piter p n) f).toReal * (p a).toReal * F (Fin.cons a f) =
        ∑ f, ((p a).toReal * ∏ i, (p (f i)).toReal) * F (Fin.cons a f)
      have hre : ∀ f : Fin n → α, ((piter p n) f).toReal * (p a).toReal * F (Fin.cons a f)
          = ((piter p n) f).toReal * ((p a).toReal * F (Fin.cons a f)) := fun f => by ring
      simp only [hre]
      have hre2 : ∀ f : Fin n → α, ((p a).toReal * ∏ i, (p (f i)).toReal) * F (Fin.cons a f)
          = (∏ i, (p (f i)).toReal) * ((p a).toReal * F (Fin.cons a f)) := fun f => by ring
      simp only [hre2]
      exact ih (fun f => (p a).toReal * F (Fin.cons a f))
    · intro x
      have hcons : Fin.cons (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
      have h1 : (e.symm x).1 = x 0 := rfl
      have h2 : (e.symm x).2 = (fun i => x i.succ) := rfl
      rw [hcons, h1, h2, Fin.prod_univ_succ]
    · intro x
      have hcons : Fin.cons (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
      have h1 : (e.symm x).1 = x 0 := rfl
      have h2 : (e.symm x).2 = (fun i => x i.succ) := rfl
      rw [hcons, h1, h2]

open scoped ENNReal in
/-- Head-маргинализация: среднее по `piter q (n+1)` равно среднему по первой координате
от условного среднего по хвосту (шаг башни для итерированного произведения PMF). -/
theorem pmfMean_piter_succ {α : Type} [Fintype α] [DecidableEq α] (q : PMF α) (n : ℕ)
    (F : (Fin (n + 1) → α) → ℝ) :
    pmfMean (piter q (n + 1)) F
      = pmfMean q (fun a => pmfMean (piter q n) (fun s => F (Fin.cons a s))) := by
  classical
  rw [pmfMean_piter]
  unfold pmfMean
  have hR : ∀ a : α, (∑ s : Fin n → α, (piter q n s).toReal * F (Fin.cons a s))
      = ∑ s : Fin n → α, (∏ i, (q (s i)).toReal) * F (Fin.cons a s) := fun a => by
    rw [show (∑ s : Fin n → α, (piter q n s).toReal * F (Fin.cons a s))
        = pmfMean (piter q n) (fun s => F (Fin.cons a s)) from rfl]
    exact pmfMean_piter q n _
  simp only [hR, Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun p : α × (Fin n → α) =>
    (q p.1).toReal * ((∏ i, (q (p.2 i)).toReal) * F (Fin.cons p.1 p.2)))]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => α))
      (fun p => (q p.1).toReal * ((∏ i, (q (p.2 i)).toReal) * F (Fin.cons p.1 p.2)))
      (fun g => (∏ i, (q (g i)).toReal) * F g)
      (fun p => by
        rw [show ((Fin.consEquiv (fun _ => α)) p) = Fin.cons p.1 p.2 from rfl]
        rw [show (∏ i : Fin (n + 1), (q ((Fin.cons p.1 p.2 : Fin (n + 1) → α) i)).toReal)
            = (q ((Fin.cons p.1 p.2 : Fin (n + 1) → α) 0)).toReal
              * ∏ i : Fin n, (q ((Fin.cons p.1 p.2 : Fin (n + 1) → α) i.succ)).toReal from
            Fin.prod_univ_succ _]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring)]




open scoped ENNReal in
theorem pmfMean_piter_one {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ) :
    pmfMean (piter p n) (fun _ => (1 : ℝ)) = 1 := by
  classical
  rw [pmfMean_piter]
  have hprod : (∑ g : Fin n → α, ∏ i, (p (g i)).toReal)
      = ∏ i, ∑ a, (p a).toReal := (Fintype.prod_sum (fun i (a : α) => (p a).toReal)).symm
  simp only [mul_one]
  rw [hprod]
  exact Finset.prod_eq_one (fun i _ => pmf_weight_sum p)
theorem pmfMean_piter_smul {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (F : (Fin n → α) → ℝ) (c : ℝ) :
    pmfMean (piter p n) (fun g => c * F g) = c * pmfMean (piter p n) F := by
  classical
  rw [pmfMean_piter, pmfMean_piter, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => by ring)
theorem pmfMean_piter_const {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (c : ℝ) :
    pmfMean (piter p n) (fun _ => c) = c := by
  classical
  have h := pmfMean_piter_smul p n (fun _ => (1 : ℝ)) c
  rw [pmfMean_piter_one p n] at h
  have hc : (fun _ => c : (Fin n → α) → ℝ) = (fun g => c * (fun _ => (1 : ℝ)) g) := by
    funext g; simp
  rw [hc, h, mul_one]
theorem pmfMean_piter_add {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (F G : (Fin n → α) → ℝ) :
    pmfMean (piter p n) (fun g => F g + G g)
      = pmfMean (piter p n) F + pmfMean (piter p n) G := by
  classical
  rw [pmfMean_piter, pmfMean_piter, pmfMean_piter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun g _ => by ring)

open scoped ENNReal in
/-- Произведение с двумя неединичными множителями (`j` и `k`, `j ≠ k`) равно их произведению. -/
theorem prod_two_ite {n : ℕ} {M : Type} [CommMonoid M] (j k : Fin n) (hjk : j ≠ k)
    (A B : Fin n → M) :
    (∏ i, (if j = i then A i else if k = i then B i else 1)) = A j * B k := by
  classical
  rw [(Finset.prod_erase_mul Finset.univ (fun i => if j = i then A i else if k = i then B i else 1)
    (Finset.mem_univ j)).symm, if_pos rfl, mul_comm]
  congr 1
  have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨fun e => hjk e.symm, Finset.mem_univ k⟩
  rw [Finset.prod_eq_single_of_mem k hmem]
  · rw [if_neg hjk, if_pos rfl]
  · intro i hi hne
    rw [if_neg (fun e => (Finset.mem_erase.mp hi).1 e.symm), if_neg (fun e => hne e.symm)]
/-- Координаты `piter p n` независимы: матожидание произведения координатных функций
равно произведению матожиданий. -/
theorem pmfMean_piter_prod {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (f : Fin n → α → ℝ) :
    pmfMean (piter p n) (fun g => ∏ i, f i (g i))
      = ∏ i, pmfMean p (f i) := by
  classical
  rw [pmfMean_piter]
  have hterm : ∀ g : Fin n → α, (∏ i, (p (g i)).toReal) * ∏ i, f i (g i)
      = ∏ i, (p (g i)).toReal * f i (g i) := fun g => (Finset.prod_mul_distrib).symm
  simp only [hterm]
  rw [← Fintype.prod_sum (fun i (a : α) => (p a).toReal * f i a)]
  unfold pmfMean
  exact Finset.prod_congr rfl (fun i _ => Finset.sum_congr rfl (fun g _ => rfl))
/-- Центрированная ковариация двух различных координат под `piter` равна нулю. -/
theorem pmfMean_piter_pair_centered {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (h : α → ℝ) (m : ℝ) (hm : pmfMean p h = m) (j k : Fin n) (hjk : j ≠ k) :
    pmfMean (piter p n) (fun g => (h (g j) - m) * (h (g k) - m)) = 0 := by
  classical
  let w : Fin n → α → ℝ := fun i a =>
    (p a).toReal * (if j = i then h a - m else if k = i then h a - m else 1)
  have hw : ∀ g : Fin n → α, ∏ i, w i (g i)
      = (∏ i, (p (g i)).toReal) * ((h (g j) - m) * (h (g k) - m)) := by
    intro g
    have hterm : ∀ i, w i (g i)
        = (p (g i)).toReal * (if j = i then h (g i) - m else if k = i then h (g i) - m else 1) :=
      fun i => rfl
    simp only [hterm]
    rw [Finset.prod_mul_distrib, prod_two_ite j k hjk (fun i => h (g i) - m) (fun i => h (g i) - m)]
  have hsum : (∑ g : Fin n → α, ∏ i, w i (g i)) = ∏ i, ∑ a, w i a :=
    (Fintype.prod_sum (fun i (a : α) => w i a)).symm
  have hj : (∑ a, w j a) = 0 := by
    have hz : ∑ a, (p a).toReal * (h a - m) = 0 := by
      have hs := pmf_weight_sum p
      rw [← hm]
      unfold pmfMean at *
      rw [Finset.sum_congr rfl (fun a _ => mul_sub _ _ _), Finset.sum_sub_distrib,
        ← Finset.sum_mul, hs, one_mul, sub_self]
    have hterm : ∀ a, w j a = (p a).toReal * (h a - m) := by
      intro a
      simp only [w]
      simp
    rw [Finset.sum_congr rfl (fun a _ => hterm a), hz]
  rw [pmfMean_piter, Finset.sum_congr rfl (fun g _ => (hw g).symm), hsum]
  exact Finset.prod_eq_zero (i := j) (f := fun i => ∑ a, w i a) (Finset.mem_univ j) hj

open scoped ENNReal in
/-- Маргинал одной координаты под `piter` равен матожиданию под `p`. -/
theorem pmfMean_piter_coord {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (i : Fin n) (f : α → ℝ) :
    pmfMean (piter p n) (fun g => f (g i)) = pmfMean p f := by
  classical
  let w : Fin n → α → ℝ := fun j a => (p a).toReal * (if i = j then f a else 1)
  have hw : ∀ g : Fin n → α, ∏ j, w j (g j) = (∏ j, (p (g j)).toReal) * f (g i) := by
    intro g
    have hterm : ∀ j, w j (g j) = (p (g j)).toReal * (if i = j then f (g j) else 1) := fun j => rfl
    simp only [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq_of_mem Finset.univ i _ (Finset.mem_univ i)]
  have hsum : (∑ g : Fin n → α, ∏ j, w j (g j)) = ∏ j, ∑ a, w j a :=
    (Fintype.prod_sum (fun j (a : α) => w j a)).symm
  have hi : (∑ a, w i a) = pmfMean p f := by
    have hterm : ∀ a, w i a = (p a).toReal * f a := by
      intro a
      simp only [w]
      simp
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    rfl
  have hone : ∀ j, i ≠ j → (∑ a, w j a) = 1 := by
    intro j hj
    have hterm : ∀ a, w j a = (p a).toReal := by
      intro a
      simp only [w, if_neg hj]
      simp
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    exact pmf_weight_sum p
  rw [pmfMean_piter, Finset.sum_congr rfl (fun g _ => (hw g).symm), hsum]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · exact hi
  · intro j _ hj
    exact hone j (fun e => hj e.symm)
/-- Линейность матожидания под `piter` по конечной сумме. -/
theorem pmfMean_piter_sum {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    {ι : Type} [Fintype ι] (F : ι → (Fin n → α) → ℝ) :
    pmfMean (piter p n) (fun g => ∑ k, F k g)
      = ∑ k, pmfMean (piter p n) (fun g => F k g) := by
  classical
  simp only [pmfMean_piter]
  rw [Finset.sum_congr rfl (fun g _ => Finset.mul_sum Finset.univ (fun k => F k g) (∏ i, (p (g i)).toReal)),
    Finset.sum_comm]
/-- Дисперсия среднего `n` iid-выборок равна дисперсии одной, делённой на `n`. -/
theorem pmfMean_piter_avg_var {α : Type} [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ)
    (hn : 0 < n) (h : α → ℝ) (m : ℝ) (hm : pmfMean p h = m) :
    pmfMean (piter p n) (fun g => ((∑ i, (h (g i) - m)) / n) ^ 2)
      = pmfMean p (fun a => (h a - m) ^ 2) / n := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hfun : (fun (g : Fin n → α) => ((∑ i, (h (g i) - m)) / n) ^ 2)
      = (fun (g : Fin n → α) => (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, (h (g i) - m) * (h (g j) - m)) := by
    funext g
    rw [div_pow, sq, ← Finset.sum_mul_sum]
    ring
  rw [hfun, pmfMean_piter_smul]
  simp only [pmfMean_piter_sum]
  have hij : ∀ i j : Fin n, pmfMean (piter p n) (fun (g : Fin n → α) => (h (g i) - m) * (h (g j) - m))
      = if i = j then pmfMean p (fun a => (h a - m) ^ 2) else 0 := by
    intro i j
    by_cases e : i = j
    · subst e
      rw [if_pos rfl]
      have hsq : (fun (g : Fin n → α) => (h (g i) - m) * (h (g i) - m))
          = (fun (g : Fin n → α) => ((h (g i) - m)) ^ 2) := by funext g; rw [sq]
      rw [hsq]
      have hc : (fun (g : Fin n → α) => ((h (g i) - m)) ^ 2)
          = (fun (g : Fin n → α) => (fun a => (h a - m) ^ 2) (g i)) := rfl
      rw [hc]
      exact pmfMean_piter_coord p n i (fun a => (h a - m) ^ 2)
    · rw [if_neg e]
      exact pmfMean_piter_pair_centered p n h m hm i j e
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hij i j))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_ite_eq Finset.univ i (fun _ => pmfMean p (fun a => (h a - m) ^ 2)))]
  simp only [Finset.mem_univ, if_true]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  rw [div_eq_inv_mul, div_eq_inv_mul]
  field_simp

open scoped ENNReal InnerProductSpace in
/-- Векторная версия (EuclideanSpace): дисперсия среднего `n` iid-выборок равна
дисперсии одной, делённой на `n`; среднее задано покоординатно. -/
theorem pmfMean_piter_avg_var_euclid {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (p : PMF α) (n : ℕ) (hn : 0 < n) (g : α → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) (hm : ∀ j, pmfMean p (fun a => g a j) = m j) :
    pmfMean (piter p n) (fun x => ‖(n : ℝ)⁻¹ • ∑ i, (g (x i) - m)‖ ^ 2)
      = pmfMean p (fun a => ‖g a - m‖ ^ 2) / n := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsq : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 = ∑ j, (v.ofLp j) ^ 2 := by
    intro v
    rw [sq, EuclideanSpace.norm_eq, ← sq, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    exact Finset.sum_congr rfl (fun j _ => by rw [Real.norm_eq_abs, sq_abs])
  have hcoord : ∀ (x : Fin n → α) (j : Fin d),
      ((n : ℝ)⁻¹ • ∑ i, (g (x i) - m)).ofLp j = (∑ i, ((g (x i)).ofLp j - m.ofLp j)) / n := by
    intro x j
    simp [PiLp.smul_apply, inv_mul_eq_div]
  have hfun : (fun (x : Fin n → α) => ‖(n : ℝ)⁻¹ • ∑ i, (g (x i) - m)‖ ^ 2)
      = (fun (x : Fin n → α) => ∑ j, (((∑ i, ((g (x i)).ofLp j - m.ofLp j)) / n)) ^ 2) := by
    funext x
    rw [hsq]
    exact Finset.sum_congr rfl (fun j _ => by rw [hcoord x j])
  rw [hfun, pmfMean_piter_sum]
  rw [Finset.sum_congr rfl (fun j _ => pmfMean_piter_avg_var p n hn
    (fun a => (g a).ofLp j) (m.ofLp j) (hm j))]
  rw [show (fun a => ‖g a - m‖ ^ 2) = (fun a => ∑ j, ((g a).ofLp j - m.ofLp j) ^ 2) from by
    funext a
    rw [hsq]
    simp [PiLp.sub_apply]]
  rw [← Finset.sum_div]
  have hlin : pmfMean p (fun a => ∑ j, ((g a).ofLp j - m.ofLp j) ^ 2)
      = ∑ j, pmfMean p (fun a => ((g a).ofLp j - m.ofLp j) ^ 2) := by
    unfold pmfMean
    rw [Finset.sum_congr rfl (fun a _ => Finset.mul_sum Finset.univ
      (fun j => ((g a).ofLp j - m.ofLp j) ^ 2) ((p a).toReal)), Finset.sum_comm]
  rw [hlin]

open scoped ENNReal InnerProductSpace in
/-- Второй момент среднего `n` iid-выборок: `E‖avg‖² = ‖m‖² + Var/n`
(среднее `m` задано покоординатно). -/
theorem pmfMean_piter_avg_sq_euclid {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (p : PMF α) (n : ℕ) (hn : 0 < n) (g : α → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) (hm : ∀ j, pmfMean p (fun a => (g a).ofLp j) = m.ofLp j) :
    pmfMean (piter p n) (fun x => ‖(n : ℝ)⁻¹ • ∑ i, g (x i)‖ ^ 2)
      = ‖m‖ ^ 2 + pmfMean p (fun a => ‖g a - m‖ ^ 2) / n := by
  classical
  have h0 : ∀ j : Fin d, pmfMean p (fun a => (g a).ofLp j - m.ofLp j) = 0 := by
    intro j
    have h := hm j
    unfold pmfMean at h ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, h, ← Finset.sum_mul, pmf_weight_sum, one_mul,
      sub_self]
  have hE0 : ∀ j : Fin d, pmfMean (piter p n)
      (fun x : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, (g (x i) - m)).ofLp j) = 0 := by
    intro j
    rw [show (fun x : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, (g (x i) - m)).ofLp j)
        = (fun x : Fin n → α => (n : ℝ)⁻¹ * ∑ i, ((g (x i)).ofLp j - m.ofLp j)) from by
      funext x; simp [PiLp.smul_apply, PiLp.sub_apply]]
    rw [pmfMean_piter_smul, pmfMean_piter_sum]
    rw [Finset.sum_congr rfl (fun i _ =>
      pmfMean_piter_coord p n i (fun a => (g a).ofLp j - m.ofLp j))]
    simp only [h0 j, Finset.sum_const_zero, mul_zero]
  have hCross : pmfMean (piter p n) (fun x : Fin n → α => ⟪(n : ℝ)⁻¹ • ∑ i, (g (x i) - m), m⟫_ℝ)
      = 0 := by
    have hin : ∀ x : Fin n → α,
        ⟪((n : ℝ)⁻¹ • ∑ i, (g (x i) - m) : EuclideanSpace ℝ (Fin d)), m⟫_ℝ
          = ∑ j, ((n : ℝ)⁻¹ • ∑ i, (g (x i) - m)).ofLp j * m.ofLp j := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [funext hin, pmfMean_piter_sum]
    exact Finset.sum_eq_zero (fun j _ => by
      rw [show (fun y : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, (g (y i) - m)).ofLp j * m.ofLp j)
          = (fun y => m.ofLp j * ((n : ℝ)⁻¹ • ∑ i, (g (y i) - m)).ofLp j)
          from funext fun y => mul_comm _ _]
      rw [pmfMean_piter_smul p n
        (fun z : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, (g (z i) - m)).ofLp j), hE0 j, mul_zero])
  have hCross2 : pmfMean (piter p n)
      (fun x : Fin n → α => 2 * ⟪(n : ℝ)⁻¹ • ∑ i, (g (x i) - m), m⟫_ℝ) = 0 := by
    rw [pmfMean_piter_smul p n
      (fun z : Fin n → α => ⟪(n : ℝ)⁻¹ • ∑ i, (g (z i) - m), m⟫_ℝ), hCross, mul_zero]
  have hAc : ∀ x : Fin n → α, (n : ℝ)⁻¹ • ∑ i, g (x i)
      = (n : ℝ)⁻¹ • ∑ i, (g (x i) - m) + m := by
    intro x
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    ext j
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    field_simp
    ring
  have hnorm : ∀ x : Fin n → α, ‖(n : ℝ)⁻¹ • ∑ i, g (x i)‖ ^ 2
      = ‖(n : ℝ)⁻¹ • ∑ i, (g (x i) - m)‖ ^ 2
        + 2 * ⟪(n : ℝ)⁻¹ • ∑ i, (g (x i) - m), m⟫_ℝ + ‖m‖ ^ 2 := by
    intro x
    rw [hAc x, norm_add_sq_real]
  rw [funext hnorm, pmfMean_piter_add, pmfMean_piter_add,
    pmfMean_piter_avg_var_euclid p n hn g m hm, hCross2, pmfMean_piter_const, add_zero, add_comm]

open scoped ENNReal InnerProductSpace in
/-- Один шаг SGD с минибатчем из `n` iid-выборок: ожидаемое квадратичное расстояние
до опорной точки `z` распадается на детерминированную часть и второй момент градиента. -/
theorem pmfMean_piter_step_dist_sq {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (p : PMF α) (n : ℕ) (hn : 0 < n) (g : α → EuclideanSpace ℝ (Fin d))
    (m x z : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (hm : ∀ j, pmfMean p (fun a => (g a).ofLp j) = m.ofLp j) :
    pmfMean (piter p n) (fun s => ‖(x - γ • ((n : ℝ)⁻¹ • ∑ i, g (s i))) - z‖ ^ 2)
      = ‖x - z‖ ^ 2 - 2 * γ * ⟪m, x - z⟫_ℝ
        + γ ^ 2 * (‖m‖ ^ 2 + pmfMean p (fun a => ‖g a - m‖ ^ 2) / n) := by
  classical
  have hnorm : ∀ s : Fin n → α, ‖(x - γ • ((n : ℝ)⁻¹ • ∑ i, g (s i))) - z‖ ^ 2
      = ‖x - z‖ ^ 2 + (-2 * γ * ⟪(n : ℝ)⁻¹ • ∑ i, g (s i), x - z⟫_ℝ
        + γ ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i, g (s i)‖ ^ 2) := by
    intro s
    have hsub : x - γ • ((n : ℝ)⁻¹ • ∑ i, g (s i)) - z
        = (x - z) - γ • ((n : ℝ)⁻¹ • ∑ i, g (s i)) := by abel
    rw [hsub, norm_sub_sq_real]
    have hs : ‖γ • ((n : ℝ)⁻¹ • ∑ i, g (s i))‖ ^ 2
        = γ ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i, g (s i)‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hc : ⟪x - z, γ • ((n : ℝ)⁻¹ • ∑ i, g (s i))⟫_ℝ
        = γ * ⟪(n : ℝ)⁻¹ • ∑ i, g (s i), x - z⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    rw [hs, hc]
    ring
  have hE : ∀ j : Fin d, pmfMean (piter p n)
      (fun s : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp j) = m.ofLp j := by
    intro j
    have hf : (fun s : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp j)
        = (fun s : Fin n → α => (n : ℝ)⁻¹ * ∑ i, (g (s i)).ofLp j) := by
      funext s; simp [PiLp.smul_apply]
    rw [hf, pmfMean_piter_smul, pmfMean_piter_sum]
    rw [Finset.sum_congr rfl (fun i _ => pmfMean_piter_coord p n i (fun a => (g a).ofLp j))]
    simp only [hm j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hCross : pmfMean (piter p n) (fun s : Fin n → α =>
      ⟪(n : ℝ)⁻¹ • ∑ i, g (s i), x - z⟫_ℝ) = ⟪m, x - z⟫_ℝ := by
    have hin : ∀ s : Fin n → α,
        ⟪((n : ℝ)⁻¹ • ∑ i, g (s i) : EuclideanSpace ℝ (Fin d)), x - z⟫_ℝ
          = ∑ j, ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp j * (x - z).ofLp j := by
      intro s
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hmin : ⟪(m : EuclideanSpace ℝ (Fin d)), x - z⟫_ℝ = ∑ k, m.ofLp k * (x - z).ofLp k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hcoord : ∀ k : Fin d, pmfMean (piter p n)
        (fun s : Fin n → α => (x - z).ofLp k * ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp k)
        = (x - z).ofLp k * m.ofLp k := by
      intro k
      rw [show (fun s : Fin n → α => (x - z).ofLp k * ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp k)
          = (fun s : Fin n → α => (x - z).ofLp k * (fun (y : Fin n → α) => ((n : ℝ)⁻¹ • ∑ i, g (y i)).ofLp k) s)
          from funext fun s => rfl]
      rw [pmfMean_piter_smul p n (fun s : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp k), hE k]
    rw [funext hin, pmfMean_piter_sum, hmin]
    exact Finset.sum_congr rfl (fun k _ => by
      rw [show (fun s : Fin n → α => ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp k * (x - z).ofLp k)
          = (fun s : Fin n → α => (x - z).ofLp k * ((n : ℝ)⁻¹ • ∑ i, g (s i)).ofLp k)
          from funext fun s => mul_comm _ _, hcoord k, mul_comm])
  rw [funext hnorm, pmfMean_piter_add, pmfMean_piter_add, pmfMean_piter_const]
  rw [pmfMean_piter_smul p n _ (-2 * γ), hCross, pmfMean_piter_smul p n _ (γ ^ 2),
    pmfMean_piter_avg_sq_euclid p n hn g m hm]
  ring












@[simp] theorem pmfMean_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    pmfMean p (fun _ => c) = c := by
  simp only [pmfMean, ← Finset.sum_mul, pmf_weight_sum, one_mul]

theorem pmfMean_congr {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : pmfMean p f = pmfMean p g := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

theorem pmfMean_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfMean p (fun a => f a + g a) = pmfMean p f + pmfMean p g := by
  simp only [pmfMean, mul_add, Finset.sum_add_distrib]

theorem pmfMean_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfMean p (fun a => f a - g a) = pmfMean p f - pmfMean p g := by
  simp only [pmfMean, mul_sub, Finset.sum_sub_distrib]

theorem pmfMean_mul_const {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    pmfMean p (fun a => f a * c) = pmfMean p f * c := by
  simp only [pmfMean, ← mul_assoc, ← Finset.sum_mul]

theorem pmfMean_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfMean p (fun a => c * f a) = c * pmfMean p f := by
  simpa only [mul_comm] using pmfMean_mul_const p f c

theorem pmfMean_nonneg {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) : 0 ≤ pmfMean p f := by
  apply Finset.sum_nonneg
  intro a _
  by_cases ha : a ∈ p.support
  · exact mul_nonneg ENNReal.toReal_nonneg (h a ha)
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

theorem pmfMean_mono {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : pmfMean p f ≤ pmfMean p g := by
  have hh := pmfMean_nonneg p (fun a ha => sub_nonneg.mpr (h a ha))
  rwa [pmfMean_sub, sub_nonneg] at hh

/-- Траектория длины `n` из состояния `x` по шагам `step` и выборке `s`
(первая координата `s 0` — последний шаг, согласовано с `pmfMean_piter_succ`). -/
noncomputable def traj {S : Type} {α : Type} (step : S → α → S) (x : S) :
    (n : ℕ) → (Fin n → α) → S
  | 0, _ => x
  | n + 1, s => step (traj step x n (Fin.tail s)) (s 0)
theorem traj_cons {S : Type} {α : Type} (step : S → α → S) (x : S) (n : ℕ) (a : α)
    (s : Fin n → α) : traj step x (n + 1) (Fin.cons a s) = step (traj step x n s) a := by
  simp [traj]
open scoped ENNReal in
/-- Многошаговый дрейф: если каждый шаг увеличивает потенциал не более чем на `w`,
то ожидаемый потенциал после `T` шагов не превосходит `r x + T·w`
(сумма стоимостей получается расширением состояния `S × ℝ`). -/
theorem pmfMean_traj_drift {S : Type} {α : Type} [Fintype α] [DecidableEq α] (q : PMF α)
    (step : S → α → S) (r : S → ℝ) (w : ℝ) (T : ℕ) (x : S)
    (hstep : ∀ s a, r (step s a) ≤ r s + w) :
    pmfMean (piter q T) (fun s => r (traj step x T s)) ≤ r x + T * w := by
  classical
  induction T generalizing x with
  | zero =>
      have h : (fun s : Fin 0 → α => r (traj step x 0 s)) = (fun _ : Fin 0 → α => r x) :=
        funext fun s => rfl
      rw [h, pmfMean_const]
      simp
  | succ n ih =>
      rw [pmfMean_piter_succ q n (fun s : Fin (n + 1) → α => r (traj step x (n + 1) s))]
      simp only [traj_cons]
      have hmono := pmfMean_mono q (f := fun a : α =>
        pmfMean (piter q n) (fun s => r (step (traj step x n s) a)))
        (g := fun a : α => pmfMean (piter q n) (fun s => r (traj step x n s) + w))
        (fun a _ => pmfMean_mono (piter q n) (fun s _ => hstep (traj step x n s) a))
      rw [pmfMean_add] at hmono
      rw [pmfMean_const, pmfMean_const] at hmono
      refine hmono.trans ?_
      rw [Nat.cast_add, Nat.cast_one]
      have h := add_le_add_right (ih x) w
      linarith
theorem pmfMean_sq_sub {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    pmfMean p (fun a => (f a - c) ^ 2) =
      pmfMean p (fun a => f a ^ 2) - 2 * c * pmfMean p f + c ^ 2 := by
  have hpoly : (fun a => (f a - c) ^ 2) =
      (fun a => (f a ^ 2 - (2 * c) * f a) + c ^ 2) := by
    funext a
    ring
  rw [hpoly, pmfMean_add, pmfMean_sub, pmfMean_const_mul, pmfMean_const]

theorem pmfMean_sq_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    (pmfMean p f) ^ 2 ≤ pmfMean p (fun a => f a ^ 2) := by
  have h := pmfMean_nonneg p
    (fun a (_ : a ∈ p.support) => sq_nonneg (f a - pmfMean p f))
  rw [pmfMean_sq_sub] at h
  nlinarith

theorem pmfMean_markov_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    pmfMean p (fun a => if ε < |f a| then 1 else 0) ≤
      pmfMean p (fun a => f a ^ 2) / ε ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [← pmfMean_mul_const]
  apply pmfMean_mono
  intro a _
  split_ifs with ha
  · simp only [one_mul]
    exact sq_le_sq.mpr (by rw [abs_of_pos hε]; exact le_of_lt ha)
  · simp only [zero_mul]
    exact sq_nonneg _

@[simp] theorem pmfMean_pure {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    pmfMean (PMF.pure a) f = f a := by
  classical
  simp [pmfMean, PMF.pure_apply, apply_ite]

theorem pmfMean_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    pmfMean (p.bind q) f = pmfMean p (fun a => pmfMean (q a) f) := by
  classical
  simp only [pmfMean, PMF.bind_apply, tsum_fintype]
  have hfin (b : β) (a : α) : p a * q a b ≠ ⊤ :=
    ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)
  simp_rw [ENNReal.toReal_sum (fun a _ => hfin _ a), Finset.sum_mul,
    ENNReal.toReal_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[simp] theorem pmfMean_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfMean (p.map g) f = pmfMean p (fun a => f (g a)) := by
  rw [← PMF.bind_pure_comp, pmfMean_bind]
  simp

namespace PMF
open scoped ENNReal Classical in
/-- Равномерное распределение со значениями PMF на непустом Finset.

Восстановлено локально: в Mathlib 4.35 `PMF.uniformOfFinset` стало
определением со значениями в `Measure`, но ядро PMF ниже (и лемма
о его применении) всё ещё используется в `pmfMean_uniformOfFinset`. -/
noncomputable def uniformOfFinset {α : Type*} [Fintype α] (s : Finset α) (_hs : s.Nonempty) :
    PMF α :=
  ⟨fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0, by
    classical
    have hcard : (s.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr _hs).ne'
    have hval : (∑ a, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else (0:ℝ≥0∞))) = 1 := by
      have hzero : (∑ a ∈ sᶜ, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else (0:ℝ≥0∞))) = 0 :=
        Finset.sum_eq_zero (fun a ha => by simp [Finset.mem_compl.mp ha])
      rw [← Finset.sum_add_sum_compl s, hzero, add_zero]
      refine Eq.trans (Finset.sum_congr rfl (fun a ha => by rw [ite_eq_left ha])) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hcard (by simp)
    have hsum := hasSum_fintype (fun a : α => (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else (0:ℝ≥0∞)))
    rwa [hval] at hsum⟩

open scoped ENNReal Classical in
@[simp] theorem uniformOfFinset_apply {α : Type*} [Fintype α] {s : Finset α} {_hs : s.Nonempty} (a : α) :
    uniformOfFinset s _hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  show (uniformOfFinset s _hs).val a = _
  rfl

end PMF

theorem pmfMean_uniformOfFinset {α : Type*} [Fintype α]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    pmfMean (PMF.uniformOfFinset s hs) f = (∑ a ∈ s, f a) / (s.card : ℝ) := by
  classical
  simp only [pmfMean, PMF.uniformOfFinset_apply]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_univ_mem]
  simp only [div_eq_mul_inv, mul_comm, Finset.sum_mul]


end Hagi.Probability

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

namespace Hagi.Probability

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

open Filter Topology in
/-- **Стационарный уровень шума башни.** При `ρ = (1+γ)(1−β)² < 1` и `k → ∞`
квадрат ошибки башни в среднем не превосходит `C/(1−ρ)` — `ε`:
`C = σ² + (1+1/γ)‖d‖²`. -/
theorem kernel_tower_limit_bound {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : Fin n → ℝ) (β γ σ : ℝ) (e₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hz : ∀ (k : ℕ) (s : Fin k → α) (i : Fin n), pmfMean (κ k s) (fun a => z a k s i) = 0)
    (hσ : ∀ (k : ℕ) (s : Fin k → α), pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2) ≤ σ ^ 2)
    (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : (1 + γ) * (1 - β) ^ 2 < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      pmfMean (T k) (fun x => ‖errK z d β e₀ k x‖ ^ 2)
        ≤ (σ ^ 2 + (1 + 1 / γ) * ∑ i, (d i) ^ 2) / (1 - (1 + γ) * (1 - β) ^ 2) + ε := by
  classical
  set ρ : ℝ := (1 + γ) * (1 - β) ^ 2 with hρdef
  set C : ℝ := σ ^ 2 + (1 + 1 / γ) * ∑ i, (d i) ^ 2 with hCdef
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) (sq_nonneg _)
  have hρ1 : ρ < 1 := hρ
  have hne : ρ ≠ 1 := ne_of_lt hρ1
  have hE0 : 0 ≤ ∑ i, (e₀ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- точное значение суммы
  have hsum : ∀ k, ∑ j ∈ Finset.range k, ρ ^ j = (1 - ρ ^ k) / (1 - ρ) := by
    intro k
    rw [geom_sum_eq hne]
    field_simp
    ring
  -- суммарная граница
  have hb : ∀ k, pmfMean (T k) (fun x => ‖errK z d β e₀ k x‖ ^ 2)
      ≤ ρ ^ k * (∑ i, (e₀ i) ^ 2) + C * ((1 - ρ ^ k) / (1 - ρ)) := by
    intro k
    have h := kernel_tower_bound_sup T κ z d β γ σ e₀ hT hz hσ hγ hβ0 hβ1 k
    rw [hsum] at h
    convert h using 1
  -- C * (1 − ρ^k)/(1 − ρ) ≤ C/(1 − ρ)
  have hle : ∀ k, C * ((1 - ρ ^ k) / (1 - ρ)) ≤ C / (1 - ρ) := fun k => by
    have h1 : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
    have h2 : 0 < 1 - ρ := by linarith
    have : 0 ≤ C := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) h2.le
  -- ρ^k → 0, значит ρ^k * E₀ < ε в остатке
  have htend : Tendsto (fun k => ρ ^ k * (∑ i, (e₀ i) ^ 2)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_nonneg hρ0]; exact hρ1)
    simpa using h1.mul_const (∑ i, (e₀ i) ^ 2)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 htend) ε hε
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have hk' := hK k hk
  rw [Real.dist_eq, sub_zero, abs_lt] at hk'
  exact le_trans (hb k) (by nlinarith [hle k])

/-- **Оптимальный параметр Юнга для стационарного уровня башни.**
`F g = (A + B/g)/(1 − a(1+g))`, `a = (1−β)²`, `A = σ²+‖d‖²`, `B = ‖d‖²`.
Если `g*` — положительный корень `A·a·g² + 2·B·a·g + B(a−1) = 0`, то `F g* ≤ F g`
для всех `g > 0` с `a(1+g) < 1`. -/
theorem tower_floor_opt {a A B g s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hA : 0 < A) (hB : 0 < B)
    (hs0 : 0 < s) (hs : A * a * s ^ 2 + 2 * B * a * s + B * (a - 1) = 0)
    (hg0 : 0 < g) (hg : a * (1 + g) < 1) :
    (A + B / s) / (1 - a * (1 + s)) ≤ (A + B / g) / (1 - a * (1 + g)) := by
  have ha1' : 0 < 1 - a := sub_pos.mpr ha1
  have hAa : 0 < A * a := mul_pos hA ha0
  have hBa : 0 < B * a := mul_pos hB ha0
  have hSa : a * ((1 - a) / a) = 1 - a := by field_simp
  have hS0 : 0 < (1 - a) / a := div_pos ha1' ha0
  have hmono : ∀ u v, 0 ≤ u → u ≤ v →
      A * a * u ^ 2 + 2 * B * a * u + B * (a - 1)
        ≤ A * a * v ^ 2 + 2 * B * a * v + B * (a - 1) := by
    intro u v hu huv
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    have hv0 : 0 ≤ v := le_trans hu huv
    have hvu0 : 0 ≤ v + u := add_nonneg hv0 hu
    have hnn : 0 ≤ A * a * (v + u) + 2 * B * a :=
      add_nonneg (mul_nonneg hAa.le hvu0) (mul_nonneg (mul_nonneg (by norm_num) hB.le) ha0.le)
    have hprod := mul_nonneg hvu hnn
    have hprod' : (v - u) * (A * a * (v + u) + 2 * B * a)
        = A * a * v ^ 2 - A * a * u ^ 2 + 2 * B * a * v - 2 * B * a * u := by ring
    nlinarith
  have hPS : 0 < A * a * ((1 - a) / a) ^ 2 + 2 * B * a * ((1 - a) / a) + B * (a - 1) := by
    have h1 : A * ((1 - a) / a) * (a * ((1 - a) / a)) = A * ((1 - a) / a) * (1 - a) :=
      congrArg (fun t => A * ((1 - a) / a) * t) hSa
    have h2 : 2 * B * (a * ((1 - a) / a)) = 2 * B * (1 - a) := congrArg (fun t => 2 * B * t) hSa
    nlinarith
  -- s < S, иначе P s ≥ P S > 0
  have hlt : s < (1 - a) / a := by
    by_contra hcon
    have hge : (1 - a) / a ≤ s := le_of_not_gt hcon
    have := hmono ((1 - a) / a) s hS0.le hge
    nlinarith
  have hs1 : a * (1 + s) < 1 := by nlinarith [hSa]
  have hgs : 0 < 1 - a * (1 + g) := by linarith
  have hss : 0 < 1 - a * (1 + s) := by linarith
  have hkey : (A + B / s) * (1 - a * (1 + g)) * (g * s)
      = (A + B / g) * (1 - a * (1 + s)) * (g * s) - (g - s) ^ 2 * (A * a * s + B * a) := by
    have hgs0 : g * s ≠ 0 := mul_ne_zero (ne_of_gt hg0) (ne_of_gt hs0)
    field_simp
    nlinarith [hs]
  have hsq : 0 ≤ (g - s) ^ 2 * (A * a * s + B * a) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hAa.le hs0.le) hBa.le)
  have hgs0 : 0 < g * s := mul_pos hg0 hs0
  have hle : (A + B / s) * (1 - a * (1 + g)) * (g * s)
      ≤ (A + B / g) * (1 - a * (1 + s)) * (g * s) := by linarith
  have hle2 : (A + B / s) * (1 - a * (1 + g)) ≤ (A + B / g) * (1 - a * (1 + s)) :=
    le_of_mul_le_mul_left (by linarith [hle]) hgs0
  have hr : (A + B / g) / (1 - a * (1 + g)) * (1 - a * (1 + s))
      = (A + B / g) * (1 - a * (1 + s)) / (1 - a * (1 + g)) := div_mul_eq_mul_div _ _ _
  refine (div_le_iff₀ hss).2 ?_
  rw [hr]
  exact (le_div_iff₀ hgs).2 (by nlinarith [hle2])

/-- Положительный корень `A·a·s² + 2B·a·s + B(a−1) = 0` меньше `(1−a)/a`. -/
theorem tower_floor_root_lt {a A B s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hA : 0 < A) (hB : 0 < B)
    (hs0 : 0 < s) (hs : A * a * s ^ 2 + 2 * B * a * s + B * (a - 1) = 0) :
    s < (1 - a) / a := by
  have hAa : 0 < A * a := mul_pos hA ha0
  have hBa : 0 < B * a := mul_pos hB ha0
  have hSa : a * ((1 - a) / a) = 1 - a := by field_simp
  have hS0 : 0 < (1 - a) / a := div_pos (sub_pos.mpr ha1) ha0
  have hmono : ∀ u v, 0 ≤ u → u ≤ v →
      A * a * u ^ 2 + 2 * B * a * u + B * (a - 1)
        ≤ A * a * v ^ 2 + 2 * B * a * v + B * (a - 1) := by
    intro u v hu huv
    have hv0 : 0 ≤ v := le_trans hu huv
    have hvu0 : 0 ≤ v + u := add_nonneg hv0 hu
    have hnn : 0 ≤ A * a * (v + u) + 2 * B * a :=
      add_nonneg (mul_nonneg hAa.le hvu0) (mul_nonneg (mul_nonneg (by norm_num) hB.le) ha0.le)
    have hprod := mul_nonneg (sub_nonneg.mpr huv) hnn
    have hprod' : (v - u) * (A * a * (v + u) + 2 * B * a)
        = A * a * v ^ 2 - A * a * u ^ 2 + 2 * B * a * v - 2 * B * a * u := by ring
    nlinarith
  have hPS : 0 < A * a * ((1 - a) / a) ^ 2 + 2 * B * a * ((1 - a) / a) + B * (a - 1) := by
    have h1 : A * ((1 - a) / a) * (a * ((1 - a) / a)) = A * ((1 - a) / a) * (1 - a) :=
      congrArg (fun t => A * ((1 - a) / a) * t) hSa
    have h2 : 2 * B * (a * ((1 - a) / a)) = 2 * B * (1 - a) := congrArg (fun t => 2 * B * t) hSa
    nlinarith
  by_contra hcon
  have hge : (1 - a) / a ≤ s := le_of_not_gt hcon
  have := hmono ((1 - a) / a) s hS0.le hge
  nlinarith

/-- **Башня с оптимальным параметром Юнга.** `γ*` — положительный корень
`A·a·γ² + 2B·a·γ + B(a−1) = 0`, где `a = (1−β)²`, `A = σ² + ‖d‖²`, `B = ‖d‖² > 0`:
стационарный уровень башни не превосходит `(A + B/γ*)/(1 − a(1+γ*)) + ε`. -/
theorem kernel_tower_bound_opt {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : Fin n → ℝ) (β σ γ : ℝ) (e₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hz : ∀ (k : ℕ) (s : Fin k → α) (i : Fin n), pmfMean (κ k s) (fun a => z a k s i) = 0)
    (hσ : ∀ (k : ℕ) (s : Fin k → α), pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2) ≤ σ ^ 2)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < ∑ i, (d i) ^ 2)
    (hopt : (σ ^ 2 + ∑ i, (d i) ^ 2) * (1 - β) ^ 2 * γ ^ 2
      + 2 * (∑ i, (d i) ^ 2) * (1 - β) ^ 2 * γ + (∑ i, (d i) ^ 2) * ((1 - β) ^ 2 - 1) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      pmfMean (T k) (fun x => ‖errK z d β e₀ k x‖ ^ 2)
        ≤ (σ ^ 2 + ∑ i, (d i) ^ 2 + (∑ i, (d i) ^ 2) / γ)
            / (1 - (1 - β) ^ 2 * (1 + γ)) + ε := by
  classical
  have hβ1' : β ≤ 1 := le_of_lt hβ1
  have ha0 : 0 < (1 - β) ^ 2 := pow_pos (sub_pos.mpr hβ1) 2
  have hprod : 0 < β * (2 - β) := mul_pos hβ0 (by linarith)
  have ha1 : (1 - β) ^ 2 < 1 := by nlinarith [sq_nonneg (1 - β)]
  have hA : 0 < σ ^ 2 + ∑ i, (d i) ^ 2 := lt_of_lt_of_le hB (by linarith [sq_nonneg σ])
  have hβ1' : β ≤ 1 := le_of_lt hβ1
  -- оптимальность γ: F γ ≤ F (1/γ') для сравнения не нужна; напрямую limit_bound
  -- нужно только ρ < 1, что следует из tower_floor_opt-леммы о корне: γ < (1−a)/a
  have hroot : (σ ^ 2 + ∑ i, (d i) ^ 2) * (1 - β) ^ 2 * γ ^ 2
      + 2 * (∑ i, (d i) ^ 2) * (1 - β) ^ 2 * γ + (∑ i, (d i) ^ 2) * ((1 - β) ^ 2 - 1) = 0 := hopt
  have hρ : (1 + γ) * (1 - β) ^ 2 < 1 := by
    have := tower_floor_root_lt ha0 ha1 hA hB hγ hroot
    have hd : (1 - β) ^ 2 ≠ 0 := ne_of_gt ha0
    rw [lt_div_iff₀ ha0] at this
    nlinarith
  have h := kernel_tower_limit_bound T κ z d β γ σ e₀ hT hz hσ hγ hβ0.le hβ1' hρ ε hε
  -- привести C/(1−ρ) к виду (A + B/γ)/(1 − a(1+γ))
  have hC : σ ^ 2 + (1 + 1 / γ) * ∑ i, (d i) ^ 2
      = σ ^ 2 + ∑ i, (d i) ^ 2 + (∑ i, (d i) ^ 2) / γ := by ring
  rw [hC] at h
  convert h using 1 <;> ring

/-- Рекурсия с переменным источником: `V (k+1) ≤ ρ V k + C k` ⇒
`V k ≤ ρ^k V 0 + Σ_{j<k} ρ^(k−1−j) · C j`. -/
theorem geom_rec_bound_var (ρ : ℝ) (V C : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hstep : ∀ k, V (k + 1) ≤ ρ * V k + C k) (k : ℕ) :
    V k ≤ ρ ^ k * V 0 + ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * C j := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc V (k + 1) ≤ ρ * V k + C k := hstep k
        _ ≤ ρ * (ρ ^ k * V 0 + ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * C j) + C k :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ) le_rfl
        _ = ρ ^ (k + 1) * V 0 + ∑ j ∈ Finset.range (k + 1), ρ ^ (k - j) * C j := by
          have hshift : ρ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * C j
              = ∑ j ∈ Finset.range k, ρ ^ (k - j) * C j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            have hj' : j < k := Finset.mem_range.mp hj
            have e1 : k - 1 - j + 1 = k - j := by omega
            rw [← mul_assoc, ← pow_succ', e1]
          rw [Finset.sum_range_succ, mul_add, hshift, add_assoc, show ρ ^ (k - k : ℕ) = 1 by simp,
            ← mul_assoc, ← pow_succ', one_mul]

/-- Ядровая башня с переменным по шагам смещением `d k`. -/
def errKv {α : Type} {n : ℕ} (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : ℕ → Fin n → ℝ)
    (β : ℝ) (e₀ : Fin n → ℝ) : (k : ℕ) → (Fin k → α) → Fin n → ℝ
  | 0, _ => e₀
  | k + 1, x => (1 - β) • errKv z d β e₀ k (x ∘ Fin.succ) + z (x 0) k (x ∘ Fin.succ) + d k

/-- **Многошаговая условная башня с переменным смещением.** -/
theorem kernel_tower_bound_var {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : ℕ → Fin n → ℝ) (β γ : ℝ)
    (σ : ℕ → ℝ) (e₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hz : ∀ (k : ℕ) (s : Fin k → α) (i : Fin n), pmfMean (κ k s) (fun a => z a k s i) = 0)
    (hσ : ∀ (k : ℕ) (s : Fin k → α), pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2) ≤ (σ k) ^ 2)
    (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ) :
    pmfMean (T k) (fun x => ∑ i, (errKv z d β e₀ k x i) ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (e₀ i) ^ 2)
        + ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
            * ((σ j) ^ 2 + (1 + 1 / γ) * ∑ i, (d j i) ^ 2) := by
  classical
  set ρ : ℝ := (1 + γ) * (1 - β) ^ 2 with hρ
  set C : ℕ → ℝ := fun j => (σ j) ^ 2 + (1 + 1 / γ) * ∑ i, (d j i) ^ 2 with hC
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) (sq_nonneg _)
  have hstep : ∀ k, pmfMean (T (k + 1)) (fun x => ∑ i, (errKv z d β e₀ (k + 1) x i) ^ 2)
      ≤ ρ * pmfMean (T k) (fun s => ∑ i, (errKv z d β e₀ k s i) ^ 2) + C k := by
    intro k
    have hdef : ∀ (a : α) (s : Fin k → α), errKv z d β e₀ (k + 1) (Fin.cons a s)
        = (1 - β) • errKv z d β e₀ k s + z a k s + d k := by
      intro a s
      simp only [errKv, Fin.cons_zero, Fin.cons_comp_succ]
    rw [hT k]
    rw [show pmfMean ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
          (fun x => ∑ i, (errKv z d β e₀ (k + 1) x i) ^ 2)
        = pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => ∑ i, (errKv z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2)) from
      tower_step k (T k) ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s))) (κ k) rfl _]
    have hexp : (fun s : Fin k → α => pmfMean (κ k s) (fun a => ∑ i, (errKv z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2))
        = (fun s => pmfMean (κ k s) (fun a => ∑ i, (((1 - β) • errKv z d β e₀ k s + z a k s + d k) i) ^ 2)) := by
      funext s
      exact congrArg _ (funext fun a => by rw [hdef a s])
    rw [hexp]
    have hb := errD_step_bound_kernel (T k) (κ k) (errKv z d β e₀ k) (fun a s => z a k s) (d k) β γ
      (fun s i => hz k s i) hγ hβ0 hβ1
    rw [add_assoc] at hb
    have hnoise : pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2)) ≤ (σ k) ^ 2 := by
      have hle : ∀ s ∈ (T k).support,
          (fun s => pmfMean (κ k s) (fun a => ∑ i, (z a k s i) ^ 2)) s ≤ (fun _ => (σ k) ^ 2) s :=
        fun s _ => hσ k s
      have hm := pmfMean_mono (T k) hle
      rw [pmfMean_const] at hm
      exact hm
    linarith
  have hV0 : pmfMean (T 0) (fun x => ∑ i, (errKv z d β e₀ 0 x i) ^ 2) = ∑ i, (e₀ i) ^ 2 := by
    have he : (fun x : Fin 0 → α => ∑ i, (errKv z d β e₀ 0 x i) ^ 2) = (fun _ => ∑ i, (e₀ i) ^ 2) := by
      funext x
      simp [errKv]
    rw [he, pmfMean_const]
  have hmain := geom_rec_bound_var ρ (fun k => pmfMean (T k) (fun x => ∑ i, (errKv z d β e₀ k x i) ^ 2)) C
    hρ0 hstep k
  rw [hV0] at hmain
  convert hmain using 1 <;> ring

/-- Координатное неравенство Юнга для сумм квадратов. -/
theorem sq_sum_young {n : ℕ} (γ : ℝ) (a b : Fin n → ℝ) (hγ : 0 < γ) :
    ∑ i, (a i + b i) ^ 2 ≤ (1 + γ) * ∑ i, (a i) ^ 2 + (1 + 1 / γ) * ∑ i, (b i) ^ 2 := by
  have h : ∀ i, (a i + b i) ^ 2 ≤ (1 + γ) * (a i) ^ 2 + (1 + 1 / γ) * (b i) ^ 2 := by
    intro i
    have h0 : 0 ≤ (γ * a i - b i) ^ 2 := sq_nonneg _
    have hinv : γ * (1 / γ) = 1 := by field_simp
    nlinarith [mul_nonneg hγ.le (sq_nonneg (b i))]
  calc ∑ i, (a i + b i) ^ 2 ≤ ∑ i, ((1 + γ) * (a i) ^ 2 + (1 + 1 / γ) * (b i) ^ 2) :=
        Finset.sum_le_sum fun i _ => h i
    _ = (1 + γ) * ∑ i, (a i) ^ 2 + (1 + 1 / γ) * ∑ i, (b i) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Шаг башни без центрирования.** Для произвольного возмущения `w a s`:
`E_s E_a‖(1−β)e(s) + w‖² ≤ (1+γ)(1−β)² E‖e‖² + (1+1/γ) E‖w‖²`. -/
theorem tower_step_gen_sq {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    {S : Type} [Fintype S] (p : PMF S) (q : S → PMF α)
    (E : S → Fin n → ℝ) (w : α → S → Fin n → ℝ) (β γ : ℝ) (hγ : 0 < γ) :
    pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + w a s) i) ^ 2))
      ≤ (1 + γ) * (1 - β) ^ 2 * pmfMean p (fun s => ∑ i, (E s i) ^ 2)
        + (1 + 1 / γ) * pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (w a s i) ^ 2)) := by
  classical
  have hpt : ∀ s, pmfMean (q s) (fun a => ∑ i, (((1 - β) • E s + w a s) i) ^ 2)
      ≤ (1 + γ) * (1 - β) ^ 2 * (∑ i, (E s i) ^ 2)
        + (1 + 1 / γ) * pmfMean (q s) (fun a => ∑ i, (w a s i) ^ 2) := by
    intro s
    have h1 : ∀ a ∈ (q s).support,
        (fun a => ∑ i, (((1 - β) • E s + w a s) i) ^ 2) a
          ≤ (fun a => (1 + γ) * ((1 - β) ^ 2 * ∑ i, (E s i) ^ 2) + (1 + 1 / γ) * ∑ i, (w a s i) ^ 2) a := by
      intro a _
      have hY := sq_sum_young γ (fun i => (1 - β) * E s i) (fun i => w a s i) hγ
      simp only [mul_pow, ← Finset.mul_sum] at hY
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hY
    have hm := pmfMean_mono (q s) h1
    rw [pmfMean_add, pmfMean_const_mul, pmfMean_const, pmfMean_const_mul] at hm
    convert hm using 1 <;> ring
  have hm := pmfMean_mono p (fun s _ => hpt s)
  rw [pmfMean_add, pmfMean_const_mul, pmfMean_const_mul] at hm
  exact hm


/-- **Башня без центрирования.** Возмущение `z a k s + d k` произвольно (шум и смещение
не разделены): `E‖e_k‖² ≤ ρ^k‖e₀‖² + (1+1/γ)·Σ_{j<k} ρ^(k−1−j)·E‖z_j + d_j‖²`,
`ρ = (1+γ)(1−β)²`. -/
theorem kernel_tower_bound_gen {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : ℕ → Fin n → ℝ) (β γ : ℝ) (e₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hγ : 0 < γ) (k : ℕ) :
    pmfMean (T k) (fun x => ∑ i, (errKv z d β e₀ k x i) ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (e₀ i) ^ 2)
        + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
            * pmfMean (T j) (fun s => pmfMean (κ j s) (fun a => ∑ i, (z a j s i + d j i) ^ 2)) := by
  classical
  set ρ : ℝ := (1 + γ) * (1 - β) ^ 2 with hρ
  set C : ℕ → ℝ := fun j => (1 + 1 / γ) * pmfMean (T j) (fun s =>
    pmfMean (κ j s) (fun a => ∑ i, (z a j s i + d j i) ^ 2)) with hC
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) (sq_nonneg _)
  have hstep : ∀ k, pmfMean (T (k + 1)) (fun x => ∑ i, (errKv z d β e₀ (k + 1) x i) ^ 2)
      ≤ ρ * pmfMean (T k) (fun s => ∑ i, (errKv z d β e₀ k s i) ^ 2) + C k := by
    intro k
    have hdef : ∀ (a : α) (s : Fin k → α), errKv z d β e₀ (k + 1) (Fin.cons a s)
        = (1 - β) • errKv z d β e₀ k s + z a k s + d k := by
      intro a s
      simp only [errKv, Fin.cons_zero, Fin.cons_comp_succ]
    rw [hT k]
    rw [show pmfMean ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
          (fun x => ∑ i, (errKv z d β e₀ (k + 1) x i) ^ 2)
        = pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => ∑ i, (errKv z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2)) from
      tower_step k (T k) ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s))) (κ k) rfl _]
    have hexp : (fun s : Fin k → α => pmfMean (κ k s) (fun a => ∑ i, (errKv z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2))
        = (fun s => pmfMean (κ k s) (fun a => ∑ i, (((1 - β) • errKv z d β e₀ k s + z a k s + d k) i) ^ 2)) := by
      funext s
      exact congrArg _ (funext fun a => by rw [hdef a s])
    rw [hexp]
    have hb := tower_step_gen_sq (T k) (κ k) (errKv z d β e₀ k) (fun a s => z a k s + d k) β γ hγ
    convert hb using 1 <;> simp [add_assoc] <;> ring
  have hV0 : pmfMean (T 0) (fun x => ∑ i, (errKv z d β e₀ 0 x i) ^ 2) = ∑ i, (e₀ i) ^ 2 := by
    have he : (fun x : Fin 0 → α => ∑ i, (errKv z d β e₀ 0 x i) ^ 2) = (fun _ => ∑ i, (e₀ i) ^ 2) := by
      funext x
      simp [errKv]
    rw [he, pmfMean_const]
  have hV0 := hV0
  have hmain := geom_rec_bound_var ρ (fun k => pmfMean (T k) (fun x => ∑ i, (errKv z d β e₀ k x i) ^ 2)) C
    hρ0 hstep k
  rw [hV0] at hmain
  refine le_trans hmain ?_
  rw [Finset.mul_sum]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact le_of_eq (by rw [hC]; ring)

/-- Момент STORM на истории батчей: `d (t+1) = gNew (x 0) + (1−β)(d t − gOld (x 0))`. -/
def stormHist {α : Type} (gNew gOld : α → Fin n → ℝ) (β : ℝ) (d₀ : Fin n → ℝ) :
    (k : ℕ) → (Fin k → α) → Fin n → ℝ
  | 0, _ => d₀
  | k + 1, x => gNew (x 0) + (1 - β) • (stormHist gNew gOld β d₀ k (x ∘ Fin.succ) - gOld (x 0))

/-- **Мост STORM ↔ башня.** Ошибка момента относительно `F k` — это `errKv` с
`z a = gNew a − (1−β)•gOld a` и `d k = (1−β)•F k − F (k+1)`. -/
theorem stormHist_eq_errKv {α : Type} (gNew gOld : α → Fin n → ℝ) (F : ℕ → Fin n → ℝ)
    (β : ℝ) (d₀ : Fin n → ℝ) (k : ℕ) (x : Fin k → α) :
    stormHist gNew gOld β d₀ k x - F k
      = errKv (fun a _ _ => gNew a - (1 - β) • gOld a) (fun k => (1 - β) • F k - F (k + 1))
          β (d₀ - F 0) k x := by
  induction k with
  | zero => simp [stormHist, errKv]
  | succ k ih =>
      refine Fin.consCases ?_ x
      clear x
      intro a s
      simp only [stormHist, errKv, Fin.cons_zero, Fin.cons_comp_succ]
      rw [← ih s]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring


/-- **Стохастическая граница STORM.** В ядровой башне батчей:
`E‖d_k − F k‖² ≤ ρ^k‖d₀ − F 0‖² + (1+1/γ)·Σ_{j<k} ρ^(k−1−j)·E‖gNew − (1−β)gOld + (1−β)F j − F (j+1)‖²`,
`ρ = (1+γ)(1−β)²`. -/
theorem stormHist_bound {α : Type} [Fintype α] [DecidableEq α]
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (gNew gOld : α → Fin n → ℝ) (F : ℕ → Fin n → ℝ) (β γ : ℝ) (d₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hγ : 0 < γ) (k : ℕ) :
    pmfMean (T k) (fun x => ∑ i, (stormHist gNew gOld β d₀ k x - F k) i ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (d₀ - F 0) i ^ 2)
        + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
            * pmfMean (T j) (fun s => pmfMean (κ j s) (fun a => ∑ i,
                (gNew a - (1 - β) • gOld a + ((1 - β) • F j - F (j + 1))) i ^ 2)) := by
  classical
  have h := kernel_tower_bound_gen T κ (fun a _ _ => gNew a - (1 - β) • gOld a)
    (fun j => (1 - β) • F j - F (j + 1)) β γ (d₀ - F 0) hT hγ k
  have heq : (fun x => ∑ i, (errKv (fun a _ _ => gNew a - (1 - β) • gOld a)
      (fun j => (1 - β) • F j - F (j + 1)) β (d₀ - F 0) k x) i ^ 2)
      = (fun x => ∑ i, (stormHist gNew gOld β d₀ k x - F k) i ^ 2) := by
    funext x
    rw [stormHist_eq_errKv gNew gOld F β d₀ k x]
  rw [heq] at h
  simpa only [Pi.add_apply] using h

/-- **Разложение шум/смещение (bias–variance).** Для случайного вектора `w` со средним `m`:
`E‖w‖² ≤ (1+γ)·E‖w − m‖² + (1+1/γ)·‖m‖²`. -/
theorem pmfMean_bias_variance {α : Type} [Fintype α] (p : PMF α) (w : α → Fin n → ℝ) (γ : ℝ)
    (hγ : 0 < γ) :
    pmfMean p (fun a => ∑ i, (w a i) ^ 2)
      ≤ (1 + γ) * pmfMean p (fun a => ∑ i, (w a i - pmfMean p (fun a => w a i)) ^ 2)
        + (1 + 1 / γ) * ∑ i, (pmfMean p (fun a => w a i)) ^ 2 := by
  classical
  have hpt : ∀ a ∈ p.support,
      (fun a => ∑ i, (w a i) ^ 2) a ≤ (fun a => (1 + γ) * (∑ i, (w a i - pmfMean p (fun a => w a i)) ^ 2)
        + (1 + 1 / γ) * ∑ i, (pmfMean p (fun a => w a i)) ^ 2) a := by
    intro a _
    have h := sq_sum_young γ (fun i => w a i - pmfMean p (fun a => w a i))
      (fun i => pmfMean p (fun a => w a i)) hγ
    have he : ∀ i, (w a i - pmfMean p (fun a => w a i)) + pmfMean p (fun a => w a i) = w a i := by
      intro i; ring
    simp only [he] at h
    exact h
  have hm := pmfMean_mono p hpt
  rw [pmfMean_add, pmfMean_const_mul, pmfMean_const_mul, pmfMean_const] at hm
  exact hm

/-- **Расщеплённый источник башни.** Если на шаге `j` возмущение `w` имеет условную
дисперсию `≤ σ²` и условное среднее с нормой `≤ B`, то `E‖w‖² ≤ (1+γ')σ² + (1+1/γ')B`. -/
theorem tower_source_split {α : Type} [Fintype α] [DecidableEq α] {S : Type} [Fintype S]
    (p : PMF S) (q : S → PMF α) (w : α → S → Fin n → ℝ) (σ B γ : ℝ) (hγ : 0 < γ)
    (hz : ∀ s ∈ p.support, pmfMean (q s) (fun a => ∑ i, (w a s i - pmfMean (q s) (fun a => w a s i)) ^ 2) ≤ σ ^ 2)
    (hb : ∀ s ∈ p.support, ∑ i, (pmfMean (q s) (fun a => w a s i)) ^ 2 ≤ B) :
    pmfMean p (fun s => pmfMean (q s) (fun a => ∑ i, (w a s i) ^ 2))
      ≤ (1 + γ) * σ ^ 2 + (1 + 1 / γ) * B := by
  classical
  have hpt : ∀ s ∈ p.support,
      pmfMean (q s) (fun a => ∑ i, (w a s i) ^ 2)
        ≤ (1 + γ) * σ ^ 2 + (1 + 1 / γ) * B := by
    intro s hs
    exact le_trans (pmfMean_bias_variance (q s) (fun a => w a s) γ hγ)
      (add_le_add (mul_le_mul_of_nonneg_left (hz s hs) (by linarith))
        (mul_le_mul_of_nonneg_left (hb s hs) (by positivity)))
  have hm := pmfMean_mono p hpt
  rw [pmfMean_const] at hm
  exact hm

/-- **STORM: шум + дрейф.** Если условная дисперсия разности батчей `≤ σ²`, а условное среднее
возмущения `w = (gNew − (1−β)gOld) + (1−β)F j − F (j+1)` имеет норму `≤ β·D j`, то
`E‖d_k − F k‖² ≤ ρ^k‖d₀ − F 0‖² + (1+1/γ)·Σ ρ^(k−1−j)·[(1+γ')σ² + (1+1/γ')β²D j²]`. -/
theorem stormHist_bound_noise_drift {α : Type} [Fintype α] [DecidableEq α]
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (gNew gOld : α → Fin n → ℝ) (F : ℕ → Fin n → ℝ) (β γ γ' σ : ℝ) (D : ℕ → ℝ) (d₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hγ : 0 < γ) (hγ' : 0 < γ') (hσ : 0 ≤ σ) (hβ0 : 0 ≤ β)
    (hz : ∀ (j : ℕ) (s : Fin j → α), pmfMean (κ j s) (fun a => ∑ i,
        ((gNew a - (1 - β) • gOld a) i - pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)) ^ 2) ≤ σ ^ 2)
    (hb : ∀ (j : ℕ) (s : Fin j → α), ∑ i, (pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)
        + ((1 - β) • F j - F (j + 1)) i) ^ 2 ≤ (β * D j) ^ 2) (k : ℕ) :
    pmfMean (T k) (fun x => ∑ i, (stormHist gNew gOld β d₀ k x - F k) i ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (d₀ - F 0) i ^ 2)
        + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
            * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2) := by
  classical
  refine le_trans (stormHist_bound T κ gNew gOld F β γ d₀ hT hγ k) ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- источник шага j: w = Δ + c, Δ = gNew − (1−β)gOld, c = (1−β)F j − F(j+1) (константа по a)
  have hmean : ∀ (s : Fin j → α) (i : Fin n),
      pmfMean (κ j s) (fun a => ((gNew a - (1 - β) • gOld a) + ((1 - β) • F j - F (j + 1))) i)
        = pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i) + ((1 - β) • F j - F (j + 1)) i := by
    intro s i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [pmfMean_add, pmfMean_const]
  have hcent : ∀ (s : Fin j → α) (a : α) (i : Fin n),
      ((gNew a - (1 - β) • gOld a) + ((1 - β) • F j - F (j + 1))) i
          - pmfMean (κ j s) (fun b => ((gNew b - (1 - β) • gOld b) + ((1 - β) • F j - F (j + 1))) i)
        = (gNew a - (1 - β) • gOld a) i - pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i) := by
    intro s a i
    rw [hmean s i]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hs := tower_source_split (T j) (κ j)
    (fun a s => (gNew a - (1 - β) • gOld a) + ((1 - β) • F j - F (j + 1))) σ ((β * D j) ^ 2) γ' hγ'
    (fun s _ => by simpa only [hcent] using hz j s)
    (fun s _ => by simpa only [hmean] using hb j s)
  simpa only [Pi.add_apply] using hs

/-- Раскрытие `‖u + v‖²` и `‖u − v‖²`. -/
theorem sq_sum_add_sub (u v : Fin n → ℝ) :
    (∑ i, (u i + v i) ^ 2) = (∑ i, (u i) ^ 2) + 2 * (∑ i, u i * v i) + (∑ i, (v i) ^ 2) ∧
    (∑ i, (u i - v i) ^ 2) = (∑ i, (u i) ^ 2) - 2 * (∑ i, u i * v i) + (∑ i, (v i) ^ 2) := by
  constructor
  · conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- **Спуск с ошибкой момента.** Если `f` удовлетворяет descent-лемме с константой `L`
и `L·η ≤ 1`, то шаг вдоль `g w + e` (оценка градиента с ошибкой `e`) даёт
`f(w − η(g+e)) ≤ f w − (η/2)‖g‖² + (η/2)‖e‖²`. -/
theorem momentum_descent_step (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ)
    (L η : ℝ) (w e : Fin n → ℝ) (hL : 0 ≤ L) (hη : 0 ≤ η) (hLη : L * η ≤ 1)
    (hsm : ∀ (w v : Fin n → ℝ), f (w - η • v) ≤ f w - η * (∑ i, g w i * v i)
      + (L * η ^ 2 / 2) * (∑ i, (v i) ^ 2)) :
    f (w - η • (g w + e)) ≤ f w - (η / 2) * (∑ i, (g w i) ^ 2) + (η / 2) * (∑ i, (e i) ^ 2) := by
  have hs := hsm w (g w + e)
  obtain ⟨h1, h2⟩ := sq_sum_add_sub (g w) e
  have h1' : 0 ≤ (∑ i, (g w i) ^ 2) + 2 * (∑ i, g w i * e i) + (∑ i, (e i) ^ 2) := by
    rw [← h1]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2' : 0 ≤ (∑ i, (g w i) ^ 2) - 2 * (∑ i, g w i * e i) + (∑ i, (e i) ^ 2) := by
    rw [← h2]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ η - L * η ^ 2 := by nlinarith
  have hmul1 := mul_nonneg hc h1'
  have hmul2 := mul_nonneg hc h2'
  have hdotg : (∑ i, g w i * (g w i + e i)) = (∑ i, (g w i) ^ 2) + (∑ i, g w i * e i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [Pi.add_apply] at hs
  rw [hdotg, h1] at hs
  have hnn : 0 ≤ L * η ^ 2 := mul_nonneg hL (sq_nonneg _)
  nlinarith [hs, hmul1, hmul2]

/-- **Телескоп спуска.** Если `V (k+1) + c·G k ≤ V k + c·E k`, `V K ≥ 0`, `c > 0`, то
`Σ_{k<K} G k ≤ V 0 / c + Σ_{k<K} E k`. -/
theorem descent_telescope (V G E : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hstep : ∀ k, V (k + 1) + c * G k ≤ V k + c * E k) (hV : ∀ k, 0 ≤ V k) (K : ℕ) :
    ∑ k ∈ Finset.range K, G k ≤ V 0 / c + ∑ k ∈ Finset.range K, E k := by
  have key : ∀ K, c * (∑ k ∈ Finset.range K, G k) + V K ≤ V 0 + c * (∑ k ∈ Finset.range K, E k) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
        have hs := hstep K
        simp only [Finset.sum_range_succ] at ⊢ ih
        have := hstep K
        nlinarith [this]
  have hk := key K
  have hV0 := hV K
  rw [← sub_le_iff_le_add]
  have h1 : c * ((∑ k ∈ Finset.range K, G k) - (∑ k ∈ Finset.range K, E k)) ≤ V 0 := by
    have : c * ((∑ k ∈ Finset.range K, G k) - (∑ k ∈ Finset.range K, E k))
        = c * (∑ k ∈ Finset.range K, G k) - c * (∑ k ∈ Finset.range K, E k) := by ring
    rw [this]
    nlinarith
  have hdiv : V 0 / c * c = V 0 := by field_simp
  nlinarith

/-- **Спуск в ожидании по историям.** Если на каждой истории точечно
`F_{k+1}(a·s) ≤ F_k(s) − c·G k s + c·E k s`, `F ≥ f*`, `c > 0`, то в ядровой башне
`Σ_{k<K} E[G k] ≤ (E[F 0] − f*)/c + Σ_{k<K} E[E k]`. -/
theorem expected_descent {α : Type} [Fintype α] [DecidableEq α]
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (F G E : (k : ℕ) → (Fin k → α) → ℝ) (c fstar : ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hc : 0 < c) (hmin : ∀ (k : ℕ) (s : Fin k → α), fstar ≤ F k s)
    (hstep : ∀ (k : ℕ) (s : Fin k → α) (a : α), F (k + 1) (Fin.cons a s) ≤ F k s - c * G k s + c * E k s)
    (K : ℕ) :
    ∑ k ∈ Finset.range K, pmfMean (T k) (G k)
      ≤ (pmfMean (T 0) (F 0) - fstar) / c + ∑ k ∈ Finset.range K, pmfMean (T k) (E k) := by
  classical
  set V : ℕ → ℝ := fun k => pmfMean (T k) (F k) - fstar with hV
  have hV0 : ∀ k, 0 ≤ V k := by
    intro k
    have hm := pmfMean_mono (T k) (f := fun _ => fstar) (g := F k) (fun s _ => hmin k s)
    rw [pmfMean_const] at hm
    exact sub_nonneg.mpr hm
  have hs : ∀ k, V (k + 1) + c * pmfMean (T k) (G k) ≤ V k + c * pmfMean (T k) (E k) := by
    intro k
    dsimp only [V] at ⊢
    have hlin : pmfMean (T k) (fun s => F k s - c * G k s + c * E k s)
        = pmfMean (T k) (F k) - c * pmfMean (T k) (G k) + c * pmfMean (T k) (E k) := by
      rw [pmfMean_add, pmfMean_sub, pmfMean_const_mul, pmfMean_const_mul]
    have hpt : ∀ s ∈ (T k).support,
        pmfMean (κ k s) (fun a => F (k + 1) (Fin.cons a s)) ≤ F k s - c * G k s + c * E k s := by
      intro s _
      have hm := pmfMean_mono (κ k s) (f := fun a => F (k + 1) (Fin.cons a s))
        (g := fun a => F k s - c * G k s + c * E k s) (fun a _ => hstep k s a)
      rw [pmfMean_const] at hm
      exact hm
    have hm := pmfMean_mono (T k) hpt
    rw [hlin] at hm
    rw [hT k]
    rw [show pmfMean ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s))) (F (k + 1))
        = pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => F (k + 1) (Fin.cons a s))) from
      tower_step k (T k) ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s))) (κ k) rfl _]
    nlinarith
  have ht := descent_telescope V (fun k => pmfMean (T k) (G k)) (fun k => pmfMean (T k) (E k)) c hc hs hV0 K
  dsimp only [V] at ht
  exact ht

/-- Возмущение момента STORM относительно историей-зависимого `F`. -/
def stormW {α : Type} (gNew gOld : α → Fin n → ℝ) (F : (k : ℕ) → (Fin k → α) → Fin n → ℝ)
    (β : ℝ) : (a : α) → (k : ℕ) → (Fin k → α) → Fin n → ℝ :=
  fun a k s => gNew a - (1 - β) • gOld a + (1 - β) • F k s - F (k + 1) (Fin.cons a s)

/-- **Мост STORM ↔ башня (общий `F` по историям).** -/
theorem stormHist_eq_errKv_gen {α : Type} (gNew gOld : α → Fin n → ℝ)
    (F : (k : ℕ) → (Fin k → α) → Fin n → ℝ) (β : ℝ) (d₀ : Fin n → ℝ) (k : ℕ) (x : Fin k → α)
    (x₀ : Fin 0 → α) :
    stormHist gNew gOld β d₀ k x - F k x
      = errKv (stormW gNew gOld F β) (fun _ => 0) β (d₀ - F 0 x₀) k x := by
  induction k with
  | zero =>
      simp [stormHist, errKv, Subsingleton.elim x x₀]
  | succ k ih =>
      refine Fin.consCases ?_ x
      clear x
      intro a s
      simp only [stormHist, errKv, stormW, Fin.cons_zero, Fin.cons_comp_succ]
      rw [← ih s]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
      ring

/-- **STORM с шумом и дрейфом, `F` по историям.** -/
theorem stormHist_bound_noise_drift_gen {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (gNew gOld : α → Fin n → ℝ) (F : (k : ℕ) → (Fin k → α) → Fin n → ℝ)
    (β γ γ' σ : ℝ) (D : ℕ → ℝ) (d₀ : Fin n → ℝ) (x₀ : Fin 0 → α)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hγ : 0 < γ) (hγ' : 0 < γ') (hσ : 0 ≤ σ)
    (hFa : ∀ (k : ℕ) (s : Fin k → α) (a b : α), F (k + 1) (Fin.cons a s) = F (k + 1) (Fin.cons b s))
    (hz : ∀ (j : ℕ) (s : Fin j → α), pmfMean (κ j s) (fun a => ∑ i,
        ((gNew a - (1 - β) • gOld a) i - pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)) ^ 2) ≤ σ ^ 2)
    (hb : ∀ (j : ℕ) (s : Fin j → α) (a : α), ∑ i, (pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)
        + ((1 - β) • F j s - F (j + 1) (Fin.cons a s)) i) ^ 2 ≤ (β * D j) ^ 2) (k : ℕ) :
    pmfMean (T k) (fun x => ∑ i, (stormHist gNew gOld β d₀ k x - F k x) i ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * (∑ i, (d₀ - F 0 (x₀)) i ^ 2)
        + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
            * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2) := by
  classical
  have h := kernel_tower_bound_gen T κ (stormW gNew gOld F β) (fun _ => 0) β γ (d₀ - F 0 (x₀)) hT hγ k
  have heq : (fun x => ∑ i, (errKv (stormW gNew gOld F β) (fun _ => 0) β (d₀ - F 0 (x₀)) k x) i ^ 2)
      = (fun x => ∑ i, (stormHist gNew gOld β d₀ k x - F k x) i ^ 2) := by
    funext x
    rw [stormHist_eq_errKv_gen gNew gOld F β d₀ k x x₀]
  rw [heq] at h
  simp only [Pi.zero_apply, add_zero] at h
  refine le_trans h ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hmean : ∀ (s : Fin j → α) (a : α) (i : Fin n),
      pmfMean (κ j s) (fun b => (stormW gNew gOld F β b j s) i)
        = pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)
          + ((1 - β) • F j s - F (j + 1) (Fin.cons a s)) i := by
    intro s a i
    simp only [stormW, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (fun b : α => gNew b i - (1 - β) * gOld b i + (1 - β) * F j s i - F (j + 1) (Fin.cons b s) i)
        = (fun b => gNew b i - (1 - β) * gOld b i + (1 - β) * F j s i) - (fun _ => F (j + 1) (Fin.cons a s) i) from by
      funext b
      rw [hFa j s b a]
      simp]
    show pmfMean (κ j s) (fun b => gNew b i - (1 - β) * gOld b i + (1 - β) * F j s i
        - F (j + 1) (Fin.cons a s) i) = _
    simp only [pmfMean_sub, pmfMean_const, pmfMean_add, pmfMean_const_mul]
    ring
  have hcent : ∀ (s : Fin j → α) (b : α) (i : Fin n),
      stormW gNew gOld F β b j s i
          - pmfMean (κ j s) (fun c => stormW gNew gOld F β c j s i)
        = (gNew b - (1 - β) • gOld b) i - pmfMean (κ j s) (fun c => (gNew c - (1 - β) • gOld c) i) := by
    intro s b i
    rw [hmean s b i]
    simp only [stormW, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hs := tower_source_split (T j) (κ j) (fun b s => stormW gNew gOld F β b j s) σ ((β * D j) ^ 2) γ' hγ'
    (fun s _ => by simpa only [hcent, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hz j s)
    (fun s _ => by simpa only [hmean s (Classical.arbitrary α), Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hb j s (Classical.arbitrary α))
  exact hs

/-- **STORM: last-iterate bound.** Шаг `w_{k+1} = w_k − η·d_k` по моменту `d_k`; descent-лемма
с `L·η ≤ 1`; условная дисперсия разности батчей `≤ σ²`; дрейф `≤ β·D j`.
Тогда `(η/2)·Σ_{k<K} E‖∇f(w_k)‖² ≤ (E f(w_0) − f*)·2/η + Σ_{k<K} B_k`, где `B_k` — башня. -/
theorem storm_last_iterate {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (gNew gOld : α → Fin n → ℝ) (W : (k : ℕ) → (Fin k → α) → Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (grad : (Fin n → ℝ) → Fin n → ℝ) (L η fstar β γ γ' σ : ℝ)
    (D : ℕ → ℝ) (d₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hw : ∀ (k : ℕ) (s : Fin k → α) (a : α),
      W (k + 1) (Fin.cons a s) = W k s - η • stormHist gNew gOld β d₀ k s)
    (hL : 0 ≤ L) (hη : 0 < η) (hLη : L * η ≤ 1)
    (hsm : ∀ (w v : Fin n → ℝ), f (w - η • v) ≤ f w - η * (∑ i, grad w i * v i)
      + (L * η ^ 2 / 2) * (∑ i, (v i) ^ 2))
    (hmin : ∀ w, fstar ≤ f w)
    (hγ : 0 < γ) (hγ' : 0 < γ') (hσ : 0 ≤ σ)
    (hz : ∀ (j : ℕ) (s : Fin j → α), pmfMean (κ j s) (fun a => ∑ i,
        ((gNew a - (1 - β) • gOld a) i - pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)) ^ 2) ≤ σ ^ 2)
    (hb : ∀ (j : ℕ) (s : Fin j → α) (a : α), ∑ i, (pmfMean (κ j s) (fun b => (gNew b - (1 - β) • gOld b) i)
        + ((1 - β) • grad (W j s) - grad (W (j + 1) (Fin.cons a s))) i) ^ 2 ≤ (β * D j) ^ 2)
    (K : ℕ) :
    ∑ k ∈ Finset.range K, pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2)
      ≤ (pmfMean (T 0) (fun x => f (W 0 x)) - fstar) / (η / 2)
        + ∑ k ∈ Finset.range K, (((1 + γ) * (1 - β) ^ 2) ^ k
            * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)
          + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
              * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2)) := by
  classical
  -- независимость целевого градиента от нового батча
  have hFa : ∀ (k : ℕ) (s : Fin k → α) (a b : α),
      grad (W (k + 1) (Fin.cons a s)) = grad (W (k + 1) (Fin.cons b s)) := by
    intro k s a b
    show grad (W (k + 1) (Fin.cons a s)) = _
    rw [hw k s a, hw k s b]
  -- точечный шаг спуска
  have hstep : ∀ (k : ℕ) (s : Fin k → α) (a : α),
      f (W (k + 1) (Fin.cons a s)) ≤ f (W k s)
        - (η / 2) * (∑ i, (grad (W k s) i) ^ 2)
        + (η / 2) * (∑ i, (stormHist gNew gOld β d₀ k s - grad (W k s)) i ^ 2) := by
    intro k s a
    have hs := momentum_descent_step f grad L η (W k s) (stormHist gNew gOld β d₀ k s - grad (W k s))
      hL hη.le hLη hsm
    have hg : grad (W k s) + (stormHist gNew gOld β d₀ k s - grad (W k s))
        = stormHist gNew gOld β d₀ k s := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hg] at hs
    show f (W (k + 1) (Fin.cons a s)) ≤ _
    rw [hw k s a]
    convert hs using 1 <;> ring
  -- спуск в ожидании
  have hed := expected_descent T κ (fun k s => f (W k s)) (fun k s => ∑ i, (grad (W k s) i) ^ 2)
    (fun k s => ∑ i, (stormHist gNew gOld β d₀ k s - grad (W k s)) i ^ 2) (η / 2) fstar hT
    (by positivity) (fun k s => hmin (W k s)) hstep K
  -- башенная граница для каждого k
  have hE0 : pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)
      = ∑ i, (d₀ - grad (W 0 (Classical.arbitrary (Fin 0 → α)))) i ^ 2 := by
    have hq : ∀ x : Fin 0 → α, (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2) x
        = ∑ i, (d₀ - grad (W 0 (Classical.arbitrary (Fin 0 → α)))) i ^ 2 := by
      intro x
      rw [Subsingleton.elim x (Classical.arbitrary (Fin 0 → α))]
      simp [stormHist]
    simp only [hq, pmfMean_const]
  have htw : ∀ k, pmfMean (T k) (fun x => ∑ i, (stormHist gNew gOld β d₀ k x - grad (W k x)) i ^ 2)
      ≤ ((1 + γ) * (1 - β) ^ 2) ^ k * pmfMean (T 0)
          (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)
        + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
            * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2) := by
    intro k
    have h := stormHist_bound_noise_drift_gen T κ gNew gOld (fun k s => grad (W k s)) β γ γ' σ D d₀
      (Classical.arbitrary (Fin 0 → α)) hT hγ hγ' hσ hFa hz hb k
    rw [← hE0] at h
    exact h
  refine le_trans hed (add_le_add le_rfl (Finset.sum_le_sum fun k _ => htw k))

/-- **Сворачивание двойной суммы башни.** При `0 ≤ ρ < 1`, `c_j ≥ 0`, `c, E₀ ≥ 0`:
`Σ_{k<K} [ρ^k E₀ + c·Σ_{j<k} ρ^(k−1−j) c_j] ≤ K·E₀ + c·(Σ_{j<K} c_j)/(1−ρ)`. -/
theorem tower_sum_bound (ρ E₀ c : ℝ) (C : ℕ → ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hE₀ : 0 ≤ E₀) (hc : 0 ≤ c) (hC : ∀ j, 0 ≤ C j) (K : ℕ) :
    ∑ k ∈ Finset.range K, (ρ ^ k * E₀ + c * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * C j)
      ≤ (K : ℝ) * E₀ + c * (∑ j ∈ Finset.range K, C j) / (1 - ρ) := by
  classical
  have hne : ρ ≠ 1 := ne_of_lt hρ1
  -- геометрическая сумма
  have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range m, ρ ^ i) ≤ 1 / (1 - ρ) := by
    intro m
    have heq : (∑ i ∈ Finset.range m, ρ ^ i) = (1 - ρ ^ m) / (1 - ρ) := by
      rw [geom_sum_eq hne]
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by have hp : 0 ≤ ρ ^ m := pow_nonneg hρ0 m; linarith) (by linarith)
  -- вклад фиксированного j: c·Σ_{k ∈ Ico (j+1) K} ρ^(k−1−j)·C j ≤ c·(C j/(1−ρ))
  have hin : ∀ j : ℕ, c * (∑ k ∈ Finset.Ico (j + 1) K, ρ ^ (k - 1 - j) * C j) ≤ c * (C j / (1 - ρ)) := by
    intro j
    by_cases hj : j < K
    · rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (K - (j + 1)),
          c * (ρ ^ (j + 1 + i - 1 - j) * C j) = c * (ρ ^ i * C j) := by
        intro i hi
        have := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i from by omega]
      rw [Finset.sum_congr rfl hterm]
      calc (∑ i ∈ Finset.range (K - (j + 1)), c * (ρ ^ i * C j))
          = c * (C j * (∑ i ∈ Finset.range (K - (j + 1)), ρ ^ i)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ ≤ c * (C j * (1 / (1 - ρ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgeom _) (hC j)) hc
        _ = c * (C j / (1 - ρ)) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    · have hle : K ≤ j + 1 := by
        have := not_lt.mp hj
        omega
      have hempty : Finset.Ico (j + 1) K = ∅ := by rw [Finset.Ico_eq_empty_iff]; omega
      rw [hempty, Finset.sum_empty, mul_zero]
      exact mul_nonneg hc (div_nonneg (hC j) (by linarith))
  -- обмен порядков
  have hsplit : ∑ k ∈ Finset.range K, (ρ ^ k * E₀ + c * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * C j)
      ≤ (∑ k ∈ Finset.range K, ρ ^ k * E₀) + c * (∑ j ∈ Finset.range K, C j) / (1 - ρ) := by
    rw [Finset.sum_add_distrib]
    have hstep1 : (∑ k ∈ Finset.range K, c * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * C j)
        = ∑ j ∈ Finset.range K, c * (∑ k ∈ Finset.Ico (j + 1) K, ρ ^ (k - 1 - j) * C j) := by
      simp only [Finset.range_eq_Ico, Finset.mul_sum]
      rw [← Finset.sum_Ico_Ico_comm' 0 K (fun j k => c * (ρ ^ (k - 1 - j) * C j))]
    rw [hstep1]
    conv_rhs => rw [Finset.mul_sum, Finset.sum_div]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro j _
    convert hin j using 1
    ring
  -- степень затухает
  have hpow : ∀ k ∈ Finset.range K, ρ ^ k * E₀ ≤ E₀ := by
    intro k _
    have hle : ∀ k, ρ ^ k ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          calc ρ ^ (k + 1) = ρ ^ k * ρ := pow_succ _ _
            _ ≤ 1 * ρ := by have := mul_le_mul_of_nonneg_left ih hρ0; nlinarith [this]
            _ ≤ 1 := by simp; linarith
    have h := mul_le_mul_of_nonneg_right (hle k) hE₀
    exact (mul_le_mul_of_nonneg_right (hle k) hE₀).trans_eq (one_mul _)
  have h1 : (∑ k ∈ Finset.range K, ρ ^ k * E₀) ≤ (K : ℝ) * E₀ := by
    have h := Finset.sum_le_sum (s := Finset.range K) (fun k hk => hpow k hk)
    have hsumE : Finset.sum (Finset.range K) (fun _ => E₀) = (K : ℝ) * E₀ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsumE] at h
    exact h
  exact le_trans hsplit (add_le_add h1 le_rfl)

/-- **Явная скорость STORM.** (Повышенный лимит heartbeats: унификация `pmfMean`-термов башни.) -/
theorem storm_rate_bound {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (gNew gOld : α → Fin n → ℝ) (W : (k : ℕ) → (Fin k → α) → Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (grad : (Fin n → ℝ) → Fin n → ℝ) (L η fstar β γ γ' σ : ℝ)
    (D : ℕ → ℝ) (d₀ : Fin n → ℝ)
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
        + ((1 - β) • grad (W j s) - grad (W (j + 1) (Fin.cons a s))) i) ^ 2 ≤ (β * D j) ^ 2)
    {K : ℕ} (hK : 0 < K) :
    ∃ k < K, pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2)
      ≤ ((pmfMean (T 0) (fun x => f (W 0 x)) - fstar) / (η / 2)
        + (K : ℝ) * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2) + ((1 + 1 / γ) * ∑ j ∈ Finset.range K,
            ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2)) / (1 - (1 + γ) * (1 - β) ^ 2)) / K := by
  classical
  have h := storm_last_iterate T κ gNew gOld W f grad L η fstar β γ γ' σ D d₀ hT hw hL hη hLη hsm hmin
    hγ hγ' hσ hz hb K
  -- Σ_k B_k ≤ K·E₀ + (1+1/γ)(Σ c_j)/(1−ρ)
  set S : ℝ := ((pmfMean (T 0) (fun x => f (W 0 x)) - fstar) / (η / 2)
        + (K : ℝ) * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2) + ((1 + 1 / γ) * ∑ j ∈ Finset.range K,
            ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2)) / (1 - (1 + γ) * (1 - β) ^ 2)) with hS
  have hsum : ∑ k ∈ Finset.range K, (((1 + γ) * (1 - β) ^ 2) ^ k
            * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)
          + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
              * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2))
      ≤ (K : ℝ) * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2) + ((1 + 1 / γ) * ∑ j ∈ Finset.range K,
            ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2)) / (1 - (1 + γ) * (1 - β) ^ 2) := by
    have hb := tower_sum_bound ((1 + γ) * (1 - β) ^ 2)
      (pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)) (1 + 1 / γ)
      (fun j => (1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2) (by positivity) hρ
      (pmfMean_nonneg _ fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      (fun j => by positivity) K
    calc ∑ k ∈ Finset.range K, (((1 + γ) * (1 - β) ^ 2) ^ k
            * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)
          + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
              * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2))
        = ∑ k ∈ Finset.range K, (((1 + γ) * (1 - β) ^ 2) ^ k
            * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2)
          + (1 + 1 / γ) * ∑ j ∈ Finset.range k, ((1 + γ) * (1 - β) ^ 2) ^ (k - 1 - j)
              * ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro k _
          ring_nf
      _ ≤ (K : ℝ) * pmfMean (T 0) (fun x => ∑ i, (stormHist gNew gOld β d₀ 0 x - grad (W 0 x)) i ^ 2) + ((1 + 1 / γ) * ∑ j ∈ Finset.range K,
            ((1 + γ') * σ ^ 2 + (1 + 1 / γ') * (β * D j) ^ 2)) / (1 - (1 + γ) * (1 - β) ^ 2) := hb
  have htot : ∑ k ∈ Finset.range K, pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2)
      ≤ S := by
    have := le_trans h (add_le_add le_rfl hsum)
    convert this using 1
    ring
  by_contra hcon
  push Not at hcon
  have hlt : ∀ k ∈ Finset.range K, S / K < pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2) := by
    intro k hk
    exact hcon k (Finset.mem_range.mp hk)
  have hsumlt : S < ∑ k ∈ Finset.range K, pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2) := by
    have hne : (Finset.range K).Nonempty := ⟨0, by simp; omega⟩
    have hex : ∃ k ∈ Finset.range K, S / K < pmfMean (T k) (fun x => ∑ i, (grad (W k x) i) ^ 2) :=
      ⟨0, by simp; omega, by simpa using hlt 0 (by simp; omega)⟩
    have h1 := Finset.sum_lt_sum (fun k hk => (hlt k hk).le) hex
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range] at h1
    have h2 : (K : ℝ) * (S / K) = S := by field_simp
    rw [h2] at h1
    exact h1
  linarith

/-- **Рекурсия с переменным коэффициентом.** `V (k+1) ≤ ρ k · V k + C k` ⇒
`V k ≤ (Π_{i<k} ρ i)·V 0 + Σ_{j<k} (Π_{j < i < k} ρ i)·C j`. -/
theorem geom_rec_bound_prod (ρ : ℕ → ℝ) (V C : ℕ → ℝ) (hρ : ∀ k, 0 ≤ ρ k)
    (hstep : ∀ k, V (k + 1) ≤ ρ k * V k + C k) (k : ℕ) :
    V k ≤ (∏ i ∈ Finset.range k, ρ i) * V 0
      + ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) k, ρ i) * C j := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc V (k + 1) ≤ ρ k * V k + C k := hstep k
        _ ≤ ρ k * ((∏ i ∈ Finset.range k, ρ i) * V 0
            + ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) k, ρ i) * C j) + C k :=
          add_le_add (mul_le_mul_of_nonneg_left ih (hρ k)) le_rfl
        _ = (∏ i ∈ Finset.range (k + 1), ρ i) * V 0
            + ∑ j ∈ Finset.range (k + 1), (∏ i ∈ Finset.Ico (j + 1) (k + 1), ρ i) * C j := by
          rw [Finset.prod_range_succ, Finset.sum_range_succ]
          have hlast : (∏ i ∈ Finset.Ico (k + 1) (k + 1), ρ i) = 1 := by
            simp
          rw [hlast, one_mul]
          have hsum : ρ k * (∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) k, ρ i) * C j)
              = ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) (k + 1), ρ i) * C j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            have hj' : j + 1 ≤ k := by have := Finset.mem_range.mp hj; omega
            rw [Finset.prod_Ico_succ_top hj']
            ring
          rw [mul_add, hsum]
          ring

/-- Ядровая башня с расписанием `β k`. -/
def errKvβ {α : Type} {n : ℕ} (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : ℕ → Fin n → ℝ)
    (β : ℕ → ℝ) (e₀ : Fin n → ℝ) : (k : ℕ) → (Fin k → α) → Fin n → ℝ
  | 0, _ => e₀
  | k + 1, x => (1 - β k) • errKvβ z d β e₀ k (x ∘ Fin.succ) + z (x 0) k (x ∘ Fin.succ) + d k

/-- **Башня с расписанием.** `E‖e_k‖² ≤ (Π_{i<k}ρ_i)‖e₀‖² + Σ_{j<k}(Π_{j<i<k}ρ_i)(1+1/γ_j)E‖z_j+d_j‖²`,
`ρ_k = (1+γ_k)(1−β_k)²`. -/
theorem kernel_tower_bound_genβ {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : (k : ℕ) → PMF (Fin k → α)) (κ : (k : ℕ) → (Fin k → α) → PMF α)
    (z : α → (k : ℕ) → (Fin k → α) → Fin n → ℝ) (d : ℕ → Fin n → ℝ) (β γ : ℕ → ℝ) (e₀ : Fin n → ℝ)
    (hT : ∀ k, T (k + 1) = (T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
    (hγ : ∀ k, 0 < γ k) (k : ℕ) :
    pmfMean (T k) (fun x => ∑ i, (errKvβ z d β e₀ k x i) ^ 2)
      ≤ (∏ i ∈ Finset.range k, (1 + γ i) * (1 - β i) ^ 2) * (∑ i, (e₀ i) ^ 2)
        + ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) k, (1 + γ i) * (1 - β i) ^ 2)
            * ((1 + 1 / γ j) * pmfMean (T j) (fun s => pmfMean (κ j s) (fun a => ∑ i, (z a j s i + d j i) ^ 2))) := by
  classical
  have hstep : ∀ k, pmfMean (T (k + 1)) (fun x => ∑ i, (errKvβ z d β e₀ (k + 1) x i) ^ 2)
      ≤ (1 + γ k) * (1 - β k) ^ 2 * pmfMean (T k) (fun s => ∑ i, (errKvβ z d β e₀ k s i) ^ 2)
        + (1 + 1 / γ k) * pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => ∑ i, (z a k s i + d k i) ^ 2)) := by
    intro k
    have hdef : ∀ (a : α) (s : Fin k → α), errKvβ z d β e₀ (k + 1) (Fin.cons a s)
        = (1 - β k) • errKvβ z d β e₀ k s + z a k s + d k := by
      intro a s
      simp only [errKvβ, Fin.cons_zero, Fin.cons_comp_succ]
    rw [hT k]
    rw [show pmfMean ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s)))
          (fun x => ∑ i, (errKvβ z d β e₀ (k + 1) x i) ^ 2)
        = pmfMean (T k) (fun s => pmfMean (κ k s) (fun a => ∑ i, (errKvβ z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2)) from
      tower_step k (T k) ((T k).bind (fun s => PMF.map (fun a => Fin.cons a s) (κ k s))) (κ k) rfl _]
    have hexp : (fun s : Fin k → α => pmfMean (κ k s) (fun a => ∑ i, (errKvβ z d β e₀ (k + 1) (Fin.cons a s) i) ^ 2))
        = (fun s => pmfMean (κ k s) (fun a => ∑ i, (((1 - β k) • errKvβ z d β e₀ k s + z a k s + d k) i) ^ 2)) := by
      funext s
      exact congrArg _ (funext fun a => by rw [hdef a s])
    rw [hexp]
    have hb := tower_step_gen_sq (T k) (κ k) (errKvβ z d β e₀ k) (fun a s => z a k s + d k) (β k) (γ k) (hγ k)
    convert hb using 1 <;> simp [add_assoc]
  have hV0 : pmfMean (T 0) (fun x => ∑ i, (errKvβ z d β e₀ 0 x i) ^ 2) = ∑ i, (e₀ i) ^ 2 := by
    have he : (fun x : Fin 0 → α => ∑ i, (errKvβ z d β e₀ 0 x i) ^ 2) = (fun _ => ∑ i, (e₀ i) ^ 2) := by
      funext x
      simp [errKvβ]
    rw [he, pmfMean_const]
  have hmain := geom_rec_bound_prod (fun k => (1 + γ k) * (1 - β k) ^ 2)
    (fun k => pmfMean (T k) (fun x => ∑ i, (errKvβ z d β e₀ k x i) ^ 2))
    (fun j => (1 + 1 / γ j) * pmfMean (T j) (fun s => pmfMean (κ j s) (fun a => ∑ i, (z a j s i + d j i) ^ 2)))
    (fun k => mul_nonneg (by linarith [hγ k]) (sq_nonneg _)) hstep k
  rw [hV0] at hmain
  exact hmain

/-- **Оптимум при равных шуме и дрейфе.** Если `A = B`, корень уравнения башни —
`γ* = β/(1−β)` (для `0 < β < 1`, `a = (1−β)²`); тогда `ρ = (1+γ*)(1−β)² = 1−β`. -/
theorem tower_floor_opt_storm {c β : ℝ} (hc : 0 < c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (g : ℝ) (hg : 0 < g) (hg1 : (1 - β) ^ 2 * (1 + g) < 1) :
    (c + c / (β / (1 - β))) / (1 - (1 + β / (1 - β)) * (1 - β) ^ 2)
      ≤ (c + c / g) / (1 - (1 + g) * (1 - β) ^ 2) := by
  have hβ' : 0 < 1 - β := sub_pos.mpr hβ1
  have hs : c * (1 - β) ^ 2 * (β / (1 - β)) ^ 2 + 2 * c * (1 - β) ^ 2 * (β / (1 - β))
      + c * ((1 - β) ^ 2 - 1) = 0 := by
    field_simp
    ring
  have h := @tower_floor_opt ((1 - β) ^ 2) c c g (β / (1 - β)) (pow_pos hβ' 2)
    (by nlinarith [sq_nonneg (1 - β), mul_pos hβ0 hβ']) hc hc (by positivity) hs (by positivity) hg1
  convert h using 1 <;> ring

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


end Hagi.Probability
