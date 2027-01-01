/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Optimization.MirrorHedge
import Hagi.Probability.MirrorHedgeGibbs
import Hagi.Probability.MirrorHedgeMWU
import Mathlib
import Hagi.Probability.GibbsCore
import Hagi.Probability.GibbsCooling
import Hagi.Probability.EntropyConvexity
import Hagi.Probability.FannesPinsker
import Hagi.Probability.ChernoffCGF
import Hagi.Probability.MomentBounds
import Hagi.Probability.Freedman
import Mathlib.Tactic

/-!
# MirrorHedgeWealth — богатство, Hedge-маршрутизация, survivor-склейка

Вторая половина `Hagi.Optimization.MirrorHedge` (P2-388): блоки
# MirrorHedgeWealth, маршрутизация экспоненциальными весами (Hagi.Autonomy),
# MirrorHedgeSurvivor / HedgeSurvivor и InfoPreservation.
-/

/-!
# MirrorHedgeWealth

Hedge-капитал: hedge_wealth_product (телескопирование нормировок), hedge_wealth_nernst, hedge_wealth_rate, mirror_step_variational_descent, mirrorIterate_partial_mono.
-/

namespace Hagi.Optimization

open Finset

/-- КАПИТАЛ HEDGE ТЕЛЕСКОПИРУЕТ: произведение пошаговых
нормировок траектории равно кумулятивной нормировке:
∏_{k<n} Z(w_k, ℓ_k, T) = Z(ρ₀, Σ_{k<n} ℓ_k, T) —
потенциал-функция MWU/Hedge в замкнутой форме. -/
theorem hedge_wealth_product {V : Type*} [Fintype V] [Nonempty V]
    (ρ₀ : V → ℝ) (ℓs : ℕ → V → ℝ) (T : ℝ) (hT : 0 < T)
    (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ₀1 : ∑ v, ρ₀ v = 1) (n : ℕ) :
    (∏ k ∈ Finset.range n,
        stepNorm (mirrorIterate ρ₀ ℓs T k) (ℓs k) T)
      = stepNorm ρ₀ (fun v => ∑ k ∈ Finset.range n, ℓs k v) T := by
  induction n with
  | zero =>
      show (1:ℝ) = stepNorm ρ₀
        (fun v => ∑ k ∈ Finset.range 0, ℓs k v) T
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero,
        div_zero, Real.exp_zero, mul_one, stepNorm, zero_div]
      exact hρ₀1.symm
  | succ m ih =>
      -- кумулятивность: w_m = mirrorStep ρ₀ (Σ_{<m}) T
      have hcum : mirrorIterate ρ₀ ℓs T m
          = mirrorStep ρ₀ (fun v => ∑ k ∈ Finset.range m, ℓs k v) T :=
        mirrorIterate_cumulative ρ₀ ℓs T hT hρ₀ hρ₀1 m
      -- композиция нормировок на уровне ρ₀
      have hcomp := stepNorm_compose ρ₀
        (fun v => ∑ k ∈ Finset.range m, ℓs k v) (ℓs m) T hT hρ₀
      -- кумулятивная сумма range (m+1)
      have hsum : (fun v => ∑ k ∈ Finset.range (m+1), ℓs k v)
          = (fun v => (∑ k ∈ Finset.range m, ℓs k v) + ℓs m v) := by
        funext v
        rw [Finset.sum_range_succ]
      rw [Finset.prod_range_succ, hsum, ih, hcum, mul_comm,
        ← hcomp]

/-- НЕРНСТ-СЭНДВИЧ КАПИТАЛА HEDGE: логарифм капитала
(произведения пошаговых нормировок) зажат:
n·ℓmin − T·log|V| ≤ −T·log(∏ Z_k) ≤ n·ℓmin − T·log(min ρ₀).
Низ: каждый член ≤ e^{−nℓmin/T}, сумма ≤ |V|·e^{−nm/T};
верх: Z ≥ (min ρ₀)·e^{−nℓmin/T} — кумулятивная свободная
энергия итераций зажата энтропийным запасом и минимальным
априорным весом (термодинамический предел капитала). -/
theorem hedge_wealth_nernst {V : Type*} [Fintype V] [Nonempty V]
    (ρ₀ ℓ : V → ℝ) (T : ℝ) (hT : 0 < T)
    (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ₀1 : ∑ v, ρ₀ v = 1)
    (n : ℕ) :
    ((n : ℝ) * (Finset.min' (Finset.univ.image ℓ)
          (Finset.image_nonempty.2 Finset.univ_nonempty))
        - T * Real.log (Fintype.card V : ℝ)
      ≤ -T * Real.log (∏ k ∈ Finset.range n,
          stepNorm (mirrorIterate ρ₀ (fun _ => ℓ) T k) ℓ T))
    ∧ (-T * Real.log (∏ k ∈ Finset.range n,
          stepNorm (mirrorIterate ρ₀ (fun _ => ℓ) T k) ℓ T)
      ≤ (n : ℝ) * (Finset.min' (Finset.univ.image ℓ)
          (Finset.image_nonempty.2 Finset.univ_nonempty))
        - T * Real.log (Finset.min' (Finset.univ.image ρ₀)
          (Finset.image_nonempty.2 Finset.univ_nonempty))) := by
  set m := Finset.min' (Finset.univ.image ℓ)
    (Finset.image_nonempty.2 Finset.univ_nonempty) with hm
  set r := Finset.min' (Finset.univ.image ρ₀)
    (Finset.image_nonempty.2 Finset.univ_nonempty) with hr
  have hneℓ : (Finset.univ.image ℓ).Nonempty :=
    Finset.image_nonempty.2 Finset.univ_nonempty
  have hneρ : (Finset.univ.image ρ₀).Nonempty :=
    Finset.image_nonempty.2 Finset.univ_nonempty
  obtain ⟨vt, hvt⟩ := Finset.mem_image.mp (Finset.min'_mem _ hneℓ)
  obtain ⟨wt, hwt⟩ := Finset.mem_image.mp (Finset.min'_mem _ hneρ)
  have hmle : ∀ v : V, m ≤ ℓ v := fun v =>
    Finset.min'_le (Finset.univ.image ℓ) (ℓ v)
      (Finset.mem_image_of_mem ℓ (Finset.mem_univ v))
  have hrle : ∀ v : V, r ≤ ρ₀ v := fun v =>
    Finset.min'_le (Finset.univ.image ρ₀) (ρ₀ v)
      (Finset.mem_image_of_mem ρ₀ (Finset.mem_univ v))
  have hrpos : (0:ℝ) < r := by
    have hrw : r = ρ₀ wt := hwt.2.symm
    rw [hrw]; exact hρ₀ wt
  -- капитал = кумулятивная нормировка
  have hwealth := hedge_wealth_product ρ₀ (fun _ => ℓ) T hT hρ₀
    hρ₀1 n
  set Z : ℝ := stepNorm ρ₀
    (fun v => ∑ k ∈ Finset.range n, ℓ v) T with hZ
  have hZn : Z = ∑ w, ρ₀ w
      * Real.exp (-((n : ℝ) * ℓ w)/T) := by
    rw [hZ]
    refine Finset.sum_congr rfl fun w _ => ?_
    show ρ₀ w * Real.exp ((-∑ k ∈ Finset.range n, ℓ w)/T)
      = ρ₀ w * Real.exp (-((n : ℝ) * ℓ w)/T)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Z ≥ r·e^{−nm/T}
  have hZge : r * Real.exp (-((n : ℝ) * m)/T) ≤ Z := by
    rw [hZn]
    have hterm := Finset.single_le_sum
      (f := fun w => ρ₀ w
        * Real.exp (-((n : ℝ) * ℓ w)/T))
      (fun w (_ : w ∈ Finset.univ) =>
        mul_nonneg (le_of_lt (hρ₀ w)) (Real.exp_nonneg _))
      (Finset.mem_univ vt)
    rw [hvt.2] at hterm
    nlinarith [hterm, hrle vt, Real.exp_pos
      (-((n : ℝ) * m)/T)]
  -- Z ≤ |V|·e^{−nm/T}
  have hZle : Z ≤ (Fintype.card V : ℝ)
      * Real.exp (-((n : ℝ) * m)/T) := by
    rw [hZn]
    have hterm : ∀ w : V, ρ₀ w
        * Real.exp (-((n : ℝ) * ℓ w)/T)
        ≤ Real.exp (-((n : ℝ) * m)/T) := by
      intro w
      have h1 : ρ₀ w ≤ 1 := by
        have hs := Finset.single_le_sum
          (fun u (_ : u ∈ Finset.univ) => le_of_lt (hρ₀ u))
          (Finset.mem_univ w)
        rw [hρ₀1] at hs
        exact hs
      have h2 : Real.exp (-((n : ℝ) * ℓ w)/T)
          ≤ Real.exp (-((n : ℝ) * m)/T) := by
        refine Real.exp_le_exp.mpr ?_
        have hnle : ((n : ℝ)) * m ≤ (n : ℝ) * ℓ w :=
          mul_le_mul_of_nonneg_left (hmle w)
            (Nat.cast_nonneg n)
        have hnegr : -((n : ℝ) * ℓ w)
            ≤ -((n : ℝ) * m) := by
          have h1 : -((n : ℝ) * ℓ w) ≤ -((n : ℝ) * m) :=
            neg_le_neg hnle
          exact h1
        exact (div_le_div_iff_of_pos_right (show (0:ℝ) < T by
          exact hT)).mpr hnegr
      exact (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    calc (∑ w, ρ₀ w * Real.exp (-((n : ℝ) * ℓ w)/T))
        ≤ ∑ w : V, Real.exp (-((n : ℝ) * m)/T) :=
          Finset.sum_le_sum (fun w _ => hterm w)
      _ = (Fintype.card V : ℝ)
          * Real.exp (-((n : ℝ) * m)/T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- позитивность Z
  have hZpos : (0:ℝ) < Z := by
    have hrpos' : (0:ℝ) < r * Real.exp (-((n : ℝ) * m)/T) :=
      mul_pos hrpos (Real.exp_pos _)
    linarith [hZge, hrpos']
  -- логарифмический сэндвич
  have hZpos : (0:ℝ) < Z := by
    have hrpos' : (0:ℝ) < r * Real.exp (-((n : ℝ) * m)/T) :=
      mul_pos hrpos (Real.exp_pos _)
    linarith [hZge, hrpos']
  have hcardpos : (0:ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcpos : (0:ℝ) < (Fintype.card V : ℝ)
      * Real.exp (-((n : ℝ) * m)/T) :=
    mul_pos hcardpos (Real.exp_pos _)
  -- card·e^{−nm/T} = e^{log card − nm/T}
  have hEqC : (Fintype.card V : ℝ)
      * Real.exp (-((n : ℝ) * m)/T)
      = Real.exp (Real.log (Fintype.card V : ℝ)
        - ((n : ℝ) * m)/T) := by
    rw [Real.exp_sub, Real.exp_log hcardpos,
      div_eq_mul_inv (Fintype.card V : ℝ)
        (Real.exp (((n : ℝ) * m)/T)), ← Real.exp_neg]
    congr 1
    ring
  -- log Z ≤ log card − nm/T
  have hlogZle : Real.log Z
      ≤ Real.log (Fintype.card V : ℝ)
        - ((n : ℝ) * m)/T := by
    have h1 := Real.log_le_log hZpos hZle
    rw [hEqC, Real.log_exp] at h1
    exact h1
  -- log r − nm/T ≤ log Z
  -- r·e^{−nm/T} = e^{log r − nm/T}
  have hEqR : r * Real.exp (-((n : ℝ) * m)/T)
      = Real.exp (Real.log r - ((n : ℝ) * m)/T) := by
    rw [Real.exp_sub, Real.exp_log hrpos,
      div_eq_mul_inv r (Real.exp (((n : ℝ) * m)/T)),
      ← Real.exp_neg]
    congr 1
    ring
  -- log r − nm/T ≤ log Z
  have hlogZge : Real.log r - ((n : ℝ) * m)/T ≤ Real.log Z := by
    have hrpos' : (0:ℝ) < r * Real.exp (-((n : ℝ) * m)/T) :=
      mul_pos hrpos (Real.exp_pos _)
    have h1 := Real.log_le_log hrpos' hZge
    rw [hEqR, Real.log_exp] at h1
    exact h1
  -- финальные умножения на −T < 0
  have hTnn : (0:ℝ) ≤ T := le_of_lt hT
  constructor
  · -- nm − T·log card ≤ −T·log Z
    rw [hwealth]
    have hmul := mul_le_mul_of_nonneg_left hlogZle hTnn
    have hsplit : T * (Real.log (Fintype.card V : ℝ)
        - ((n : ℝ) * m)/T)
        = T * Real.log (Fintype.card V : ℝ) - (n : ℝ) * m := by
      rw [mul_sub, mul_div_assoc',
        mul_div_cancel_left₀ _ (ne_of_gt hT)]
    rw [hsplit] at hmul
    have hneg : -T * Real.log Z = -(T * Real.log Z) := by ring
    rw [hneg]
    linarith
  · -- −T·log Z ≤ nm − T·log r
    rw [hwealth]
    have hlogZge' : Real.log r + (-(((n : ℝ) * m)/T))
        ≤ Real.log Z := by
      have := hlogZge
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlogZge' hTnn
    have hkey : T * Real.log r - (n : ℝ) * m ≤ T * Real.log Z := by
      have hTdiv : T * (((n : ℝ) * m)/T) = (n : ℝ) * m :=
        mul_div_cancel₀ _ (ne_of_gt hT)
      have hexp : T * (Real.log r + -(((n : ℝ) * m)/T))
          = T * Real.log r - T * (((n : ℝ) * m)/T) := by ring
      rw [hexp, hTdiv] at hmul
      exact hmul
    have hneg : -T * Real.log Z = -(T * Real.log Z) := by ring
    rw [hneg]
    linarith

/-- СРЕДНИЙ ЛОГ-КАПИТАЛ СХОДИТСЯ К МИНИМУМУ: из
Нернст-сэндвича капитала: −T·log(∏Z_k)/n → ℓmin при
n → ∞ — средняя свободная энергия на шаг итерированного
hedge стремится к минимальным потерям (скорость —
T·log|V|/n сверху и T·log(min ρ₀)/n снизу). -/
theorem hedge_wealth_rate {V : Type*} [Fintype V] [Nonempty V]
    (ρ₀ ℓ : V → ℝ) (T : ℝ) (hT : 0 < T)
    (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ₀1 : ∑ v, ρ₀ v = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      abs ((-T * Real.log (∏ k ∈ Finset.range n,
            stepNorm (mirrorIterate ρ₀ (fun _ => ℓ) T k) ℓ T))
        / (n : ℝ)
        - (Finset.min' (Finset.univ.image ℓ)
            (Finset.image_nonempty.2 Finset.univ_nonempty))) ≤ ε := by
  set m := Finset.min' (Finset.univ.image ℓ)
    (Finset.image_nonempty.2 Finset.univ_nonempty) with hm
  set r := Finset.min' (Finset.univ.image ρ₀)
    (Finset.image_nonempty.2 Finset.univ_nonempty) with hr
  have hsand : ∀ n : ℕ,
      ((n : ℝ) * m - T * Real.log (Fintype.card V : ℝ)
        ≤ -T * Real.log (∏ k ∈ Finset.range n,
            stepNorm (mirrorIterate ρ₀ (fun _ => ℓ) T k) ℓ T))
      ∧ (-T * Real.log (∏ k ∈ Finset.range n,
            stepNorm (mirrorIterate ρ₀ (fun _ => ℓ) T k) ℓ T)
        ≤ (n : ℝ) * m - T * Real.log r) :=
    fun n => hedge_wealth_nernst ρ₀ ℓ T hT hρ₀ hρ₀1 n
  -- границы смещения на шаг n
  set E := fun n : ℕ => (-T * Real.log (∏ k ∈ Finset.range n,
      stepNorm (mirrorIterate ρ₀ (fun _ => ℓ) T k) ℓ T))
    / (n : ℝ) with hE
  -- |E n − m| ≤ max(T·log card, −T·log r)/n ≤ ε при больших n
  have hcardpos : (0:ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : (0:ℝ) < r := by
    have hneρ : (Finset.univ.image ρ₀).Nonempty :=
      Finset.image_nonempty.2 Finset.univ_nonempty
    obtain ⟨wt, hwt⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ hneρ)
    have hrw : r = ρ₀ wt := hwt.2.symm
    rw [hrw]; exact hρ₀ wt
  have hrle1 : r ≤ 1 := by
    have hneρ : (Finset.univ.image ρ₀).Nonempty :=
      Finset.image_nonempty.2 Finset.univ_nonempty
    obtain ⟨wt, hwt⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ hneρ)
    have hrw : r = ρ₀ wt := hwt.2.symm
    rw [hrw]
    have h1 := Finset.single_le_sum
      (fun u (_ : u ∈ Finset.univ) => le_of_lt (hρ₀ u))
      (Finset.mem_univ wt)
    rw [hρ₀1] at h1
    exact h1
  have hlogr : Real.log r ≤ 0 :=
    (Real.log_le_log hrpos hrle1).trans_eq Real.log_one
  -- обе границы отклонения: T·log card / n и T·(−log r)/n
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ,
      T * Real.log (Fintype.card V : ℝ) / ε ≤ N1 :=
    exists_nat_ge (T * Real.log (Fintype.card V : ℝ) / ε)
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℕ,
      T * (-(Real.log r)) / ε ≤ N2 :=
    exists_nat_ge (T * (-(Real.log r)) / ε)
  refine ⟨N1 + N2 + 1, fun n hn => ?_⟩
  have hnpos : (0:ℕ) < n := by omega
  have hnR : (0:ℝ) < (n : ℝ) := by
    have := hnpos; exact_mod_cast this
  obtain ⟨hlo_n, hhi_n⟩ := hsand n
  set W := -T * Real.log (∏ k ∈ Finset.range n,
      stepNorm (mirrorIterate ρ₀ (fun _ => ℓ) T k) ℓ T) with hWdef
  rw [hWdef] at hlo_n hhi_n
  -- пороги: A := T·log|V| ≥ 0, B := −T·log r ≥ 0
  have hcard1 : (1:ℝ) ≤ (Fintype.card V : ℝ) := by
    have := Fintype.card_pos (α := V)
    exact_mod_cast this
  have hA : (0:ℝ) ≤ T * Real.log (Fintype.card V : ℝ) :=
    mul_nonneg (le_of_lt hT) (Real.log_nonneg hcard1)
  have hB : (0:ℝ) ≤ T * (-(Real.log r)) :=
    mul_nonneg (le_of_lt hT) (neg_nonneg.mpr hlogr)
  -- W/n − m = (W − n·m)/n
  rw [div_sub' hnR.ne', abs_le]
  constructor
  · -- −ε ≤ (W − nm)/n ⟸ nm − A ≤ W и A ≤ n·ε
    rw [le_div_iff₀ hnR]
    -- цель: −ε·n ≤ W − n·m
    have hN1le : (N1 : ℝ) ≤ (n : ℝ) := by
      have : (N1 : ℕ) ≤ n := by omega
      exact_mod_cast this
    have hN1e : T * Real.log (Fintype.card V : ℝ) ≤ (N1 : ℝ) * ε :=
      (div_le_iff₀ hε).mp hN1
    nlinarith [hN1e, hN1le, hε, hlo_n]
  · -- (W − nm)/n ≤ ε ⟸ W ≤ nm + B и B ≤ n·ε
    rw [div_le_iff₀ hnR]
    have hN2le : (N2 : ℝ) ≤ (n : ℝ) := by
      have : (N2 : ℕ) ≤ n := by omega
      exact_mod_cast this
    have hN2e : T * (-(Real.log r)) ≤ (N2 : ℝ) * ε :=
      (div_le_iff₀ hε).mp hN2
    nlinarith [hN2e, hN2le, hε, hhi_n]


/-! ### Источник №70 (arXiv 2609.15897): вариационный шаг как спуск
JKO-подобная схема: каждое экспоненциальное обновление —
минимизация свободной энергии F(q) = ⟨q,ℓ⟩ + T·KL(q‖ρ₀).
Отсюда НЕВОЗРАСТАНИЕ F вдоль итераций при том же ландшафте ℓ
(частный случай: конкурент q = ρ₀ с KL = 0). -/

/-- ВАРИАЦИОННЫЙ СПУСК ЗЕРКАЛЬНОГО ШАГА: γ = mirrorStep ρ₀ ℓ T
даёт F(γ) := ⟨γ,ℓ⟩ + T·KL(γ‖ρ₀) ≤ ⟨ρ₀,ℓ⟩ = F(ρ₀) — каждое
экспоненциальное обновление НЕ УВЕЛИЧИВАЕТ свободную энергию
(конкурент ρ₀ имеет нулевой KL-штраф; частный случай
вариационного принципа источника №70, arXiv 2609.15897). -/
theorem mirror_step_variational_descent {V : Type*} [Fintype V]
    [Nonempty V] (ρ₀ ℓ : V → ℝ) (T : ℝ) (hT : 0 < T)
    (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ1 : ∑ v, ρ₀ v = 1) :
    (∑ v, mirrorStep ρ₀ ℓ T v * ℓ v)
      + T * (∑ v, mirrorStep ρ₀ ℓ T v
          * Real.log (mirrorStep ρ₀ ℓ T v / ρ₀ v))
      ≤ ∑ v, ρ₀ v * ℓ v := by
  -- достижимость: F(γ) = −T·log Z ...
  have hatt := mirror_descent_attainment ρ₀ ℓ T hT hρ₀
  -- ... и пол с конкурентом ρ₀ (KL(ρ₀‖ρ₀) = 0):
  --   −T·log Z ≤ ⟨ρ₀,ℓ⟩ + T·KL(ρ₀‖ρ₀) = ⟨ρ₀,ℓ⟩
  have hself : (∑ v, ρ₀ v * Real.log (ρ₀ v / ρ₀ v)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro v _
    rw [div_self (hρ₀ v).ne', Real.log_one, mul_zero]
  have hfloor := mirror_descent_floor ρ₀ ℓ T hT hρ₀ ρ₀ hρ₀ hρ1
  rw [hself, mul_zero] at hfloor
  linarith

/-- ИТЕРАЦИОННАЯ МОНОТОННОСТЬ (№70): при фиксированном
ландшафте ℓ частная свободная энергия шага не возрастает
вдоль траектории mirrorIterate: F_{k+1} ≤ F_k, где
F_k = ⟨ρ_k,ℓ⟩ (KL-штраф относительно ρ_k обнуляется на
следующем шаге). Кумулятивный аналог убывания свободной
энергии в JKO-схеме. -/
theorem mirrorIterate_partial_mono {V : Type*} [Fintype V]
    [Nonempty V] (ρ₀ ℓ : V → ℝ) (T : ℝ) (hT : 0 < T)
    (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ1 : ∑ v, ρ₀ v = 1)
    (ℓs : ℕ → V → ℝ) (k : ℕ) (hls : ℓs k = ℓ) :
    ∑ v, (mirrorIterate ρ₀ ℓs T (k+1)) v * ℓ v
      ≤ ∑ v, (mirrorIterate ρ₀ ℓs T k) v * ℓ v := by
  have hpos : ∀ v, 0 < mirrorIterate ρ₀ ℓs T k v :=
    mirrorIterate_pos ρ₀ ℓs T hT hρ₀ k
  have hsum : ∑ v, mirrorIterate ρ₀ ℓs T k v = 1 :=
    mirrorIterate_sum_one ρ₀ ℓs T hT hρ₀ hρ1 k
  have hstep : mirrorIterate ρ₀ ℓs T (k+1)
      = mirrorStep (mirrorIterate ρ₀ ℓs T k) (ℓs k) T := rfl
  rw [hls] at hstep
  rw [hstep]
  -- KL-штраф ≥ 0, поэтому вариационный спуск даёт ⟨γ,ℓ⟩ ≤ F(γ) ≤ ⟨ρ_k,ℓ⟩
  have hd := mirror_step_variational_descent
    (mirrorIterate ρ₀ ℓs T k) ℓ T hT hpos hsum
  have hKL0 : (0:ℝ) ≤ T * (∑ v, mirrorStep
      (mirrorIterate ρ₀ ℓs T k) ℓ T v
      * Real.log (mirrorStep (mirrorIterate ρ₀ ℓs T k) ℓ T v
        / mirrorIterate ρ₀ ℓs T k v)) := by
    have hγpos : ∀ v, 0 < mirrorStep
        (mirrorIterate ρ₀ ℓs T k) ℓ T v :=
      mirrorStep_pos _ ℓ T hT hpos
    have hγ1 : ∑ v, mirrorStep (mirrorIterate ρ₀ ℓs T k) ℓ T v
        = 1 := mirrorStep_sum_one _ ℓ T hT hpos
    have := finite_kl_nonneg (mirrorStep (mirrorIterate ρ₀ ℓs T k) ℓ T)
      (mirrorIterate ρ₀ ℓs T k) hγpos hγ1 hpos hsum
    exact mul_nonneg hT.le this
  linarith


end Hagi.Optimization


/-!
# Маршрутизация экспоненциальными весами (Hedge)

`exp_neg_le_quad`, `hedge_step`, `hedge_telescope`, `router_regret_bound`:
поэтапная оценка потенциала, телескопическое произведение, оценка regret роутера.
-/

open Real Finset Set

namespace Hagi.Autonomy

theorem exp_neg_le_quad (y : ℝ) (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  by_cases hy0 : y = 0
  · simp [hy0]
  set f : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x) with hf
  have hderiv : ∀ x : ℝ, HasDerivAt f (x - 1 + Real.exp (-x)) x := by
    intro x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have h3 : HasDerivAt (fun x => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h4 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x / 2) x := h3.div_const (2 : ℝ)
      simpa using h4
    have hA : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x) (x - 1) x :=
      HasDerivAt.sub h2 (hasDerivAt_id x)
    have hB : HasDerivAt (fun x : ℝ => 1 + (x ^ 2 / 2 - x)) (0 + (x - 1)) x :=
      HasDerivAt.add (hasDerivAt_const x (1 : ℝ)) hA
    have hC : HasDerivAt (fun x : ℝ => 1 + (x ^ 2 / 2 - x) - Real.exp (-x))
      ((0 + (x - 1)) - (-Real.exp (-x))) x := by
      have hE : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        have hE0 : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) x := (hasDerivAt_id x).neg
        have hE2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
          HasDerivAt.comp x (hasDerivAt_exp (-x)) hE0
        exact hE2.congr_deriv (by ring)
      exact HasDerivAt.sub hB hE
    exact hC.congr_of_eventuallyEq (by filter_upwards with z; ring) |>.congr_deriv (by ring)
  -- MVT on [0, y]
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hcont : ContinuousOn f (Set.Icc 0 y) :=
    (show Continuous f from by continuity).continuousOn
  obtain ⟨ξ, hξm, hξ2⟩ := exists_hasDerivAt_eq_slope f
    (fun x => x - 1 + Real.exp (-x)) hypos hcont
    (fun x hx => hderiv x)
  -- f y - f 0 = f'(ξ) * (y - 0), and f' ξ ≥ 0
  have hposξ : 0 ≤ ξ - 1 + Real.exp (-ξ) := by
    have := add_one_le_exp (-ξ)
    linarith
  have hval : (ξ - 1 + Real.exp (-ξ)) = (f y - f 0) / (y - 0) := hξ2
  have h0 : f 0 = 0 := by simp [hf]
  rw [h0, sub_zero] at hval
  have hmul : (ξ - 1 + Real.exp (-ξ)) * y = f y := by
    rw [hval]
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith : (y:ℝ) - 0 ≠ 0)]
    ring
  -- f y = y · f' ξ ≥ 0
  have hnn : 0 ≤ (ξ - 1 + Real.exp (-ξ)) * y := by positivity
  rw [hmul] at hnn
  simp only [hf] at hnn
  linarith

open Finset

/-- Для потерь `l i ∈ [0, 1]`, весов `p` с `p i ≥ 0` и
`Σ p = 1` и `η ∈ [0, 1]`:
`Σ p i * exp (-η * l i) ≤ 1 - η * Σ p i * l i + η ^ 2 / 2`. -/
theorem hedge_step {ι : Type} [Fintype ι] (p l : ι → ℝ) (eta : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1) (heta : 0 ≤ eta ∧ eta ≤ 1) :
    ∑ i, p i * Real.exp (-eta * l i) ≤ 1 - eta * ∑ i, p i * l i + eta ^ 2 / 2 := by
  have hquad : ∀ i, Real.exp (-eta * l i) ≤ 1 - eta * l i + (eta * l i) ^ 2 / 2 := by
    intro i
    have h := exp_neg_le_quad (eta * l i) (mul_nonneg heta.1 (hl i).1)
    convert h using 1 ; ring
  have hmul : ∀ i, p i * Real.exp (-eta * l i)
      ≤ p i * (1 - eta * l i + (eta * l i) ^ 2 / 2) :=
    fun i => mul_le_mul_of_nonneg_left (hquad i) (hp i)
  have hsumle := Finset.sum_le_sum (s := Finset.univ) (f := fun i => p i * Real.exp (-eta * l i))
    (g := fun i => p i * (1 - eta * l i + (eta * l i) ^ 2 / 2)) (fun i _ => hmul i)
  have hsplit : ∑ i, p i * (1 - eta * l i + (eta * l i) ^ 2 / 2)
      = (∑ i, p i) - eta * (∑ i, p i * l i)
        + ∑ i, p i * ((eta * l i) ^ 2 / 2) := by
    have e1 : ∑ i : ι, p i * (1 - eta * l i + (eta * l i) ^ 2 / 2)
        = ∑ i : ι, (p i - eta * (p i * l i) + p i * ((eta * l i) ^ 2 / 2)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [e1]
    have e2 : ∑ i : ι, (p i - eta * (p i * l i) + p i * ((eta * l i) ^ 2 / 2))
        = (∑ i : ι, (p i - eta * (p i * l i))) + ∑ i : ι, p i * ((eta * l i) ^ 2 / 2) :=
      sum_add_distrib
    have e3 : ∑ i : ι, (p i - eta * (p i * l i))
        = (∑ i : ι, p i) - eta * (∑ i : ι, p i * l i) := by
      rw [sum_sub_distrib]
      rw [Finset.mul_sum (s := Finset.univ) (f := fun i => p i * l i) (a := eta)]
    rw [e2, e3]
  -- последнее слагаемое ≤ η²/2 · Σp = η²/2 (так как l ≤ 1)
  have hsq : ∀ i, p i * ((eta * l i) ^ 2 / 2) ≤ p i * (eta ^ 2 / 2) := by
    intro i
    have h1 : (eta * l i) ^ 2 ≤ eta ^ 2 := by
      have := hl i
      nlinarith [sq_nonneg (eta * l i - eta)]
    calc p i * ((eta * l i) ^ 2 / 2) ≤ p i * (eta ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (hp i)
      _ = p i * (eta ^ 2 / 2) := rfl
  have hlast : ∑ i, p i * ((eta * l i) ^ 2 / 2) ≤ eta ^ 2 / 2 := by
    calc ∑ i, p i * ((eta * l i) ^ 2 / 2)
        ≤ ∑ i, p i * (eta ^ 2 / 2) :=
          Finset.sum_le_sum (s := Finset.univ) (f := fun i => p i * ((eta * l i) ^ 2 / 2))
            (g := fun i => p i * (eta ^ 2 / 2)) (fun i _ => hsq i)
      _ = (∑ i, p i) * (eta ^ 2 / 2) :=
          (Finset.sum_mul (s := Finset.univ) (f := fun i => p i)
            (a := eta ^ 2 / 2)).symm
      _ = eta ^ 2 / 2 := by rw [hsum, one_mul]
  calc ∑ i, p i * Real.exp (-eta * l i)
      ≤ (∑ i, p i) - eta * (∑ i, p i * l i)
        + ∑ i, p i * ((eta * l i) ^ 2 / 2) := hsplit ▸ hsumle
    _ ≤ (∑ i, p i) - eta * (∑ i, p i * l i) + eta ^ 2 / 2 := by
          have hadd : ∑ i, p i * ((eta * l i) ^ 2 / 2) ≤ eta ^ 2 / 2 := hlast
          linarith
    _ = 1 - eta * (∑ i, p i * l i) + eta ^ 2 / 2 := by
          rw [hsum]

theorem hedge_telescope (u : ℕ → ℝ) (hnn : ∀ t, (0:ℝ) ≤ 1 + u t) (T : ℕ) :
    ∏ t ∈ Finset.range T, (1 + u t) ≤ Real.exp (∑ t ∈ Finset.range T, u t) := by
  induction T with
  | zero => simp
  | succ T ih =>
      have h1 := ih
      have h2 : (1:ℝ) + u T ≤ Real.exp (u T) := by
        have := add_one_le_exp (u T)
        linarith
      calc ∏ t ∈ Finset.range (T+1), (1 + u t)
          = (∏ t ∈ Finset.range T, (1 + u t)) * (1 + u T) :=
            Finset.prod_range_succ (fun t => 1 + u t) T
      _ ≤ Real.exp (∑ t ∈ Finset.range T, u t) * Real.exp (u T) :=
          mul_le_mul h1 h2 (hnn T) (le_of_lt (Real.exp_pos (∑ t ∈ Finset.range T, u t)))
      _ = Real.exp (∑ t ∈ Finset.range T, u t + u T) := by rw [Real.exp_add]
      _ = Real.exp (∑ t ∈ Finset.range (T+1), u t) := by
          rw [Finset.sum_range_succ]

/-- Если верна оценка выживания `(1/K) * exp (-η * Lstar) ≤
exp (-η * A + T * η ^ 2 / 2)` при `η > 0` и `K > 0`, то разрыв
разрыв кумулятивных потерь: `A - Lstar ≤ log K / η + η * T / 2`.
При `η = √(ln K / T)` это `2√(T * ln K)`. -/
theorem router_regret_bound (K T : ℕ) (eta A Lstar : ℝ)
    (hK : 0 < K) (heta : 0 < eta)
    (hsurv : (1:ℝ) / K * Real.exp (-eta * Lstar)
      ≤ Real.exp (-eta * A + T * eta ^ 2 / 2)) :
    A - Lstar ≤ Real.log K / eta + eta * T / 2 := by
  have hlogle : Real.log ((1:ℝ) / K * Real.exp (-eta * Lstar))
      ≤ -eta * A + T * eta ^ 2 / 2 := by
    have h1 := Real.log_le_log (x := (1:ℝ) / K * Real.exp (-eta * Lstar))
      (y := Real.exp (-eta * A + T * eta ^ 2 / 2)) (by positivity) hsurv
    rw [Real.log_exp] at h1
    exact h1
  rw [Real.log_mul (by positivity) (by positivity)] at hlogle
  rw [Real.log_exp] at hlogle
  -- log(1/K) = -log K
  have hlog1 : Real.log ((1:ℝ) / K) = -Real.log K := by
    rw [Real.log_div (by norm_num) (by positivity)]
    norm_num
  rw [hlog1] at hlogle
  -- осталось: -log K - eta*Lstar <= -eta*A + T*eta^2/2; делим на eta и готово
  field_simp
  linarith


/-- **Порог окупаемости роутера** (TO-CODE 220a). Если потери в `[0, 1]`, выживание
выполнено и лучший эксперт (в числе которых — «ствол без волокна») проигрывает стволу
не меньше `G·T`, то при `ln K/η + η·T/2 ≤ G·T` кумулятивная потеря смеси не хуже потери
ствола. То есть роутер окупается, когда гарантированный регрет меньше выигрыша. -/
theorem router_profit_threshold (K T : ℕ) (eta A Lstar Ltrunk G : ℝ)
    (hK : 0 < K) (heta : 0 < eta)
    (hsurv : (1 : ℝ) / K * Real.exp (-eta * Lstar)
      ≤ Real.exp (-eta * A + T * eta ^ 2 / 2))
    (hG : Ltrunk - Lstar ≥ G * T)
    (hrule : Real.log K / eta + eta * T / 2 ≤ G * T) :
    A ≤ Ltrunk := by
  have h := router_regret_bound K T eta A Lstar hK heta hsurv
  linarith

/-- **Порог окна селектора** (TO-CODE 220a): при `η = √(ln K / T)` регрет роутера
`2·√(T·ln K)` не превосходит выигрыша `G·T` (то есть смесь не хуже ствола),
как только `T ≥ 4·ln K / G²`. Пример: `K = 56`, `G = 0.1` — `T ≥ 1610`. -/
theorem router_window_threshold (T K : ℕ) (G : ℝ) (hK : 0 < K) (hG : 0 < G)
    (hT : 4 * Real.log K ≤ G ^ 2 * T) :
    2 * Real.sqrt (T * Real.log K) ≤ G * T := by
  have hln : 0 ≤ Real.log K := by
    have : (1:ℝ) ≤ K := by exact_mod_cast hK
    exact Real.log_nonneg this
  have hT : (0:ℝ) ≤ T := by exact_mod_cast Nat.zero_le T
  have hsq : Real.sqrt (T * Real.log K) ^ 2 = T * Real.log K := Real.sq_sqrt (mul_nonneg hT hln)
  have hnn : 0 ≤ Real.sqrt (T * Real.log K) := Real.sqrt_nonneg _
  have ha : 0 ≤ G * T / 2 := by positivity
  have hle : Real.sqrt (T * Real.log K) ^ 2 ≤ (G * T / 2) ^ 2 := by
    rw [hsq]
    have h4 : T * Real.log K * 4 ≤ T * (G ^ 2 * T) := by nlinarith
    have := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).2 h4
    linarith [this]
  nlinarith [mul_nonneg hnn ha, sq_nonneg (G * T / 2 - Real.sqrt (T * Real.log K)),
    sq_nonneg (G * T / 2 + Real.sqrt (T * Real.log K))]
end Hagi.Autonomy

namespace Hagi.Optimization
end Hagi.Optimization


/-!
# MirrorHedgeSurvivor

`ewWeight`/`ewPot`/`ewNorm`, `hsurv_derived`,
`ewNorm_survivor_lower`, `ewNorm_as_mirror`.
-/

/-!
# HedgeSurvivor

Вывод посылки выживания `hsurv` из САМИХ hedge_step +
hedge_telescope: строится экспоненциально-взвешенный процесс
(веса w, потенциал W, нормированные p), шаг связывается с
hedge_step, произведение — с монотонностью exp, и получается
`(1/K)·exp(-η·L*) ≤ exp(-η·A + T·η²/2)`.
-/

namespace Hagi.Autonomy

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Веса экспоненциальных весов: w 0 = 1, мультипликативное
обновление. -/
noncomputable def ewWeight (l : ℕ → ι → ℝ) (eta : ℝ) :
    ℕ → ι → ℝ
  | 0, _ => 1
  | t + 1, i => ewWeight l eta t i * Real.exp (-eta * l t i)

/-- Потенциал (суммарная масса весов). -/
noncomputable def ewPot (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) : ℝ :=
  ∑ i, ewWeight l eta t i

/-- Нормированные веса (распределение алгоритма). -/
noncomputable def ewNorm (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) (i : ι) : ℝ :=
  ewWeight l eta t i / ewPot l eta t

theorem ewWeight_nonneg (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) (i : ι) :
    0 ≤ ewWeight l eta t i := by
  induction t with
  | zero => simp [ewWeight]
  | succ t ih =>
      simp only [ewWeight]
      exact mul_nonneg ih (Real.exp_pos _).le

/-- Явная форма веса: w T i = exp (-η · Σ_{t<T} l t i). -/
theorem ewWeight_exp (l : ℕ → ι → ℝ) (eta : ℝ) (T : ℕ) (i : ι) :
    ewWeight l eta T i
      = Real.exp (-eta * ∑ t ∈ Finset.range T, l t i) := by
  induction T with
  | zero => simp [ewWeight]
  | succ T ih =>
      rw [Finset.sum_range_succ, ewWeight, ih, ← Real.exp_add]
      congr 1
      ring

theorem ewWeight_pos (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) (i : ι) :
    0 < ewWeight l eta t i := by
  rw [ewWeight_exp]
  positivity

theorem ewPot_pos (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) :
    0 < ewPot l eta t := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  unfold ewPot
  exact Finset.sum_pos' (fun i _ => ewWeight_nonneg l eta t i)
    ⟨j, Finset.mem_univ _, ewWeight_pos l eta t j⟩

theorem ewNorm_nonneg (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) (i : ι) :
    0 ≤ ewNorm l eta t i :=
  div_nonneg (ewWeight_nonneg l eta t i) (ewPot_pos l eta t).le

theorem ewNorm_sum (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) :
    ∑ i, ewNorm l eta t i = 1 := by
  have h : (∑ i ∈ Finset.univ, ewWeight l eta t i)
      / ewPot l eta t
      = ∑ i ∈ Finset.univ, ewWeight l eta t i / ewPot l eta t :=
    Finset.sum_div Finset.univ (fun i => ewWeight l eta t i)
      (ewPot l eta t)
  unfold ewNorm at h ⊢
  rw [← h]
  exact div_self (ne_of_gt (ewPot_pos l eta t))

/-- Потенциальный шаг: W(t+1) = W t · Σ p t i exp(-η l t i). -/
theorem ewPot_step (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) :
    ewPot l eta (t + 1)
      = ewPot l eta t
        * ∑ i, ewNorm l eta t i * Real.exp (-eta * l t i) := by
  unfold ewPot ewNorm
  simp only [ewWeight]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hW : ewPot l eta t = ∑ i, ewWeight l eta t i := rfl
  rw [hW]
  have hsum_ne : (∑ i, ewWeight l eta t i) ≠ 0 := by
    have := ewPot_pos l eta t
    rw [hW] at this
    exact ne_of_gt this
  field_simp


/-- ВЕРХНИЙ ТЕЛЕСКОП: W T ≤ card ι · exp (-η·A + T·η²/2),
где A = Σ_t a_t, a_t = Σ_i p t i · l t i — потери алгоритма.
Шаг — hedge_step, переход 1+u ≤ exp u, связка — индукция. -/
theorem ewPot_upper (l : ℕ → ι → ℝ) (eta : ℝ) (T : ℕ)
    (hl : ∀ t < T, ∀ i, 0 ≤ l t i ∧ l t i ≤ 1)
    (heta : 0 ≤ eta ∧ eta ≤ 1) :
    ewPot l eta T ≤ (Fintype.card ι : ℝ)
      * Real.exp (-eta * (∑ t ∈ Finset.range T,
          ∑ i, ewNorm l eta t i * l t i) + T * eta ^ 2 / 2) := by
  have hbase : ewPot l eta 0 = (Fintype.card ι : ℝ) := by
    simp [ewPot, ewWeight]
  induction T with
  | zero => rw [hbase]; simp
  | succ T ih =>
      have hlT : ∀ i, 0 ≤ l T i ∧ l T i ≤ 1 := hl T (by omega)
      have hstep : ewPot l eta (T + 1)
          ≤ ewPot l eta T * (1 - eta * (∑ i, ewNorm l eta T i * l T i)
            + eta ^ 2 / 2) := by
        rw [ewPot_step l eta T]
        exact mul_le_mul_of_nonneg_left
          (hedge_step (ewNorm l eta T) (l T) eta
            (ewNorm_nonneg l eta T) (ewNorm_sum l eta T) hlT heta)
          (ewPot_pos l eta T).le
      -- шаг через hedge_step и 1+u ≤ exp u
      have hexp : (1:ℝ) + (-eta * (∑ i, ewNorm l eta T i * l T i)
          + eta ^ 2 / 2) ≤ Real.exp (-eta * (∑ i, ewNorm l eta T i * l T i)
          + eta ^ 2 / 2) := by
        have := Real.add_one_le_exp (-eta * (∑ i, ewNorm l eta T i * l T i)
          + eta ^ 2 / 2)
        linarith
      have hW := ih (fun t ht => hl t (by omega))
      calc ewPot l eta (T + 1)
          ≤ ewPot l eta T * (1 - eta * (∑ i, ewNorm l eta T i * l T i)
            + eta ^ 2 / 2) := by
              rw [ewPot_step l eta T]
              exact mul_le_mul_of_nonneg_left
                (hedge_step (ewNorm l eta T) (l T) eta
                  (ewNorm_nonneg l eta T) (ewNorm_sum l eta T) hlT heta)
                (ewPot_pos l eta T).le
        _ ≤ ewPot l eta T * Real.exp (-eta * (∑ i, ewNorm l eta T i * l T i)
            + eta ^ 2 / 2) := by
              have hnn : (0:ℝ) ≤ ewPot l eta T := (ewPot_pos l eta T).le
              have hnn1 : (0:ℝ) ≤ Real.exp (-eta * (∑ i, ewNorm l eta T i * l T i)
                + eta ^ 2 / 2) := Real.exp_nonneg _
              have h1 : (1:ℝ) - eta * (∑ i, ewNorm l eta T i * l T i)
                  + eta ^ 2 / 2
                  = 1 + (-eta * (∑ i, ewNorm l eta T i * l T i)
                    + eta ^ 2 / 2) := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_left hexp hnn
        _ ≤ ((Fintype.card ι : ℝ)
            * Real.exp (-eta * (∑ t ∈ Finset.range T,
              ∑ i, ewNorm l eta t i * l t i) + (T:ℝ) * eta ^ 2 / 2))
            * Real.exp (-eta * (∑ i, ewNorm l eta T i * l T i)
              + eta ^ 2 / 2) := by
              apply mul_le_mul_of_nonneg_right hW
              exact Real.exp_nonneg _
        _ = (Fintype.card ι : ℝ)
            * (Real.exp (-eta * (∑ t ∈ Finset.range T,
              ∑ i, ewNorm l eta t i * l t i) + (T:ℝ) * eta ^ 2 / 2)
              * Real.exp (-eta * (∑ i, ewNorm l eta T i * l T i)
                + eta ^ 2 / 2)) := by ring
        _ = (Fintype.card ι : ℝ)
            * Real.exp ((-eta * (∑ t ∈ Finset.range T,
              ∑ i, ewNorm l eta t i * l t i) + (T:ℝ) * eta ^ 2 / 2)
              + (-eta * (∑ i, ewNorm l eta T i * l T i)
                + eta ^ 2 / 2)) := by rw [← Real.exp_add]
        _ = (Fintype.card ι : ℝ)
            * Real.exp (-eta * (∑ t ∈ Finset.range (T + 1),
              ∑ i, ewNorm l eta t i * l t i)
              + ((T:ℝ) + 1) * eta ^ 2 / 2) := by
              congr 2
              rw [Finset.sum_range_succ]
              ring
        _ = (Fintype.card ι : ℝ)
            * Real.exp (-eta * (∑ t ∈ Finset.range (T + 1),
              ∑ i, ewNorm l eta t i * l t i)
              + ((T + 1 : ℕ) : ℝ) * eta ^ 2 / 2) := by
              congr 2
              push_cast
              ring


/-- НИЖНЯЯ ГРАНИЦА: потенциал доминирует любую экспорту —
W T ≥ exp (-η·L i*). -/
theorem ewPot_lower (l : ℕ → ι → ℝ) (eta : ℝ) (T : ℕ) (i : ι) :
    Real.exp (-eta * ∑ t ∈ Finset.range T, l t i) ≤ ewPot l eta T := by
  have hterm : Real.exp (-eta * ∑ t ∈ Finset.range T, l t i)
      ≤ ewWeight l eta T i :=
    (ewWeight_exp l eta T i).symm ▸ le_refl _
  have hsum : ewWeight l eta T i ≤ ∑ j, ewWeight l eta T j :=
    Finset.single_le_sum (f := fun j => ewWeight l eta T j)
      (fun j _ => ewWeight_nonneg l eta T j) (Finset.mem_univ i)
  exact hterm.trans hsum

/-- СКЛЕЙКА: для EW-процесса
hsurv из router_regret_bound выполняется С АЛГОРИТМИЧЕСКИМИ
потерями A = Σ_t Σ_i p t i l t i. Больше не гипотеза. -/
theorem hsurv_derived (l : ℕ → ι → ℝ) (eta : ℝ) (T : ℕ) (i : ι)
    (hl : ∀ t < T, ∀ i, 0 ≤ l t i ∧ l t i ≤ 1)
    (heta : 0 ≤ eta ∧ eta ≤ 1) :
    (1:ℝ) / (Fintype.card ι : ℕ)
      * Real.exp (-eta * ∑ t ∈ Finset.range T, l t i)
      ≤ Real.exp (-eta * (∑ t ∈ Finset.range T,
        ∑ i, ewNorm l eta t i * l t i) + ((T:ℝ)) * eta ^ 2 / 2) := by
  have hlow := ewPot_lower l eta T i
  have hhigh := ewPot_upper l eta T hl heta
  -- exp(-η L i) ≤ W T ≤ card · exp(-η A + Tη²/2)
  have hkey : Real.exp (-eta * ∑ t ∈ Finset.range T, l t i)
      ≤ (Fintype.card ι : ℝ)
        * Real.exp (-eta * (∑ t ∈ Finset.range T,
          ∑ i, ewNorm l eta t i * l t i) + T * eta ^ 2 / 2) :=
    hlow.trans hhigh
  have hcardpos : (0:ℝ) < (Fintype.card ι : ℕ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_mul_eq_mul_div, one_mul]
  refine (div_le_iff₀ hcardpos).mpr ?_
  calc Real.exp (-eta * ∑ t ∈ Finset.range T, l t i)
      ≤ (Fintype.card ι : ℝ)
        * Real.exp (-eta * ∑ t ∈ Finset.range T,
          ∑ i, ewNorm l eta t i * l t i + (T:ℝ) * eta ^ 2 / 2) := hkey
    _ = Real.exp (-eta * ∑ t ∈ Finset.range T,
          ∑ i, ewNorm l eta t i * l t i + (T:ℝ) * eta ^ 2 / 2)
        * (Fintype.card ι : ℝ) := by ring


/-- АНТИ-ЛОК-ИН: при неотрицательных потерях и η ≥ 0
нормированный вес ЛЮБОГО ключа после T шагов удовлетворяет
экспоненциальной нижней оценке выживания
`ewNorm ≥ (1/K)·exp(−η·Σ_{t<T} ℓ t i)`. Вес может убывать не
быстрее, чем экспоненциально по собственной накопленной потере —
он никогда не ноль: роутер не может навсегда shut out ключ с
ограниченными потерями. (Обёртка над `ewWeight_exp`; посылки
слабее, чем у `hsurv_derived` — только ℓ ≥ 0, регрет-сторона при
этом НЕ утверждается.) -/
theorem ewNorm_survivor_lower (l : ℕ → ι → ℝ) (eta : ℝ) (T : ℕ) (i : ι)
    (heta : 0 ≤ eta) (hl : ∀ t, ∀ j, 0 ≤ l t j) :
    (1 / (Fintype.card ι : ℝ))
      * Real.exp (-eta * ∑ t ∈ Finset.range T, l t i)
      ≤ ewNorm l eta T i := by
  have hwle1 : ∀ j, ewWeight l eta T j ≤ 1 := by
    intro j
    rw [ewWeight_exp]
    have hL : 0 ≤ ∑ t ∈ Finset.range T, l t j :=
      Finset.sum_nonneg fun t _ => hl t j
    calc Real.exp (-eta * ∑ t ∈ Finset.range T, l t j)
        ≤ Real.exp (0:ℝ) := (Real.exp_le_exp).2 (by nlinarith [mul_nonneg heta hL])
      _ = 1 := Real.exp_zero
  have hWpos : 0 < ewPot l eta T := ewPot_pos l eta T
  have hcardpos : (0:ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hEpos : 0 < Real.exp (-eta * ∑ t ∈ Finset.range T, l t i) :=
    Real.exp_pos _
  have hW : ewPot l eta T ≤ (Fintype.card ι : ℝ) := by
    calc ewPot l eta T = ∑ j, ewWeight l eta T j := rfl
      _ ≤ ∑ j : ι, (1:ℝ) := Finset.sum_le_sum fun j _ => hwle1 j
      _ = (Fintype.card ι : ℝ) := by simp
  have hone : (1:ℝ) / (Fintype.card ι : ℝ) ≤ 1 / ewPot l eta T := by
    rw [le_div_iff₀ hWpos, div_mul_eq_mul_div, div_le_one]
    · rw [one_mul]; exact hW
    · exact_mod_cast Fintype.card_pos
  calc (1 / (Fintype.card ι : ℝ))
      * Real.exp (-eta * ∑ t ∈ Finset.range T, l t i)
      ≤ (1 / ewPot l eta T)
        * Real.exp (-eta * ∑ t ∈ Finset.range T, l t i) :=
        mul_le_mul_of_nonneg_right hone hEpos.le
    _ = ewNorm l eta T i := by
        unfold ewNorm
        rw [ewWeight_exp, div_mul_eq_mul_div, one_mul]

open Hagi.Optimization

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem ewNorm_as_mirror (l : ℕ → ι → ℝ) (eta : ℝ) (t : ℕ) (i : ι) :
    ewNorm l eta t i
      = mirrorStep (fun _ => (1:ℝ))
          (fun j => ∑ s ∈ Finset.range t, l s j) (1 / eta) i := by
  unfold ewNorm mirrorStep
  have hw : ∀ j, ewWeight l eta t j
      = (1:ℝ) * Real.exp (-((∑ s ∈ Finset.range t, l s j)) / (1/eta)) := by
    intro j
    rw [ewWeight_exp]
    field_simp
  have hWpot : ewPot l eta t
      = ∑ x, (1:ℝ) * Real.exp (-((∑ s ∈ Finset.range t, l s x)) / (1/eta)) :=
    Finset.sum_congr rfl (fun x _ => hw x)
  rw [hw i, hWpot]


end Hagi.Autonomy

namespace Hagi.Optimization
end Hagi.Optimization

/-!
# InfoPreservation — сохранение информации вдоль траектории

Регрет-форма: вдоль mirrorIterate (вариационное ядро №70) превышение
потерь траектории над ЛЮБЫМ целевым ρ* ограничено T·KL(ρ*‖ρ₀) —
это в точности `mirror_regret`; отдельных объявлений нет.
-/

namespace Hagi.Optimization.InfoPreservation

open Hagi.Optimization

variable {V : Type*} [Fintype V] [Nonempty V]


end Hagi.Optimization.InfoPreservation

/-!
# Причинный онлайн-регрет Hedge

`mirror_regret` выше — это FTL (веса `w_{k+1}` подсматривают текущую потерю).
Здесь — честный причинный регрет: `w_k` играет на `ℓ_k` до обновления.
-/

namespace Hagi.Optimization.HedgeRegret

/-- **Одношаговый причинный регрет Hedge.** Если `w' = mirrorStep w ℓ T` и `m ≤ ℓ ≤ M`, то
`⟨w,ℓ⟩ − ⟨ρ,ℓ⟩ ≤ T·(KL(ρ‖w) − KL(ρ‖w')) + (M−m)²/(8T)`. -/
theorem hedge_one_step {V : Type} [Fintype V] [Nonempty V]
    (w ρ : V → ℝ) (ℓ : V → ℝ) (T m M : ℝ) (hT : 0 < T)
    (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hρ : ∀ v, 0 < ρ v) (hρ1 : ∑ v, ρ v = 1)
    (hlo : ∀ v, m ≤ ℓ v) (hhi : ∀ v, ℓ v ≤ M) :
    (∑ v, w v * ℓ v) - (∑ v, ρ v * ℓ v)
      ≤ T * ((∑ v, ρ v * Real.log (ρ v / w v))
            - (∑ v, ρ v * Real.log (ρ v / mirrorStep w ℓ T v))) + (M - m) ^ 2 / (8 * T) := by
  classical
  have hid := Hagi.Optimization.mirror_descent_identity w ℓ T hT hw ρ hρ hρ1
  have hh := Hagi.Probability.mwu_potential_hoeffding w ℓ (1 / T) m M (by positivity)
    (fun v => (hw v).le) hw1 hlo hhi
  have hT1 : T * (1 / T) = 1 := by field_simp
  have hT2 : T * (((1 / T) * (M - m)) ^ 2 / 8) = (M - m) ^ 2 / (8 * T) := by
    field_simp
  have hh' : T * Real.log (∑ v, w v * Real.exp (-(1 / T * ℓ v)))
      ≤ -(∑ v, w v * ℓ v) + (M - m) ^ 2 / (8 * T) := by
    have hm := mul_le_mul_of_nonneg_left hh hT.le
    rw [mul_add] at hm
    calc T * Real.log (∑ v, w v * Real.exp (-(1 / T * ℓ v))) ≤ T * (-(1 / T) * (∑ v, w v * ℓ v)) + T * (((1 / T) * (M - m)) ^ 2 / 8) := hm
      _ = _ := by
          have e1 : T * (-(1 / T) * (∑ v, w v * ℓ v)) = -(∑ v, w v * ℓ v) := by
            linear_combination (-(∑ v, w v * ℓ v)) * hT1
          rw [e1, hT2]
  rw [mul_sub]
  have heq : (∑ v, w v * Real.exp (-ℓ v / T)) = (∑ v, w v * Real.exp (-(1 / T * ℓ v))) := by
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    ring
  rw [heq] at hid
  nlinarith [hid, hh']

set_option maxHeartbeats 1600000 in
/-- **Причинный онлайн-регрет Hedge.** Веса `w_k = mirrorIterate ρ₀ ℓs T k` (шаг по `ℓ_k`
`Σ_{k<n}(⟨w_k,ℓ_k⟩ − ⟨ρ,ℓ_k⟩) ≤ T·KL(ρ‖w₀) + n·(M−m)²/(8T)`. -/
theorem hedge_causal_regret {V : Type} [Fintype V] [Nonempty V]
    (ρ₀ : V → ℝ) (ℓs : ℕ → V → ℝ) (T m M : ℝ) (hT : 0 < T)
    (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ₀1 : ∑ v, ρ₀ v = 1)
    (hlo : ∀ k v, m ≤ ℓs k v) (hhi : ∀ k v, ℓs k v ≤ M)
    (ρ : V → ℝ) (hρ : ∀ v, 0 < ρ v) (hρ1 : ∑ v, ρ v = 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((∑ v, Hagi.Optimization.mirrorIterate ρ₀ ℓs T k v * ℓs k v) - (∑ v, ρ v * ℓs k v))
      ≤ T * (∑ v, ρ v * Real.log (ρ v / ρ₀ v)) + (n : ℝ) * ((M - m) ^ 2 / (8 * T)) := by
  classical
  have hpos : ∀ k, ∀ v, 0 < Hagi.Optimization.mirrorIterate ρ₀ ℓs T k v := fun k =>
    Hagi.Optimization.mirrorIterate_pos ρ₀ ℓs T hT hρ₀ k
  have hone : ∀ k, ∑ v, Hagi.Optimization.mirrorIterate ρ₀ ℓs T k v = 1 := fun k =>
    Hagi.Optimization.mirrorIterate_sum_one ρ₀ ℓs T hT hρ₀ hρ₀1 k
  have main : ∀ n, (∑ k ∈ Finset.range n, ((∑ v, Hagi.Optimization.mirrorIterate ρ₀ ℓs T k v * ℓs k v) - (∑ v, ρ v * ℓs k v)))
      + T * (∑ v, ρ v * Real.log (ρ v / Hagi.Optimization.mirrorIterate ρ₀ ℓs T n v))
      ≤ T * (∑ v, ρ v * Real.log (ρ v / ρ₀ v)) + (n : ℝ) * ((M - m) ^ 2 / (8 * T)) := by
    intro n
    induction n with
    | zero => simp [Hagi.Optimization.mirrorIterate]
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hs := hedge_one_step (Hagi.Optimization.mirrorIterate ρ₀ ℓs T n) ρ (ℓs n) T m M hT (hpos n) (hone n) hρ hρ1
          (hlo n) (hhi n)
        have hwn : Hagi.Optimization.mirrorIterate ρ₀ ℓs T (n + 1)
            = Hagi.Optimization.mirrorStep (Hagi.Optimization.mirrorIterate ρ₀ ℓs T n) (ℓs n) T := rfl
        rw [hwn]
        rw [mul_sub] at hs
        have hc : (((n + 1 : ℕ) : ℝ)) * ((M - m) ^ 2 / (8 * T))
            = ((n : ℝ)) * ((M - m) ^ 2 / (8 * T)) + (M - m) ^ 2 / (8 * T) := by
          push_cast
          ring
        rw [hc]
        linarith
  have hkl : (0 : ℝ) ≤ ∑ v, ρ v * Real.log (ρ v / Hagi.Optimization.mirrorIterate ρ₀ ℓs T n v) :=
    Hagi.Probability.finite_kl_nonneg ρ (Hagi.Optimization.mirrorIterate ρ₀ ℓs T n) hρ hρ1 (hpos n) (hone n)
  have := main n
  nlinarith

/-- **Безусловный шаг Mirror-Hedge (снимает ложный отказ O86).** Без посылки `ηℓ ≤ 1/2`:
свободная энергия обновлённой смеси не более текущей средней потери (константа `1` вместо
`2`). Опирается на `mwu_potential_jensen`; `η = 0.25, L = 8` (`ηL = 2`) допустимо. -/
theorem hedge_free_energy_step' {V : Type} [Fintype V]
    [Nonempty V] (w ℓ : V → ℝ) (η : ℝ) (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hη : 0 < η) :
    (∑ v, mirrorStep w ℓ (1/η) v * ℓ v)
      + (1/η) * (∑ v, mirrorStep w ℓ (1/η) v
          * Real.log (mirrorStep w ℓ (1/η) v / w v))
      ≤ ∑ v, w v * ℓ v := by
  have hT : (0:ℝ) < 1/η := one_div_pos.mpr hη
  have hatt := mirror_descent_attainment w ℓ (1/η) hT hw
  have hmwu := Hagi.Probability.mwu_potential_jensen w ℓ η (fun v => (hw v).le) hw1
  have hZeq : (∑ v, w v * Real.exp (-(ℓ v)/(1/η)))
      = ∑ v, w v * Real.exp (-(η * ℓ v)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    field_simp
  rw [hZeq] at hatt
  have hsplit : (∑ v, mirrorStep w ℓ (1/η) v * ℓ v)
      + (1/η) * (∑ v, mirrorStep w ℓ (1/η) v
          * Real.log (mirrorStep w ℓ (1/η) v / w v))
      = (1/η) * (-Real.log (∑ v, w v * Real.exp (-(η * ℓ v)))) := by
    rw [hatt]
    ring
  rw [hsplit]
  calc (1/η) * (-Real.log (∑ v, w v * Real.exp (-(η * ℓ v))))
      ≤ (1/η) * (η * (∑ v, w v * ℓ v)) := by nlinarith [hmwu]
    _ = ∑ v, w v * ℓ v := by field_simp

end Hagi.Optimization.HedgeRegret
