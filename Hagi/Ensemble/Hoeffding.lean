/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Ensemble.GapLaw
import Hagi.Math.Foundations.Chord
import Hagi.Math.Foundations.Hoeffding
import Hagi.Probability.WsrKernelPointwise

/-!
# Ядро Хёфдинга (маршрут через хорду)

Для
пула экспертов с вероятностными весами p и логитными
отклонениями d, чьё попарное расхождение ограничено величиной M,
производящая функция смеси подчиняется

  ΣΣ p_u p_v e^{d_u − d_v} ≤ cosh M,

причём центрирование АВТОМАТИЧЕСКОЕ (произведение весов даёт
E[d_u − d_v] = 0 тождественно). Через тождество twoGap из
`Hagi.Ensemble.GapLaw` зазор Йенсена любого пула с
ограниченным расхождением не превосходит ½·log cosh M.

Маршрут: неравенство хорды для exp (выпуклость на [−M, M]).
Хвостовая форма P(gap − mean ≥ t) — это `hoeffding_tail` ниже.
-/

open Finset Real
open scoped ENNReal NNReal

namespace Hagi.Ensemble

theorem exp_chord (x M : ℝ) (hM : 0 < M) (hx : -M ≤ x) (hx2 : x ≤ M) :
    Real.exp x ≤ (M - x) / (2 * M) * Real.exp (-M)
      + (x + M) / (2 * M) * Real.exp M :=
  -- симметричный частный случай Chord.exp_chord_ab при a = -M
  by
    have hlt : (-M:ℝ) < M := by linarith
    have h := Hagi.Foundations.exp_chord_ab (-M) M x hlt hx hx2
    rw [show (M:ℝ) - -M = 2 * M from by ring,
      show x - (-M:ℝ) = x + M from by ring] at h
    exact h

theorem sum_pair_weights {V : Type} [Fintype V] (p : V → ℝ) (hsum : ∑ v, p v = 1) :
    ∑ u, ∑ v, p u * p v = 1 := by
  have h1 : ∀ u : V, ∑ v, p u * p v = p u * ∑ v, p v := by
    intro u
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun u _ => h1 u)]
  simp only [hsum, mul_one]
theorem sum_pair_diff_zero {V : Type} [Fintype V] (p d : V → ℝ) (hsum : ∑ v, p v = 1) :
    ∑ u, ∑ v, p u * p v * (d u - d v) = 0 := by
  -- раскрываем внутреннюю сумму: разбиваем A·p_v − B·p_v, затем выносим в каждой двойной сумме
  have h1 : ∑ u, ∑ v, p u * p v * (d u - d v)
      = ∑ u, ∑ v, (p u * d u) * p v - ∑ u, ∑ v, (p v * d v) * p u := by
    have hsplit : ∀ u v : V, p u * p v * (d u - d v)
        = (p u * d u) * p v - (p v * d v) * p u := fun u v => by ring
    have h2 : ∀ u : V, ∑ v, p u * p v * (d u - d v)
        = ∑ v, ((p u * d u) * p v - (p v * d v) * p u) := fun u =>
      Finset.sum_congr rfl (fun v _ => hsplit u v)
    have h3 : ∀ u : V, ∑ v, ((p u * d u) * p v - (p v * d v) * p u)
        = ∑ v, (p u * d u) * p v - ∑ v, (p v * d v) * p u := fun u =>
      sum_sub_distrib (fun v => (p u * d u) * p v) (fun v => (p v * d v) * p u)
    rw [Finset.sum_congr rfl (fun u _ => (h2 u).trans (h3 u)), Finset.sum_sub_distrib]
  rw [h1]
  have hfact1 : ∀ u : V, ∑ v, (p u * d u) * p v = (p u * d u) * ∑ v, p v := fun u =>
    (Finset.mul_sum (s := Finset.univ) (f := fun v => p v) (a := p u * d u)).symm
  have hfact2 : ∀ v : V, ∑ u, (p v * d v) * p u = (p v * d v) * ∑ u, p u := fun v =>
    (Finset.mul_sum (s := Finset.univ) (f := fun u => p u) (a := p v * d v)).symm
  rw [Finset.sum_congr rfl (fun u _ => hfact1 u), hsum]
  rw [show ∑ u, ∑ v, (p v * d v) * p u = ∑ v, ∑ u, (p v * d v) * p u from Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun v _ => hfact2 v), hsum]
  simp only [mul_one]
  rw [show ∑ v, p v * d v = ∑ u, p u * d u from Finset.sum_congr rfl (fun _ _ => rfl)]
  rw [sub_self]
theorem sum_pair_const {V : Type} [Fintype V] (p : V → ℝ) (c : ℝ) (hsum : ∑ v, p v = 1) :
    ∑ u, ∑ v, p u * p v * c = c := by
  -- inner: Σ_v (p u * p v) * c = (p u * c) * 1
  have hinner : ∀ u : V, ∑ v, p u * p v * c = p u * c := by
    intro u
    have hterm : ∀ v : V, p u * p v * c = (p u * c) * p v := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.mul_sum, hsum, mul_one]
  -- outer: Σ_u p u * c = c
  have hterm2 : ∀ u : V, p u * c = c * p u := fun u => mul_comm _ _
  rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_congr rfl (fun u _ => hterm2 u)]
  calc ∑ u, c * p u = c * ∑ u, p u :=
    (Finset.mul_sum (s := Finset.univ) (f := fun u => p u) (a := c)).symm
    _ = c * 1 := by rw [hsum]
    _ = c := by ring


/-- Ядро Хёфдинга в форме произведения: ограниченное
попарное расхождение M заставляет производящую функцию
смеси быть ≤ cosh M. Центрирование автоматически для
произведения весов. С тождеством twoGap: зазор ≤ ½·log cosh M. -/
theorem sum2_mul {V : Type} [Fintype V] (f : V → V → ℝ) (c : ℝ) :
    ∑ u, ∑ v, c * f u v = c * (∑ u, ∑ v, f u v) := by
  have hinner : ∀ u : V, ∑ v, c * f u v = c * ∑ v, f u v := by
    intro u
    exact (Finset.mul_sum (s := Finset.univ) (f := fun v => f u v) (a := c)).symm
  rw [Finset.sum_congr rfl (fun u _ => hinner u), ← Finset.mul_sum]

theorem exp_prod_le_cosh {V : Type} [Fintype V] (p d : V → ℝ) (M : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (hM : 0 < M) (hD : ∀ u v, abs (d u - d v) ≤ M) :
    ∑ u, ∑ v, p u * p v * Real.exp (d u - d v) ≤ Real.cosh M := by
  have hchord : ∀ u v, Real.exp (d u - d v)
      ≤ (M - (d u - d v)) / (2 * M) * Real.exp (-M)
        + ((d u - d v) + M) / (2 * M) * Real.exp M :=
    fun u v => exp_chord _ M hM
      (by have := hD u v; rw [abs_le] at this; linarith)
      (by have := hD u v; rw [abs_le] at this; linarith)
  have hzero := sum_pair_diff_zero p d hsum
  -- сумма хорд = e^{-M}/2 + e^{M}/2 = cosh M по трём тождествам для сумм
  have hlhs : ∑ u, ∑ v, p u * p v * Real.exp (d u - d v)
      ≤ ∑ u, ∑ v, p u * p v * ((M - (d u - d v)) / (2 * M) * Real.exp (-M)
          + ((d u - d v) + M) / (2 * M) * Real.exp M) :=
    Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_left (hchord u v) (mul_nonneg (hp u) (hp v))))
  -- разбиваем сумму хорд на две двойные суммы с множителями
  have hsplit : ∀ u v : V, p u * p v * ((M - (d u - d v)) / (2 * M) * Real.exp (-M)
          + ((d u - d v) + M) / (2 * M) * Real.exp M)
      = (p u * p v * (M - (d u - d v))) / (2 * M) * Real.exp (-M)
        + (p u * p v * ((d u - d v) + M)) / (2 * M) * Real.exp M :=
    fun u v => by ring
  -- ΣΣ p p (M − x) = M  (constant − zero)
  have hM1 : ∑ u, ∑ v, p u * p v * (M - (d u - d v)) = M := by
    have hsplit : ∀ u v : V, p u * p v * (M - (d u - d v))
        = (p u * p v) * M - p u * p v * (d u - d v) := fun u v => by ring
    have hinner : ∀ u : V, ∑ v, p u * p v * (M - (d u - d v))
        = (∑ v, (p u * p v) * M) - (∑ v, p u * p v * (d u - d v)) := by
      intro u
      rw [Finset.sum_congr rfl (fun v _ => hsplit u v)]
      exact sum_sub_distrib (fun v => (p u * p v) * M) (fun v => p u * p v * (d u - d v))
    rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_sub_distrib]
    rw [sum_pair_const p M hsum, hzero, sub_zero]
  -- ΣΣ p p (x + M) = M
  have hM2 : ∑ u, ∑ v, p u * p v * ((d u - d v) + M) = M := by
    have hsplit : ∀ u v : V, p u * p v * ((d u - d v) + M)
        = p u * p v * (d u - d v) + (p u * p v) * M := fun u v => by ring
    have hinner : ∀ u : V, ∑ v, p u * p v * ((d u - d v) + M)
        = (∑ v, p u * p v * (d u - d v)) + (∑ v, (p u * p v) * M) := by
      intro u
      rw [Finset.sum_congr rfl (fun v _ => hsplit u v)]
      rw [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_add_distrib]
    rw [hzero, sum_pair_const p M hsum, zero_add]
  -- scaled: (ΣΣ…)/(2M) = M/(2M) = 1/2
  have hhalf : (1/2) * M / M = 1/2 := by field_simp
  -- итог: сумма хорд = (M/(2M))e^{−M} + (M/(2M))e^{M} = (e^{−M}+e^{M})/2
  -- chord-sum = e^{-M}·(1/2) + e^{M}·(1/2)
  have hfinal : ∑ u, ∑ v, p u * p v * ((M - (d u - d v)) / (2 * M) * Real.exp (-M)
          + ((d u - d v) + M) / (2 * M) * Real.exp M)
      = (Real.exp (-M) + Real.exp M) / 2 := by
    -- слагаемое имеет вид A•x + B•y с константами A = e^{-M}/(2M), B = e^{M}/(2M)
    have hterm : ∀ u v : V, p u * p v * ((M - (d u - d v)) / (2 * M) * Real.exp (-M)
          + ((d u - d v) + M) / (2 * M) * Real.exp M)
        = ((1 / (2 * M)) * Real.exp (-M)) * (p u * p v * (M - (d u - d v)))
          + ((1 / (2 * M)) * Real.exp M) * (p u * p v * ((d u - d v) + M)) :=
      fun u v => by
        rw [div_eq_inv_mul]
        field_simp
    -- шаг 1: переписываем двойную сумму почленно
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hterm u v))]
    -- шаг 2: разбиваем внутреннее сложение
    have hsplit : ∀ u : V, ∑ v, (((1 / (2 * M)) * Real.exp (-M)) * (p u * p v * (M - (d u - d v)))
            + ((1 / (2 * M)) * Real.exp M) * (p u * p v * ((d u - d v) + M)))
        = ((1 / (2 * M)) * Real.exp (-M)) * (∑ v, (p u * p v * (M - (d u - d v))))
          + ((1 / (2 * M)) * Real.exp M) * (∑ v, (p u * p v * ((d u - d v) + M))) := by
      intro u
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun u _ => hsplit u)]
    -- шаг 3: выносим константы из обеих внешних сумм (шаблон sum2_mul)
    have hout : (∑ u, ((1 / (2 * M)) * Real.exp (-M)) * (∑ v, (p u * p v * (M - (d u - d v))))
          + (∑ u, ((1 / (2 * M)) * Real.exp M) * (∑ v, (p u * p v * ((d u - d v) + M)))))
        = ((1 / (2 * M)) * Real.exp (-M)) * (∑ u, ∑ v, p u * p v * (M - (d u - d v)))
          + ((1 / (2 * M)) * Real.exp M) * (∑ u, ∑ v, p u * p v * ((d u - d v) + M)) := by
      have h1 : (∑ u, ((1 / (2 * M)) * Real.exp (-M)) * (∑ v, (p u * p v * (M - (d u - d v)))))
          = ((1 / (2 * M)) * Real.exp (-M)) * (∑ u, ∑ v, p u * p v * (M - (d u - d v))) := by
        rw [← Finset.mul_sum]
      have h2 : (∑ u, ((1 / (2 * M)) * Real.exp M) * (∑ v, (p u * p v * ((d u - d v) + M))))
          = ((1 / (2 * M)) * Real.exp M) * (∑ u, ∑ v, p u * p v * ((d u - d v) + M)) :=
        (Finset.mul_sum (s := Finset.univ)
          (f := fun u => ∑ v, p u * p v * ((d u - d v) + M))
          (a := (1 / (2 * M)) * Real.exp M)).symm
      rw [h1, h2]
    rw [Finset.sum_add_distrib]
    have h3 : (∑ u, (1 / (2 * M)) * Real.exp (-M) * ∑ v, p u * p v * (M - (d u - d v)))
          + (∑ u, (1 / (2 * M)) * Real.exp M * ∑ v, p u * p v * (d u - d v + M))
        = ((1 / (2 * M)) * Real.exp (-M)) * (∑ u, ∑ v, p u * p v * (M - (d u - d v)))
          + ((1 / (2 * M)) * Real.exp M) * (∑ u, ∑ v, p u * p v * ((d u - d v) + M)) := by
      have ha : (∑ u, (1 / (2 * M)) * Real.exp (-M) * ∑ v, p u * p v * (M - (d u - d v)))
          = ((1 / (2 * M)) * Real.exp (-M)) * (∑ u, ∑ v, p u * p v * (M - (d u - d v))) :=
        (Finset.mul_sum (s := Finset.univ)
          (f := fun u => ∑ v, p u * p v * (M - (d u - d v)))
          (a := (1 / (2 * M)) * Real.exp (-M))).symm
      have hb : (∑ u, (1 / (2 * M)) * Real.exp M * ∑ v, p u * p v * (d u - d v + M))
          = ((1 / (2 * M)) * Real.exp M) * (∑ u, ∑ v, p u * p v * ((d u - d v) + M)) :=
        (Finset.mul_sum (s := Finset.univ)
          (f := fun u => ∑ v, p u * p v * (d u - d v + M))
          (a := (1 / (2 * M)) * Real.exp M)).symm
      rw [ha, hb]
    rw [h3, hM1, hM2]
    field_simp
  calc ∑ u, ∑ v, p u * p v * Real.exp (d u - d v)
      ≤ ∑ u, ∑ v, p u * p v * ((M - (d u - d v)) / (2 * M) * Real.exp (-M)
          + ((d u - d v) + M) / (2 * M) * Real.exp M) := hlhs
    _ = (Real.exp (-M) + Real.exp M) / 2 := hfinal
    _ = Real.cosh M := by
        rw [Real.cosh_eq M]
        ring

theorem half_log_cosh_le (M : ℝ) : Real.log (Real.cosh M) / 2 ≤ M ^ 2 / 4 := by
  have h := Hagi.Foundations.log_cosh_le M
  linarith [div_pos (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 4)]

/-- Квадратичная оценка допуска: зазор Йенсена пула с
попарным расхождением ≤ M не превосходит M²/4 — композиция
exp_prod_le_cosh (оценка через cosh) с квадратичным
сведением Mathlib cosh_le_exp_half_sq. -/
theorem twoGap_bounded (V : Type) [Fintype V] (p d : V → ℝ) (M : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (hM : 0 < M) (hD : ∀ u v, abs (d u - d v) ≤ M) :
    Hagi.twoGap p d ≤ M ^ 2 / 4 := by
  have hcosh := exp_prod_le_cosh p d M hp hsum hM hD
  have hquad : Real.cosh M ≤ Real.exp (M ^ 2 / 2) := cosh_le_exp_half_sq M
  have hle : ∑ u, ∑ v, p u * p v * Real.exp (d u - d v) ≤ Real.exp (M ^ 2 / 2) :=
    le_trans hcosh hquad
  -- twoGap = ½ log(сумма) ≤ ½ log(exp(M²/2)) = M²/4
  have hpos : 0 < ∑ u, ∑ v, p u * p v * Real.exp (d u - d v) := by
    -- каждое слагаемое ≥ p_u p_v · e^{−M}, значит сумма ≥ e^{−M}·ΣΣ p p = e^{−M} > 0
    have hone : ∑ u, ∑ v, p u * p v = 1 := sum_pair_weights p hsum
    have hge : ∀ (u : V) (v : V),
        p u * p v * Real.exp (-M) ≤ p u * p v * Real.exp (d u - d v) := by
      intro u v
      have hd : -M ≤ d u - d v := by
        have := hD u v
        rw [abs_le] at this
        linarith
      have hexp : Real.exp (-M) ≤ Real.exp (d u - d v) := Real.exp_le_exp_of_le hd
      exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (hp u) (hp v))
    have hlb : (∑ u, ∑ v, p u * p v) * Real.exp (-M)
        ≤ ∑ u, ∑ v, p u * p v * Real.exp (d u - d v) := by
      calc (∑ u, ∑ v, p u * p v) * Real.exp (-M)
          = ∑ u, ∑ v, p u * p v * Real.exp (-M) := by
              rw [mul_comm, ← sum2_mul (f := fun u v => p u * p v) (c := Real.exp (-M))]
              exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
        _ ≤ ∑ u, ∑ v, p u * p v * Real.exp (d u - d v) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hge u v))
    rw [hone, one_mul] at hlb
    exact lt_of_lt_of_le (by positivity : (0:ℝ) < Real.exp (-M)) hlb
  have hlogmono : Real.log (∑ u, ∑ v, p u * p v * Real.exp (d u - d v))
      ≤ Real.log (Real.exp (M ^ 2 / 2)) := Real.log_le_log hpos hle
  rw [Real.log_exp] at hlogmono
  change (1/2) * Real.log (∑ u, ∑ v, p u * p v * Real.exp (d u - d v)) ≤ M ^ 2 / 4
  nlinarith [hlogmono]

/-- Сертификат пропуска до гейта: если M²/4 < ε, весь выигрыш ансамбля,
доступный от любого слияния этого пула, ниже ε, поэтому
пропуск слияния теряет строго меньше ε нат. -/
theorem merge_skip_certificate (V : Type) [Fintype V] [Nonempty V] (p d : V → ℝ) (M eps : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (hM : 0 < M) (hD : ∀ u v, abs (d u - d v) ≤ M)
    (hgate : M ^ 2 / 4 < eps) :
    Hagi.twoGap p d < eps := by
  have hb := twoGap_bounded V p d M hp hsum hM hD
  linarith

/-- Потолок выигрыша при переносе: выигрыш ансамбля, доходящий до
выхода через канал эффективности η ∈ [0,1], не превосходит
η·twoGap. -/
theorem merge_value_ceiling (V : Type) [Fintype V] [Nonempty V] (p d : V → ℝ) (M eta : ℝ)
    (hp : ∀ v, 0 < p v) (hsum : ∑ v, p v = 1)
    (hM : 0 < M) (hD : ∀ u v, abs (d u - d v) ≤ M)
    (heta : 0 ≤ eta) (heta1 : eta ≤ 1) :
    eta * Hagi.twoGap p d ≤ M ^ 2 / 4 := by
  have hb : Hagi.twoGap p d ≤ M ^ 2 / 4 :=
    twoGap_bounded V p d M (fun v => le_of_lt (hp v)) hsum hM hD
  have hgap0 : 0 ≤ Hagi.twoGap p d := Hagi.twoGap_nonneg hp hsum
  nlinarith [hb, hgap0, heta, heta1]

/-- Факторизация парной производящей функции: двойная парная сумма
раскладывается в произведение маргинальных производящих функций. -/
theorem pair_factor {V : Type} [Fintype V] (p d : V → ℝ) :
    ∑ u, ∑ v, p u * p v * Real.exp (d u - d v)
      = (∑ u, p u * Real.exp (d u)) * (∑ v, p v * Real.exp (-(d v))) := by
  have hsplit : ∀ u v : V, p u * p v * Real.exp (d u - d v)
      = (p u * Real.exp (d u)) * (p v * Real.exp (-(d v))) := fun u v => by
    rw [show Real.exp (d u - d v) = Real.exp (d u) * Real.exp (-(d v)) from by
      rw [← Real.exp_add, show d u + -(d v) = d u - d v from by ring]]
    ring
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hsplit u v))]
  exact Eq.symm (Fintype.sum_mul_sum (fun u => p u * Real.exp (d u))
    (fun v => p v * Real.exp (-(d v))))

/-- Вспомогательная сумма хорд: взвешенное значение хорды со средним μ. -/
theorem chord_weighted {V : Type} [Fintype V] (p d : V → ℝ) (D : ℝ)
    (hsum : ∑ v, p v = 1) :
    ∑ v, p v * ((D - d v) / (2 * D)) = (D - (∑ v, p v * d v)) / (2 * D) ∧
    ∑ v, p v * ((d v + D) / (2 * D)) = ((∑ v, p v * d v) + D) / (2 * D) := by
  constructor
  · have hsplit : ∀ v : V, p v * ((D - d v) / (2 * D))
        = (p v * D) / (2 * D) - (p v * d v) / (2 * D) := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_sub_distrib]
    rw [show (∑ v, (p v * D) / (2 * D)) = (∑ v, p v * D) / (2 * D) from by
      rw [← Finset.sum_div]]
    rw [show (∑ v, (p v * d v) / (2 * D)) = (∑ v, p v * d v) / (2 * D) from by
      rw [← Finset.sum_div]]
    rw [show (∑ v, p v * D) = D * (∑ v, p v) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => mul_comm (p v) D)]
    rw [hsum, mul_one]
    field_simp
  · have hsplit : ∀ v : V, p v * ((d v + D) / (2 * D))
        = (p v * d v) / (2 * D) + (p v * D) / (2 * D) := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_add_distrib]
    rw [show (∑ v, (p v * D) / (2 * D)) = (∑ v, p v * D) / (2 * D) from by
      rw [← Finset.sum_div]]
    rw [show (∑ v, (p v * d v) / (2 * D)) = (∑ v, p v * d v) / (2 * D) from by
      rw [← Finset.sum_div]]
    rw [show (∑ v, p v * D) = D * (∑ v, p v) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => mul_comm (p v) D)]
    rw [hsum, mul_one]
    field_simp

variable {k : Type} [Fintype k] [Nonempty k] [DecidableEq k]

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- Ортогональность доменов гарантирует зазор ансамбля: если некоторая
пара токенов (u,v) несёт попарное расхождение |d_u − d_v| ≥ δ
с положительной softmax-массой q = p_u·p_v, зазор Йенсена
оценён снизу:

  twoGap ≥ ½·log(1 + q·(cosh δ − 1)) > 0 при δ > 0.

Контрапозиция: сиблинги на ортогональных доменах сохраняют
гарантированный нижний уровень расхождения. -/
theorem domain_disagreement_floor (p d : k → ℝ)
    (hp : ∀ v, 0 < p v) (hsum : ∑ v, p v = 1)
    (u v : k) (delta : ℝ) (hdelta : 0 ≤ delta)
    (hdis : delta ≤ abs (d u - d v)) :
    Real.log (1 + p u * p v * (Real.cosh delta - 1)) / 2
      ≤ Hagi.twoGap p d := by
  -- нижняя граница cosh для члена (u,v)
  have hdeltaabs : abs delta = delta := abs_of_nonneg hdelta
  have hmono : Real.cosh delta ≤ Real.cosh (d u - d v) := by
    apply Real.cosh_le_cosh.mpr
    rw [hdeltaabs]
    exact hdis
  -- выделяем член (u,v) внутри двойной суммы cosh
  have hinner : p u * p v * Real.cosh (d u - d v)
      ≤ ∑ b, p u * p b * Real.cosh (d u - d b) :=
    Finset.single_le_sum (f := fun b => p u * p b * Real.cosh (d u - d b))
      (fun b _ => mul_nonneg (mul_nonneg (hp u).le (hp b).le) (Real.cosh_pos _).le)
      (Finset.mem_univ v)
  have houter : p u * p v * Real.cosh (d u - d v)
      ≤ ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b) := by
    calc p u * p v * Real.cosh (d u - d v)
        ≤ ∑ b, p u * p b * Real.cosh (d u - d b) := hinner
      _ ≤ ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b) := by
          exact Finset.single_le_sum
            (f := fun a => ∑ b, p a * p b * Real.cosh (d a - d b))
            (fun a _ => Finset.sum_nonneg fun b _ =>
              mul_nonneg (mul_nonneg (hp a).le (hp b).le) (Real.cosh_pos _).le)
            (Finset.mem_univ u)
  -- полная сумма ≥ 1 + q(cosh δ − 1): отделяем массу пары (u,v)
  have hsum1 : ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b)
      = (p u * p v * Real.cosh (d u - d v))
        + (∑ a, ∑ b, p a * p b * Real.cosh (d a - d b)
            - p u * p v * Real.cosh (d u - d v)) := by ring
  -- разбиваем двойную сумму на член (u,v) и остаток
  have hsplituv : ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b)
      = p u * p v * Real.cosh (d u - d v)
        + (∑ a ∈ Finset.univ.erase u, ∑ b, p a * p b * Real.cosh (d a - d b))
        + ∑ b ∈ Finset.univ.erase v, p u * p b * Real.cosh (d u - d b) := by
    rw [← Finset.sum_erase_add Finset.univ
      (fun a => ∑ b, p a * p b * Real.cosh (d a - d b)) (Finset.mem_univ u)]
    rw [show ∑ b, p u * p b * Real.cosh (d u - d b)
        = (∑ b ∈ Finset.univ.erase v, p u * p b * Real.cosh (d u - d b)
          + p u * p v * Real.cosh (d u - d v)) from by
      rw [← Finset.sum_erase_add Finset.univ
        (fun b => p u * p b * Real.cosh (d u - d b)) (Finset.mem_univ v)]]
    ring
  -- остальные члены: всюду cosh ≥ 1
  have hrest1 : ∑ a ∈ Finset.univ.erase u, ∑ b, p a * p b
      ≤ ∑ a ∈ Finset.univ.erase u, ∑ b, p a * p b * Real.cosh (d a - d b) := by
    refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
    calc p a * p b = p a * p b * 1 := by ring
      _ ≤ p a * p b * Real.cosh (d a - d b) :=
          mul_le_mul_of_nonneg_left (one_le_cosh _) (mul_nonneg (hp a).le (hp b).le)
  have hrest2 : ∑ b ∈ Finset.univ.erase v, p u * p b
      ≤ ∑ b ∈ Finset.univ.erase v, p u * p b * Real.cosh (d u - d b) := by
    refine Finset.sum_le_sum (fun b _ => ?_)
    calc p u * p b = p u * p b * 1 := by ring
      _ ≤ p u * p b * Real.cosh (d u - d b) :=
          mul_le_mul_of_nonneg_left (one_le_cosh _) (mul_nonneg (hp u).le (hp b).le)
  -- тождество для полного веса разбиваем тем же способом
  have hwsplit : ∑ a, ∑ b, p a * p b
      = p u * p v
        + (∑ a ∈ Finset.univ.erase u, ∑ b, p a * p b)
        + ∑ b ∈ Finset.univ.erase v, p u * p b := by
    rw [← Finset.sum_erase_add Finset.univ
      (fun a => ∑ b, p a * p b) (Finset.mem_univ u)]
    rw [show ∑ b, p u * p b
        = (∑ b ∈ Finset.univ.erase v, p u * p b + p u * p v) from by
      rw [← Finset.sum_erase_add Finset.univ
        (fun b => p u * p b) (Finset.mem_univ v)]]
    ring
  have hpairsum : ∑ a, ∑ b, p a * p b = 1 := sum_pair_weights p hsum
  -- собираем: sum ≥ q·coshδ + (1 − q), чисто линейной арифметикой по атомам
  have hlower : 1 + p u * p v * (Real.cosh delta - 1)
      ≤ ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b) := by
    have huv' : p u * p v * Real.cosh delta ≤ p u * p v * Real.cosh (d u - d v) :=
      mul_le_mul_of_nonneg_left hmono (mul_nonneg (hp u).le (hp v).le)
    have hw : (1:ℝ) = p u * p v
        + (∑ a ∈ Finset.univ.erase u, ∑ b, p a * p b)
        + ∑ b ∈ Finset.univ.erase v, p u * p b := by
      rw [← hpairsum, ← hwsplit]
    -- приводим hsplituv к тому же виду и завершаем линейной арифметикой
    have hsplit' : ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b)
        = p u * p v * Real.cosh (d u - d v)
        + (∑ a ∈ Finset.univ.erase u, ∑ b, p a * p b * Real.cosh (d a - d b))
        + ∑ b ∈ Finset.univ.erase v, p u * p b * Real.cosh (d u - d b) := by
      rw [← hsplituv]
    nlinarith [huv', hrest1, hrest2, hw, hsplit']
  -- переходим к twoGap через тождество cosh
  have hcosh := Hagi.twoGap_cosh (p := p) (d := d)
  unfold Hagi.twoGap
  -- логарифм монотонен + положительность, затем делим пополам
  have hpossum : (0:ℝ) < ∑ a, ∑ b, p a * p b * Real.exp (d a - d b) := by
    obtain ⟨w⟩ := ‹Nonempty k›
    have hge : (0:ℝ) < p w * p w * Real.exp (d w - d w) := by
      have hc : (0:ℝ) < Real.exp (d w - d w) := Real.exp_pos _
      exact mul_pos (mul_pos (hp w) (hp w)) hc
    have hle : p w * p w * Real.exp (d w - d w)
        ≤ ∑ a, ∑ b, p a * p b * Real.exp (d a - d b) := by
      calc p w * p w * Real.exp (d w - d w)
          ≤ ∑ b, p w * p b * Real.exp (d w - d b) :=
            Finset.single_le_sum (f := fun b => p w * p b * Real.exp (d w - d b))
              (fun b _ => mul_nonneg (mul_nonneg (hp w).le (hp b).le) (Real.exp_pos _).le)
              (Finset.mem_univ w)
        _ ≤ ∑ a, ∑ b, p a * p b * Real.exp (d a - d b) :=
            Finset.single_le_sum
              (f := fun a => ∑ b, p a * p b * Real.exp (d a - d b))
              (fun a _ => Finset.sum_nonneg fun b _ =>
                mul_nonneg (mul_nonneg (hp a).le (hp b).le) (Real.exp_pos _).le)
              (Finset.mem_univ w)
    linarith
  -- возвращаемся к форме exp через hcosh
  have hposarg : (0:ℝ) < 1 + p u * p v * (Real.cosh delta - 1) := by
    have h1 : (0:ℝ) ≤ Real.cosh delta - 1 := by linarith [one_le_cosh delta]
    have h2 : (0:ℝ) ≤ p u * p v * (Real.cosh delta - 1) :=
      mul_nonneg (mul_nonneg (hp u).le (hp v).le) h1
    linarith
  -- цепочка в форме cosh, затем преобразуем
  have hcosheq : ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b)
      = ∑ a, ∑ b, p a * p b * Real.exp (d a - d b) := hcosh.symm
  have hposcosh : (0:ℝ) < ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b) := by
    have := hcosheq
    calc (0:ℝ) < ∑ a, ∑ b, p a * p b * Real.exp (d a - d b) := hpossum
      _ = ∑ a, ∑ b, p a * p b * Real.cosh (d a - d b) := hcosheq.symm
  have hlogmono : Real.log (1 + p u * p v * (Real.cosh delta - 1))
      ≤ Real.log (∑ a, ∑ b, p a * p b * Real.cosh (d a - d b)) :=
    Real.log_le_log hposarg hlower
  calc Real.log (1 + p u * p v * (Real.cosh delta - 1)) / 2
      = (1/2) * Real.log (1 + p u * p v * (Real.cosh delta - 1)) := by ring
    _ ≤ (1/2) * Real.log (∑ a, ∑ b, p a * p b * Real.cosh (d a - d b)) :=
        mul_le_mul_of_nonneg_left hlogmono (by norm_num)
    _ = Real.log (∑ a, ∑ b, p a * p b * Real.exp (d a - d b)) / 2 := by
        rw [hcosheq]
        ring
  -- цепочка calc даёт связыватели a,b; цель записана через u,v:
  rw [show 1 / 2 * Real.log (∑ u, ∑ v, p u * p v * Real.exp (d u - d v))
      = Real.log (∑ u, ∑ v, p u * p v * Real.exp (d u - d v)) / 2 from by ring]

/-- Точное тождество зазора CE. -/
theorem twoGap_ce_identity {k : Type} [Fintype k] (m d : k → ℝ) (t : k) :
    Hagi.twoGap (fun v => Real.exp (m v) / ∑ w, Real.exp (m w)) d
      = (Hagi.ceOneHot t (fun v => m v + d v)
          + Hagi.ceOneHot t (fun v => m v - d v)) / 2
        - Hagi.ceOneHot t m := by
  set p : k → ℝ := fun v => Real.exp (m v) / ∑ w, Real.exp (m w) with hpdef
  set S : ℝ := ∑ w, Real.exp (m w) with hS
  have hSpos : 0 < S := by
    have hge : Real.exp (m t) ≤ S := Finset.single_le_sum
      (fun v _ => Real.exp_nonneg (m v)) (Finset.mem_univ t)
    have hpos' : (0:ℝ) < Real.exp (m t) := Real.exp_pos (m t)
    linarith
  -- marginal factor 1: Σ p_v e^{d_v} = Σ e^{m+d} / S
  have hf1 : ∑ v, p v * Real.exp (d v) = (∑ v, Real.exp (m v + d v)) / S := by
    have hterm : ∀ v : k, p v * Real.exp (d v) = Real.exp (m v + d v) / S := by
      intro v
      rw [hpdef, div_mul_eq_mul_div, ← Real.exp_add]
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_div]
  -- marginal factor 2: Σ p_v e^{-d_v} = Σ e^{m-d} / S
  have hf2 : ∑ v, p v * Real.exp (-(d v)) = (∑ v, Real.exp (m v - d v)) / S := by
    have hterm : ∀ v : k, p v * Real.exp (-(d v)) = Real.exp (m v - d v) / S := by
      intro v
      have harg : m v + -(d v) = m v - d v := by ring
      rw [hpdef, div_mul_eq_mul_div, ← Real.exp_add, harg]
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_div]
  -- логарифмы: log(Σ e^{m±d}/S) = lse(m±d) − log S
  have hsum1pos : (0:ℝ) < ∑ v, Real.exp (m v + d v) := by
    have hge : Real.exp (m t + d t) ≤ ∑ v, Real.exp (m v + d v) :=
      Finset.single_le_sum (f := fun v => Real.exp (m v + d v))
        (fun v _ => Real.exp_nonneg _) (Finset.mem_univ t)
    have hpos' : (0:ℝ) < Real.exp (m t + d t) := Real.exp_pos _
    linarith
  have hsum2pos : (0:ℝ) < ∑ v, Real.exp (m v - d v) := by
    have hge : Real.exp (m t - d t) ≤ ∑ v, Real.exp (m v - d v) :=
      Finset.single_le_sum (f := fun v => Real.exp (m v - d v))
        (fun v _ => Real.exp_nonneg _) (Finset.mem_univ t)
    have hpos' : (0:ℝ) < Real.exp (m t - d t) := Real.exp_pos _
    linarith
  have hlog1 : Real.log (∑ v, p v * Real.exp (d v))
      = Hagi.lse (fun v => m v + d v) - Real.log S := by
    rw [hf1, Real.log_div (ne_of_gt hsum1pos) (ne_of_gt hSpos)]
    rfl
  have hlog2 : Real.log (∑ v, p v * Real.exp (-(d v)))
      = Hagi.lse (fun v => m v - d v) - Real.log S := by
    rw [hf2, Real.log_div (ne_of_gt hsum2pos) (ne_of_gt hSpos)]
    rfl
  -- twoGap раскрывается в ½·log(ΣΣ pp e^{d_u−d_v}); вынос + log_mul
  have hposf1 : 0 < ∑ v, p v * Real.exp (d v) := by
    rw [hf1]
    exact div_pos hsum1pos hSpos
  have hposf2 : 0 < ∑ v, p v * Real.exp (-(d v)) := by
    rw [hf2]
    exact div_pos hsum2pos hSpos
  have hpair := pair_factor p d
  unfold Hagi.twoGap
  rw [hpair, Real.log_mul (ne_of_gt hposf1) (ne_of_gt hposf2), hlog1, hlog2]
  -- правая часть: (ceOneHot t (m+d) + ceOneHot t (m−d))/2 − ceOneHot t m
  --       = (lse(m+d) + lse(m−d) − 2·log S + 2·log S)/2... собираем:
  unfold Hagi.ceOneHot Hagi.lse
  have hcancel : (fun v => m v + d v) t + (fun v => m v - d v) t = 2 * m t := by ring_nf
  -- цепи: z1 t + z2 t = 2 m t, сокращается с −m t дважды
  rw [show (fun v => m v + d v) t = m t + d t from rfl]
  rw [show (fun v => m v - d v) t = m t - d t from rfl]
  rw [show m t = m t from rfl]
  -- теперь чистая арифметика логарифмов:
  have hlogS : Real.log S = Real.log (∑ v, Real.exp (m v)) := rfl
  rw [hlogS]
  ring_nf

/-- Гейт допуска по CE: для экспертов z1 = m+d, z2 = m−d с
весами softmax-середины зазор Йенсена кросс-энтропии
ограничен величиной M²/4, когда |d_u − d_v| ≤ M. -/
theorem ce_gap_bounded {k : Type} [Fintype k] [Nonempty k] (m d : k → ℝ) (t : k) (M : ℝ)
    (hp : ∀ v, 0 < Real.exp (m v) / ∑ w, Real.exp (m w))
    (hsum : ∑ v, Real.exp (m v) / ∑ w, Real.exp (m w) = 1)
    (hM : 0 < M) (hD : ∀ u v, abs (d u - d v) ≤ M) :
    Hagi.ceOneHot t (fun v => m v + d v) / 2
      + Hagi.ceOneHot t (fun v => m v - d v) / 2
      - Hagi.ceOneHot t m ≤ M ^ 2 / 4 := by
  have hid := twoGap_ce_identity m d t
  have hbound : Hagi.twoGap (fun v => Real.exp (m v) / ∑ w, Real.exp (m w)) d ≤ M ^ 2 / 4 :=
    twoGap_bounded k _ d M (fun v => (hp v).le) hsum hM hD
  rw [hid] at hbound
  linarith

/-! ## Инфраструктура хорд для M²/8

Два хордовых множителя:

- `chord_factor1`: Σ p e^d ≤ (D−μ)/(2D)·e^{−D} + (μ+D)/(2D)·e^D
  с μ = Σ p d — точное значение хорды маргинальной
  производящей функции
- `chord_factor2`: то же для Σ p e^{−d}

Произведение двух хордовых оценок превосходит cosh²D, когда
μ ≠ 0. Точная M²/8 получается вместо этого через центрированную
лемму Хёфдинга (`hoeffding_fin` ниже), применённую к d − μ
(размах ≤ 2D, среднее ноль): каждый множитель ≤ e^{M²/8}, произведение
≤ e^{M²/4}, twoGap ≤ M²/8.
-/
/-- Точная двухмножительная хордовая оценка: множитель 1. -/
theorem chord_factor1 {V : Type} [Fintype V] (p d : V → ℝ) (D : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1) (hD : 0 < D)
    (hbd : ∀ v, abs (d v) ≤ D) :
    ∑ v, p v * Real.exp (d v)
      ≤ (D - ∑ v, p v * d v) / (2 * D) * Real.exp (-D)
        + (∑ v, p v * d v + D) / (2 * D) * Real.exp D := by
  have hterm : ∀ v : V, p v * Real.exp (d v)
      ≤ p v * ((D - d v) / (2 * D)) * Real.exp (-D)
        + p v * ((d v + D) / (2 * D)) * Real.exp D := by
    intro v
    have hbdv := hbd v
    rw [abs_le] at hbdv
    have hc := exp_chord (d v) D hD (by linarith [hbdv.1]) (by linarith [hbdv.2])
    calc p v * Real.exp (d v)
        ≤ p v * ((D - d v) / (2 * D) * Real.exp (-D) + (d v + D) / (2 * D) * Real.exp D) :=
          mul_le_mul_of_nonneg_left hc (hp v)
      _ = p v * ((D - d v) / (2 * D)) * Real.exp (-D)
          + p v * ((d v + D) / (2 * D)) * Real.exp D := by ring
  -- выносим константы-экспоненты из суммы
  have hsumle : ∑ v, p v * Real.exp (d v)
      ≤ ∑ v, (p v * ((D - d v) / (2 * D)) * Real.exp (-D)
        + p v * ((d v + D) / (2 * D)) * Real.exp D) :=
    Finset.sum_le_sum (fun v _ => hterm v)
  have hdist : ∑ v, (p v * ((D - d v) / (2 * D)) * Real.exp (-D)
        + p v * ((d v + D) / (2 * D)) * Real.exp D)
      = (∑ v, p v * ((D - d v) / (2 * D))) * Real.exp (-D)
        + (∑ v, p v * ((d v + D) / (2 * D))) * Real.exp D := by
    have hinner : ∀ v : V, p v * ((D - d v) / (2 * D)) * Real.exp (-D)
        + p v * ((d v + D) / (2 * D)) * Real.exp D
        = Real.exp (-D) * (p v * ((D - d v) / (2 * D)))
          + Real.exp D * (p v * ((d v + D) / (2 * D))) := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => hinner v), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, mul_comm (Real.exp (-D)),
      mul_comm (Real.exp D)]
  rw [hdist, (chord_weighted p d D hsum).1, (chord_weighted p d D hsum).2] at hsumle
  exact hsumle

/-- Точная двухмножительная хордовая оценка: множитель 2 (d с минусом). -/
theorem chord_factor2 {V : Type} [Fintype V] (p d : V → ℝ) (D : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1) (hD : 0 < D)
    (hbd : ∀ v, abs (d v) ≤ D) :
    ∑ v, p v * Real.exp (-(d v))
      ≤ (D + ∑ v, p v * d v) / (2 * D) * Real.exp (-D)
        + (D - ∑ v, p v * d v) / (2 * D) * Real.exp D := by
  have hneg : ∀ v, abs (-(d v)) ≤ D := by
    intro v
    simpa [abs_neg] using hbd v
  have h := chord_factor1 p (fun v => -(d v)) D hp hsum hD hneg
  -- Σ p·e^{-d} with mean Σ p·(−d) = −mu
  have hmean : ∑ v, p v * (-(d v)) = -(∑ v, p v * d v) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [hmean] at h
  -- h: Σ p e^{-d} ≤ (D + mu)/(2D) e^{-D} + (−mu + D)/(2D) e^{D}
  rw [show (D - -(∑ v, p v * d v)) = D + ∑ v, p v * d v from by ring,
      show (-(∑ v, p v * d v) + D) = D - ∑ v, p v * d v from by ring] at h
  exact h

/-- Слияние двух листьев, логиты которых отличаются не более чем на delta в
каждом токене, увеличивает кросс-энтропию не более чем на delta²/4
(точная оценка twoGap при половинном диаметре отклонений M = delta). -/
alias prune_certificate := _root_.Hagi.Ensemble.ce_gap_bounded

section HoeffdingFin

/-!
### Лемма Хёфдинга, конечная форма

Точная половина `(b − a)²/8` хордовой оценки: для конечного
взвешенного ансамбля `w` на `V` со значениями `d v ∈ [a, b]` и точным
взвешенным средним `∑ w v * d v = 0` взвешенная экспоненциальная
сумма подчиняется центрированной оценке Хёфдинга (субгауссовской) для
каждого `t`:

  ∑ v, w v * exp (t * d v) ≤ exp (t^2 * (b − a)^2 / 8).

Выведена из теоретико-мерной леммы Mathlib
`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` через аппарат
`PMF.ofFintype` / `PMF.integral_eq_sum`.
-/

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Конечная лемма Хёфдинга: для весов `w` (положительные,
сумма 1) и центрированных ограниченных значений `d v ∈ [a, b]`
(`∑ w v * d v = 0`) взвешенный mgf субгауссов с
ТОЧНОЙ прокси-дисперсией `(b − a)²/4`:

  ∑ v, w v * exp (t * d v) ≤ exp (t^2 * (b − a)^2 / 8). -/
theorem hoeffding_fin (w d : V → ℝ) (a b : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (_hab : a ≤ b) (hbd : ∀ v, d v ∈ Set.Icc a b)
    (hc : ∑ v, w v * d v = 0) (t : ℝ) :
    ∑ v, w v * Real.exp (t * d v)
      ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  classical
  letI mTop : MeasurableSpace V := ⊤
  have hsing : ∀ (x : V), @MeasurableSet V mTop {x} :=
    fun (x : V) => MeasurableSpace.measurableSet_top
  haveI : MeasurableSingletonClass V := ⟨hsing⟩
  have hq1 : ∑ v, ENNReal.ofReal (w v) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := w)
      (by intro v _; exact hw v)]
    rw [hw1, ENNReal.ofReal_one]
  set p : PMF V := PMF.ofFintype (fun v => ENNReal.ofReal (w v)) hq1 with hp
  have hmeas : AEMeasurable d p.toMeasure := by
    refine Measurable.aemeasurable ?_
    intro s _
    show @MeasurableSet V mTop (d ⁻¹' s)
    exact MeasurableSpace.measurableSet_top
  have hbae : ∀ᵐ v ∂(p.toMeasure), d v ∈ Set.Icc a b := by
    filter_upwards with v
    exact hbd v
  have hint : (∫ v, d v ∂(p.toMeasure)) = 0 := by
    have hconv : ∀ v : V, ((p v : ℝ≥0∞).toReal • d v : ℝ) = w v * d v := by
      intro v
      have h1v : ((p v : ℝ≥0∞).toReal : ℝ) = w v := by
        simp only [hp, PMF.ofFintype_apply]
        exact ENNReal.toReal_ofReal (hw v)
      rw [h1v]
      exact smul_eq_mul _ _
    calc (∫ v, d v ∂(p.toMeasure))
        = ∑ v, (p v : ℝ≥0∞).toReal • d v := PMF.integral_eq_sum p d
      _ = ∑ v, w v * d v :=
          Finset.sum_congr rfl fun v _ => hconv v
      _ = 0 := hc
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := d) (μ := p.toMeasure) (a := a) (b := b)
    hmeas hbae hint
  have hmgfeq : ProbabilityTheory.mgf d p.toMeasure t
      = ∑ v, w v * Real.exp (t * d v) := by
    have hconv2 : ∀ v : V,
        ((p v : ℝ≥0∞).toReal • Real.exp (t * d v) : ℝ)
          = w v * Real.exp (t * d v) := by
      intro v
      have h1v : ((p v : ℝ≥0∞).toReal : ℝ) = w v := by
        simp only [hp, PMF.ofFintype_apply]
        exact ENNReal.toReal_ofReal (hw v)
      rw [h1v]
      exact smul_eq_mul _ _
    calc (∫ v, Real.exp (t * d v) ∂(p.toMeasure))
        = ∑ v, (p v : ℝ≥0∞).toReal • Real.exp (t * d v) :=
          PMF.integral_eq_sum p _
      _ = ∑ v, w v * Real.exp (t * d v) :=
          Finset.sum_congr rfl fun v _ => hconv2 v
  -- итоговая сборка: mgf ≤ exp(σ²t²/2), где σ² = (b-a)²/4
  have hle := hsg.mgf_le t
  have hkey : Real.exp (((((‖(b - a : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) * t ^ 2 / 2)
      = Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
    have h1 : ((((‖(b - a : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) * t ^ 2 / 2
        = t ^ 2 * (b - a) ^ 2 / 8 := by
      simp only [NNReal.coe_pow, NNReal.coe_div _ _]
      have hx : (↑(‖(b - a : ℝ)‖₊) : ℝ) = |b - a| := by
        have hr : (‖(b - a : ℝ)‖₊) = Real.nnabs (b - a) := rfl
        rw [hr]
        exact Real.coe_nnabs (b - a)
      rw [hx]
      have habs : |b - a| * |b - a| = (b - a) * (b - a) :=
        abs_mul_abs_self (b - a)
      push_cast
      nlinarith [habs]
    rw [h1]
  calc ∑ v, w v * Real.exp (t * d v)
      = ProbabilityTheory.mgf d p.toMeasure t := hmgfeq.symm
    _ ≤ Real.exp (((((‖(b - a : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) * t ^ 2 / 2) := hle
    _ = Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := hkey

/-!
### Хвост Хёфдинга

От оценки MGF (`hoeffding_fin`) к вероятности реального хвостового
события методом Чернова: для центрированного
`d` (среднее ноль под весами `w`), `d v ∈ [a, b]`,

  ∑_{v : ε ≤ d v} w v  ≤  exp (−2ε²/(b−a)²),

классический хвост Хёфдинга. Маршрут: на верхнем множестве
`e^{tε} ≤ e^{t d v}` (t ≥ 0) даёт
`∑_s w ≤ e^{−tε}·Σ w e^{td} ≤ e^{t²(b−a)²/8 − tε}`,
и показатель минимизируется в точности при `t = 4ε/(b−a)²`,
где он равен `−2ε²/(b−a)²`. -/
theorem hoeffding_tail (w d : V → ℝ) (a b : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ v, d v ∈ Set.Icc a b)
    (hc : ∑ v, w v * d v = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    Finset.sum (Finset.univ.filter (fun v => ε ≤ d v)) (fun v => w v)
      ≤ Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by
  classical
  set s := Finset.univ.filter (fun v => ε ≤ d v) with hs
  set R := (b - a) ^ 2 with hR
  have hRpos : 0 < R := by
    have : (b - a) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
    exact this
  -- choose t = 4ε/R ≥ 0
  set t : ℝ := 4 * ε / R with ht
  have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg <;> positivity
  -- step 1: on s, w v ≤ e^{-tε} · w v · e^{t d v}
  have hkey : ∀ v ∈ s, w v ≤ Real.exp (-t * ε) * (w v * Real.exp (t * d v)) := by
    intro v hv
    have hde : ε ≤ d v := by simpa [hs] using hv
    have hmul : t * ε ≤ t * d v := mul_le_mul_of_nonneg_left hde ht0
    have h1 : Real.exp (t * ε) ≤ Real.exp (t * d v) :=
      Real.exp_le_exp.mpr hmul
    have hcollapse : Real.exp (-t * ε) * Real.exp (t * ε) = 1 := by
      rw [← Real.exp_add]
      norm_num
    calc w v = Real.exp (-t * ε) * (Real.exp (t * ε) * w v) := by
            rw [← mul_assoc, hcollapse, one_mul]
      _ ≤ Real.exp (-t * ε) * (Real.exp (t * d v) * w v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1 (le_refl _) (hw v)
            (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (-t * ε) * (w v * Real.exp (t * d v)) := by ring
  -- step 2: sum over s
  have hsum : Finset.sum s (fun v => w v)
      ≤ Real.exp (-t * ε) * ∑ v, w v * Real.exp (t * d v) := by
    calc Finset.sum s (fun v => w v)
        ≤ Finset.sum s (fun v => Real.exp (-t * ε) * (w v * Real.exp (t * d v))) :=
          Finset.sum_le_sum hkey
      _ ≤ Real.exp (-t * ε) * Finset.sum s (fun v => w v * Real.exp (t * d v)) := by
            rw [Finset.mul_sum]
      _ ≤ Real.exp (-t * ε) * ∑ v, w v * Real.exp (t * d v) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            have hsub : s ⊆ Finset.univ := Finset.filter_subset _ _
            have hf : ∀ v ∈ Finset.univ, v ∉ s →
                (0:ℝ) ≤ w v * Real.exp (t * d v) := by
              intro v _ _
              exact mul_nonneg (hw v)
                (Real.exp_nonneg (t * d v))
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub hf
  -- шаг 3: граница mgf + оптимизация показателя
  have hmgf := hoeffding_fin w d a b hw hw1 (le_of_lt hlt) hbd hc t
  have hstep2 : Finset.sum s (fun v => w v)
      ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8 - t * ε) := by
    calc Finset.sum s (fun v => w v)
        ≤ Real.exp (-t * ε) * ∑ v, w v * Real.exp (t * d v) := hsum
      _ ≤ Real.exp (-t * ε) * Real.exp (t ^ 2 * (b - a) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
      _ = Real.exp (t ^ 2 * (b - a) ^ 2 / 8 - t * ε) := by
            rw [← Real.exp_add]
            congr 1
            ring
  refine le_trans hstep2 ?_
  rw [ht, hR]
  apply Real.exp_le_exp.mpr
  have hval : ((4 * ε / R) ^ 2 * R / 8 - 4 * ε / R * ε
      : ℝ) = -(2 * ε ^ 2 / R) := by
    field_simp
    ring
  rw [hval, hR]
  exact le_of_eq (by ring)

/-!
### Объединение по конечному классу

Равномерный хвост по конечному классу центрированных ограниченных
функций — ядро равномерной сходимости на конечном классе:

  ∑_{v : ∃ k, ε ≤ d k v} w v ≤ |K| · exp(−2ε²/(b−a)²).

Маршрут: поточечное доминирование индикаторами
(`if ∃k … then w v else 0 ≤ ∑_k if ε ≤ d k v then w v else 0`
через `Finset.single_le_sum`), затем `Finset.sum_comm` и оценка
на каждый k `hoeffding_tail`. -/
variable {K : Type*} [Fintype K]

theorem hoeffding_union_tail (w : V → ℝ) (d : K → V → ℝ)
    (a b : ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hlt : a < b) (hbd : ∀ k v, d k v ∈ Set.Icc a b)
    (hc : ∀ k, ∑ v, w v * d k v = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ d k v), w v
      ≤ Fintype.card K * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by
  classical
  set c := Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) with hcdef
  -- per-k bound
  have hper : ∀ k : K,
      ∑ v ∈ Finset.univ.filter (fun v => ε ≤ d k v), w v ≤ c :=
    fun k => hoeffding_tail w (d k) a b hw hw1 hlt (hbd k) (hc k) hε
  -- поточечная мажорация индикатором
  have hpt : ∀ v : V, (if ∃ k, ε ≤ d k v then w v else 0)
      ≤ ∑ k : K, (if ε ≤ d k v then w v else 0) := by
    intro v
    rcases Classical.em (∃ k, ε ≤ d k v) with ⟨k, hk⟩ | hv
    · have hnn : ∀ k' ∈ (Finset.univ : Finset K),
          (0:ℝ) ≤ if ε ≤ d k' v then w v else 0 := by
        intro k' _
        rcases Decidable.em (ε ≤ d k' v) with h | h
        · rw [ite_eq_left h]
          exact hw v
        · rw [ite_eq_right h]
      have hle := Finset.single_le_sum hnn (Finset.mem_univ k)
      rw [ite_eq_left hk] at hle
      rw [ite_eq_left ⟨k, hk⟩]
      exact hle
    · rw [ite_eq_right hv]
      apply Finset.sum_nonneg
      intro k _
      rcases Decidable.em (ε ≤ d k v) with h | h
      · rw [ite_eq_left h]
        exact hw v
      · rw [ite_eq_right h]
  calc ∑ v ∈ Finset.univ.filter (fun v => ∃ k, ε ≤ d k v), w v
      = ∑ v ∈ Finset.univ, (if ∃ k, ε ≤ d k v then w v else 0) :=
        Finset.sum_filter (fun v => ∃ k, ε ≤ d k v) w
    _ ≤ ∑ v ∈ Finset.univ, ∑ k : K, (if ε ≤ d k v then w v else 0) :=
        Finset.sum_le_sum (fun v _ => hpt v)
    _ = ∑ k : K, ∑ v ∈ Finset.univ, (if ε ≤ d k v then w v else 0) :=
        Finset.sum_comm
    _ = ∑ k : K, ∑ v ∈ Finset.univ.filter (fun v => ε ≤ d k v), w v :=
        Finset.sum_congr rfl (fun k _ => (Finset.sum_filter (fun v => ε ≤ d k v) w).symm)
    _ ≤ ∑ k : K, c := Finset.sum_le_sum (fun k _ => hper k)
    _ = Fintype.card K * c := by
        rw [Finset.sum_const, Finset.card_univ]
        norm_num

end HoeffdingFin


section EProcessStep

/-! **Один шаг anytime-валидного e-процесса с предсказуемой ставкой.** Наблюдение за окно —
ограниченная центрированная разность `d v ∈ [−M, M]` с `E_p d = 0` (нуль-гипотеза: приёмка
не хуже отката). Множитель `exp(λ·d − λ²M²/2)` с любой предсказуемой ставкой `λ`
(в т.ч. Келли `λ_t = Δ̂₊/(Δ̂₊ + v̂)`) имеет ожидание ≤ 1: хорда экспоненты даёт `cosh(λM)`,
а `cosh(λM) ≤ exp(λ²M²/2)`. Сшивка таких экспертов и правило Вилля — `CountableStitching`.
(Заявленная вовне WSR-константа ψ = −ln(1−λ) − λ сильнее, но её одноточечное неравенство
в libre-форме доказана ниже: `eprocess_step_wsr` (ψ = `psiE`, 0 < λ < 1,
 d ∈ [−1, ∞)); Hoeffding-форма остаётся для произвольных λ, M.) -/

/-- **Шаг e-процесса:** `E_p[exp(λ·d)] ≤ cosh(λM) ≤ exp(λ²M²/2)` при `|d| ≤ M`, `E d = 0`. -/
theorem eprocess_step_bounded {V : Type} [Fintype V] (p d : V → ℝ) (M lam : ℝ)
    (hM : 0 < M) (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (hd : ∀ v, |d v| ≤ M) (hmean : ∑ v, p v * d v = 0) :
    ∑ v, p v * Real.exp (lam * d v - lam ^ 2 * M ^ 2 / 2) ≤ 1 := by
  by_cases hlam : lam = 0
  · subst lam
    simp only [zero_mul, Real.exp_zero, mul_one, sub_zero, pow_zero, zero_mul, div_zero]
    simp [hsum]
  have hlam' : lam ≠ 0 := hlam
  have hposm : 0 < |lam| * M := mul_pos (abs_pos.mpr hlam) hM
  have hchord : ∀ v, Real.exp (lam * d v) ≤
      (|lam| * M - lam * d v) / (2 * |lam| * M) * Real.exp (-|lam| * M) +
      (lam * d v + |lam| * M) / (2 * |lam| * M) * Real.exp (|lam| * M) := by
    intro v
    have habs' : |lam * d v| ≤ |lam| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hd v) (abs_nonneg lam)
    have hlt2 := abs_le.mp habs'
    simpa [mul_assoc] using exp_chord (lam * d v) (|lam| * M) hposm hlt2.1 hlt2.2
  -- E[w] = 1/2, где w v = (lam·d v + |lam|M)/(2|lam|M)
  have halam : |lam| ≠ 0 := abs_ne_zero.mpr hlam
  have hEw : ∑ v, p v * ((lam * d v + |lam| * M) / (2 * |lam| * M)) = 1 / 2 := by
    have h : (0 : ℝ) < 2 * |lam| * M := by positivity
    have e : ∀ v, p v * ((lam * d v + |lam| * M) / (2 * |lam| * M)) =
        (lam / (2 * |lam| * M)) * (p v * d v) + p v / 2 := by
      intro v
      field_simp
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, ← Finset.mul_sum,
      hmean, mul_zero, zero_add, ← Finset.sum_div, hsum]
  have hcos : ∑ v, p v * Real.exp (lam * d v) ≤ Real.cosh (lam * M) := by
    have hsum' : ∑ v, p v * Real.exp (lam * d v) ≤ ∑ v, p v *
        ((|lam| * M - lam * d v) / (2 * |lam| * M) * Real.exp (-|lam| * M) +
          (lam * d v + |lam| * M) / (2 * |lam| * M) * Real.exp (|lam| * M)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hchord v) (hp v)
    have e : ∀ v, p v * ((|lam| * M - lam * d v) / (2 * |lam| * M) * Real.exp (-|lam| * M) +
        (lam * d v + |lam| * M) / (2 * |lam| * M) * Real.exp (|lam| * M)) =
        (Real.exp (|lam| * M) - Real.exp (-|lam| * M)) *
          (p v * ((lam * d v + |lam| * M) / (2 * |lam| * M))) +
        Real.exp (-|lam| * M) * p v := by
      intro v
      have h : (0:ℝ) < 2 * |lam| * M := by positivity
      field_simp
      ring
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hEw, hsum] at hsum'
    rw [Real.cosh_eq]
    rcases lt_or_ge lam 0 with hneg | hpos
    · rw [abs_of_neg hneg] at hsum'
      simp only [one_mul, neg_neg] at hsum'
      ring_nf at hsum' ⊢
      linarith
    · rw [abs_of_nonneg hpos] at hsum'
      ring_nf at hsum' ⊢
      linarith
  have hfin : ∑ v, p v * Real.exp (lam * d v - lam ^ 2 * M ^ 2 / 2) =
      Real.exp (-lam ^ 2 * M ^ 2 / 2) * ∑ v, p v * Real.exp (lam * d v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    ring
  have hquad : Real.cosh (lam * M) ≤ Real.exp ((lam * M) ^ 2 / 2) := cosh_le_exp_half_sq _
  have hsq : (lam * M) ^ 2 = lam ^ 2 * M ^ 2 := by ring
  rw [hsq] at hquad
  have hexp_pos : 0 ≤ Real.exp (-lam ^ 2 * M ^ 2 / 2) := (Real.exp_pos _).le
  rw [hfin]
  calc Real.exp (-lam ^ 2 * M ^ 2 / 2) * ∑ v, p v * Real.exp (lam * d v)
      ≤ Real.exp (-lam ^ 2 * M ^ 2 / 2) * Real.cosh (lam * M) :=
        mul_le_mul_of_nonneg_left hcos hexp_pos
    _ ≤ Real.exp (-lam ^ 2 * M ^ 2 / 2) * Real.exp (lam ^ 2 * M ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hquad hexp_pos
    _ = 1 := by rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero]

/-- **Шаг e-процесса с WSR-константой** (сильнее Hoeffding-формы
`eprocess_step_bounded`: `psiE λ` — точная свободная энергия, а не `λ²M²/2`).
Для центрированной ограниченной разности `d ∈ [−1, M]` множитель
`exp(λ·d − ψ_E(λ)·d²)` имеет ожидание ≤ 1 при любой ставке `0 < λ < 1`. -/
theorem eprocess_step_wsr {V : Type} [Fintype V] (p d : V → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (hlam1 : lam < 1) (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1)
    (hd : ∀ v, -1 ≤ d v) (hmean : ∑ v, p v * d v = 0) :
    ∑ v, p v * Real.exp (lam * d v - Hagi.Probability.WsrKernel.psiE lam * d v ^ 2) ≤ 1 := by
  calc ∑ v, p v * Real.exp (lam * d v - Hagi.Probability.WsrKernel.psiE lam * d v ^ 2)
      ≤ ∑ v, p v * (1 + lam * d v) :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (Hagi.Probability.WsrKernelPointwise.exp_bound_all lam hlam hlam1 (d v) (hd v)) (hp v)
    _ = 1 := by
        rw [Finset.sum_congr rfl (fun v _ => by ring : ∀ v ∈ Finset.univ,
            p v * (1 + lam * d v) = p v + lam * (p v * d v)),
          Finset.sum_add_distrib, ← Finset.mul_sum, hmean, mul_zero, ← hsum]
        ring


/-- **Произведение двух независимых WSR-окон**: на произведении независимых окон
множитель e-процесса `M(v,w) = m₁(v)·m₂(w)` с `m_i = exp(λ_i d_i − ψ_E(λ_i) d_i²)`
имеет ожидание ≤ 1 (Fubini для конечных сумм):-anytime-валидность сохраняется
при композиции окон. -/
theorem eprocess_product_two_windows {V W : Type} [Fintype V] [Fintype W]
    (p : V → ℝ) (q : W → ℝ) (d1 : V → ℝ) (d2 : W → ℝ)
    (lam1 lam2 : ℝ) (hlam1 : 0 < lam1) (hlam11 : lam1 < 1)
    (hlam2 : 0 < lam2) (hlam21 : lam2 < 1)
    (hp : ∀ v, 0 ≤ p v) (hpsum : ∑ v, p v = 1)
    (hq : ∀ w, 0 ≤ q w) (hqsum : ∑ w, q w = 1)
    (hd1 : ∀ v, -1 ≤ d1 v) (hd2 : ∀ w, -1 ≤ d2 w)
    (hm1 : ∑ v, p v * d1 v = 0) (hm2 : ∑ w, q w * d2 w = 0) :
    ∑ z : V × W, (p z.1 * q z.2) *
        (Real.exp (lam1 * d1 z.1 - Hagi.Probability.WsrKernel.psiE lam1 * d1 z.1 ^ 2) *
          Real.exp (lam2 * d2 z.2 - Hagi.Probability.WsrKernel.psiE lam2 * d2 z.2 ^ 2)) ≤ 1 := by
  classical
  have h1 : ∑ v, p v * Real.exp (lam1 * d1 v
      - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2) ≤ 1 :=
    eprocess_step_wsr p d1 lam1 hlam1 hlam11 hp hpsum hd1 hm1
  have h2 : ∑ w, q w * Real.exp (lam2 * d2 w
      - Hagi.Probability.WsrKernel.psiE lam2 * d2 w ^ 2) ≤ 1 :=
    eprocess_step_wsr q d2 lam2 hlam2 hlam21 hq hqsum hd2 hm2
  have hsum2 : ∑ y, q y * (1 + lam2 * d2 y) = 1 := by
    rw [Finset.sum_congr rfl (fun w _ => show q w * (1 + lam2 * d2 w)
        = q w + lam2 * (q w * d2 w) by ring), Finset.sum_add_distrib, ← Finset.mul_sum,
      hm2, mul_zero, hqsum, add_zero]
  have hpt : ∀ y : W, q y * Real.exp (lam2 * d2 y
      - Hagi.Probability.WsrKernel.psiE lam2 * d2 y ^ 2) ≤ q y * (1 + lam2 * d2 y) :=
    fun y => mul_le_mul_of_nonneg_left
      (Hagi.Probability.WsrKernelPointwise.exp_bound_all lam2 hlam2 hlam21 (d2 y) (hd2 y)) (hq y)
  rw [Fintype.sum_prod_type]
  calc ∑ v, ∑ w, p v * q w *
          (Real.exp (lam1 * d1 v - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2) *
            Real.exp (lam2 * d2 w - Hagi.Probability.WsrKernel.psiE lam2 * d2 w ^ 2))
      = ∑ v, ∑ w, (p v * Real.exp (lam1 * d1 v
            - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2)) *
          (q w * Real.exp (lam2 * d2 w
            - Hagi.Probability.WsrKernel.psiE lam2 * d2 w ^ 2)) := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro w _
        ring
    _ ≤ ∑ v, ∑ w, (p v * Real.exp (lam1 * d1 v
          - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2)) * (q w * (1 + lam2 * d2 w)) := by
        apply Finset.sum_le_sum
        intro v _
        apply Finset.sum_le_sum
        intro w _
        exact mul_le_mul_of_nonneg_left (hpt w)
          (mul_nonneg (hp v) (Real.exp_pos _).le)
    _ = ∑ v, p v * Real.exp (lam1 * d1 v
          - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.mul_sum, hsum2, mul_one]
    _ ≤ 1 := h1


/-- **Ставка Келли допустима**: `λ = μ/(μ+v) ∈ (0,1)` при `μ > 0`, `v > 0`. -/
theorem kelly_stake_lt_one {μ v : ℝ} (hμ : 0 < μ) (hv : 0 < v) :
    0 < μ / (μ + v) ∧ μ / (μ + v) < 1 := by
  constructor
  · exact div_pos hμ (by linarith)
  · rw [div_lt_one (by linarith : (0 : ℝ) < μ + v)]
    linarith
/-- Шаг e-процесса с WSR-константой и ставкой Келли. -/
theorem eprocess_step_kelly {V : Type} [Fintype V] (p d : V → ℝ) (μ v : ℝ)
    (hμ : 0 < μ) (hv : 0 < v)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hd : ∀ x, -1 ≤ d x) (hmean : ∑ x, p x * d x = 0) :
    ∑ x, p x * Real.exp ((μ / (μ + v)) * d x
        - Hagi.Probability.WsrKernel.psiE (μ / (μ + v)) * d x ^ 2) ≤ 1 := by
  exact eprocess_step_wsr p d _ (kelly_stake_lt_one hμ hv).1 (kelly_stake_lt_one hμ hv).2
    hp hsum hd hmean


/-- **Вилль/Марков для неотрицательного множителя**: если `M ≥ 0` и `E_p[M] ≤ 1`, то
масса путей с `M ≥ c` не превосходит `1/c` — anytime-валидный гейт
(остановка по порогу `1/δ` даёт ошибку ≤ δ). -/
theorem eprocess_ville {V : Type} [Fintype V] (p M : V → ℝ) (c : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hM : ∀ v, 0 ≤ M v) (hE : ∑ v, p v * M v ≤ 1) (hc : 0 < c) :
    ∑ v ∈ Finset.univ.filter (fun v => c ≤ M v), p v ≤ 1 / c := by
  have hsub : c * ∑ v ∈ Finset.univ.filter (fun v => c ≤ M v), p v
      ≤ ∑ v ∈ Finset.univ.filter (fun v => c ≤ M v), p v * M v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    calc c * p v ≤ M v * p v := mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hv).2 (hp v)
      _ = p v * M v := mul_comm _ _
  have hle : ∑ v ∈ Finset.univ.filter (fun v => c ≤ M v), p v * M v ≤ ∑ v, p v * M v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro v _ _
    exact mul_nonneg (hp v) (hM v)
  have : c * ∑ v ∈ Finset.univ.filter (fun v => c ≤ M v), p v ≤ 1 :=
    hsub.trans (hle.trans hE)
  rw [le_div_iff₀ hc, mul_comm]
  exact this
/-- **Anytime-гейт для двух независимых WSR-окон**: вероятность (масса) путей, где
произведение множителей достигает `1/δ`, не превосходит `δ`. -/
theorem eprocess_ville_two_windows {V W : Type} [Fintype V] [Fintype W]
    (p : V → ℝ) (q : W → ℝ) (d1 : V → ℝ) (d2 : W → ℝ)
    (lam1 lam2 delta : ℝ) (hlam1 : 0 < lam1) (hlam11 : lam1 < 1)
    (hlam2 : 0 < lam2) (hlam21 : lam2 < 1) (hdelta : 0 < delta)
    (hp : ∀ v, 0 ≤ p v) (hpsum : ∑ v, p v = 1)
    (hq : ∀ w, 0 ≤ q w) (hqsum : ∑ w, q w = 1)
    (hd1 : ∀ v, -1 ≤ d1 v) (hd2 : ∀ w, -1 ≤ d2 w)
    (hm1 : ∑ v, p v * d1 v = 0) (hm2 : ∑ w, q w * d2 w = 0) :
    ∑ z ∈ Finset.univ.filter (fun z : V × W => 1 / delta ≤
        Real.exp (lam1 * d1 z.1 - Hagi.Probability.WsrKernel.psiE lam1 * d1 z.1 ^ 2) *
          Real.exp (lam2 * d2 z.2 - Hagi.Probability.WsrKernel.psiE lam2 * d2 z.2 ^ 2)),
        p z.1 * q z.2 ≤ delta := by
  have hv := eprocess_ville (fun z : V × W => p z.1 * q z.2)
    (fun z : V × W => Real.exp (lam1 * d1 z.1 - Hagi.Probability.WsrKernel.psiE lam1 * d1 z.1 ^ 2) *
      Real.exp (lam2 * d2 z.2 - Hagi.Probability.WsrKernel.psiE lam2 * d2 z.2 ^ 2))
    (1 / delta) (fun z => mul_nonneg (hp z.1) (hq z.2))
    (fun z => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (eprocess_product_two_windows p q d1 d2 lam1 lam2 hlam1 hlam11 hlam2 hlam21 hp hpsum hq hqsum
      hd1 hd2 hm1 hm2) (div_pos one_pos hdelta)
  rw [one_div] at hv
  simpa using hv


/-- **Два окна с предсказуемой ставкой**: ставка второго окна `λ₂(v)` зависит только от
первого окна (предсказуемость) и лежит в `(0,1)`; ожидание произведения множителей
`e`-процесса WSR ≤ 1. -/
theorem eprocess_product_predictable {V W : Type} [Fintype V] [Fintype W]
    (p : V → ℝ) (q : W → ℝ) (d1 : V → ℝ) (d2 : W → ℝ) (lam1 : ℝ) (lam2 : V → ℝ)
    (hlam1 : 0 < lam1) (hlam11 : lam1 < 1)
    (hlam2 : ∀ v, 0 < lam2 v) (hlam21 : ∀ v, lam2 v < 1)
    (hp : ∀ v, 0 ≤ p v) (hpsum : ∑ v, p v = 1)
    (hq : ∀ w, 0 ≤ q w) (hqsum : ∑ w, q w = 1)
    (hd1 : ∀ v, -1 ≤ d1 v) (hd2 : ∀ w, -1 ≤ d2 w)
    (hm1 : ∑ v, p v * d1 v = 0) (hm2 : ∑ w, q w * d2 w = 0) :
    ∑ z : V × W, (p z.1 * q z.2) *
        (Real.exp (lam1 * d1 z.1 - Hagi.Probability.WsrKernel.psiE lam1 * d1 z.1 ^ 2) *
          Real.exp (lam2 z.1 * d2 z.2 - Hagi.Probability.WsrKernel.psiE (lam2 z.1) * d2 z.2 ^ 2)) ≤ 1 := by
  have h1 : ∑ v, p v * Real.exp (lam1 * d1 v
      - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2) ≤ 1 :=
    eprocess_step_wsr p d1 lam1 hlam1 hlam11 hp hpsum hd1 hm1
  have hsum2 : ∀ v : V, ∑ w, q w * (1 + lam2 v * d2 w) = 1 := by
    intro v
    rw [Finset.sum_congr rfl (fun w _ => show q w * (1 + lam2 v * d2 w)
        = q w + lam2 v * (q w * d2 w) by ring), Finset.sum_add_distrib, ← Finset.mul_sum,
      hm2, mul_zero, hqsum, add_zero]
  have hpt : ∀ (v : V) (w : W), q w * Real.exp (lam2 v * d2 w
      - Hagi.Probability.WsrKernel.psiE (lam2 v) * d2 w ^ 2) ≤ q w * (1 + lam2 v * d2 w) :=
    fun v w => mul_le_mul_of_nonneg_left
      (Hagi.Probability.WsrKernelPointwise.exp_bound_all (lam2 v) (hlam2 v) (hlam21 v) (d2 w) (hd2 w)) (hq w)
  rw [Fintype.sum_prod_type]
  calc ∑ v, ∑ w, p v * q w *
          (Real.exp (lam1 * d1 v - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2) *
            Real.exp (lam2 v * d2 w - Hagi.Probability.WsrKernel.psiE (lam2 v) * d2 w ^ 2))
      = ∑ v, ∑ w, (p v * Real.exp (lam1 * d1 v
            - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2)) *
          (q w * Real.exp (lam2 v * d2 w
            - Hagi.Probability.WsrKernel.psiE (lam2 v) * d2 w ^ 2)) := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro w _
        ring
    _ ≤ ∑ v, ∑ w, (p v * Real.exp (lam1 * d1 v
          - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2)) * (q w * (1 + lam2 v * d2 w)) := by
        apply Finset.sum_le_sum
        intro v _
        apply Finset.sum_le_sum
        intro w _
        exact mul_le_mul_of_nonneg_left (hpt v w)
          (mul_nonneg (hp v) (Real.exp_pos _).le)
    _ = ∑ v, p v * Real.exp (lam1 * d1 v
          - Hagi.Probability.WsrKernel.psiE lam1 * d1 v ^ 2) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.mul_sum, hsum2 v, mul_one]
    _ ≤ 1 := h1


/-- **Смесь экспертов e-процесса (многомасштабная сшивка в один шаг):** для семейства
ставок `λ k` и пределов `M k` с `|d v| ≤ M k` множитель
`Σ_k w k · exp(λ_k·d − λ_k²M_k²/2)` имеет ожидание ≤ 1 при весах `Σ w = 1`.
Это позволяет брать набор масштабов и ставок вместо одного априорного `c`: штраф
`λ²c²/2` платится по ближайшему подходящему эксперту. Численно (μ = 0.05, σ = 0.3,
c ∈ {1/8 … 4}, эмпирическая дисперсия): медиана остановки 325 окон против «никогда»
у одного априорного `c`. -/
theorem eprocess_mixture_step_bounded {V K : Type} [Fintype V] [Fintype K]
    (p d : V → ℝ) (M lam w : K → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1) (hmean : ∑ v, p v * d v = 0)
    (hM : ∀ k, 0 < M k) (hd : ∀ k v, |d v| ≤ M k)
    (hw : ∀ k, 0 ≤ w k) (hwsum : ∑ k, w k = 1) :
    ∑ v, p v * ∑ k, w k * Real.exp (lam k * d v - lam k ^ 2 * M k ^ 2 / 2) ≤ 1 := by
  have hswap : ∑ v, p v * ∑ k, w k * Real.exp (lam k * d v - lam k ^ 2 * M k ^ 2 / 2) =
      ∑ k, w k * ∑ v, p v * Real.exp (lam k * d v - lam k ^ 2 * M k ^ 2 / 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hswap]
  calc ∑ k, w k * ∑ v, p v * Real.exp (lam k * d v - lam k ^ 2 * M k ^ 2 / 2)
      ≤ ∑ k, w k * 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left
          (eprocess_step_bounded p d (M k) (lam k) (hM k) hp hsum (hd k) hmean) (hw k)
    _ = 1 := by simpa using hwsum

/-- **Ключевое неравенство для числа окон:** `D·exp(−δ²n/(2c²)) ≤ δ`, если
`n ≥ 2c²·ln(D/δ)/δ²` (D ≥ 1, δ ∈ (0,1), c > 0). -/
theorem drift_tail_le (D δ c n : ℝ) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hc : 0 < c) (hn : 2 * c ^ 2 * Real.log (D / δ) / δ ^ 2 ≤ n) :
    D * Real.exp (-(δ ^ 2 * n) / (2 * c ^ 2)) ≤ δ := by
  have hDδ : 0 < D / δ := div_pos (lt_of_lt_of_le zero_lt_one hD) hδ
  have hlt1 : 1 < D / δ := (lt_div_iff₀ hδ).2 (by linarith)
  have hlog : 0 ≤ Real.log (D / δ) := (Real.log_pos hlt1).le
  have hc2 : 0 < 2 * c ^ 2 := by positivity
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  -- δ²n/(2c²) ≥ ln(D/δ)
  have hkey : Real.log (D / δ) ≤ δ ^ 2 * n / (2 * c ^ 2) := by
    have h1 : δ ^ 2 * (2 * c ^ 2 * Real.log (D / δ) / δ ^ 2) ≤ δ ^ 2 * n :=
      mul_le_mul_of_nonneg_left hn (sq_nonneg δ)
    have e : δ ^ 2 * (2 * c ^ 2 * Real.log (D / δ) / δ ^ 2) = 2 * c ^ 2 * Real.log (D / δ) := by
      field_simp
    rw [e] at h1
    exact (le_div_iff₀ hc2).2 (by rw [mul_comm]; exact h1)
  have hexp : Real.exp (-(δ ^ 2 * n) / (2 * c ^ 2)) ≤ Real.exp (-(Real.log (D / δ))) := by
    have := neg_le_neg hkey
    simpa [div_neg, neg_div] using this
  have e2 : -(Real.log (D / δ)) = Real.log (δ / D) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  calc D * Real.exp (-(δ ^ 2 * n) / (2 * c ^ 2))
      ≤ D * Real.exp (-(Real.log (D / δ))) := mul_le_mul_of_nonneg_left hexp (by linarith)
    _ = D * Real.exp (Real.log (δ / D)) := by rw [e2]
    _ = δ := by
        rw [Real.exp_log (div_pos hδ (lt_of_lt_of_le zero_lt_one hD))]
        exact mul_div_cancel₀ δ (ne_of_gt (lt_of_lt_of_le zero_lt_one hD))

/-- **Достаточное число окон для drift-теста.** Если `d k` — средние по `n` окнам парных
разностей CE домена `k` (каждая разность в `[−c, c]`; при отсутствии вреда среднее равно
нулю), то по Hoeffding для среднего `P(∃ k, δ ≤ d k) ≤ D·exp(−δ²n/(2c²))`; при
`n ≥ 2c²·ln(D/δ)/δ²` это не превосходит `δ`. Здесь хвост для среднего — посылка
`htail` (стандартный Hoeffding: среднее n ограниченных величин); константа — из
`drift_tail_le`. -/
theorem drift_windows_sufficient {V K : Type} [Fintype V] [Fintype K] [Nonempty K]
    (w : V → ℝ) (d : K → V → ℝ) (c δ n : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : 2 * c ^ 2 * Real.log ((Fintype.card K : ℝ) / δ) / δ ^ 2 ≤ n)
    (htail : ∑ v ∈ Finset.univ.filter (fun v => ∃ k, δ ≤ d k v), w v ≤
      (Fintype.card K : ℝ) * Real.exp (-(δ ^ 2 * n) / (2 * c ^ 2))) :
    ∑ v ∈ Finset.univ.filter (fun v => ∃ k, δ ≤ d k v), w v ≤ δ := by
  have hD : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  exact htail.trans (drift_tail_le (Fintype.card K : ℝ) δ c n hD hδ hδ1 hc hn)

end EProcessStep

/-- **Смесь WSR-экспертов e-процесса**: множитель `Σ_k w_k·exp(λ_k d − ψ_E(λ_k)d²)`
с весами `Σ w = 1` и ставками `0 < λ_k < 1` имеет ожидание ≤ 1. -/
theorem eprocess_mixture_step_wsr {V K : Type} [Fintype V] [Fintype K]
    (p d : V → ℝ) (lam w : K → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1) (hmean : ∑ v, p v * d v = 0)
    (hd : ∀ v, -1 ≤ d v)
    (hlam : ∀ k, 0 < lam k) (hlam1 : ∀ k, lam k < 1)
    (hw : ∀ k, 0 ≤ w k) (hwsum : ∑ k, w k = 1) :
    ∑ v, p v * ∑ k, w k * Real.exp (lam k * d v
        - Hagi.Probability.WsrKernel.psiE (lam k) * d v ^ 2) ≤ 1 := by
  have hswap : ∑ v, p v * ∑ k, w k * Real.exp (lam k * d v
        - Hagi.Probability.WsrKernel.psiE (lam k) * d v ^ 2)
      = ∑ k, w k * ∑ v, p v * Real.exp (lam k * d v
        - Hagi.Probability.WsrKernel.psiE (lam k) * d v ^ 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hswap]
  calc ∑ k, w k * ∑ v, p v * Real.exp (lam k * d v
        - Hagi.Probability.WsrKernel.psiE (lam k) * d v ^ 2)
      ≤ ∑ k, w k * 1 := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left
          (eprocess_step_wsr p d (lam k) (hlam k) (hlam1 k) hp hsum hd hmean) (hw k)
    _ = 1 := by simp [hwsum]

/-- **Anytime-гейт смеси WSR-экспертов**: масса `{v | Σ_k w_k·m_k(v) ≥ 1/δ}` ≤ δ. -/
theorem eprocess_ville_mixture_wsr {V K : Type} [Fintype V] [Fintype K]
    (p d : V → ℝ) (lam w : K → ℝ) (delta : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1) (hmean : ∑ v, p v * d v = 0)
    (hd : ∀ v, -1 ≤ d v)
    (hlam : ∀ k, 0 < lam k) (hlam1 : ∀ k, lam k < 1)
    (hw : ∀ k, 0 ≤ w k) (hwsum : ∑ k, w k = 1) (hdelta : 0 < delta) :
    ∑ v ∈ Finset.univ.filter (fun v => 1 / delta ≤ ∑ k, w k * Real.exp (lam k * d v
        - Hagi.Probability.WsrKernel.psiE (lam k) * d v ^ 2)), p v ≤ delta := by
  have hM0 : ∀ v : V, 0 ≤ ∑ k, w k * Real.exp (lam k * d v
      - Hagi.Probability.WsrKernel.psiE (lam k) * d v ^ 2) := fun v =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (Real.exp_pos _).le
  have hv := eprocess_ville p (fun v => ∑ k, w k * Real.exp (lam k * d v
      - Hagi.Probability.WsrKernel.psiE (lam k) * d v ^ 2)) (1 / delta)
    hp hM0
    (eprocess_mixture_step_wsr p d lam w hp hsum hmean hd hlam hlam1 hw hwsum)
    (div_pos one_pos hdelta)
  simpa using hv

end Hagi.Ensemble

namespace Hagi
export Hagi.Ensemble (hoeffding_tail hoeffding_union_tail exp_chord ce_gap_bounded)
end Hagi
