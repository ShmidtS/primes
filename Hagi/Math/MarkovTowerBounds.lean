/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/

import Hagi.Math.FreedmanMarkov

/-!
# MarkovTowerBounds — оценки башни ядер (ядро выведено из FreedmanMarkov, P2-387)

Вторая половина `FreedmanMarkov` (P2-387): стационарный уровень шума башни,
оптимальный пол башни, вариантные/общие границы `kernel_tower_bound_*`,
`stormHist*`, `expected_descent` и оценки смещения.
-/

namespace Hagi.Math

open Hagi.Math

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

end Hagi.Math
