/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Probability.GibbsCore
import Hagi.Probability.GibbsCooling
import Hagi.Probability.EntropyConvexity
import Hagi.Probability.FannesPinsker
import Hagi.Probability.ChernoffCGF
import Hagi.Probability.MomentBounds
import Hagi.Probability.Freedman


/-!
# MirrorHedgeGibbs

Gibbs-концентрация: дисперсия энергии Гиббса, thermostat-стопы, затухание дисперсии и грубая оценка избыточной средней энергии.
-/

namespace Hagi.Probability

open Finset Real Filter

/-- **Экспоненциальное затухание флуктуаций энергии Гиббса **:
если все энергии лежат в [E*, E* + Δ] и есть зазор δ > 0,
то дисперсия энергии при распределении Гиббса не превосходит
Δ² · (n−1) · exp(−δ/T). Доказательство связывает `gibbs_expected_energy_bound`
(экспоненциальная оценка избытка среднего) с `excess_ge_var_over_range`
(Бхатия—Дэвис: Var ≤ (b−μ)(μ−a)). Это даёт сертифицированную
границу энергетических флуктуаций для термостатного stop-gate. -/
theorem gibbs_energy_variance_bound
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (E : V → ℝ) (δ T : ℝ) (_hδ : 0 < δ) (hT : 0 < T)
    (vstar : V) (Δ : ℝ)
    (hmin : ∀ v, E vstar ≤ E v)
    (hgap : ∀ v, v ≠ vstar → E vstar + δ ≤ E v)
    (hΔ : ∀ v, E v - E vstar ≤ Δ) :
    let Z : ℝ := ∑ v, Real.exp (-(E v) / T)
    let p : V → ℝ := fun v => Real.exp (-(E v) / T) / Z
    let μ : ℝ := ∑ v : V, p v * E v
    ∑ v : V, p v * (E v - μ) ^ 2
      ≤ Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / T) := by
  let Z : ℝ := ∑ v, Real.exp (-(E v) / T)
  let p : V → ℝ := fun v => Real.exp (-(E v) / T) / Z
  let μ : ℝ := ∑ v : V, p v * E v
  change ∑ v : V, p v * (E v - μ) ^ 2
      ≤ Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / T)
  have hZpos : (0:ℝ) < Z :=
    Finset.sum_pos (fun v _ => Real.exp_pos _)
      ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  have hp : ∀ v : V, 0 < p v := by
    intro v
    dsimp [p]
    exact div_pos (Real.exp_pos _) hZpos
  have hp1 : ∑ v : V, p v = 1 := by
    have hsd : ∑ v : V, Real.exp (-(E v) / T) / Z
        = (∑ v : V, Real.exp (-(E v) / T)) / Z :=
      (Finset.sum_div Finset.univ (fun v => Real.exp (-(E v) / T)) Z).symm
    rw [hsd]
    exact div_self hZpos.ne'
  -- Convert the normalized Gibbs mean into the partition-function form.
  have hμeq : μ =
      (∑ v : V, E v * Real.exp (-(E v) / T)) / Z := by
    calc
      μ = ∑ v : V, p v * E v := rfl
      _ = ∑ v : V, (E v * Real.exp (-(E v) / T)) / Z := by
        apply Finset.sum_congr rfl
        intro v _
        change (Real.exp (-(E v) / T) / Z) * E v
          = (E v * Real.exp (-(E v) / T)) / Z
        ring
      _ = (∑ v : V, E v * Real.exp (-(E v) / T)) / Z := by
        rw [Finset.sum_div]
  have hmean := gibbs_expected_energy_bound E δ T hT vstar Δ hmin hgap hΔ
  have hμupper : μ ≤ E vstar
      + Δ * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / T) := by
    rw [hμeq]
    simpa [Z] using hmean
  have hΔ0 : (0:ℝ) ≤ Δ := by
    have h := hΔ vstar
    simpa using h
  have hconst : ∑ v : V, p v * E vstar = E vstar := by
    rw [Finset.sum_congr rfl (fun v _ => mul_comm (p v) (E vstar)),
      ← Finset.mul_sum, hp1, mul_one]
  have hμlower : E vstar ≤ μ := by
    calc
      E vstar = ∑ v : V, p v * E vstar := hconst.symm
      _ ≤ ∑ v : V, p v * E v :=
        Finset.sum_le_sum (fun v _ =>
          mul_le_mul_of_nonneg_left (hmin v) (le_of_lt (hp v)))
      _ = μ := rfl
  have hconstB : ∑ v : V, p v * (E vstar + Δ) = E vstar + Δ := by
    rw [Finset.sum_congr rfl
        (fun v _ => mul_comm (p v) (E vstar + Δ)),
      ← Finset.mul_sum, hp1, mul_one]
  have hμleB : μ ≤ E vstar + Δ := by
    calc
      μ = ∑ v : V, p v * E v := rfl
      _ ≤ ∑ v : V, p v * (E vstar + Δ) :=
        Finset.sum_le_sum (fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hΔ v]) (le_of_lt (hp v)))
      _ = E vstar + Δ := hconstB
  have hmeanExcess : μ - E vstar
      ≤ Δ * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / T) := by
    linarith [hμupper]
  -- Apply the sharper Bhatia-Davis variance inequality.
  have hbd := bhatia_davis p E (E vstar) (E vstar + Δ) hp hp1
    hmin (fun v => by linarith [hΔ v])
  have hvar : ∑ v : V, p v * (E v - μ) ^ 2
      ≤ (E vstar + Δ - μ) * (μ - E vstar) := by
    simpa [μ] using hbd
  have hfactor1 : E vstar + Δ - μ ≤ Δ := by
    linarith [hμlower]
  have hfactor2 : (0:ℝ) ≤ μ - E vstar := by
    linarith [hμlower]
  calc
    ∑ v : V, p v * (E v - μ) ^ 2
        ≤ (E vstar + Δ - μ) * (μ - E vstar) := hvar
    _ ≤ Δ * (μ - E vstar) :=
      mul_le_mul_of_nonneg_right hfactor1 hfactor2
    _ ≤ Δ * (Δ * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / T)) :=
      mul_le_mul_of_nonneg_left hmeanExcess hΔ0
    _ = Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / T) := by ring

/-- Термостатный variance-stop сертификат: если
Δ²·(n−1)·e^{−δ/T} <= eps, то Var_{p_T}(E) <= eps. -/
theorem thermostat_var_stop {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (E : V → ℝ) (δ T eps : ℝ)
    (hδ : 0 < δ) (hT : 0 < T) (_heps : 0 ≤ eps)
    (vstar : V) (Δ : ℝ)
    (hmin : ∀ v, E vstar ≤ E v)
    (hgap : ∀ v, v ≠ vstar → E vstar + δ ≤ E v)
    (hΔ : ∀ v, E v - E vstar ≤ Δ)
    (hgate : Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
      * Real.exp (-δ / T) ≤ eps) :
    let Z : ℝ := ∑ v, Real.exp (-(E v) / T)
    let p : V → ℝ := fun v => Real.exp (-(E v) / T) / Z
    let μ : ℝ := ∑ v : V, p v * E v
    ∑ v : V, p v * (E v - μ) ^ 2 ≤ eps := by
  intro Z p μ
  exact le_trans (gibbs_energy_variance_bound E δ T hδ hT vstar Δ
    hmin hgap hΔ) hgate

/-- Явный температурный порог: при T <= δ / ln(Δ²(n−1)/eps)
гейт выполнен (eps > 0, Δ²(n−1) > eps-ветка). -/
theorem thermostat_threshold {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (E : V → ℝ) (δ T eps : ℝ)
    (hδ : 0 < δ) (hT : 0 < T) (heps : 0 < eps)
    (vstar : V) (Δ : ℝ)
    (_hmin : ∀ v, E vstar ≤ E v)
    (_hgap : ∀ v, v ≠ vstar → E vstar + δ ≤ E v)
    (_hΔ : ∀ v, E v - E vstar ≤ Δ)
    (hΔpos : 0 < Δ)
    (hcard : 0 < (((Finset.univ.erase vstar).card : ℕ) : ℝ))
    (hTle : T ≤ δ / Real.log (Δ ^ 2
      * (((Finset.univ.erase vstar).card : ℕ) : ℝ) / eps)) :
    Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
      * Real.exp (-(δ / T)) ≤ eps := by
  set c : ℝ := Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ) with hc
  have hcpos : (0:ℝ) < c := by
    rw [hc]
    positivity
  -- log(c/eps) > 0 since T > 0 and T <= delta/log(c/eps) implies log(c/eps) > 0
  have hlogpos : (0:ℝ) < Real.log (c / eps) := by
    by_contra hlog
    push Not at hlog
    rcases lt_or_eq_of_le hlog with hlogneg | hlog0
    · have h1 : δ / Real.log (c / eps) < 0 :=
        div_neg_of_pos_of_neg hδ hlogneg
      have h2 : T ≤ δ / Real.log (c / eps) := hTle
      linarith
    · rw [hlog0] at hTle
      have hdiv : δ / (0:ℝ) ≤ 0 := by
        apply div_nonpos_of_nonneg_of_nonpos
        · exact le_of_lt hδ
        · norm_num
      have : T ≤ 0 := le_trans hTle hdiv
      linarith
  -- so c/eps > 1, i.e. eps < c
  have hceps : eps < c := by
    have h1 : (1:ℝ) ≤ c / eps := by
      have := Real.one_le_exp (by linarith : (0:ℝ) ≤ Real.log (c / eps))
      rw [Real.exp_log (show (0:ℝ) < c / eps from div_pos hcpos heps)] at this
      exact this
    rw [le_div_iff₀ heps] at h1
    rcases lt_or_eq_of_le h1 with h | h
    · linarith
    · -- c = eps contradicts log(c/eps) > 0
      rw [one_mul] at h
      rw [← h] at hlogpos
      rw [div_self heps.ne'] at hlogpos
      rw [Real.log_one] at hlogpos
      linarith
  have hdTpos : (0:ℝ) < δ / T := div_pos hδ hT
  -- key: log(c/eps) <= delta/T from T <= delta/L
  have hkey : Real.log (c / eps) ≤ δ / T := by
    rw [le_div_iff₀ hT]
    have := hTle
    rw [le_div_iff₀ hlogpos] at this
    -- this : T * log(c/eps) <= delta
    linarith [this]
  -- exp(-L) = (c/eps)^{-1} = eps/c; c * eps/c = eps
  have hexplog : Real.exp (-(Real.log (c / eps))) = eps / c := by
    rw [Real.exp_neg, Real.exp_log (show (0:ℝ) < c / eps from div_pos hcpos heps)]
    rw [inv_div]
  calc c * Real.exp (-(δ / T))
      ≤ c * Real.exp (-(Real.log (c / eps))) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (show -(δ / T) ≤ -(Real.log (c / eps)) from
              neg_le_neg hkey)) (le_of_lt hcpos)
    _ = c * (eps / c) := by rw [hexplog]
    _ = eps := mul_div_cancel₀ eps (by linarith : c ≠ 0)

/-- Сходимость флуктуаций к нулю вдоль графика T_n = δ/(n+1):
Var_{p_{T_n}}(E) <= Δ²(n−1)e^{−(n+1)} -> 0. -/
theorem gibbs_var_tendsto_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (E : V → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (vstar : V) (Δ : ℝ)
    (hmin : ∀ v, E vstar ≤ E v)
    (hgap : ∀ v, v ≠ vstar → E vstar + δ ≤ E v)
    (hΔ : ∀ v, E v - E vstar ≤ Δ) :
    Tendsto (fun n => ∑ v, (Real.exp (-(E v)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))))
      * (E v - ∑ w, (Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ u, Real.exp (-(E u)/(δ/((n+1 : ℕ) : ℝ)))) * E w) ^ 2)
      atTop (nhds 0) := by
  -- temperature schedule
  have hTn : ∀ n, (0:ℝ) < δ/((n+1 : ℕ) : ℝ) := fun n =>
    div_pos hδ (Nat.cast_pos.mpr n.succ_pos)
  -- per-n bound from gibbs_energy_variance_bound
  have hbd : ∀ n : ℕ, ∑ v, (Real.exp (-(E v)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))))
      * (E v - ∑ w, (Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ u, Real.exp (-(E u)/(δ/((n+1 : ℕ) : ℝ)))) * E w) ^ 2
      ≤ Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / (δ/((n+1 : ℕ) : ℝ))) := by
    intro n
    exact gibbs_energy_variance_bound E δ (δ/((n+1 : ℕ) : ℝ)) hδ
      (hTn n) vstar Δ hmin hgap hΔ
  -- collapse -δ/(δ/(n+1)) = -(n+1)
  have hkey : ∀ n : ℕ, -δ / (δ/((n+1 : ℕ) : ℝ))
      = -((n+1 : ℕ) : ℝ) := by
    intro n
    field_simp
  -- the bound tends to 0: const * (const * exp(-(n+1)))
  have hzero : Tendsto (fun n => Δ ^ 2
      * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
      * Real.exp (-((n+1 : ℕ) : ℝ))) atTop (nhds 0) := by
    have hexp : Tendsto (fun n => Real.exp (-((n+1 : ℕ) : ℝ)))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hconst : Tendsto (fun n : ℕ => Δ ^ 2
        * (((Finset.univ.erase vstar).card : ℕ) : ℝ)) atTop
        (nhds (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ))) :=
      tendsto_const_nhds
    simpa [mul_zero] using hconst.mul hexp
  -- squeeze: 0 <= Var_n <= bound_n -> 0
  have hnn : ∀ n : ℕ, (0:ℝ) ≤ ∑ v, (Real.exp (-(E v)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))))
      * (E v - ∑ w, (Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ u, Real.exp (-(E u)/(δ/((n+1 : ℕ) : ℝ)))) * E w) ^ 2 := by
    intro n
    refine Finset.sum_nonneg (fun v _ => ?_)
    have hZpos : (0:ℝ) < ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))) :=
      Finset.sum_pos (fun w _ => Real.exp_pos _)
        ⟨Classical.arbitrary V, Finset.mem_univ (Classical.arbitrary V)⟩
    exact mul_nonneg
      (div_pos (Real.exp_pos _) hZpos).le (sq_nonneg _)
  -- rewrite the bound into the exp(-(n+1)) form for the squeeze
  have hbd2 : ∀ n : ℕ, ∑ v, (Real.exp (-(E v)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))))
      * (E v - ∑ w, (Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ u, Real.exp (-(E u)/(δ/((n+1 : ℕ) : ℝ)))) * E w) ^ 2
      ≤ Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-((n+1 : ℕ) : ℝ)) := by
    intro n
    rw [← hkey n]
    exact hbd n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (nhds 0))
    hzero hnn hbd2

/-- Явная граница шагов: при (n+1) >= ln(c/eps), c = Δ²(n−1),
Var_{p_{T_n}}(E) <= eps, T_n = delta/(n+1).  Если c <= eps —
тривиально (граница <= c <= eps). -/
theorem gibbs_var_steps_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (E : V → ℝ) (δ : ℝ) (eps : ℝ)
    (hδ : 0 < δ) (heps : 0 < eps)
    (vstar : V) (Δ : ℝ)
    (hmin : ∀ v, E vstar ≤ E v)
    (hgap : ∀ v, v ≠ vstar → E vstar + δ ≤ E v)
    (hΔ : ∀ v, E v - E vstar ≤ Δ)
    (hcard : 0 < (((Finset.univ.erase vstar).card : ℕ) : ℝ))
    (hΔpos : 0 < Δ)
    (n : ℕ)
    (hn : (Real.log (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ) / eps) : ℝ) ≤ (n + 1 : ℕ)) :
    ∑ v, (Real.exp (-(E v)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))))
      * (E v - ∑ w, (Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ)))
        / ∑ u, Real.exp (-(E u)/(δ/((n+1 : ℕ) : ℝ)))) * E w) ^ 2
      ≤ eps := by
  -- everything in explicit form (no set)
  have hcpos : (0:ℝ) < (Δ ^ 2
      * (((Finset.univ.erase vstar).card : ℕ) : ℝ)) :=
    mul_pos (sq_pos_of_pos hΔpos) hcard
  have hTn : (0:ℝ) < δ/((n+1 : ℕ) : ℝ) :=
    div_pos hδ (Nat.cast_pos.mpr n.succ_pos)
  have hbd := gibbs_energy_variance_bound E δ (δ/((n+1 : ℕ) : ℝ)) hδ
    hTn vstar Δ hmin hgap hΔ
  have hkey : -δ / (δ/((n+1 : ℕ) : ℝ)) = -((n+1 : ℕ) : ℝ) := by
    field_simp
  rw [hkey] at hbd
  by_cases hce : (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)) ≤ eps
  · -- degenerate: bound <= c * 1 <= eps
    have hexp1 : Real.exp (-((n+1 : ℕ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    calc ∑ v, (Real.exp (-(E v)/(δ/((n+1 : ℕ) : ℝ)))
          / ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))))
        * (E v - ∑ w, (Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ)))
          / ∑ u, Real.exp (-(E u)/(δ/((n+1 : ℕ) : ℝ)))) * E w) ^ 2
        ≤ (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ))
          * Real.exp (-((n+1 : ℕ) : ℝ)) := hbd
      _ ≤ (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (le_of_lt hcpos)
      _ ≤ eps := by rwa [mul_one]
  · -- main: log(c/eps) > 0 and exp(-(n+1)) <= eps/c
    have hlogpos : (0:ℝ) < Real.log (Δ ^ 2
        * (((Finset.univ.erase vstar).card : ℕ) : ℝ) / eps) := by
      by_contra hlog
      push Not at hlog
      have hexp : Real.exp (Real.log (Δ ^ 2
          * (((Finset.univ.erase vstar).card : ℕ) : ℝ) / eps)) ≤ 1 :=
        Real.exp_le_one_iff.mpr hlog
      have h1 : Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
          / eps ≤ 1 := by
        rwa [Real.exp_log (div_pos hcpos heps)] at hexp
      rw [div_le_iff₀ heps, one_mul] at h1
      linarith
    have hexplog : Real.exp (-(Real.log (Δ ^ 2
        * (((Finset.univ.erase vstar).card : ℕ) : ℝ) / eps)))
        = eps / (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hcpos heps), inv_div]
    have hexp : Real.exp (-((n+1 : ℕ) : ℝ))
        ≤ eps / (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ)) :=
      le_trans (Real.exp_le_exp.mpr (neg_le_neg hn)) (le_of_eq hexplog)
    -- final chain: Var <= c*exp(-(n+1)) <= c*(eps/c) = eps
    calc ∑ v, (Real.exp (-(E v)/(δ/((n+1 : ℕ) : ℝ)))
          / ∑ w, Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ))))
        * (E v - ∑ w, (Real.exp (-(E w)/(δ/((n+1 : ℕ) : ℝ)))
          / ∑ u, Real.exp (-(E u)/(δ/((n+1 : ℕ) : ℝ)))) * E w) ^ 2
        ≤ (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ))
          * Real.exp (-((n+1 : ℕ) : ℝ)) := hbd
      _ ≤ (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ))
          * (eps / (Δ ^ 2 * (((Finset.univ.erase vstar).card : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (le_of_lt hcpos)
      _ = eps := mul_div_cancel₀ eps (by
            exact ne_of_gt hcpos)

/-- Автономный сертификат среднего избытка в P-форме:
⟨E⟩_{p_T} - E* <= Δ(n−1)e^{−δ/T} (`gibbs_expected_energy_bound` в упаковке с
нормированными весами Гиббса). Вместе с var_le_delta_excess
даёт гейт по дисперсии напрямую из сертификата избытка
(без экспоненциального отступа). -/
theorem gibbs_excess_mean_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (E : V → ℝ) (δ T : ℝ) (_hδ : 0 < δ) (hT : 0 < T)
    (vstar : V) (Δ : ℝ)
    (hmin : ∀ v, E vstar ≤ E v)
    (hgap : ∀ v, v ≠ vstar → E vstar + δ ≤ E v)
    (hΔ : ∀ v, E v - E vstar ≤ Δ) :
    let Z : ℝ := ∑ v, Real.exp (-(E v) / T)
    let p : V → ℝ := fun v => Real.exp (-(E v) / T) / Z
    ∑ v : V, p v * E v - E vstar
      ≤ Δ * (((Finset.univ.erase vstar).card : ℕ) : ℝ)
        * Real.exp (-δ / T) := by
  intro Z p
  have hZpos : (0:ℝ) < Z :=
    Finset.sum_pos (fun v _ => Real.exp_pos _)
      ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  have hp1 : ∑ v : V, p v = 1 := by
    have hsd : ∑ v : V, Real.exp (-(E v) / T) / Z
        = (∑ v : V, Real.exp (-(E v) / T)) / Z :=
      (Finset.sum_div Finset.univ (fun v => Real.exp (-(E v) / T)) Z).symm
    rw [hsd]
    exact div_self hZpos.ne'
  have hμeq : ∑ v : V, p v * E v
      = (∑ v : V, E v * Real.exp (-(E v) / T)) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [show p v * E v = (E v * Real.exp (-(E v) / T)) / Z from by
      rw [div_mul_eq_mul_div, mul_comm]]
  have hmean := gibbs_expected_energy_bound E δ T hT vstar Δ hmin hgap hΔ
  have hconst : ∑ v : V, p v * E vstar = E vstar := by
    rw [Finset.sum_congr rfl (fun v _ => mul_comm (p v) (E vstar)),
      ← Finset.mul_sum, hp1, mul_one]
  -- is already in P-form: ⟨E⟩ ≤ E* + Δ(n−1)e^{−δ/T}
  have hR := gibbs_expected_energy_bound E δ T hT vstar Δ hmin hgap hΔ
  -- hR : (∑ E e)/Z ≤ E* + Δ(n−1)e^{−δ/T}; goal: (∑ E e)/Z − E* ≤ Δ(n−1)e^{−δ/T}
  linarith

/-- Шаг 1: для вероятностных весов `Σ p (E − μ)² ≤ Σ p (E − c)²` для любого `c`. -/
theorem var_le_sq_dist_point {V : Type*} [Fintype V] (p E : V → ℝ) (c : ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hps : ∑ v, p v = 1) :
    ∑ v, p v * (E v - ∑ u, p u * E u) ^ 2 ≤ ∑ v, p v * (E v - c) ^ 2 := by
  set μ : ℝ := ∑ u, p u * E u with hmu
  have hid : ∀ v, p v * (E v - c) ^ 2
      = p v * (E v - μ) ^ 2 + p v * (μ - c) ^ 2 + 2 * p v * (E v - μ) * (μ - c) := by
    intro v; ring
  have hs : ∑ v, p v * (E v - μ) = 0 := by
    have h1 : ∀ v, p v * (E v - μ) = p v * E v - μ * p v := by intro v; ring
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hmu, hps]; ring
  have hcross : ∑ v, 2 * p v * (E v - μ) * (μ - c) = 0 := by
    rw [Finset.sum_congr rfl (fun v _ => show
      2 * p v * (E v - μ) * (μ - c) = (2 * (μ - c)) * (p v * (E v - μ)) by ring),
      ← Finset.mul_sum, hs, mul_zero]
  have hn : 0 ≤ ∑ v, p v * (μ - c) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hp0 v) (sq_nonneg _)
  rw [Finset.sum_congr rfl (fun v _ => hid v), Finset.sum_add_distrib, Finset.sum_add_distrib,
    hcross, add_zero]
  linarith

/-- **Спектральная граница дисперсии энергии Гиббса (аудит 1.3).**
`Var_{p_T}(E) ≤ Σ_v Δ_v²·e^{−Δ_v/T}`, `Δ_v = E v − E v*`: без `(n−1)`, без общего `Δ`,
без зазора `δ` (на неоднородном спектре в 50–75× точнее `gibbs_energy_variance_bound`). -/
theorem gibbs_variance_spectral {V : Type*} [Fintype V] [Nonempty V]
    (E : V → ℝ) (T : ℝ) (hT : 0 < T) (vstar : V) :
    ∑ v, (gibbsW E T v / gibbsZ E T) * (E v - ∑ u, (gibbsW E T u / gibbsZ E T) * E u) ^ 2
      ≤ ∑ v, (E v - E vstar) ^ 2 * Real.exp (-(E v - E vstar) / T) := by
  have hZ : 0 < gibbsZ E T := gibbsZ_pos E T hT
  have hps : ∑ v, gibbsW E T v / gibbsZ E T = 1 := gibbs_normalize E T hT
  have hp0 : ∀ v, 0 ≤ gibbsW E T v / gibbsZ E T :=
    fun v => div_nonneg (gibbsW_pos E T hT v).le hZ.le
  have hfactor : ∀ v, gibbsW E T v = Real.exp (-(E v - E vstar) / T) * gibbsW E T vstar := by
    intro v
    unfold gibbsW
    rw [show -(E v) / T = -(E v - E vstar) / T + -(E vstar) / T by ring, Real.exp_add]
  have hdom : gibbsW E T vstar / gibbsZ E T ≤ 1 := by
    rw [div_le_one hZ]
    exact Finset.single_le_sum (f := gibbsW E T)
      (fun u _ => (gibbsW_pos E T hT u).le) (Finset.mem_univ vstar)
  have hle : ∀ v, (gibbsW E T v / gibbsZ E T) * (E v - E vstar) ^ 2
      ≤ (E v - E vstar) ^ 2 * Real.exp (-(E v - E vstar) / T) := by
    intro v
    rw [hfactor v]
    calc Real.exp (-(E v - E vstar) / T) * gibbsW E T vstar / gibbsZ E T * (E v - E vstar) ^ 2
        = (gibbsW E T vstar / gibbsZ E T) * ((E v - E vstar) ^ 2
            * Real.exp (-(E v - E vstar) / T)) := by ring
      _ ≤ 1 * ((E v - E vstar) ^ 2 * Real.exp (-(E v - E vstar) / T)) :=
        mul_le_mul_of_nonneg_right hdom (by positivity)
      _ = (E v - E vstar) ^ 2 * Real.exp (-(E v - E vstar) / T) := one_mul _
  exact le_trans (var_le_sq_dist_point _ _ _ hp0 hps) (Finset.sum_le_sum fun v _ => hle v)

end Hagi.Probability
