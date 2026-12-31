/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Probability.Freedman
import Hagi.Probability.CertifiedEstimator
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Empirical-Bernstein-граница

Empirical-Bernstein (EB) confidence — дополнение
Freedman-канона в стиле Maurer–Pontil 2009
("Empirical Bernstein Bounds and Sample Variance
Penalization"): вместо диапазонной дисперсии R² (Hoeffding,
AuditLedger) подставляется измеренная эмпирическая дисперсия
σ̂² + аддитивный диапазонный член за подстановку.

  ε_EB = √(2σ̂²·L/n) + 2R·L/n,  L = ln(2/α)

(у Maurer–Pontil константы 3·R·ln(3/α)/(n−1) — та же
структура, чуть тоньше; наши константы честно выведены из
инверсии freedman_tail_low, см. `eb_radius_algebra`).

**Экономия валидации**: при ΔCE = 0.04, R = 11.09 (R = 2ln256),
σ̂ = 0.25 (σ̂² = 0.0625), α = 0.01 — Hoeffding требует n_H =
R²L/(2Δ²) ≈ 177k сэмплов; MP-форма ε_EB (3R·ln(3/α)/(n−1)) —
n = 6439 (27.5×, в точности план); наша форма (√(2σ̂²L/n) +
2RL/n, L = ln(2/α)) — n = 4267 (41.5×): инверсия Freedman с
L = ln(2/α) и слагаемым 2/n даже тоньше констант MP на этой
точке. Числа — bench-witness.

**Честные границы**: sig — измеряемая runtime-посылка
(условная дисперсия при каждом префиксе, h_emp-стиль канона —
как `adaptive_success_freedman`); теорема НЕ утверждает
стохастическую валидность подстановки случайного σ̂ (это
Maurer–Pontil λ-трюк, открытая форма). b — конструкторский
диапазон приращений.

- `freedman_tail_two_sided` — двухсторонний Freedman-хвост
  (union bound + neg-конгруэнция событий);
- `eb_radius_algebra` — инверсия хвоста: радиус
  Δ = √(2nσL) + 2bL даёт exp(−Δ²/(2(nσ+bΔ))) ≤ exp(−L);
- `empirical_bernstein_bound` — main: P[|ΣX| < ε_EB·n] ≥ 1−α;
- `empirical_bernstein_mean_bound` — mean-форма плана
  |μ̂| < √(2σL/n) + 2bL/n с вероятностью ≥ 1−α.
-/

open Finset Real

namespace Hagi.Probability

variable {V : Type} [Fintype V] [Nonempty V]

/-! ## Двухсторонний Freedman-хвост -/

/-- **Двухсторонний Freedman-хвост**: при условно
центрированных приращениях (|X| ≤ b, Σ q·X² ≤ σ²)

  P[|ΣX| ≥ Δ] ≤ 2·exp(−Δ²/(2(nσ² + bΔ)))

— `freedman_tail_low` для X и −X (событийная конгруэнция
через `azumaSum_neg`) + `prodPq_union_le` (ср.
`hoeffding_two_sided` для iid-координат). -/
theorem freedman_tail_two_sided (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : ∀ t, (Fin t → V) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ t pref, |X t pref| ≤ b)
    (sig : ℝ) (hsig : 0 < sig)
    (hmean : ∀ t pref,
      ∑ v, q v * X (t + 1) (Fin.snoc (α := fun _ => V) pref v) = 0)
    (hvar : ∀ t pref,
      ∑ v, q v * (X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2
        ≤ sig)
    (n : ℕ) (hn : 0 < n)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    prodPq (fun _ => q)
      (fun ω => Δ ≤ azumaSum X n ω ∨ azumaSum X n ω ≤ -Δ)
      ≤ 2 * Real.exp (- Δ ^ 2 / (2 * ((n : ℝ) * sig + b * Δ))) := by
  classical
  have hnegmean : ∀ (t : ℕ) (pref : Fin t → V),
      ∑ v, q v * (- X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) = 0 := by
    intro t pref
    have h0 := hmean t pref
    have hstep : ∑ v, q v * (- X (t + 1) (Fin.snoc (α := fun _ => V) pref v))
        = - ∑ v, q v * X (t + 1) (Fin.snoc (α := fun _ => V) pref v) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hstep, h0]
    ring
  have hnegvar : ∀ (t : ℕ) (pref : Fin t → V),
      ∑ v, q v * (- X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2
        ≤ sig := by
    intro t pref
    have h0 := hvar t pref
    have hrw : ∀ v, q v * (- X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2
        = q v * (X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2 := by
      intro v
      rw [neg_sq]
    rw [Finset.sum_congr rfl (fun v _ => hrw v)]
    exact h0
  have hnegbnd : ∀ (t : ℕ) (pref : Fin t → V),
      |(- X : ∀ t, (Fin t → V) → ℝ) t pref| ≤ b := by
    intro t pref
    show |-(X t pref)| ≤ b
    rw [abs_neg]
    exact hbnd t pref
  have hup := freedman_tail_low (V := V) q hq0 hq1
    (fun t pref => -X t pref) b hb hnegbnd sig hsig hnegmean hnegvar n hn Δ hΔ
  have hlow := freedman_tail_low q hq0 hq1 X b hb hbnd sig hsig hmean hvar n hn Δ hΔ
  have hisprob : IsProbSys (fun _ : Fin n => q) := fun _ => ⟨hq0, hq1⟩
  have hmono1 : prodPq (fun _ : Fin n => q) (fun ω => Δ ≤ azumaSum X n ω)
      ≤ prodPq (fun _ : Fin n => q)
        (fun ω => azumaSum (fun t pref => -X t pref) n ω ≤ -Δ) := by
    refine prodPq_mono _ hisprob _ _ (fun ω hω => ?_)
    rw [azumaSum_neg]
    linarith
  have hu := prodPq_union_le (fun _ : Fin n => q) hisprob
    (fun ω => Δ ≤ azumaSum X n ω) (fun ω => azumaSum X n ω ≤ -Δ)
  calc prodPq (fun _ : Fin n => q)
        (fun ω => Δ ≤ azumaSum X n ω ∨ azumaSum X n ω ≤ -Δ)
      ≤ prodPq (fun _ : Fin n => q) (fun ω => Δ ≤ azumaSum X n ω)
        + prodPq (fun _ : Fin n => q) (fun ω => azumaSum X n ω ≤ -Δ) := hu
    _ ≤ prodPq (fun _ : Fin n => q)
          (fun ω => azumaSum (fun t pref => -X t pref) n ω ≤ -Δ)
        + prodPq (fun _ : Fin n => q) (fun ω => azumaSum X n ω ≤ -Δ) :=
          add_le_add hmono1 le_rfl
    _ ≤ Real.exp (- Δ ^ 2 / (2 * ((n : ℝ) * sig + b * Δ)))
        + Real.exp (- Δ ^ 2 / (2 * ((n : ℝ) * sig + b * Δ))) :=
          add_le_add hup hlow
    _ = _ := by ring

/-! ## Инверсия радиуса -/

/-- **Алгебра EB-радиуса**: при b ≥ 0, σ > 0, L > 0, n ≥ 1
радиус Δ := √(2nσL) + 2bL удовлетворяет

  exp(−Δ²/(2(nσ + bΔ))) ≤ exp(−L),

поскольку Δ² − 2L(nσ + bΔ) = 2bL·√(2σnL) ≥ 0 — квадратика
Freedman-хвоста решена явно (верхняя мажорация точного
решения bL + √(b²L² + 2nσL); избыточная часть 2bL·s ≥ 0). -/
theorem eb_radius_algebra (b sig L : ℝ) (hb : 0 ≤ b) (hsig : 0 < sig)
    (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    0 < Real.sqrt (2 * (n : ℝ) * sig * L) + 2 * b * L ∧
    Real.exp (- (Real.sqrt (2 * (n : ℝ) * sig * L) + 2 * b * L) ^ 2
        / (2 * ((n : ℝ) * sig + b * (Real.sqrt (2 * (n : ℝ) * sig * L)
          + 2 * b * L))))
      ≤ Real.exp (- L) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_nn : 0 ≤ Real.sqrt (2 * (n : ℝ) * sig * L) :=
    Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (2 * (n : ℝ) * sig * L) ^ 2
      = 2 * (n : ℝ) * sig * L :=
    Real.sq_sqrt (by
      have := hsig.le
      have := hL.le
      have : (0 : ℝ) ≤ (n : ℝ) := hn'.le
      positivity)
  constructor
  · have hpos : 0 < Real.sqrt (2 * (n : ℝ) * sig * L) := by
      have := hsig
      have := hL
      have : (0 : ℝ) < (n : ℝ) := hn'
      positivity
    have hbL : 0 ≤ 2 * b * L := by positivity
    linarith
  · -- ключ: Δ² − 2L(nσ + bΔ) = 2bL·s ≥ 0, s = √(2nσL)
    set s : ℝ := Real.sqrt (2 * (n : ℝ) * sig * L) with hs_def
    have hkey : (s + 2 * b * L) ^ 2
        - 2 * L * ((n : ℝ) * sig + b * (s + 2 * b * L))
        = 2 * b * L * s := by
      have hexp : (s + 2 * b * L) ^ 2
          = s ^ 2 + 4 * b * L * s + 4 * b ^ 2 * L ^ 2 := by ring
      have hrhs : 2 * L * ((n : ℝ) * sig + b * (s + 2 * b * L))
          = 2 * L * (n : ℝ) * sig + 2 * b * L * s + 4 * b ^ 2 * L ^ 2 := by
        ring
      have hsl : s ^ 2 = 2 * L * (n : ℝ) * sig := by
        rw [hs_sq]; ring
      rw [hexp, hrhs, hsl]
      ring
    have hdenpos : 0 < 2 * ((n : ℝ) * sig + b * (s + 2 * b * L)) := by
      positivity
    refine le_trans (Real.exp_le_exp.mpr ?_) le_rfl
    rw [neg_div, neg_le_neg_iff]
    refine (le_div_iff₀ hdenpos).mpr ?_
    have hbLs : 0 ≤ 2 * b * L * s := by positivity
    have hle : 2 * L * ((n : ℝ) * sig + b * (s + 2 * b * L))
        ≤ (s + 2 * b * L) ^ 2 := by linarith
    calc L * (2 * ((n : ℝ) * sig + b * (s + 2 * b * L)))
        = 2 * L * ((n : ℝ) * sig + b * (s + 2 * b * L)) := by ring
      _ ≤ _ := hle

/-! ## Empirical-Bernstein-граница -/

/-- **Empirical-Bernstein-граница (main)**: для условно
центрированных приращений с диапазоном b и ИЗМЕРЕННОЙ
эмпирической дисперсией σ̂² = sig (runtime-посылка hvar,
h_emp-стиль канона) при 0 < α < 1

  P[|ΣX| < √(2nσ̂²L) + 2bL] ≥ 1 − α,  L = ln(2/α)

— двухсторонняя инвертированная Freedman-граница: √-член
несёт σ̂-подстановку (EB vs Hoeffding R²), аддитивный 2bL —
диапазонную цену. Семантика плана P1: 27.5× экономия
валидации vs Hoeffding при σ̂² ≪ R². -/
theorem empirical_bernstein_bound (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : ∀ t, (Fin t → V) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ t pref, |X t pref| ≤ b)
    (sig : ℝ) (hsig : 0 < sig)
    (hmean : ∀ t pref,
      ∑ v, q v * X (t + 1) (Fin.snoc (α := fun _ => V) pref v) = 0)
    (hvar : ∀ t pref,
      ∑ v, q v * (X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2
        ≤ sig)
    (n : ℕ) (hn : 0 < n)
    (alpha : ℝ) (halpha1 : 0 < alpha) (halpha2 : alpha < 1) :
    1 - alpha ≤ prodPq (fun _ => q)
      (fun ω => |azumaSum X n ω| <
        Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
          + 2 * b * Real.log (2 / alpha)) := by
  classical
  have hLpos : 0 < Real.log (2 / alpha) :=
    Real.log_pos ((one_lt_div halpha1).mpr (by linarith))
  obtain ⟨hΔpos, hexpα⟩ :=
    eb_radius_algebra (L := Real.log (2 / alpha)) b sig hb hsig hLpos n hn
  -- exp(−L) = α/2
  have hexpL : Real.exp (- Real.log (2 / alpha)) = alpha / 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) halpha1)]
    field_simp
  have hΔexp : Real.exp (- (Real.sqrt (2 * (n : ℝ) * sig
        * Real.log (2 / alpha)) + 2 * b * Real.log (2 / alpha)) ^ 2
      / (2 * ((n : ℝ) * sig + b * (Real.sqrt (2 * (n : ℝ) * sig
        * Real.log (2 / alpha)) + 2 * b * Real.log (2 / alpha)))))
      ≤ alpha / 2 := by
    rw [hexpL] at hexpα
    exact hexpα
  have htwo := freedman_tail_two_sided q hq0 hq1 X b hb hbnd sig hsig
    hmean hvar n hn _ hΔpos
  have hisprob : IsProbSys (fun _ : Fin n => q) := fun _ => ⟨hq0, hq1⟩
  -- дополнение: ¬(Δ ≤ S ∨ S ≤ −Δ) → |S| < Δ
  have hmono : prodPq (fun _ : Fin n => q)
      (fun ω => ¬ (Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
          + 2 * b * Real.log (2 / alpha) ≤ azumaSum X n ω
        ∨ azumaSum X n ω
          ≤ - (Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
            + 2 * b * Real.log (2 / alpha))))
      ≤ prodPq (fun _ : Fin n => q)
        (fun ω => |azumaSum X n ω| <
          Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
            + 2 * b * Real.log (2 / alpha)) :=
    prodPq_mono _ hisprob _ _ (fun ω hω => by
      rw [abs_lt]
      push Not at hω
      exact ⟨hω.2, hω.1⟩)
  have hfinal : prodPq (fun _ : Fin n => q)
      (fun ω => Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
          + 2 * b * Real.log (2 / alpha) ≤ azumaSum X n ω
        ∨ azumaSum X n ω
          ≤ - (Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
            + 2 * b * Real.log (2 / alpha))) ≤ alpha := by
    refine le_trans htwo ?_
    have := hΔexp
    linarith
  have hone : prodPq (fun _ : Fin n => q)
      (fun ω => Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
          + 2 * b * Real.log (2 / alpha) ≤ azumaSum X n ω
        ∨ azumaSum X n ω
          ≤ - (Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
            + 2 * b * Real.log (2 / alpha))) ≤ 1 :=
    prodPq_le_one _ hisprob _
  have hcompl := prodPq_compl (fun _ : Fin n => q) hisprob
    (fun ω => Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
          + 2 * b * Real.log (2 / alpha) ≤ azumaSum X n ω
        ∨ azumaSum X n ω
          ≤ - (Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
            + 2 * b * Real.log (2 / alpha)))
  rw [hcompl] at hmono
  linarith

/-- **EB mean-граница (форма плана)**: per-sample версия
`empirical_bernstein_bound` — |μ̂| < ε_EB :=
√(2σ̂²L/n) + 2bL/n с вероятностью ≥ 1 − α. -/
theorem empirical_bernstein_mean_bound (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : ∀ t, (Fin t → V) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ t pref, |X t pref| ≤ b)
    (sig : ℝ) (hsig : 0 < sig)
    (hmean : ∀ t pref,
      ∑ v, q v * X (t + 1) (Fin.snoc (α := fun _ => V) pref v) = 0)
    (hvar : ∀ t pref,
      ∑ v, q v * (X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2
        ≤ sig)
    (n : ℕ) (hn : 0 < n)
    (alpha : ℝ) (halpha1 : 0 < alpha) (halpha2 : alpha < 1) :
    1 - alpha ≤ prodPq (fun _ => q)
      (fun ω => |azumaSum X n ω / (n : ℝ)| <
        Real.sqrt (2 * sig * Real.log (2 / alpha) / (n : ℝ))
          + 2 * b * Real.log (2 / alpha) / (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hLpos : (0 : ℝ) < Real.log (2 / alpha) :=
    Real.log_pos ((one_lt_div halpha1).mpr (by linarith))
  -- n · √(2σL/n) = √(2nσL) — через квадраты
  have hnsqrt : (n : ℝ) * Real.sqrt (2 * sig * Real.log (2 / alpha)
      / (n : ℝ)) = Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha)) := by
    have hA : (0 : ℝ) ≤ (n : ℝ)
        * Real.sqrt (2 * sig * Real.log (2 / alpha) / (n : ℝ)) := by
      positivity
    have hB : (0 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha)) :=
      Real.sqrt_nonneg _
    refine (sq_eq_sq₀ hA hB).mp ?_
    have hAn : ((n : ℝ)
        * Real.sqrt (2 * sig * Real.log (2 / alpha) / (n : ℝ))) ^ 2
        = (n : ℝ) ^ 2
          * (2 * sig * Real.log (2 / alpha) / (n : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hBn : (Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))) ^ 2
        = 2 * (n : ℝ) * sig * Real.log (2 / alpha) :=
      Real.sq_sqrt (by positivity)
    rw [hAn, hBn]
    field_simp
  have hmain := empirical_bernstein_bound q hq0 hq1 X b hb hbnd sig hsig
    hmean hvar n hn alpha halpha1 halpha2
  refine le_trans hmain ?_
  refine prodPq_mono (fun _ : Fin n => q) (fun _ => ⟨hq0, hq1⟩) _ _ ?_
  intro ω hω
  rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  -- |S| < (√(2σL/n) + 2bL/n)·n = √(2nσL) + 2bL
  have hsplit : (Real.sqrt (2 * sig * Real.log (2 / alpha)
        / (n : ℝ)) + 2 * b * Real.log (2 / alpha) / (n : ℝ)) * (n : ℝ)
      = Real.sqrt (2 * (n : ℝ) * sig * Real.log (2 / alpha))
        + 2 * b * Real.log (2 / alpha) := by
    rw [add_mul, mul_comm (Real.sqrt (2 * sig * Real.log (2 / alpha)
      / (n : ℝ))) (n : ℝ), hnsqrt,
      div_mul_cancel₀ _ (ne_of_gt hn')]
  rw [hsplit]
  exact hω

/-- **EB с union bound по числу оценённых состояний** (`paired_margin_eb(…, n_states)`,
unified.py:1000/1414/1435): `L = ln(2·m/α)` — применяем `empirical_bernstein_mean_bound`
с `α' = α/m` к каждому из `m` состояний; вероятность, что **хотя бы одно** из `m` состояний
нарушает границу, ≤ α (union bound). Формула кода `√(2σ̂²L/n) + 2bL/n` с
`L = ln(2·n_states/0.05)` — точная. -/
theorem eb_union_log_form (m : ℕ) (alpha : ℝ) (hm : 0 < m) (hα1 : 0 < alpha) (hα2 : alpha < 1) :
    Real.log (2 / (alpha / m)) = Real.log (2 * m / alpha) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  have hm0 : (m:ℝ) ≠ 0 := ne_of_gt hm'
  field_simp [Real.log_div (by positivity) (by positivity)]

/-- Вероятность объединения: если каждое из `m` событий имеет вероятность ≥ 1 − α/m,
то все `m` выполняются с вероятностью ≥ 1 − α (независимость не нужна). -/
theorem union_bound_complement (m : ℕ) (alpha : ℝ) (hm : 0 < m) (p : ℕ → ℝ)
    (hp : ∀ i, i < m → p i ≤ alpha / m) :
    (∑ i ∈ Finset.range m, p i) ≤ alpha := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  calc (∑ i ∈ Finset.range m, p i) ≤ ∑ _i ∈ Finset.range m, alpha / m :=
        Finset.sum_le_sum fun i hi => hp i (Finset.mem_range.1 hi)
    _ = (m : ℝ) * (alpha / m) := by simp
    _ = alpha := by field_simp

/-- **Недосчёт числа проверок ослабляет Бонферрони до `m·α/K`.** Если радиус на домен строится
по `K` проверкам (`p i ≤ α/K`), а реально проверок `m ≥ K`, то union bound даёт не `α`,
а `m·α/K`: при `K = 16`, `α = 0.05` — 0.312 при `m = 100`, 0.5 при `m = 160`, 1.0 при
`m = 320` (поправка исчезает; само неравенство верно при любых `K, m > 0`, недосчёт важен
для следующей теоремы). Это формула `unified.py:2659–2661`: `_K = WORST_GATE_BONF`
(16), а список доменов с опорой собирает **все** такие домены. -/
theorem union_bound_undercounted (K m : ℕ) (alpha : ℝ) (hK : 0 < K) (hα : 0 < alpha)
    (p : ℕ → ℝ) (hp : ∀ i, i < m → p i ≤ alpha / K) :
    (∑ i ∈ Finset.range m, p i) ≤ (m : ℝ) * alpha / K := by
  calc (∑ i ∈ Finset.range m, p i) ≤ ∑ _i ∈ Finset.range m, alpha / K :=
        Finset.sum_le_sum fun i hi => hp i (Finset.mem_range.1 hi)
    _ = (m : ℝ) * (alpha / K) := by simp
    _ = (m : ℝ) * alpha / K := by field_simp

/-- При строгом недосчёте (`K < m`) и положительном уровне полученная граница **строго хуже**
номинала `alpha`: уровень гарантии не держится. -/
theorem union_undercounted_exceeds_nominal (K m : ℕ) (alpha : ℝ) (hK : 0 < K)
    (hα : 0 < alpha) (hKm : K < m) : alpha < (m : ℝ) * alpha / K := by
  have hm' : (K : ℝ) < m := by exact_mod_cast hKm
  have : alpha * K < alpha * m := mul_lt_mul_of_pos_left hm' hα
  rw [lt_div_iff₀ (Nat.cast_pos.2 hK)]
  calc alpha * K < alpha * m := this
    _ = (m : ℝ) * alpha := by ring

/-- **Сквозная EB-граница для `m` оценённых состояний**: если для каждого `i < m` процесс `Xᵢ`
удовлетворяет посылкам `empirical_bernstein_mean_bound` (центрирование, дисперсия ≤ sig, ограничение
`b`), то с вероятностью ≥ 1 − α **все** `m` средних внутри `ε = √(2σ²L/n) + 2bL/n`, `L = ln(2m/α)`
(`paired_margin_eb(…, n_states=m)`); без независимости между состояниями. -/
theorem eb_all_states (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : ℕ → ∀ t, (Fin t → V) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ i t pref, |X i t pref| ≤ b)
    (sig : ℝ) (hsig : 0 < sig)
    (hmean : ∀ i t pref,
      ∑ v, q v * X i (t + 1) (Fin.snoc (α := fun _ => V) pref v) = 0)
    (hvar : ∀ i t pref,
      ∑ v, q v * (X i (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2 ≤ sig)
    (n : ℕ) (hn : 0 < n)
    (m : ℕ) (hm : 0 < m) (alpha : ℝ) (halpha1 : 0 < alpha) (halpha2 : alpha < 1) :
    let L := Real.log (2 * m / alpha)
    1 - alpha ≤ prodPq (fun _ => q)
      (fun ω => ∀ i < m, |azumaSum (X i) n ω / (n : ℝ)| <
        Real.sqrt (2 * sig * L / (n : ℝ)) + 2 * b * L / (n : ℝ)) := by
  intro L
  have hαm : 0 < alpha / m := div_pos halpha1 (Nat.cast_pos.2 hm)
  have hαm2 : alpha / m < 1 := (div_lt_one (Nat.cast_pos.2 hm)).2 (by
    have : (1:ℝ) ≤ m := Nat.cast_le.2 hm
    nlinarith)
  -- вероятность дополнения «∃ i: вне границы» ≤ ∑ вероятностей ≤ α
  have hsingle : ∀ i : ℕ, i < m →
      1 - alpha / m ≤ prodPq (fun _ => q)
        (fun ω => |azumaSum (X i) n ω / (n : ℝ)| <
          Real.sqrt (2 * sig * Real.log (2 * m / alpha) / (n : ℝ)) + 2 * b * Real.log (2 * m / alpha) / (n : ℝ)) := by
    intro i hi
    have := empirical_bernstein_mean_bound q hq0 hq1 (X i) b hb (hbnd i) sig hsig
      (hmean i) (hvar i) n hn (alpha / m) hαm hαm2
    rw [eb_union_log_form m alpha hm halpha1 halpha2] at this
    exact this
  classical
  have hp : IsProbSys (fun _ : Fin n => q) := fun i => ⟨hq0, hq1⟩
  have hL : L = Real.log (2 * m / alpha) := rfl
  rw [hL]
  have himp : ∀ ω : Fin n → V, (¬ ∃ i ∈ Finset.range m, ¬ |azumaSum (X i) n ω / (n : ℝ)| <
        Real.sqrt (2 * sig * Real.log (2 * m / alpha) / (n : ℝ)) + 2 * b * Real.log (2 * m / alpha) / (n : ℝ)) →
      ∀ i < m, |azumaSum (X i) n ω / (n : ℝ)| <
        Real.sqrt (2 * sig * Real.log (2 * m / alpha) / (n : ℝ)) + 2 * b * Real.log (2 * m / alpha) / (n : ℝ) := by
    intro ω h i hi
    by_contra hneg
    exact h ⟨i, Finset.mem_range.2 hi, hneg⟩
  have hmono := prodPq_mono (fun _ : Fin n => q) hp _ _ himp
  rw [prodPq_compl (fun _ : Fin n => q) hp] at hmono
  have hunion : prodPq (fun _ : Fin n => q) (fun ω => ∃ i ∈ Finset.range m, ¬ |azumaSum (X i) n ω / (n : ℝ)| <
      Real.sqrt (2 * sig * Real.log (2 * m / alpha) / (n : ℝ)) + 2 * b * Real.log (2 * m / alpha) / (n : ℝ)) ≤
      ∑ i ∈ Finset.range m, prodPq (fun _ : Fin n => q) (fun ω => ¬ |azumaSum (X i) n ω / (n : ℝ)| <
        Real.sqrt (2 * sig * Real.log (2 * m / alpha) / (n : ℝ)) + 2 * b * Real.log (2 * m / alpha) / (n : ℝ)) :=
    prodPq_union_finset _ hp _ _
  have hsum : (∑ i ∈ Finset.range m, prodPq (fun _ : Fin n => q) (fun ω => ¬ |azumaSum (X i) n ω / (n : ℝ)| <
      Real.sqrt (2 * sig * Real.log (2 * m / alpha) / (n : ℝ)) + 2 * b * Real.log (2 * m / alpha) / (n : ℝ))) ≤ alpha := by
    refine union_bound_complement m alpha hm _ fun i hi => ?_
    rw [prodPq_compl (fun _ : Fin n => q) hp]
    have := hsingle i hi
    linarith
  have hP : prodPq (fun _ : Fin n => q) (fun ω => ∃ i ∈ Finset.range m, ¬ |azumaSum (X i) n ω / (n : ℝ)| <
      Real.sqrt (2 * sig * Real.log (2 * m / alpha) / (n : ℝ)) + 2 * b * Real.log (2 * m / alpha) / (n : ℝ)) ≤ alpha :=
    hunion.trans hsum
  linarith

/-- **Риск принятия шага ремонта** (unified.py `gain > margin`): если парный выигрыш `d > 0`
на всех `m` оценённых состояниях превышает границу `ε(L)`, а истинное среднее `μ ≤ 0`
(шаг бесполезен/вреден), то это событие лежит в «хотя бы одно состояние вне границы» ⇒
вероятность ≤ α (`eb_all_states`). Формально: на событии `∀ i, |μ̂ᵢ| < εᵢ` — если `μ ≤ 0`
и `μ̂ = μ + d` с `d > ε`, то `|μ̂ − μ| > ε` — противоречие; принятие с `d > ε` на всех
состояниях при `μ ≤ 0` невозможно на «хорошем» событии. -/
theorem repair_accept_sound (μ μhat ε : ℝ) (hε : 0 < ε) (hbound : |μhat - μ| < ε)
    (hμ : μ ≤ 0) (hd : ε < μhat) : False := by
  nlinarith [lt_of_abs_lt hbound, hε]

variable {n : ℕ} [NeZero n]

/-- Радиус кода (`trunk_ops.py:235`, `177`): `√(2σ̂²L/n) + 2bL/n`. -/
noncomputable def codeEbRadius (sig2 b L : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * sig2 * L / n) + 2 * b * L / n

/-- Радиус Maurer–Pontil (2009, Thm 4), масштабированный с диапазона ширины 1 на ширину `2b`:
`√(2σ̂²L/n) + 14bL/(3(n−1))` — валидная граница при выборочной дисперсии. -/
noncomputable def mpRadius (sig2 b L : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * sig2 * L / n) + 14 * b * L / (3 * (n - 1))

/-- **Радиус кода не превосходит радиуса Maurer–Pontил** при любом `n ≥ 2`, `b ≥ 0`, `L ≥ 0`:
свободный член кода меньше в `7n/(3(n−1)) ≥ 7/3` раза, корневой член совпадает. Значит
подстановка выборочной дисперсии в формулу с константой для истинной дисперсии занижает радиус. -/
theorem code_radius_le_mp (sig2 b L : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L) (n : ℕ) (hn : 2 ≤ n) :
    codeEbRadius sig2 b L n ≤ mpRadius sig2 b L n := by
  unfold codeEbRadius mpRadius
  have hn2 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hfree : 2 * b * L / n ≤ 14 * b * L / (3 * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hn0 (by nlinarith : (0 : ℝ) < 3 * ((n : ℝ) - 1))]
    nlinarith [mul_nonneg hb hL]
  linarith
/-- Разложение суммы квадратов отклонений от среднего. -/
theorem sum_sq_sub_mean_eq (n : ℕ) (hn : 0 < n) (z : Fin n → ℝ) :
    (∑ i, (z i - (∑ k, z k) / n) ^ 2)
      = (∑ i, (z i) ^ 2) - (∑ k, z k) ^ 2 / n := by
  have hexp : ∀ i, (z i - (∑ k, z k) / n) ^ 2
      = (z i) ^ 2 - 2 * z i * ((∑ k, z k) / n) + ((∑ k, z k) / n) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hexp i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp
  ring

/-- **Замена центра (кирпич 2 Maurer–Pontil Thm 4).** Для `z : Fin n → ℝ`, выборочного
среднего `z̄` и произвольного `μ`: `Σ (z i − μ)² = Σ (z i − z̄)² + n·(z̄ − μ)²`. Истинная
дисперсия вокруг `μ` распадается на выборочную (вокруг `z̄`) и квадрат смещения центра. -/
theorem sum_sq_center_shift {n : ℕ} (z : Fin n → ℝ) (μ : ℝ) (hn : 0 < n) :
    let zbar : ℝ := (∑ i, z i) / n
    (∑ i : Fin n, (z i - μ) ^ 2) = (∑ i, (z i - zbar) ^ 2) + n * (zbar - μ) ^ 2 := by
  intro zbar
  have hsum0 : (∑ i, (z i - zbar)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    unfold zbar
    rw [nsmul_eq_mul]
    field_simp
    ring
  have hterm : ∀ i, (z i - μ) ^ 2
      = (z i - zbar) ^ 2 + 2 * (z i - zbar) * (zbar - μ) + (zbar - μ) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp only [Finset.sum_add_distrib]
  have hcross : (∑ i, 2 * (z i - zbar) * (zbar - μ)) = 0 := by
    calc (∑ i, 2 * (z i - zbar) * (zbar - μ))
        = 2 * (zbar - μ) * (∑ i, (z i - zbar)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hsum0, mul_zero]
  have hconst : (∑ i : Fin n, (zbar - μ) ^ 2) = n * (zbar - μ) ^ 2 := by
    simp
  rw [show (∑ i, 2 * (z i - zbar) * (zbar - μ)) = 0 from hcross, add_zero, hconst]

/-- **V_n Maurer–Pontil равна несмещённой выборочной дисперсии** (`ddof=1`):
`Σ_{i,j}(Z_i−Z_j)²/(2n(n−1)) = (1/(n−1))·Σ(Z_i−Z̄)²`. Код подставляет d.var(ddof=1)
именно как `V_n` — теперь это доказано. -/
theorem sum_sq_sub_eq (n : ℕ) (z : Fin n → ℝ) :
    (∑ i, ∑ j, (z i - z j) ^ 2) = 2 * n * (∑ i, (z i) ^ 2) - 2 * (∑ i, z i) ^ 2 := by
  have h : ∀ i j, (z i - z j) ^ 2 = (z i) ^ 2 - 2 * z i * z j + (z j) ^ 2 := fun i j => by ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, sq, Finset.sum_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem mp_Vn_eq_unbiased_var (n : ℕ) (hn : 1 < n) (z : Fin n → ℝ) :
    (∑ i, ∑ j, (z i - z j) ^ 2) / (2 * n * (n - 1))
      = (∑ i, (z i - (∑ k, z k) / n) ^ 2) / (n - 1) := by
  rw [sum_sq_sub_eq n z, sum_sq_sub_mean_eq n (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hn)) z]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hn)
  have hn2 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  field_simp

/-- Доля катастрофических окон и среднее клипнутого в `[-1,1]` прироста — как в коде. -/
noncomputable def catFrac (x : Fin n → ℝ) (D : ℝ) : ℝ := (∑ i, if D < x i then 1 else 0) / n
noncomputable def clippedMean (x : Fin n → ℝ) : ℝ := (∑ i, max (-1) (min 1 (x i))) / n
/-- **Маскировка катастрофы.** Пусть `S` — окна с приростом `X > 1` (катастрофа: `X > D`), `T` —
окна с улучшением `Y ∈ [-1, 0)`, `S ∪ T = univ`, `S ∩ T = ∅`. Тогда доля катастроф равна
`|S|/n`, а среднее клипнутого прироста равно `(|S| − |T|·|Y|)/n`: достаточно `|T|·|Y| > |S|`,
чтобы среднее стало отрицательным при любой доле катастроф. -/
theorem cat_masked (S T : Finset (Fin n)) (hU : S ∪ T = Finset.univ) (hd : Disjoint S T)
    (X Y : ℝ) (hX : 1 < X) (hY : -1 ≤ Y) (hY0 : Y < 0) (D : ℝ) (hDX : D < X) (hDY : Y ≤ D)
    (x : Fin n → ℝ) (hxS : ∀ i ∈ S, x i = X) (hxT : ∀ i ∈ T, x i = Y)
    (hmask : (T.card : ℝ) * |Y| > S.card) :
    catFrac x D = S.card / n ∧ clippedMean x < 0 := by
  have hsumU : ∀ f : Fin n → ℝ, (∑ i, f i) = (∑ i ∈ S, f i) + (∑ i ∈ T, f i) := by
    intro f; rw [← hU, Finset.sum_union hd]
  have hclipS : ∀ i ∈ S, max (-1 : ℝ) (min 1 (x i)) = 1 := by
    intro i hi; rw [hxS i hi, min_eq_left hX.le]; norm_num
  have hclipT : ∀ i ∈ T, max (-1 : ℝ) (min 1 (x i)) = Y := by
    intro i hi; rw [hxT i hi, min_eq_right (hY0.le.trans (by norm_num)), max_eq_right hY]
  have hindS : ∀ i ∈ S, (if D < x i then (1 : ℝ) else 0) = 1 := by
    intro i hi; rw [hxS i hi]; simp [hDX]
  have hindT : ∀ i ∈ T, (if D < x i then (1 : ℝ) else 0) = 0 := by
    intro i hi; rw [hxT i hi]; simp [not_lt.mpr hDY]
  constructor
  · rw [catFrac, hsumU _, Finset.sum_congr rfl hindS, Finset.sum_congr rfl hindT]
    simp
  · rw [clippedMean, div_lt_iff₀ (by have := NeZero.pos n; exact_mod_cast this)]
    rw [hsumU _, Finset.sum_congr rfl hclipS, Finset.sum_congr rfl hclipT]
    simp only [Finset.sum_const, nsmul_eq_mul]
    simp only [mul_one, zero_mul]
    have hYc : ((T.card : ℕ) : ℝ) * Y = -(((T.card : ℕ) : ℝ) * |Y|) := by
      rw [abs_of_neg hY0]; ring
    rw [hYc]
    have hTn : ((T.card : ℕ) : ℝ) * |Y| > ((S.card : ℕ) : ℝ) := by exact_mod_cast hmask
    nlinarith
/-- **Односторонняя версия для гейта `gain > margin`** (unified.py): код использует
двустороннюю границу `ε` как порог для выигрыша `d > ε` — это консервативно:
`P(μ̂ − μ < ε) ≥ P(|μ̂ − μ| < ε) ≥ 1 − α`. Односторонняя Бернштейновская граница дала бы
`L = ln(m/α)` вместо `ln(2m/α)` — экономия `≈ ln 2` в логарифме (≈ 3 % ширины при m=10);
пока не требуется (KISS). -/
theorem eb_one_sided_of_two (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (n : ℕ) (Y : (Fin n → V) → ℝ) (ε : ℝ) :
    prodPq (fun _ => q) (fun ω => |Y ω| < ε) ≤ prodPq (fun _ => q) (fun ω => Y ω < ε) := by
  have hp : IsProbSys (fun _ : Fin n => q) := fun i => ⟨hq0, hq1⟩
  exact prodPq_mono (fun _ : Fin n => q) hp _ _ (fun ω h => lt_of_abs_lt h)

/-- Оценка экономии: `ln(2m/α) − ln(m/α) = ln 2` — константа, не зависящая от m и α. -/
theorem eb_one_sided_log_gap (m : ℕ) (alpha : ℝ) (hm : 0 < m) (hα : 0 < alpha) :
    Real.log (2 * m / alpha) - Real.log (m / alpha) = Real.log 2 := by
  have e : (2 * (m:ℝ)) / alpha = 2 * ((m:ℝ) / alpha) := by ring
  have hm' : (0:ℝ) < (m:ℝ) := Nat.cast_pos.2 hm
  have hma : (m:ℝ) / alpha ≠ 0 := (div_pos hm' hα).ne'
  rw [e, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hma, Real.log_div (ne_of_gt hm') (ne_of_gt hα)]
  ring

/-- **Многодоменный worst-domain гейт** (`unified.py:1419/1440`, TO-CODE 86 п.2): если
оценено `e` состояний в каждом из `d` доменов, то число оценённых серий равно `m = e·d`,
и `L = ln(2·e·d/α)`; при `n_states = e` (без `× d`) граница занижена: вероятность «хотя
бы одна серия вне границы» ≤ d·α, а не α. Следствие `eb_all_states` для `X' (e·k + j) = X k j`. -/
theorem eb_all_states_multidomain (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : ℕ → ℕ → ∀ t, (Fin t → V) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ k j t pref, |X k j t pref| ≤ b)
    (sig : ℝ) (hsig : 0 < sig)
    (hmean : ∀ k j t pref,
      ∑ v, q v * X k j (t + 1) (Fin.snoc (α := fun _ => V) pref v) = 0)
    (hvar : ∀ k j t pref,
      ∑ v, q v * (X k j (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2 ≤ sig)
    (n : ℕ) (hn : 0 < n)
    (e d : ℕ) (he : 0 < e) (hd : 0 < d) (alpha : ℝ) (halpha1 : 0 < alpha) (halpha2 : alpha < 1) :
    1 - alpha ≤ prodPq (fun _ => q)
      (fun ω => ∀ k < e, ∀ j < d,
        |azumaSum (X k j) n ω / (n : ℝ)| <
          Real.sqrt (2 * sig * Real.log (2 * (e * d) / alpha) / (n : ℝ))
            + 2 * b * Real.log (2 * (e * d) / alpha) / (n : ℝ)) := by
  have hm : 0 < e * d := mul_pos he hd
  have h := eb_all_states (m := e * d) q hq0 hq1
    (fun i => X (i / d) (i % d)) b hb (fun i => hbnd (i / d) (i % d)) sig hsig
    (fun i => hmean (i / d) (i % d)) (fun i => hvar (i / d) (i % d)) n hn hm alpha halpha1 halpha2
  have key : ∀ ω : Fin n → V,
      (∀ i < e * d, |azumaSum (X (i / d) (i % d)) n ω / (n : ℝ)| <
          Real.sqrt (2 * sig * Real.log (2 * (e * d) / alpha) / (n : ℝ))
            + 2 * b * Real.log (2 * (e * d) / alpha) / (n : ℝ)) →
      ∀ k < e, ∀ j < d,
        |azumaSum (X k j) n ω / (n : ℝ)| <
          Real.sqrt (2 * sig * Real.log (2 * (e * d) / alpha) / (n : ℝ))
            + 2 * b * Real.log (2 * (e * d) / alpha) / (n : ℝ) := by
    intro ω h k hk j hj
    have hi : k * d + j < e * d := by
      have : k * d + j < k * d + d := by omega
      calc k * d + j < k * d + d := this
        _ = (k + 1) * d := by ring
        _ ≤ e * d := by
          have : k + 1 ≤ e := by omega
          exact Nat.mul_le_mul_right d this
    have hidx : (k * d + j) / d = k ∧ (k * d + j) % d = j := by
      constructor
      · rw [Nat.mul_comm k d, Nat.mul_add_div hd k j, Nat.div_eq_of_lt hj, Nat.add_zero]
      · rw [Nat.mul_comm k d, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hh := h (k * d + j) hi
    rwa [hidx.1, hidx.2] at hh
  have hmono := prodPq_mono (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩) _ _ key
  exact le_trans h (by simpa using hmono)

/-- Ошибка при `n_states = e` вместо `e·d`: логарифм меньше на `ln d`, вероятность
ложного отката до `d·α` (Bonferroni при α/16 → (d/16)·α). -/
theorem multidomain_log_understated (e d : ℕ) (alpha : ℝ) (he : 0 < e) (hd : 1 < d)
    (hα : 0 < alpha) : Real.log (2 * (e * d) / alpha) - Real.log (2 * e / alpha) = Real.log d := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have he' : (0:ℝ) < e := Nat.cast_pos.2 he
  have hd' : (0:ℝ) < d := Nat.cast_pos.2 hd0
  have hea : (e:ℝ) / alpha ≠ 0 := (div_pos he' hα).ne'
  have e1 : (2 * ((e:ℝ) * d)) / alpha = 2 * ((e:ℝ) * d / alpha) := by ring
  have e2 : ((e:ℝ) * d) / alpha = (e:ℝ) / alpha * d := by ring
  have e3 : (2 * (e:ℝ)) / alpha = 2 * ((e:ℝ) / alpha) := by ring
  rw [e1, e2, e3, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),
    Real.log_mul hea (ne_of_gt hd'), Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hea]
  ring

/-! ### Диагностический радиус Катони против доказанного EB-радиуса -/
/-- Диагностический радиус (в стиле Катони) — это радиус EB без слагаемого `max|d|`. -/
theorem catoni_radius_le_eb (sig L n b : ℝ) (hsig : 0 ≤ sig) (hL : 0 ≤ L) (hn : 0 < n)
    (hb : 0 ≤ b) :
    Real.sqrt (2 * sig * L / n) ≤ Real.sqrt (2 * sig * L / n) + 2 * b * L / n := by
  have h : 0 ≤ 2 * b * L / n := by positivity
  linarith

/-- **Строгий зазор**: при `b > 0` и `L > 0` диагностический радиус строго меньше
доказуемого радиуса EB, поэтому НЕ является корректным `(1−α)`-радиусом для среднего. -/
theorem catoni_radius_lt_eb (sig L n b : ℝ) (hL : 0 < L) (hn : 0 < n) (hb : 0 < b) :
    Real.sqrt (2 * sig * L / n) < Real.sqrt (2 * sig * L / n) + 2 * b * L / n := by
  have h : 0 < 2 * b * L / n := by positivity
  linarith

/-- Только при нулевой границе размаха (`b = 0`) оба радиуса совпадают. -/
theorem catoni_radius_eq_eb_iff (sig L n b : ℝ) (hL : 0 < L) (hn : 0 < n) (hb : 0 ≤ b) :
    Real.sqrt (2 * sig * L / n) + 2 * b * L / n = Real.sqrt (2 * sig * L / n) ↔ b = 0 := by
  constructor
  · intro h
    have hnn : 0 ≤ 2 * b * L / n := by positivity
    by_contra hb0
    have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have : 0 < 2 * b * L / n := by positivity
    linarith
  · intro h; rw [h]; ring
/-- Ожидание суммы квадратов координат: `n·E[Z²]`. -/
theorem prodE_sum_sq {n : ℕ} (q : V → ℝ) (hq1 : ∑ v, q v = 1) (Z : V → ℝ) :
    prodE (fun _ => q) (fun ω : Fin n → V => ∑ i, (Z (ω i)) ^ 2) = n * (∑ v, q v * (Z v) ^ 2) := by
  rw [prodE_sum (n := n) q]
  rw [Finset.sum_congr rfl fun i _ => prodE_coord (n := n) q hq1 i (fun v => (Z v) ^ 2)]
  simp

omit [Nonempty V] in
/-- Линейность ожидания по сумме двух слагаемых. -/
theorem prodE_add {n : ℕ} (q : V → ℝ) (f g : (Fin n → V) → ℝ) :
    prodE (fun _ => q) (fun ω => f ω + g ω)
      = prodE (fun _ => q) f + prodE (fun _ => q) g := by
  unfold prodE
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

omit [Nonempty V] in
/-- Линейность ожидания по сумме по конечному множеству. -/
theorem prodE_sum_finset {n : ℕ} (q : V → ℝ) {ι : Type*} [Fintype ι] (s : Finset ι)
    (f : ι → (Fin n → V) → ℝ) :
    prodE (fun _ => q) (fun ω => ∑ j ∈ s, f j ω)
      = ∑ j ∈ s, prodE (fun _ => q) (fun ω => f j ω) := by
  classical
  unfold prodE
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]

/-- Ожидание квадрата суммы координат: `n·E[Z²] + n(n−1)·(E Z)²`. -/
theorem prodE_sq_sum {n : ℕ} (q : V → ℝ) (hq1 : ∑ v, q v = 1) (Z : V → ℝ) :
    prodE (fun _ => q) (fun ω : Fin n → V => (∑ k, Z (ω k)) ^ 2)
      = n * (∑ v, q v * (Z v) ^ 2)
        + (n * (n - 1)) * (∑ u, q u * Z u) ^ 2 := by
  have hexp : (fun ω : Fin n → V => (∑ k, Z (ω k)) ^ 2)
      = fun ω => ∑ i, ((Z (ω i)) ^ 2 + ∑ j ∈ Finset.univ.erase i, Z (ω i) * Z (ω j)) := by
    funext ω
    rw [sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
    simp only [← sq]
  rw [hexp, prodE_sum (n := n) q]
  rw [Finset.sum_congr rfl fun i _ => prodE_add (n := n) q _ _]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => prodE_coord (n := n) q hq1 i (fun v => (Z v) ^ 2),
    Finset.sum_congr rfl fun i _ => prodE_sum_finset (n := n) q (Finset.univ.erase i)
      (fun j : Fin n => fun ω => Z (ω i) * Z (ω j))]
  have htwo : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      prodE (fun _ => q) (fun ω => Z (ω i) * Z (ω j))
        = (∑ v, q v * Z v) * (∑ v, q v * Z v) :=
    fun i j hj => prodE_two_coords (n := n) q hq1 i j (Ne.symm (Finset.ne_of_mem_erase hj)) Z Z
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => htwo i j hj]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Nat.cast_sub (by omega : (1:ℕ) ≤ n)]
    simp only [Nat.cast_one, ← pow_two]
    ring

/-- **Несмещённость `V_n`**: ожидание выборочной дисперсии Maurer–Pontil равно дисперсии
распределения координат. Код подставляет V_n в радиус как оценку дисперсии — несмещённую. -/
theorem prodE_Vn_eq_var {n : ℕ} (hn : 1 < n) (q : V → ℝ) (hq1 : ∑ v, q v = 1) (Z : V → ℝ) :
    prodE (fun _ => q) (fun ω : Fin n → V => (∑ i, (Z (ω i) - (∑ k, Z (ω k)) / n) ^ 2) / (n - 1))
      = ∑ v, q v * (Z v - (∑ u, q u * Z u)) ^ 2 := by
  have hdiv : prodE (fun _ => q) (fun ω : Fin n → V =>
        (∑ i, (Z (ω i) - (∑ k, Z (ω k)) / n) ^ 2) / (n - 1))
      = prodE (fun _ => q)
          (fun ω : Fin n → V => ∑ i, (Z (ω i) - (∑ k, Z (ω k)) / n) ^ 2) / (n - 1) := by
    unfold prodE
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hdiv]
  have hsq : (fun ω : Fin n → V => ∑ i, (Z (ω i) - (∑ k, Z (ω k)) / n) ^ 2)
      = fun ω => (∑ i, (Z (ω i)) ^ 2) - (∑ k, Z (ω k)) ^ 2 / n :=
    funext fun ω =>
      sum_sq_sub_mean_eq n (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hn)) (fun i => Z (ω i))
  rw [hsq]
  have hsub : (fun ω : Fin n → V => (∑ i, (Z (ω i)) ^ 2) - (∑ k, Z (ω k)) ^ 2 / n)
      = fun ω => (∑ i, (Z (ω i)) ^ 2) + (-(∑ k, Z (ω k)) ^ 2 / n) := funext fun ω => by ring
  rw [hsub, prodE_add]
  rw [prodE_sum_sq (n := n) q hq1 Z]
  have hscale : prodE (fun _ => q) (fun ω : Fin n → V => -((∑ k, Z (ω k)) ^ 2) / n)
      = -(prodE (fun _ => q) (fun ω : Fin n → V => (∑ k, Z (ω k)) ^ 2)) / n := by
    unfold prodE
    symm
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hscale, prodE_sq_sum (n := n) q hq1 Z]
  have hRHS : (∑ v, q v * (Z v - (∑ u, q u * Z u)) ^ 2)
      = (∑ v, q v * (Z v) ^ 2) - (∑ u, q u * Z u) ^ 2 := by
    have hexp : ∀ v, q v * (Z v - (∑ u, q u * Z u)) ^ 2
        = q v * (Z v) ^ 2 - 2 * (∑ u, q u * Z u) * (q v * Z v)
          + (∑ u, q u * Z u) ^ 2 * q v := by
      intro v; ring
    rw [Finset.sum_congr rfl (fun v _ => hexp v)]
    have hmu : (∑ x, (∑ i, 2 * (q i * Z i)) * (q x * Z x)) = 2 * (∑ u, q u * Z u) ^ 2 := by
      simp only [← Finset.mul_sum]
      ring
    have hlast : (∑ x, (∑ u, q u * Z u) ^ 2 * q x) = (∑ u, q u * Z u) ^ 2 := by
      simp only [← Finset.mul_sum, hq1, mul_one]
    have hmu2 : (∑ x, (2 * (∑ u, q u * Z u)) * (q x * Z x))
        = 2 * ((∑ u, q u * Z u) * (∑ u, q u * Z u)) := by
      rw [← Finset.mul_sum]
      ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hmu2, hlast]
    rw [← sq]
    ring
  rw [hRHS]
  have hn2 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  field_simp
  ring
/-- **Ядро Lemma 8 Maurer–Pontil (arXiv:0907.3740): тождество симметрии.** Для
`g x y = x² − x·y − x⁴ − 3x²y² + 4x³y` на `[0,1]`:
`g x y + g y x = (x − y + 1)(y − x + 1)(y − x)²`. Числа: 0 нарушений на 200000
точек; оба множителя `≥ 0` на `[0,1]²`, поэтому `E[g(X,Y) + g(Y,X)] ≥ 0`, а при
iid `X, Y` это даёт `2·E[g(X,Y)] ≥ 0` — Lemma 8
(`E_X[(E_Y (X−Y)²)²] ≤ ½ E (X−Y)²`). Константа `½` точна: Bernoulli(½) даёт
отношение `0.9968`. -/
theorem mp_lemma8_symmetry_identity (x y : ℝ) :
    (x ^ 2 - x * y - x ^ 4 - 3 * x ^ 2 * y ^ 2 + 4 * x ^ 3 * y)
      + (y ^ 2 - y * x - y ^ 4 - 3 * y ^ 2 * x ^ 2 + 4 * y ^ 3 * x)
      = (x - y + 1) * (y - x + 1) * (y - x) ^ 2 := by
  ring

/-- **Неотрицательность ядра на квадрате.** При `x, y ∈ [0,1]`:
`g x y + g y x ≥ 0`. -/
theorem mp_lemma8_symmetry_nonneg (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ (x ^ 2 - x * y - x ^ 4 - 3 * x ^ 2 * y ^ 2 + 4 * x ^ 3 * y)
      + (y ^ 2 - y * x - y ^ 4 - 3 * y ^ 2 * x ^ 2 + 4 * y ^ 3 * x) := by
  rw [mp_lemma8_symmetry_identity]
  have h1 : 0 ≤ x - y + 1 := by linarith
  have h2 : 0 ≤ y - x + 1 := by linarith
  exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)

  /-- **Тождество сумм для Corollary 9 Maurer–Pontil.** Для `g` из Lemma 8 и любых `x`:
  `Σ_{k,j} g(x_k, x_j) = (1/2)·Σ_{k,j}(x_k − x_j)² − (1/n)·Σ_k (Σ_j (x_k − x_j)²)²`
  (проверено числами для `n = 2, 3, 7`; множитель `1/n` существенен: при `n ≥ 3`
  без него тождество ложно). Вместе с `mp_lemma8_symmetry_nonneg` (поэлементная
  симметризация даёт `Σ g ≥ 0`) это даёт Corollary 9:
  `(1/n)Σ_k((1/n)Σ_j d_kj)² ≤ (1/(2n²))Σ_{k,j} d_kj`. -/
  theorem mp_lemma8_sum_identity {n : ℕ} (x : Fin n → ℝ) :
      (∑ k, ∑ j, (x k ^ 2 - x k * x j - x k ^ 4 - 3 * x k ^ 2 * x j ^ 2 + 4 * x k ^ 3 * x j))
        = (∑ k, ∑ j, (x k - x j) ^ 2) / 2
          - (∑ k : Fin n, (∑ j, (x k - x j) ^ 2) ^ 2) / n := by
    classical
    set S : ℕ → ℝ := fun r => ∑ i, x i ^ r with hS
    -- двойная сумма произведения x_k^a * x_j^b — это произведение моментов
    have hpair : ∀ (a b : ℕ), (∑ k, ∑ j, x k ^ a * x j ^ b) = S a * S b := by
      intro a b
      rw [Finset.sum_mul_sum]
    -- слагаемое, не зависящее от внутреннего индекса
    have hconst : ∀ (c : Fin n → ℝ), (∑ k, ∑ j : Fin n, c k) = n * (∑ k, c k) := by
      intro c
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    have hsquare : ∀ k : Fin n, (∑ j, (x k - x j) ^ 2) ^ 2
        = ∑ j, ∑ j', (x k - x j) ^ 2 * (x k - x j') ^ 2 := fun k => by
      rw [sq, ← Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun k _ => hsquare k]
    -- поточечное разложение двойной суммы в моменты
    have hL : (∑ k, ∑ j, (x k ^ 2 - x k * x j - x k ^ 4 - 3 * x k ^ 2 * x j ^ 2 + 4 * x k ^ 3
      * x j))
        = (∑ k, ∑ j : Fin n, x k ^ 2) - (∑ k, ∑ j, x k ^ 1 * x j ^ 1) - (∑ k, ∑ j : Fin n, x k ^ 4)
          - 3 * (∑ k, ∑ j, x k ^ 2 * x j ^ 2) + 4 * (∑ k, ∑ j, x k ^ 3 * x j ^ 1) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have e1 : ∀ (k j : Fin n), x k * x j = x k ^ 1 * x j ^ 1 :=
        fun k j => by ring
      simp only [e1, Finset.mul_sum, pow_one, hconst]
      ring
    have hR1 : (∑ k, ∑ j, (x k - x j) ^ 2) = (∑ k, ∑ j : Fin n, x k ^ 2)
        - 2 * (∑ k, ∑ j, x k ^ 1 * x j ^ 1) + (∑ k : Fin n, ∑ j, x j ^ 2) := by
      have e : ∀ (k j : Fin n), (x k - x j) ^ 2 = x k ^ 2 - 2 * (x k * x j) + x j ^ 2 :=
        fun k j => by ring
      have e1 : ∀ (k j : Fin n), x k * x j = x k ^ 1 * x j ^ 1 := fun k j => by
        ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, Finset.mul_sum]
    -- тройная сумма сворачивается при фиксированном k (внутренняя сумма — квадрат линейной формы)
    have hT : (∑ k, ∑ j, ∑ j', (x k - x j) ^ 2 * (x k - x j') ^ 2)
        = ∑ k, (x k ^ 2 * (↑n : ℝ) - 2 * x k * S 1 + S 2) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have ein : ∀ j : Fin n, (x k - x j) ^ 2 = x k ^ 2 - 2 * x k * x j + x j ^ 2 := fun j =>
        by ring
      -- внутренняя двойная сумма — это sum_j d_j * sum_j' d_j', где d_j = (x k - x j)^2
      rw [← Finset.sum_mul_sum]
      have hin : (∑ j : Fin n, (x k - x j) ^ 2) = x k ^ 2 * (↑n : ℝ) - 2 * x k * S 1 + S 2 := by
        simp only [ein, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hfold : (∑ i, x i) = S 1 := by rw [hS]; simp
        have hfold2 : (∑ i, x i ^ 2) = S 2 := by rw [hS]
        rw [← Finset.mul_sum, hfold, hfold2]
        ring
      rw [hin]
      exact (sq _).symm
    rw [hT, hL, hR1]
    have hS0 : S 0 = (↑n : ℝ) := by simp [hS]
    have hS1 : (∑ k, ∑ j, x k ^ 1 * x j ^ 1) = S 1 * S 1 := hpair 1 1
    have hS2 : (∑ k, ∑ j : Fin n, x k ^ 2) = S 2 * (↑n : ℝ) := by rw [hconst]; ring
    have hS4 : (∑ k, ∑ j : Fin n, x k ^ 4) = S 4 * (↑n : ℝ) := by rw [hconst]; ring
    have hS22 : (∑ k, ∑ j, x k ^ 2 * x j ^ 2) = S 2 * S 2 := hpair 2 2
    have hS31 : (∑ k, ∑ j, x k ^ 3 * x j ^ 1) = S 3 * S 1 := hpair 3 1
    have hS02 : (∑ k : Fin n, ∑ j, x j ^ 2) = (↑n : ℝ) * S 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS]
    rw [hS1, hS2, hS4, hS22, hS31, hS02]
    have hQ : (∑ k, (x k ^ 2 * (↑n : ℝ) - 2 * x k * S 1 + S 2) ^ 2)
        = (∑ k, x k ^ 4) * (↑n : ℝ) ^ 2 - (4 * (↑n : ℝ) * S 1) * (∑ k, x k ^ 3)
          + (4 * S 1 ^ 2) * (∑ k, x k ^ 2) + (2 * (↑n : ℝ) * S 2) * (∑ k, x k ^ 2)
          - (4 * S 1 * S 2) * (∑ k, x k) + (↑n : ℝ) * S 2 ^ 2 := by
      have e : ∀ k : Fin n, (x k ^ 2 * (↑n : ℝ) - 2 * x k * S 1 + S 2) ^ 2
          = (↑n : ℝ) ^ 2 * x k ^ 4 - (4 * (↑n : ℝ) * S 1) * x k ^ 3 + (4 * S 1 ^ 2) * x k ^ 2
            + (2 * (↑n : ℝ) * S 2) * x k ^ 2 - (4 * S 1 * S 2) * x k + S 2 ^ 2 :=
        fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => e k]
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hc : (∑ k : Fin n, S 2 ^ 2) = (↑n : ℝ) * S 2 ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have m4 : (∑ k : Fin n, (↑n : ℝ) ^ 2 * x k ^ 4) = (↑n : ℝ) ^ 2 * (∑ k, x k ^ 4) :=
        (Finset.mul_sum Finset.univ (fun k => x k ^ 4) ((↑n : ℝ) ^ 2)).symm
      have m3 : (∑ k : Fin n, (4 * (↑n : ℝ) * S 1) * x k ^ 3)
          = (4 * (↑n : ℝ) * S 1) * (∑ k, x k ^ 3) :=
        (Finset.mul_sum Finset.univ (fun k => x k ^ 3) (4 * (↑n : ℝ) * S 1)).symm
      have m2a : (∑ k : Fin n, (4 * S 1 ^ 2) * x k ^ 2) = (4 * S 1 ^ 2) * (∑ k, x k ^ 2) :=
        (Finset.mul_sum Finset.univ (fun k => x k ^ 2) (4 * S 1 ^ 2)).symm
      have m2b : (∑ k : Fin n, (2 * (↑n : ℝ) * S 2) * x k ^ 2)
          = (2 * (↑n : ℝ) * S 2) * (∑ k, x k ^ 2) :=
        (Finset.mul_sum Finset.univ (fun k => x k ^ 2) (2 * (↑n : ℝ) * S 2)).symm
      have m1 : (∑ k : Fin n, (4 * S 1 * S 2) * x k) = (4 * S 1 * S 2) * (∑ k, x k) :=
        (Finset.mul_sum Finset.univ (fun k => x k) (4 * S 1 * S 2)).symm
      have f1 : (∑ k, x k) = S 1 := by rw [hS]; simp
      have f2 : (∑ k, x k ^ 2) = S 2 := by rw [hS]
      have f3 : (∑ k, x k ^ 3) = S 3 := by rw [hS]
      have f4 : (∑ k, x k ^ 4) = S 4 := by rw [hS]
      rw [m4, m3, m2a, m2b, m1, hc, f1, f2, f3, f4]
      ring
    rw [hQ]
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      simp [hS]
    · have hN : (n : ℝ) ≠ 0 := by
        intro h
        exact hnpos.ne' (by exact_mod_cast h)
      have g1 : (∑ x_1, x x_1 ^ 2) = S 2 := by rw [hS]
      have g2 : (∑ x_1, x x_1 ^ 3) = S 3 := by rw [hS]
      have g3 : (∑ x_1, x x_1 ^ 4) = S 4 := by rw [hS]
      have g4 : (∑ k, x k) = S 1 := by rw [hS]; simp
      rw [g1, g2, g3, g4]
      field_simp
      ring


  /-- **Corollary 9 Maurer–Pontil (конечная форма, самосглаживание выборочной дисперсии).**
  Для `x_k ∈ [0,1]`:
  `(1/n)Σ_k ((1/n)Σ_j (x_k − x_j)²)² ≤ (1/(2n²))Σ_{k,j}(x_k − x_j)²`.
  Это кирпич, которым в HAGI_v2 оправдана подстановка измеренной `σ̂²` в EB-границу
  (`empirical_bernstein_bound` принимает её как runtime-посылку `hvar`). Числа: max
  отношения `1.0000` на 4000 выборках — константа точна. -/
  theorem mp_corollary9 {n : ℕ} (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) :
      (∑ k, ((∑ j, (x k - x j) ^ 2) / n) ^ 2) / n
        ≤ (∑ k, ∑ j, (x k - x j) ^ 2)
        / (2 * n * n) := by
    classical
  -- двойная сумма g симметрична относительно перестановки двух индексов
    have hcomm : (∑ k, ∑ j, (x j ^ 2 - x j * x k - x j ^ 4 - 3 * x j ^ 2 * x k ^ 2
          + 4 * x j ^ 3 * x k))
        = ∑ k, ∑ j, (x k ^ 2 - x k * x j - x k ^ 4 - 3 * x k ^ 2 * x j ^ 2 + 4 * x k ^ 3 * x
          j) := by
      rw [Finset.sum_comm]
    -- поэтому 2 * sum g = sum (g + g^T) >= 0
    have hsym : 0 ≤ ∑ k, ∑ j, (x k ^ 2 - x k * x j - x k ^ 4 - 3 * x k ^ 2 * x j ^ 2
        + 4 * x k ^ 3 * x j) := by
      have h2 : (∑ k, ∑ j, (x k ^ 2 - x k * x j - x k ^ 4 - 3 * x k ^ 2 * x j ^ 2
            + 4 * x k ^ 3 * x j))
          + (∑ k, ∑ j, (x j ^ 2 - x j * x k - x j ^ 4 - 3 * x j ^ 2 * x k ^ 2
                + 4 * x j ^ 3 * x k))
          = 2 * (∑ k, ∑ j, (x k ^ 2 - x k * x j - x k ^ 4 - 3 * x k ^ 2 * x j ^ 2
              + 4 * x k ^ 3 * x j)) := by rw [hcomm]; ring
      have hnn : 0 ≤ (∑ k, ∑ j, (x k ^ 2 - x k * x j - x k ^ 4 - 3 * x k ^ 2 * x j ^ 2
            + 4 * x k ^ 3 * x j))
          + (∑ k, ∑ j, (x j ^ 2 - x j * x k - x j ^ 4 - 3 * x j ^ 2 * x k ^ 2 + 4 * x j ^ 3 *
            x k)) :=
      by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun j _ => ?_
        have hk := hx k; have hj := hx j
        exact mp_lemma8_symmetry_nonneg (x k) (x j) hk.1 hk.2 hj.1 hj.2
      linarith
    rw [mp_lemma8_sum_identity] at hsym
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      simp
    · have hN : (n : ℝ) ≠ 0 := by
        intro h
        exact hnpos.ne' (by exact_mod_cast h)
      have hnpos' : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hA : (∑ k, (∑ j, (x k - x j) ^ 2) ^ 2) / ↑n ≤ (∑ k, ∑ j, (x k - x j) ^ 2) / 2 := by
        linarith [hsym]
      have hkey : (∑ k, ((∑ j, (x k - x j) ^ 2) / ↑n) ^ 2) / ↑n
          = (∑ k, (∑ j, (x k - x j) ^ 2) ^ 2) / (↑n * ↑n * ↑n) := by
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_pow]
        ring
      -- по hsym получаем 2 * sum (sum d)^2 <= n * sum d
      have hmul : 2 * (∑ k, (∑ j, (x k - x j) ^ 2) ^ 2)
          ≤ (↑n : ℝ) * (∑ k, ∑ j, (x k - x j) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * ↑n by positivity)
        have e1 : 2 * (↑n : ℝ) * ((∑ k, ∑ j, (x k - x j) ^ 2) / 2)
            = (↑n : ℝ) * (∑ k, ∑ j, (x k - x j) ^ 2) := by
          field_simp
        have e2 : 2 * (↑n : ℝ) * ((∑ k, (∑ j, (x k - x j) ^ 2) ^ 2) / ↑n)
            = 2 * (∑ k, (∑ j, (x k - x j) ^ 2) ^ 2) := by
          field_simp
        rw [e1, e2] at h1
        linarith
      rw [hkey, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (∑ k, (∑ j, (x k - x j) ^ 2) ^ 2) * (2 * ↑n * ↑n)
          = (2 * (∑ k, (∑ j, (x k - x j) ^ 2) ^ 2)) * (↑n * ↑n) := by ring
        _ ≤ ((↑n : ℝ) * (∑ k, ∑ j, (x k - x j) ^ 2)) * (↑n * ↑n) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (∑ k, ∑ j, (x k - x j) ^ 2) * (↑n * ↑n * ↑n) := by ring


/-- **Хорда экспоненты на `[0, B]`.** Для `z ∈ [0, B]`, `B > 0` и любого `λ`:
`exp(λ·z) ≤ 1 + (z/B)·(exp(λB) − 1)` — секущая выпуклой функции лежит выше
графика между узлами `0` и `λB`. -/
theorem exp_chord_nonneg {B z lam : ℝ} (hB : 0 < B) (hz0 : 0 ≤ z) (hzB : z ≤ B)
    : Real.exp (lam * z) ≤ 1 + (z / B) * (Real.exp (lam * B) - 1) := by
  have hconv : Real.exp ((z / B) • (lam * B : ℝ) + (1 - z / B) • (0 : ℝ))
      ≤ (z / B) • Real.exp (lam * B) + (1 - z / B) • Real.exp (0 : ℝ) :=
    convexOn_exp.2 (Set.mem_univ (lam * B)) (Set.mem_univ (0 : ℝ))
      (show (0:ℝ) ≤ z / B from div_nonneg hz0 hB.le)
      (show (0:ℝ) ≤ 1 - z / B by linarith [div_le_one hB |>.2 hzB]) (by field_simp; ring)
  have hsplit : (z / B) • (lam * B : ℝ) + (1 - z / B) • (0 : ℝ) = lam * z := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hsplit] at hconv
  have := hconv
  rw [smul_eq_mul] at this
  have e0 : Real.exp (0 : ℝ) = 1 := Real.exp_zero
  rw [smul_eq_mul, e0] at this
  ring_nf at this ⊢
  linarith [this]

/-- **Mgf-граница для `[0,B]`-величины с известным средним (Беннетт, хордовая форма).**
`E e^{λZ} ≤ 1 + m·(e^{λB} − 1)/B` при `Z ∈ [0,B]`, `E Z = m`, `λ ≥ 0`. -/
theorem mgf_chord_bound {V : Type*} [Fintype V] (q : V → ℝ) (Z : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (B : ℝ) (hB : 0 < B)
    (hZ : ∀ v, 0 ≤ Z v ∧ Z v ≤ B) (lam : ℝ) :
    ∑ v, q v * Real.exp (lam * Z v) ≤ 1 + (∑ v, q v * Z v) * ((Real.exp (lam * B) - 1) / B) := by
  classical
  calc ∑ v, q v * Real.exp (lam * Z v)
      ≤ ∑ v, q v * (1 + (Z v / B) * (Real.exp (lam * B) - 1)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (exp_chord_nonneg hB (hZ v).1 (hZ v).2) (hq0 v)
    _ = 1 + (∑ v, q v * Z v) * ((Real.exp (lam * B) - 1) / B) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_one, hq1]
        have h2 : (∑ v, q v * ((Z v / B) * (Real.exp (lam * B) - 1)))
            = (∑ v, q v * Z v) * ((Real.exp (lam * B) - 1) / B) := by
          have e : ∀ v, q v * ((Z v / B) * (Real.exp (lam * B) - 1))
              = ((Real.exp (lam * B) - 1) / B) * (q v * Z v) := fun v => by
            field_simp
          simp only [e]
          rw [← Finset.mul_sum]
          ring
        rw [h2]

/-- **Mgf-граница с отрицательным показателем для `[0,B]`-величины** (нижняя хорда,
узлы `−λB` и `0`): `E e^{−λZ} ≤ 1 − m·(1 − e^{−λB})/B` при `m = E Z`. Вместе с
`ville_conditional` даёт anytime-верхнюю границу для `m`: остановка процесса
`−λ·Z_t + log(1 − m·h⁻)` не происходит для истинного `m` с вероятностью `≥ 1 − δ`. -/
theorem mgf_chord_bound_neg {V : Type*} [Fintype V] (q : V → ℝ) (Z : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (B : ℝ) (hB : 0 < B)
    (hZ : ∀ v, 0 ≤ Z v ∧ Z v ≤ B) (lam : ℝ) :
    ∑ v, q v * Real.exp (-lam * Z v)
      ≤ 1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B) := by
  classical
  have hexp : ∀ v, Real.exp (-lam * Z v) = Real.exp ((-lam) * Z v) := fun v => by ring_nf
  calc ∑ v, q v * Real.exp (-lam * Z v)
      = ∑ v, q v * Real.exp ((-lam) * Z v) := Finset.sum_congr rfl fun v _ => by rw [hexp v]
    _ ≤ 1 + (∑ v, q v * Z v) * ((Real.exp ((-lam) * B) - 1) / B) :=
      mgf_chord_bound q Z hq0 hq1 B hB hZ (-lam)
    _ = 1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B) := by
        have e : Real.exp (-lam * B) = Real.exp ((-lam) * B) := by ring_nf
        rw [e]
        ring

/-- **Посылка Вилье для anytime-верхней границы среднего ограниченной величины.**
Процесс `X t ω v = −λ·Z(v) + log(1 − m·h⁻)` (`h⁻ = (1 − e^{−λB})/B`, `m = E Z`,
`m·h⁻ < 1`) удовлетворяет условной посылке Вилье `E_q e^{X} ≤ 1` независимо от
истории: по `mgf_chord_bound_neg` `E e^{−λZ} ≤ 1 − m·h⁻`, и множитель
`e^{log(1 − m·h⁻)} = 1 − m·h⁻` восстанавливает единицу. С `ville_conditional_log`
это даёт: `P(∃ t: −λ·S_t + t·log(1 − m·h⁻) ≥ log(1/δ)) ≤ δ`, то есть
`m ≤ U_t(λ) = (1 − e^{−(λ S_t + log(1/δ))/t})/h⁻` с вероятностью `≥ 1 − δ` для всех `t`. -/
theorem ville_upper_mean_premise {V : Type*} [Fintype V] (q : V → ℝ) (Z : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (B : ℝ) (hB : 0 < B)
    (hZ : ∀ v, 0 ≤ Z v ∧ Z v ≤ B) (lam : ℝ) (hlam : 0 ≤ lam)
    (hm : (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B) < 1)
    (t : ℕ) (_ω : Fin t → V) :
    ∑ v, q v * Real.exp (-lam * Z v
        + Real.log (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))) ≤ 1 := by
  classical
  have hle := mgf_chord_bound_neg q Z hq0 hq1 B hB hZ lam
  have hpos : 0 < 1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B) := by linarith [hm]
  have hsplit : ∑ v, q v * Real.exp (-lam * Z v
        + Real.log (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B)))
      = (∑ v, q v * Real.exp (-lam * Z v))
        * Real.exp (Real.log (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))) := by
    rw [Finset.sum_mul (s := Finset.univ) (f := fun v : V => q v * Real.exp (-lam * Z v))
      (a := Real.exp (Real.log (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))))]
    refine Finset.sum_congr rfl fun (v : V) (_ : v ∈ Finset.univ) => ?_
    rw [Real.exp_add]
    ring
  rw [hsplit, Real.exp_log hpos]
  have hnn : 0 ≤ ∑ v, q v * Real.exp (-lam * Z v) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hq0 v) (Real.exp_pos _).le
  have h1 : 0 ≤ 1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B) := hpos.le
  calc (∑ v, q v * Real.exp (-lam * Z v))
        * (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))
      ≤ (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))
        * (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B)) :=
        mul_le_mul_of_nonneg_right hle h1
    _ ≤ 1 := by
      have hmn : 0 ≤ ∑ v, q v * Z v := Finset.sum_nonneg fun v _ => mul_nonneg (hq0 v) (hZ v).1
      have hhn : 0 ≤ (1 - Real.exp (-lam * B)) / B :=
        div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by linarith [mul_nonneg hlam hB.le]))) hB.le
      have hmh : 0 ≤ (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B) := mul_nonneg hmn hhn
      have hprod : 0 ≤ (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))
          * (1 - (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))) :=
        mul_nonneg h1 (by linarith [hmh])
      have hAx : (∑ v, q v * Real.exp (-lam * Z v))
          * (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))
          ≤ (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B))
          * (1 - (∑ v, q v * Z v) * ((1 - Real.exp (-lam * B)) / B)) :=
        mul_le_mul_of_nonneg_right hle h1
      nlinarith [hAx, hprod]



/-- **Радиус по `n` не возрастает**: `mpRadius` антитонна по числу окон. -/
theorem mpRadius_antitone (sig2 b L : ℝ) (hsig : 0 ≤ sig2) (hb : 0 ≤ b) (hL : 0 ≤ L)
    {n n' : ℕ} (hn : 2 ≤ n) (hnn : n ≤ n') : mpRadius sig2 b L n' ≤ mpRadius sig2 b L n := by
  unfold mpRadius
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  have hposn : (0 : ℝ) < n := by linarith
  have hposn' : (0 : ℝ) < n' := by linarith
  have hroot : Real.sqrt (2 * sig2 * L / n') ≤ Real.sqrt (2 * sig2 * L / n) := by
    refine Real.sqrt_le_sqrt ?_
    exact div_le_div_of_nonneg_left (by positivity) hposn hnn'
  have hfree : 14 * b * L / (3 * ((n' : ℝ) - 1)) ≤ 14 * b * L / (3 * ((n : ℝ) - 1)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
    have h3 : (3 : ℝ) * ((n : ℝ) - 1) ≤ 3 * ((n' : ℝ) - 1) := by linarith
    linarith
  linarith

/-- **Необходимое число окон**: если радиус Maurer–Pontil не больше допуска `τ`, то
    `n ≥ 2σ²L/τ²`. Это нижняя оценка «сертифицированного» объёма выборки под допуск. -/
theorem mpRadius_le_implies_n_ge (sig2 b L τ : ℝ) (hsig : 0 ≤ sig2) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hτ : 0 < τ) (n : ℕ) (hn : 2 ≤ n) (hle : mpRadius sig2 b L n ≤ τ) :
    2 * sig2 * L / τ ^ 2 ≤ n := by
  unfold mpRadius at hle
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hbL : 0 ≤ b * L := mul_nonneg hb hL
  have hfree : 0 ≤ 14 * b * L / (3 * ((n : ℝ) - 1)) := by
    refine div_nonneg ?_ (by linarith)
    nlinarith
  have hsqrt : Real.sqrt (2 * sig2 * L / n) ≤ τ := by linarith
  have hnn : 0 ≤ 2 * sig2 * L / n := by
    have h2' : 0 ≤ 2 * sig2 * L := by nlinarith
    exact div_nonneg h2' hnpos.le
  have hsq : Real.sqrt (2 * sig2 * L / n) ^ 2 ≤ τ ^ 2 := by
    have := Real.sqrt_nonneg (2 * sig2 * L / n)
    nlinarith
  rw [Real.sq_sqrt hnn] at hsq
  have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
  rw [div_le_iff₀ hτ2]
  have h2 : 2 * sig2 * L ≤ τ ^ 2 * n := by
    rw [div_le_iff₀ hnpos] at hsq
    linarith
  linarith

/-- **Достаточное число окон**: при `n ≥ 8σ²L/τ²` и `n − 1 ≥ 28bL/(3τ)` радиус
    Maurer–Pontil не больше допуска `τ`. -/
theorem mpRadius_le_of_n_ge (sig2 b L τ : ℝ)
    (hτ : 0 < τ) (n : ℕ) (hn : 2 ≤ n)
    (h1 : 8 * sig2 * L / τ ^ 2 ≤ (n : ℝ)) (h2 : 28 * b * L / (3 * τ) ≤ (n : ℝ) - 1) :
    mpRadius sig2 b L n ≤ τ := by
  unfold mpRadius
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
  have hterm1 : 2 * sig2 * L / n ≤ τ ^ 2 / 4 := by
    rw [div_le_iff₀ hnpos]
    have h := (div_le_iff₀ hτ2).mp h1
    nlinarith
  have hroot : Real.sqrt (2 * sig2 * L / n) ≤ τ / 2 := by
    have h4 : Real.sqrt (τ ^ 2 / 4) = τ / 2 := by
      rw [show τ ^ 2 / 4 = (τ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    calc Real.sqrt (2 * sig2 * L / n) ≤ Real.sqrt (τ ^ 2 / 4) := Real.sqrt_le_sqrt hterm1
      _ = τ / 2 := h4
  have hfree : 14 * b * L / (3 * ((n : ℝ) - 1)) ≤ τ / 2 := by
    have hden : (0 : ℝ) < 3 * ((n : ℝ) - 1) := by linarith
    rw [div_le_iff₀ hden]
    have h3 : 28 * b * L / (3 * τ) * (3 * τ) ≤ ((n : ℝ) - 1) * (3 * τ) := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 3 * τ)
      simpa using this
    have hmul : 28 * b * L / (3 * τ) * (3 * τ) = 28 * b * L := by
      field_simp
    rw [hmul] at h3
    nlinarith
  linarith

end Hagi.Probability
