/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Theory.MasterTheoremV3
import Hagi.Probability.Optimality
import Hagi.Probability.ZeroFailureCert
import Hagi.Probability.DiscreteVille
import Hagi.Probability.DiscreteVilleConditional
import Hagi.Runtime.TwoCutoffAccum
import Hagi.Theory.HoltzItems
import Hagi.Optimization.PolarExpressCert

set_option linter.style.header false

/-!
# MasterCertV36 — блок сертификации `hagi_master_v36`

Каждый клоз — делегат к доказанной теореме без ослабления посылок; конъюнкция собирает
цикл «исследование → сертификация → приём» в один контракт:

- (C1)–(C3) разреженный каденс Ville (iid / условный / anytime-стоп) — без union-штрафа;
- (C4)–(C5) гейт приёма по `ΔCE ≥ τ` над фоном домена: модель-фон не проходит;
- (C6) условие уменьшает энтропию (цепное правило Trunk vs cache);
- (C7) Le Cam для всех алгоритмов (общая точка), (C8) измельчение сетки;
- (C9) суб-сеточный аккумулятор сохраняет сумму точно;
- (C10) глубинное демпфирование ограничивает `stackGain`;
- (C11) Ньютон–Шульц расходится только при `s² > 5`.
-/

namespace Hagi.Theory.MasterCertV36

open Hagi.Prelude Hagi.Probability.FiniteLogScore Hagi.Probability.DiscreteVille
  Hagi.Probability.DiscreteVilleConditional Hagi.Runtime.TwoCutoffAccum Hagi.Theory.HoltzItems
  Hagi.Probability Hagi.Probability.Optimality Hagi.Optimization

open Classical in
/-- **`hagi_master_v36` — блок сертификации**: конъюнкция (C1)–(C11). -/
theorem hagi_master_v36 :
    (∀ {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ), (∀ v, 0 ≤ q v) → (∑ v, q v = 1) →
        ∀ (X : V → ℝ), (∑ v, q v * Real.exp (X v) ≤ 1) → ∀ (a : ℝ), 0 < a →
        ∀ (τ : ℕ → ℕ) (m n : ℕ), (∀ j, j < m → τ j ≤ n) →
        ∀ hτ : ∀ j, j < m → τ j ≤ n, prodPq (fun _ : Fin n => q) (fun ω => hitGrid X a τ m n hτ ω) ≤ 1 / a) ∧
    (∀ {V : Type} [Fintype V] [Nonempty V] (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (q : V → ℝ),
        (∀ v, 0 ≤ q v) → (∑ v, q v = 1) →
        (∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp (X t ω v) ≤ 1) →
        ∀ a : ℝ, 1 < a → ∀ (τ : ℕ → ℕ) (m n : ℕ), (∀ j, j < m → τ j ≤ n) →
        ∀ hτ : ∀ j, j < m → τ j ≤ n, prodPq (fun _ : Fin n => q) (fun ω => hitGridC X a τ m n hτ ω) ≤ 1 / a) ∧
    (∀ {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ), (∀ v, 0 ≤ q v) → (∑ v, q v = 1) →
        ∀ (X : V → ℝ), (∑ v, q v * Real.exp (X v) ≤ 1) → ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (τ : ℕ → ℕ) (m n : ℕ), (∀ j, j < m → τ j ≤ n) →
        ∀ hτ : ∀ j, j < m → τ j ≤ n, prodPq (fun _ : Fin n => q)
          (fun ω => ∃ j : ℕ, ∃ hj : j < m, Real.log (δ⁻¹) ≤ ∑ i, X (pref ω (τ j) (hτ j hj) i)) ≤ δ) ∧
    (∀ {V : Type*} [Fintype V] (p p₀ q : V → ℝ), (∀ v, 0 < p v) → (∑ v, p v = 1) →
        (∀ v, 0 < q v) → (∑ v, q v = 1) → (∀ v, 0 < p₀ v) → (∑ v, p₀ v = 1) →
        ∀ τ : ℝ, 0 < τ → IStream p p₀ ≤ klDef p q → ¬ (τ ≤ ceDef p p₀ - ceDef p q)) ∧
    (∀ {V : Type*} [Fintype V] (p p₀ q : V → ℝ), (∀ v, 0 < p v) → (∑ v, p v = 1) →
        (∀ v, 0 < q v) → (∑ v, q v = 1) → (∀ v, 0 < p₀ v) →
        ceDef p p₀ - ceDef p q ≤ IStream p p₀) ∧
    (∀ {A B X : Type*} [Fintype A] [Fintype B] [Fintype X] [Nonempty A] [Nonempty B] [Nonempty X],
        ∀ p : A × B × X → ℝ, (∀ z, 0 < p z) → condHAB p ≤ condHA p) ∧
    (∀ {X : Type*} [Fintype X] [DecidableEq X] (p q : X → ℝ) (A : X → ℝ) (θ₀ θ₁ α : ℝ) (x₀ : X),
        (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → 0 ≤ α → α ≤ p x₀ → α ≤ q x₀ →
        α * (θ₁ - θ₀) ^ 2 / 2 ≤ (∑ x, p x * (A x - θ₀) ^ 2) + (∑ x, q x * (A x - θ₁) ^ 2)) ∧
    (∀ {X : Type*} [Fintype X] [DecidableEq X] (p q A : X → ℝ) (θ₀ θ₁ : ℝ) (α α' : X → ℝ) (S S' : Finset X),
        (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → (∀ x ∈ S', 0 ≤ α' x) → (∀ x ∈ S', α' x ≤ p x) →
        (∀ x ∈ S', α' x ≤ q x) → S ⊆ S' → (∀ x ∈ S, α x ≤ α' x) →
        (∑ x ∈ S, α x) * (θ₁ - θ₀) ^ 2 / 2 ≤ (∑ x, p x * (A x - θ₀) ^ 2) + (∑ x, q x * (A x - θ₁) ^ 2)) ∧
    (∀ (b : ℤ) (r : ℤ) (p : ℤ × ℤ) (n : ℕ), 0 < b →
        ((step b r)^[n] p).1 * b + ((step b r)^[n] p).2 = p.1 * b + p.2 + n * r) ∧
    (∀ (κ : ℝ) (m : ℕ), 1 ≤ m → -m ≤ κ → (1 + κ / m) ^ m ≤ Real.exp κ) ∧
    (∀ s : ℝ, 0 < s → 5 < s ^ 2 → nsStep s < -s) :=
  ⟨fun q hq0 hq1 X hX a ha τ m n _ hτ => ville_grid q hq0 hq1 X hX a ha τ m n hτ,
   fun X q hq0 hq1 hX a ha τ m n _ hτ => ville_grid_conditional X q hq0 hq1 hX a ha τ m n hτ,
   fun q hq0 hq1 X hX δ hδ hδ1 τ m n _ hτ => anytime_stop_grid q hq0 hq1 X hX δ hδ hδ1 τ m n hτ,
   fun p p₀ q hp hp1 hq hq1 hp0 hp01 τ hτ hkl => gate_rejects_of_kl_ge_IStream p p₀ q hp hp1 hq hq1 hp0 hp01 τ hτ hkl,
   fun p p₀ q hp hp1 hq hq1 hp0 => delta_ce_le_IStream p p₀ q hp hp1 hq hq1 hp0,
   fun p hp => condHAB_le_condHA p hp,
   fun p q A θ₀ θ₁ α x₀ hp hq hα hp₀ hq₀ => leCam_two_point p q A θ₀ θ₁ α x₀ hp hq hα hp₀ hq₀,
   fun p q A θ₀ θ₁ α α' S S' hp hq hα' hpS hqS hsub hle =>
     leCam_grid_refine p q A θ₀ θ₁ α α' S S' hp hq hα' hpS hqS hsub hle,
   fun b r p n hb => iterate_invariant b r p n hb.ne',
   fun κ m hm hk => depth_scaled_stackGain_le_exp κ hm hk,
   fun s hs h5 => nsStep_neg_of_gt_sqrt5 h5 hs⟩

end Hagi.Theory.MasterCertV36
