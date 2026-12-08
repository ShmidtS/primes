/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
import Hagi.Data.DField
import Hagi.Data.Distill
import Hagi.Data.DistillRecursion

/-!
# InfoNCE — нижняя граница взаимной информации

Формализация ядра InfoNCE-неравенства (van den Oord et al.,
«Representation Learning with Contrastive Predictive Coding»;
корпус-подтверждение: SSL-HSICIC 2106.08320 — «InfoNCE, a
variational lower bound on the mutual information»):
контрастивный лосс (кросс-энтропия softmax-модели против
целевого индекса) НЕ МОЖЕТ опуститься ниже энтропии цели —
потому log K − L_NCE ≤ log K − H: InfoNCE-оценка никогда не
переоценивает взаимную информацию.

Доказано (на канонических CE/KL/H из Data/Canonical):
* `ce_ge_entropy`: CE q p ≥ H q — кросс-энтропия не ниже
  собственной энтропии цели;
* `infonce_never_overestimates`: log k − CE q p ≤
  log k − H q — InfoNCE-оценка MI не выше log K − H(q);
* `infonce_gap_is_kl`: зазор «MI − InfoNCE-оценка» — ТОЧНО
  KL(post ‖ model): контрастивная оценка терминально точна
  ⟺ модель равна постериору.

-/

open Finset

/-!
# Canonical information-theoretic objects and their bridges

The classical KL, entropy, TV and cross-entropy all reduce to the
`Hagi.Prelude` definitions; every variant in the repo is bridged to
that form by an `..._eq_canonical` theorem (the variant names are kept
as delegation aliases). Cross-entropy `CE` is `Hagi.Prelude.ceDef`.

Not unified: the matrix/spectral entropy
`Hagi.Information.entropy` is a different object (cfc of a
PSD matrix), related to the classical entropy only through the
diagonal-entropy bridge hypothesis of DiscreteFannes.
-/

open scoped BigOperators

namespace Hagi.Data

variable {V : Type*} [Fintype V]

/- Канонические KL/H/TV (Prelude) напрямую; CE — делегат Prelude.ceDef (= Distill.crossEntropy). -/
noncomputable def CE (q p : V → ℝ) : ℝ := Hagi.Prelude.ceDef q p

/-- Bridge: `CE` IS the canonical `Prelude.ceDef`. -/
theorem CE_eq_ceDef (q p : V → ℝ) :
    CE q p = Hagi.Prelude.ceDef q p := rfl

/-! ## Bridge theorems: every variant IS the canonical form -/



-- (the Energy.FreeEnergy.kldiv bridge lives in
-- Energy/FreeEnergy.lean itself: same-layer import rule)


theorem shannon_eq_canonical {ι : Type*} [Fintype ι]
    (p : ι → ℝ) :
    Hagi.Information.shannon p = -∑ i, p i * Real.log (p i) := by
  have h1 : Hagi.Information.shannon p
      = ∑ i, Real.negMulLog (p i) := rfl
  have h2 : ∀ i : ι, Real.negMulLog (p i)
      = -(p i * Real.log (p i)) := fun i => by
    unfold Real.negMulLog
    ring
  rw [h1, Finset.sum_congr rfl (fun i _ => h2 i),
    Finset.sum_neg_distrib]


theorem tvHalf_eq_canonical {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) :
    Hagi.Information.tvHalf p q = (∑ i, |p i - q i|) / 2 := rfl


/-! ## The canonical identity block (one place) -/

set_option linter.unusedVariables false in
/-- KL is the excess cross-entropy over the entropy
baseline — the canonical form of the law. -/
theorem kl_excess_cross_entropy (q p : V → ℝ)
    (hq : ∀ v, q v ≠ 0) (hp : ∀ v, p v ≠ 0) :
    Hagi.Prelude.klDef q p = Hagi.Data.crossEntropy q p - Hagi.Data.crossEntropy q q :=
  Hagi.Prelude.klDef_eq_ceDef_sub q p hp

end Hagi.Data

open Finset

namespace Hagi.Data

variable {V : Type} [Fintype V] [DecidableEq V]

/-- CE q q в точности равен энтропии H q (знак-соглашения
канонических определений совпадают). -/
theorem ce_self_eq_entropy (q : V → ℝ) :
    Hagi.Data.crossEntropy q q = Hagi.Prelude.entDef q := rfl

/-- Кросс-энтропия не ниже энтропии цели: CE q p ≥ H q
(KL ≥ 0 в ce-разложении kl_excess_cross_entropy). -/
theorem ce_ge_entropy (q p : V → ℝ)
    (hsumq : ∑ v, q v = 1) (hsump : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hp : ∀ v, 0 < p v) :
    Hagi.Prelude.entDef q ≤ Hagi.Data.crossEntropy q p := by
  have hex := Hagi.Data.kl_excess_cross_entropy q p
    (fun v => ne_of_gt (hq v))
    (fun v => ne_of_gt (hp v))
  have hkl : 0 ≤ Hagi.Prelude.klDef q p :=
    Hagi.kl_nonneg q p hq hp hsumq hsump
  rw [ce_self_eq_entropy] at hex
  linarith [hex, hkl]

/-- InfoNCE никогда не переоценивает MI: log k − лосс
не выше log k − энтропийного пола. -/
theorem infonce_never_overestimates (k : ℝ) (q p : V → ℝ)
    (hsumq : ∑ v, q v = 1) (hsump : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hp : ∀ v, 0 < p v) :
    k - Hagi.Data.crossEntropy q p ≤ k - Hagi.Prelude.entDef q := by
  have h := ce_ge_entropy q p hsumq hsump hq hp
  linarith

/-- Зазор «MI − InfoNCE-оценка» — ТОЧНО KL(post ‖ model):
контрастивная оценка терминально точна ⟺ модель совпадает
с постериором (зазор нулевой ⟺ KL нулевой). -/
theorem infonce_gap_is_kl (k : ℝ) (q p : V → ℝ)
    (hq : ∀ v, q v ≠ 0) (hp : ∀ v, p v ≠ 0) :
    (k - Hagi.Prelude.entDef q) - (k - Hagi.Data.crossEntropy q p)
      = Hagi.Prelude.klDef q p := by
  have hex := Hagi.Data.kl_excess_cross_entropy q p hq hp
  rw [ce_self_eq_entropy] at hex
  linarith

end Hagi.Data
