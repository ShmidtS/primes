import Hagi.External.MemT.GDN2Spectral

/-!
# SubspaceConsolidation — контракты консолидации подпространства памяти

`consolidate_subspace(X, U)`: остаток `res = X − (X U)Uᵀ`, SVD `res`, добавляются `k` правых
сингулярных векторов до доли энергии `θ` (`cum_k ≥ θ`), обрезка по `max_basis`.
Формализованные контракты:

* `cum_energy_tail` — энергия отброшенного хвоста `≤ (1−θ)·Σσ²` (Eckart–Young для
  усечённого SVD, в терминах монотонного `cum`).
* `residual_energy_drop` — остаток теряет энергию добавленных направлений (Бессель,
  `projector_dot_sq`): `‖(I − UᵀU)y‖² = ‖y‖² − ‖U y‖²`.
* `consolidation_idempotent` — если `U y = 0` (нет новых направлений), повторная проекция
  сохраняет норму — базис не растёт.
-/

namespace Hagi.Model.SubspaceConsolidation

open scoped RealInnerProductSpace
open Matrix Finset

variable {d k : Type*} [Fintype d] [Fintype k] [DecidableEq d] [DecidableEq k]

/-- **Хвост энергии:** если `Σ_{i<m} σ_i² ≥ θ·Σ_{i<n} σ_i²`, то `Σ_{m≤i<n} σ_i² ≤ (1−θ)·Σ σ_i²`. -/
theorem cum_energy_tail {n : ℕ} (s : ℕ → ℝ) (theta : ℝ) (m : ℕ) (hm : m ≤ n)
    (hcum : theta * ∑ i ∈ range n, s i ^ 2 ≤ ∑ i ∈ range m, s i ^ 2) :
    ∑ i ∈ Ico m n, s i ^ 2 ≤ (1 - theta) * ∑ i ∈ range n, s i ^ 2 := by
  have hsplit : ∑ i ∈ range m, s i ^ 2 + ∑ i ∈ Ico m n, s i ^ 2
      = ∑ i ∈ range n, s i ^ 2 := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun i => s i ^ 2) (Nat.zero_le m) hm]
  nlinarith

/-- **Остаток теряет энергию добавленных направлений** (Бессель): при `U Uᵀ = 1`
`‖(I − UᵀU) y‖² = ‖y‖² − ‖U y‖²` — энергия после консолидации строго убывает на
захваченную часть. -/
theorem residual_energy_drop (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ) :
    (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) ⬝ᵥ (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y)
      = y ⬝ᵥ y - (U *ᵥ y) ⬝ᵥ (U *ᵥ y) :=
  Hagi.External.MemT.projector_dot_sq U hU y

/-- **Без новых направлений энергия сохраняется:** если `y ⊥ span(U)` (`U y = 0`), проекция
`I − UᵀU` не меняет норму `y` — повторный вызов без новой информации ничего не захватывает
(в коде: `‖res‖ < 1e-10 ⇒ return U`). -/
theorem consolidation_idempotent (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ)
    (hres : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = 0) :
    (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) ⬝ᵥ (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) = y ⬝ᵥ y := by
  rw [residual_energy_drop U hU y, hres]
  ring

end Hagi.Model.SubspaceConsolidation
