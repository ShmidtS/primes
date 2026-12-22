/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Optimization.MuonEpsGain
open scoped BigOperators
namespace Hagi.Optimization.CauchySchwarzEquilibrium
/-- **Коши–Шварц для двухстадийного квантования.** Для масштабов `d > 0`, дисперсий
активаций `σX` и весов `σW` (обе `≥ 0`):
`(Σ σX²/d²)·(Σ d²σW²) ≥ (Σ σX·σW)²` (независимо от знаков). -/
theorem cs_quant_lower_bound {ι : Type} [Fintype ι] (σX σW d : ι → ℝ)
    (hd : ∀ j, 0 < d j) :
    (∑ j, σX j ^ 2 / d j ^ 2) * (∑ j, d j ^ 2 * σW j ^ 2) ≥ (∑ j, σX j * σW j) ^ 2 := by
  have h := MuonEpsGain.weighted_cs_ratio ι (fun j => σX j) (fun j => d j ^ 2)
    (fun j => σW j) (fun j => sq_pos_of_pos (hd j))
  have e : ∀ j, σX j ^ 2 / d j ^ 2 = σX j ^ 2 / (d j ^ 2) := fun j => rfl
  simpa only [e, mul_comm] using h

/-- **Оптимум: `d_j* = √(σX_j/σW_j)`** даёт равенство (при `σX, σW > 0`). -/
theorem cs_quant_optimum {ι : Type} [Fintype ι] (σX σW : ι → ℝ)
    (hX : ∀ j, 0 < σX j) (hW : ∀ j, 0 < σW j) :
    (∑ j, σX j ^ 2 / (Real.sqrt (σX j / σW j)) ^ 2)
        * (∑ j, (Real.sqrt (σX j / σW j)) ^ 2 * σW j ^ 2) = (∑ j, σX j * σW j) ^ 2 := by
  have hs : ∀ j, (Real.sqrt (σX j / σW j)) ^ 2 = σX j / σW j := fun j =>
    Real.sq_sqrt (div_nonneg (hX j).le (hW j).le)
  have h1 : ∀ j, σX j ^ 2 / (Real.sqrt (σX j / σW j)) ^ 2 = σX j * σW j := by
    intro j
    rw [hs j]
    apply (div_eq_iff (div_pos (hX j) (hW j)).ne').2
    have hW0 : σW j ≠ 0 := ne_of_gt (hW j)
    field_simp
  have h2 : ∀ j, (Real.sqrt (σX j / σW j)) ^ 2 * σW j ^ 2 = σX j * σW j := by
    intro j
    rw [hs j]
    field_simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_congr rfl fun j _ => h2 j, sq]

end Hagi.Optimization.CauchySchwarzEquilibrium
