/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-!
# CosPenalty — квадратичный косинусный штраф вырожден в нуле, `1 − cos` — нет

Синтез V11 (п. Б.3): штраф на сфере/окружности `f₂(θ) = ½·(1 − cos θ)²` имеет
`f₂(0) = f₂'(0) = f₂''(0) = 0` и `f₂(θ) = θ⁴/8 + O(θ⁶)` — показатель
Курдыки–Лоясевича `3/4`, лишь сублинейная скорость вблизи оптимума.
Замена `f₁(θ) = 1 − cos θ` даёт `θ²/4 ≤ f₁(θ) ≤ θ²` при `|θ| ≤ 1`
(локальное PL-неравенство), т.е. линейную скорость градиентного спуска.

Формализовано (чистые следствия `Real.cos_bound`, без новых аксиом):
* `abs_pow_four` — `|θ|⁴ = θ⁴`;
* `oneSubCos_lower` — `θ²/4 ≤ 1 − cos θ` при `|θ| ≤ 1` (PL);
* `oneSubCos_upper` — `1 − cos θ ≤ θ²` при `|θ| ≤ 1` (гладкость);
* `lim_sq` — `(1 − cos θ)²/θ² → 0` при `θ → 0⁺`;
* `sqOneSubCos_no_PL` — ни при каких `c > 0`, `δ > 0` неравенство
  `c·θ² ≤ (1 − cos θ)²` не выполняется на всей окрестности `|θ| ≤ δ`:
  квадратичный штраф не удовлетворяет PL-неравенству ни в какой
  окрестности нуля (Map ≠ Territory для «сглаживающего» штрафа).
-/

set_option relaxedAutoImplicit false

open scoped Topology
open Filter

namespace Hagi.Optimization.CosPenalty

/-- `|θ|⁴ = θ⁴` (`sq_abs` через промежуточный квадрат). -/
theorem abs_pow_four {θ : ℝ} : |θ| ^ 4 = θ ^ 4 := by
  have e : |θ| ^ 4 = (|θ| ^ 2) ^ 2 := by ring_nf
  rw [e, sq_abs]; ring_nf
/-- **Нижняя оценка (локальное PL, константа `1/2` для `θ²/2`):** при
`|θ| ≤ 1` имеем `θ²/4 ≤ 1 − cos θ`. -/
theorem oneSubCos_lower {θ : ℝ} (hθ : |θ| ≤ 1) : θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
  have h := Real.cos_bound hθ
  rw [abs_pow_four, abs_le] at h
  rw [abs_le] at hθ
  have h2 : θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ]
  have h4 : θ ^ 4 * (5 / 96 : ℝ) ≤ θ ^ 2 * (5 / 96 : ℝ) := by
    have h4' : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
    gcongr
  nlinarith

/-- **Верхняя оценка (гладкость):** при `|θ| ≤ 1` имеем `1 − cos θ ≤ θ²`. -/
theorem oneSubCos_upper {θ : ℝ} (hθ : |θ| ≤ 1) : 1 - Real.cos θ ≤ θ ^ 2 := by
  have h := Real.cos_bound hθ
  rw [abs_pow_four, abs_le] at h
  rw [abs_le] at hθ
  have h2 : θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ]
  have h4 : θ ^ 4 * (5 / 96 : ℝ) ≤ θ ^ 2 * (5 / 96 : ℝ) := by
    have h4' : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
    gcongr
  nlinarith
/-- **Предел отношения:** `(1 − cos θ)²/θ² → 0` при `θ → 0⁺`. -/
theorem lim_sq {δ : ℝ} (_hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun θ : ℝ => (1 - Real.cos θ) ^ 2 / θ ^ 2) (𝓝[Set.Ioo (0:ℝ) δ] (0:ℝ)) (𝓝 (0:ℝ)) := by
  have hsq : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[Set.Ioo (0:ℝ) δ] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[Set.Ioo (0:ℝ) δ] (0:ℝ)) (𝓝 (0:ℝ)) :=
      (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0:ℝ)) (𝓝 (0:ℝ))).mono_left inf_le_left
    have h := h0.pow 2
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hsq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have : (0:ℝ) ≤ 1 - Real.cos θ := by nlinarith [Real.cos_le_one θ]
    positivity
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hu : |θ| ≤ 1 := by rw [abs_of_pos hθ.1]; exact le_trans hθ.2.le hδ1
    have h := Real.cos_bound hu
    rw [abs_pow_four, abs_le] at h
    rw [abs_le] at hu
    have h2 : θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ]
    have h4 : θ ^ 4 * (5 / 96 : ℝ) ≤ θ ^ 2 * (5 / 96 : ℝ) := by
      have h4' : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
      gcongr
    have hup : 1 - Real.cos θ ≤ θ ^ 2 := by nlinarith [h4, h.2, sq_nonneg θ]
    calc (1 - Real.cos θ) ^ 2 / θ ^ 2 = ((1 - Real.cos θ) ^ 2) / (θ ^ 2) := rfl
      _ ≤ (θ ^ 2) ^ 2 / θ ^ 2 := by
        gcongr
        nlinarith [Real.cos_le_one θ]
      _ = θ ^ 2 := by field_simp
/-- **Квадратичный косинусный штраф не PL:** `(1 − cos θ)²` не мажорируется
снизу никаким `c·θ²` (`c > 0`) ни в какой окрестности нуля. -/
theorem sqOneSubCos_no_PL {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ θ ∈ Set.Icc (-δ) δ, c * θ ^ 2 ≤ (1 - Real.cos θ) ^ 2 := by
  intro h
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  have hδ1' : min δ 1 ≤ 1 := min_le_right _ _
  have hl := lim_sq hδ' hδ1'
  have hev : ∀ᶠ θ in 𝓝[Set.Ioo (0:ℝ) (min δ 1)] (0:ℝ), c ≤ (1 - Real.cos θ) ^ 2 / θ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    obtain ⟨h0, h1⟩ := hθ
    have hmem : θ ∈ Set.Icc (-δ) δ := ⟨by nlinarith, le_trans h1.le (min_le_left δ 1)⟩
    have hh := h θ hmem
    have hpos : (0:ℝ) < θ ^ 2 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  have hne : (0:ℝ) ≠ min δ 1 := by positivity
  have hnb : (𝓝[Set.Ioo (0:ℝ) (min δ 1)] (0:ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hne]
    exact ⟨le_rfl, hδ'.le⟩
  have hle := ge_of_tendsto (f := fun θ : ℝ => (1 - Real.cos θ) ^ 2 / θ ^ 2) hl hev
  linarith

end Hagi.Optimization.CosPenalty
