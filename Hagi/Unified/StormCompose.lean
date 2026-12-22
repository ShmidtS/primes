/-
Copyright (c) 2026 HAGI_v2 authors.
-/
import Hagi.State.TrueStorm
import Hagi.Step.GPMProjection
import Hagi.Step.GPMFreeRatio
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped BigOperators
open Hagi.State.StormStep Hagi.Step.GPM
namespace Hagi.Unified.StormCompose
/-!
# Композит: STORM-направление + GPM-проекция в `ℓ₂`
-/

/-- ℓ₂-норма вектора. -/
noncomputable def l2 {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

theorem dot_sum_left (x : Fin n → ℝ) (f : Fin k → ℝ) (u : Fin k → (Fin n → ℝ)) :
    dot (∑ i, f i • u i) x = ∑ i, f i * dot (u i) x := by
  rw [dot_comm, dot_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [dot_comm]

/-- **Мост:** `l2` — это норма `EuclideanSpace`. -/
theorem l2_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    l2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [l2, EuclideanSpace.norm_eq]
  congr 1
  simp

/-- **`ℓ₂` — норма: неравенство треугольника** (из `EuclideanSpace`). -/
theorem l2_add_le (x y : Fin n → ℝ) : l2 (x + y) ≤ l2 x + l2 y := by
  rw [l2_eq_norm, l2_eq_norm, l2_eq_norm]
  simpa using norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))

theorem l2_sq (x : Fin n → ℝ) : l2 x ^ 2 = dot x x := by
  rw [l2, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i)), dot]
  exact Finset.sum_congr rfl fun i _ => sq (x i)

/-- **Пифагор для `projOut`:** `‖P x‖² = ‖x‖² − Σ_i ⟨u_i,x⟩²`. -/
theorem l2_projOut_sq (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (x : Fin n → ℝ) :
    l2 (projOut U x) ^ 2 = l2 x ^ 2 - ∑ i, dot (U i) x ^ 2 := by
  rw [l2_sq, l2_sq, Hagi.Step.GPM.projOut_eq_sub]
  have hPx : dot (∑ i, dot (U i) x • U i) (x - ∑ j, dot (U j) x • U j) = 0 := by
    rw [dot_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    have horth := projOut_orth U hU i x
    rw [Hagi.Step.GPM.projOut_eq_sub] at horth
    rw [mul_eq_zero]
    exact Or.inr (by rw [dot_comm]; exact horth)
  calc dot (x - ∑ i, dot (U i) x • U i) (x - ∑ j, dot (U j) x • U j)
      = dot x (x - ∑ j, dot (U j) x • U j)
          - dot (∑ i, dot (U i) x • U i) (x - ∑ j, dot (U j) x • U j) := dot_sub_left _ _ _
    _ = dot x (x - ∑ j, dot (U j) x • U j) := by rw [hPx, sub_zero]
    _ = dot x x - ∑ i, dot (U i) x ^ 2 := by
        rw [dot_comm, dot_sub_left, dot_comm x, dot_sum_left]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [dot_comm, sq]

/-- **Неэкспансивность `projOut` в `ℓ₂`.** Ортогональная проекция не увеличивает евклидову
норму. В sup-норме это ложь: там проекция может усилить вектор, поэтому STORM-граница
в sup-норме напрямую через GPM не переносится. -/
theorem projOut_l2_le (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (x : Fin n → ℝ) :
    l2 (projOut U x) ≤ l2 x := by
  have h := l2_projOut_sq U hU x
  have hsq : 0 ≤ ∑ i, dot (U i) x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpx : 0 ≤ l2 (projOut U x) := Real.sqrt_nonneg _
  have hx : 0 ≤ l2 x := Real.sqrt_nonneg _
  nlinarith [mul_self_nonneg (l2 (projOut U x)), mul_self_nonneg (l2 x)]

/-- **Композит: GPM не ухудшает STORM-границу (в `ℓ₂`).** Проектированный шаг `P d T`
отстоит от `P (F T)` не дальше, чем `d T` от `F T`. -/
theorem storm_gpm_compose (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (d F : ℕ → Fin n → ℝ) (T : ℕ) (B : ℝ) (hB : l2 (d T - F T) ≤ B) :
    l2 (projOut U (d T) - projOut U (F T)) ≤ B := by
  rw [← Hagi.Step.GPM.projOut_sub]
  exact le_trans (projOut_l2_le U hU (d T - F T)) hB

end Hagi.Unified.StormCompose
