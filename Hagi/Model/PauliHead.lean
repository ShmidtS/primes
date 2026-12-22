/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.FreedmanMarkov
open scoped BigOperators

namespace Hagi.Model.PauliHead
/-!
# Pauli-Z голова против PSD-головы: контраст OOD-смещения

Живой эксперимент: Born-логит `|w†o|²` даёт строго положительное смещение на изотропном
невиденном входе, а `Re((w†o)²)` (Pauli-Z, `ar² − ai²`) имеет нулевое среднее.
-/

/-- **Тройная перестановка сумм** (веса под двойной суммой). -/
theorem sum_push3 {Ω ι : Type} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (c : ι → ι → ℂ)
    (f : ι → ι → Ω → ℂ) :
    (∑ ω, (p ω : ℂ) * ∑ j, ∑ k, c j k * f j k ω)
      = ∑ j, ∑ k, c j k * ∑ ω, (p ω : ℂ) * f j k ω := by
  have e : ∀ ω, (p ω : ℂ) * ∑ j, ∑ k, c j k * f j k ω
      = ∑ j, ∑ k, (p ω : ℂ) * (c j k * f j k ω) := by
    intro ω; simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Pauli-Z голова: нулевое смещение.** Если `E[o_j·o_k] = 0` для всех `j, k`, то
`E[(w†o)²] = 0` при любых `w` — без единого нового параметра. -/
theorem pauliZ_head_zero_bias {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (o : ι → Ω → ℂ) (w : ι → ℂ)
    (hiso : ∀ j k, ∑ ω, (p ω : ℂ) * (o j ω * o k ω) = 0) :
    ∑ ω, (p ω : ℂ) * (∑ j, (starRingEnd ℂ) (w j) * o j ω) ^ 2 = 0 := by
  have hexpand : ∀ ω, (∑ j, (starRingEnd ℂ) (w j) * o j ω) ^ 2
      = ∑ j, ∑ k, ((starRingEnd ℂ) (w j) * (starRingEnd ℂ) (w k)) * (o j ω * o k ω) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun ω _ => by rw [hexpand]]
  rw [sum_push3]
  simp only [hiso, mul_zero, Finset.sum_const_zero]


/-- **PSD-голова: смещение `σ²‖w‖²`.** Если `E[o_j·conj(o_k)] = σ²·δ_jk`, то
`E[|w†o|²] = σ²·Σ|w_j|²`. -/
theorem psd_head_ood_bias {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (o : ι → Ω → ℂ) (w : ι → ℂ) (σ : ℝ)
    (hiso : ∀ j k, ∑ ω, (p ω : ℂ) * (o j ω * (starRingEnd ℂ) (o k ω))
      = if j = k then (σ : ℂ) else 0) :
    ∑ ω, (p ω : ℂ) * ((∑ j, (starRingEnd ℂ) (w j) * o j ω)
      * (starRingEnd ℂ) (∑ k, (starRingEnd ℂ) (w k) * o k ω))
      = (σ : ℂ) * ∑ j, w j * (starRingEnd ℂ) (w j) := by
  have hconj : ∀ ω, (starRingEnd ℂ) (∑ k, (starRingEnd ℂ) (w k) * o k ω)
      = ∑ k, w k * (starRingEnd ℂ) (o k ω) := by
    intro ω
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul]; rw [RCLike.conj_conj]
  have hexpand : ∀ ω, (∑ j, (starRingEnd ℂ) (w j) * o j ω)
        * (starRingEnd ℂ) (∑ k, (starRingEnd ℂ) (w k) * o k ω)
      = ∑ j, ∑ k, ((starRingEnd ℂ) (w j) * w k) * (o j ω * (starRingEnd ℂ) (o k ω)) := by
    intro ω
    rw [hconj, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun ω _ => by rw [hexpand]]
  rw [sum_push3]
  simp only [hiso]
  have hdiag : ∀ j : ι, ∑ k, ((starRingEnd ℂ) (w j) * w k) * (if j = k then ((σ : ℂ)) else 0)
      = (σ : ℂ) * ((starRingEnd ℂ) (w j) * w j) := by
    intro j
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq Finset.univ j, Finset.mem_univ, ite_true]
    ring
  rw [Finset.sum_congr rfl fun j _ => hdiag j, ← Finset.mul_sum,
    Finset.sum_congr rfl fun x _ => mul_comm ((starRingEnd ℂ) (w x)) (w x)]

end Hagi.Model.PauliHead
