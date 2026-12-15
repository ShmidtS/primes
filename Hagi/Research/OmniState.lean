/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Research.CrossModalGap
import Hagi.Architecture.AlignedMerge
import Hagi.Architecture.CortexFiber
import Hagi.Optimization.Momentum

/-!
Quarantine (provenance): archived research code, outside the default build; not live code.

# Состояние омни-модальности (объединённое)

TemporalState (временная динамика), CapabilityMatrix
(матрица возможностей), SharedStateComposition (композиция
разделяемого состояния). Слит из трёх модулей; namespace
Hagi.Omni и имена деклараций сохранены.
-/

/-!
# TemporalState — дрейфовая труба состояния мира

Дрейфовая труба `driftTube ρ e d0 t = ρ^t·d0 + e·Σ_{i<t} ρ^i`
для сжимающей модели мира с коэффициентом сжатия `ρ` и
ошибкой наблюдения `e` на шаг. Результаты: замкнутая форма
(`driftTube_closed`), равномерная оценка
`driftTube ≤ d0 + e/(1−ρ)` при `0 ≤ ρ < 1` (`drift_limit`) и
геометрическое затухание до нуля при `e = 0` (`drift_zero`).
-/

namespace Hagi.Omni

open Finset

/-! ### Дрейфовая труба сжимающей модели мира -/

/-- Значение трубы `ρ^t * d0 + e * Σ_{i<t} ρ^i`. -/
def driftTube (ρ e d0 : ℝ) (t : ℕ) : ℝ :=
  ρ ^ t * d0 + e * ∑ i ∈ Finset.range t, ρ ^ i

/-- Конечная геометрическая сумма: Σ_{i<t} ρ^i = (1−ρ^t)/(1−ρ) при
ρ ≠ 1. -/
alias geom_sum_fin := _root_.Hagi.Optimization.geo_sum_eq

/-- **Замкнутая форма дрейфовой трубы**: труба driftTube равна
ρ^t·d0 + e·(1−ρ^t)/(1−ρ). -/
theorem driftTube_closed (ρ e d0 : ℝ) (hρ1 : ρ ≠ 1) (t : ℕ) :
    driftTube ρ e d0 t = ρ ^ t * d0 + e * (1 - ρ ^ t) / (1 - ρ) := by
  unfold driftTube
  rw [geom_sum_fin ρ hρ1 t]
  ring

/-- При `0 ≤ ρ < 1`, `e ≥ 0`, `d0 ≥ 0` и любом `t`:
`driftTube ρ e d0 t ≤ d0 + e / (1 - ρ)`. -/
theorem drift_limit (ρ e d0 : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (he : 0 ≤ e) (hd0 : 0 ≤ d0) (t : ℕ) :
    driftTube ρ e d0 t ≤ d0 + e / (1 - ρ) := by
  rw [driftTube_closed ρ e d0 (ne_of_lt hρ1) t]
  have h1 : 0 < 1 - ρ := by linarith
  have hρt : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
  have hge : ρ ^ t ≤ 1 := pow_le_one₀ hρ0 (le_of_lt hρ1)
  have hB : e * (1 - ρ ^ t) / (1 - ρ) ≤ e * 1 / (1 - ρ) :=
    (div_le_div_iff_of_pos_right h1).mpr (by nlinarith [hge, he])
  have hA : ρ ^ t * d0 ≤ 1 * d0 := mul_le_mul_of_nonneg_right hge hd0
  have hR : e * 1 / (1 - ρ) = e / (1 - ρ) := by ring
  nlinarith [hA, hB]

/-- `driftTube ρ 0 d0 t = ρ ^ t * d0`. -/
theorem drift_zero (ρ d0 : ℝ) (t : ℕ) :
    driftTube ρ 0 d0 t = ρ ^ t * d0 := by
  unfold driftTube
  simp

end Hagi.Omni

/-!
# CapabilityMatrix — групповая агрегация омни-состояния

Межмодальный зазор пары, поднятый до групп модальностей.
Результаты: `groupGap_nonneg` (зазор неотрицателен),
`groupGap_zero_iff_indep` (зазор равен нулю ровно при блочной
независимости) и `admissionChain` (цепочка допусков, каждый из
которых даёт не менее `deltaNet > 0`, удовлетворяет
`C 0 + t * deltaNet ≤ C t`).
-/

namespace Hagi.Omni

open Finset

/-! ### Агрегация на уровне групп -/

/-- `0 ≤ crossModalGap p` для положительного совместного закона `p`
(делегирование к `crossModalGap_nonneg`). -/
theorem groupGap_nonneg {X Y : Type} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    0 ≤ crossModalGap p :=
  crossModalGap_nonneg p hp hsum

/-- `crossModalGap p = 0` тогда и только тогда, когда `p` есть
произведение своих маргиналов. -/
theorem groupGap_zero_iff_indep {X Y : Type} [Fintype X]
    [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (p : X × Y → ℝ) (hp : ∀ z, 0 < p z)
    (hsum : ∑ z, p z = 1) :
    crossModalGap p = 0
      ↔ ∀ x y, p (x, y) = margX p x * margY p y :=
  crossModalGap_zero_iff_indep p hp hsum

/-! ### Цепочка допусков -/

/-- Если `0 < deltaNet` и `C s + deltaNet ≤ C (s+1)` для всех
`s < t`, то `C 0 + t * deltaNet ≤ C t`. -/
theorem admissionChain (t : ℕ) (C : ℕ → ℝ) (deltaNet : ℝ)
    (_h0 : 0 < deltaNet)
    (hstep : ∀ s : ℕ, s < t → C s + deltaNet ≤ C (s + 1)) :
    C 0 + t * deltaNet ≤ C t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : t < t + 1 := Nat.lt_succ_self t
    have h1 := hstep t hlt
    have h2 : C 0 + t * deltaNet ≤ C t := by
      refine ih ?_
      intro s hs
      exact hstep s (Nat.lt_of_lt_of_le hs (Nat.le_succ t))
    have h3 : C 0 + (t + 1) * deltaNet = (C 0 + t * deltaNet) + deltaNet := by
      ring
    push_cast
    linarith

end Hagi.Omni

/-!
# SharedStateComposition — энергия и стоимость параметров омни-слияния

* `sharedStateEnergy`: для ортонормальных листьев с `Uᵀ * V = 0`
  энергия составного состояния равна точной сумме энергий
  листьев.
* `omniParamCost` / `sharedStateCostBound`: k листьев ранга r
  над d-мерной корой стоят `k·r·d` элементов — меньше `d·d`, если
  `k·r < d`.
* `sharedStatePerturbed`: составная энергия превышает
  пифагорову сумму не более чем на член, линейный по остаточному
  рассогласованию `frobSq (Vᵀ * W)`.
-/

namespace Hagi.Omni

open Matrix

/-! ### Точная композиция при полном выравнивании -/

/-- For orthonormal `U`, `V` with `Uᵀ * V = 0`:
`(U *ᵥ z + V *ᵥ w) ⬝ᵥ (U *ᵥ z + V *ᵥ w) = z ⬝ᵥ z + w ⬝ᵥ w`. -/
alias sharedStateEnergy := _root_.Hagi.Architecture.fiberPythagoras

/-! ### The parameter arithmetic of the omni state -/

/-- Число элементов матрицы. -/
def entryCount {m n : ℕ} (_M : Matrix (Fin m) (Fin n) ℝ) : ℕ := m * n

/-- **Стоимость листа**: один лист модальности ранга r над d-мерной
корой стоит r·d элементов. -/
theorem omniLeafCost {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) :
    entryCount V = r * d := by
  unfold entryCount
  exact Nat.mul_comm d r

/-- `∑ i : Fin k, r * d = k * (r * d)`. -/
theorem omniParamCost (k r d : ℕ) :
    ∑ _i : Fin k, r * d = k * (r * d) := by
  rw [Finset.sum_const]
  simp

/-- Если `0 < d` и `k * r < d`, то число параметров k листьев
`k * (r * d)` строго меньше `d * d`. -/
theorem sharedStateCostBound (k r d : ℕ) (hd : 0 < d)
    (hkr : k * r < d) :
    ∑ _i : Fin k, r * d < d * d := by
  rw [omniParamCost k r d]
  nlinarith [hkr, hd, Nat.succ_le_of_lt hd]

/-- Для ортонормальных `V`, `W`: составная энергия не превосходит
`r ⬝ᵥ r + s ⬝ᵥ s + 2 * √(frobSq (Vᵀ * W)) * ‖r‖ * ‖s‖`; при
`Vᵀ * W = 0` это равенство из `sharedStateEnergy`. -/
alias sharedStatePerturbed := _root_.Hagi.Architecture.mergeEnergyPerturbed

end Hagi.Omni
