/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Step.GPMProjection

/-!
# GPMFreeRatio — доля градиента в свободном подпространстве GPM (триггер роста)

Отчёт hagi_opt: на 5-м домене защищённое подпространство GPM заполнилось до `0.7·d`,
градиент нового домена почти лёг в занятую часть, защита откатила обучение (ROLLBACK).
Вместо порога по рангу — измеряемая доля `rhoFree = ‖(I−UUᵀ)g‖²/‖g‖²`: если она ≤ τ,
GPM-проекция выбрасывает ≥ `1−τ` квадрата нормы градиента (`rhoFree_le_iff_lost`,
следствие `pythagoras_k`), обучаться в защищённом базисе нечему — расти
(`Net2Widen.rms_widen`) или открывать волокно (`fiberPythagoras`).
-/

namespace Hagi.Step.GPM
private theorem dot_pos_of_ne_zero (g : Fin n → ℝ) (hg : g ≠ 0) : 0 < dot g g := by
  have hnn : 0 ≤ dot g g := Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
  have hz : dot g g ≠ 0 := by
    intro h
    apply hg; funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (g j))).mp (by simpa [dot] using h)
    simpa using this i (Finset.mem_univ i)
  exact lt_of_le_of_ne hnn (Ne.symm hz)

/-- Доля градиента в свободном (незащищённом) подпространстве: `ρ_free = ‖(I−UUᵀ)g‖²/‖g‖²`
(отчёт hagi_opt: триггер насыщения GPM). -/
noncomputable def rhoFree (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) : ℝ :=
  dot (projOut U g) (projOut U g) / dot g g

/-- Насыщение: если `ρ_free ≤ τ`, то GPM-проекция выбрасывает `≥ 1−τ` квадрата нормы градиента —
обучение в защищённом подпространстве почти бессмысленно, нужен рост или
новое волокно (fiberPythagoras). -/
theorem rhoFree_le_iff_lost (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ)
    (hg : g ≠ 0) (τ : ℝ) :
    rhoFree U g ≤ τ ↔ dot g g - dot (projOut U g) (projOut U g) ≥ (1 - τ) * dot g g := by
  have hgg : 0 < dot g g := dot_pos_of_ne_zero g hg
  rw [rhoFree, div_le_iff₀ hgg]
  constructor <;> intro h
  · linarith [pythagoras_k U hU g]
  · linarith [pythagoras_k U hU g]

/-- Свободная доля — между 0 и 1. -/
theorem rhoFree_nonneg (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) (hg : g ≠ 0) : 0 ≤ rhoFree U g := by
  have hgg : 0 < dot g g := dot_pos_of_ne_zero g hg
  unfold rhoFree; exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hgg.le

/-- При ортонормальном `U` свободная доля ≤ 1 (проекция не увеличивает норму). -/
theorem rhoFree_le_one (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ)
    (hg : g ≠ 0) : rhoFree U g ≤ 1 := by
  have hgg : 0 < dot g g := dot_pos_of_ne_zero g hg
  rw [rhoFree, div_le_one hgg]
  have := pythagoras_k U hU g
  have h : 0 ≤ ∑ j, dot (U j) g ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- После точного расширения ширины (`d₀ → d₁`) старые входы живут в первых `d₀`
координатах; градиент нового домена, лежащий в свежих `d₁ − d₀` измерениях, ортогонален
защищённому базису — свободная доля равна 1, GPM его не трогает (расти достаточно). -/
theorem rhoFree_eq_one_of_orth (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ)
    (hg : dot g g ≠ 0) (horth : ∀ j, dot (U j) g = 0) : rhoFree U g = 1 := by
  have hp : projOut U g = g := projOut_of_orth U g horth
  rw [rhoFree, hp, div_self hg]
end Hagi.Step.GPM
