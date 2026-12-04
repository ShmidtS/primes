/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Step.SafeQP
import Hagi.Unified.RepairShareOpt

/-!
# MOPDSafeConsolidation — веса RepairShare → допуск SafeQP

Консолидация `K` RL-экспертов в одного студента (MOPD). Шаг A: веса доменов `x_d` из
`RepairShareOpt.share_is_minimax` (минимакс остатка, `x_d ≥ 0`, `∑ x_d = 1`).
Шаг B: SafeQP на взвешенных градиентах `g_j = x_j • gbar_j`. Если для каждого домена
допуск задан как `ε_j = x_j • ε`, то шаг `d* ∈ safeSet g ε` гарантирует исходным
(невзвешенным) градиентам `gbar_j` единый допуск `ε`: `⟪gbar_j, d*⟫ ≥ −ε` для всех `j` с
`x_j > 0`. Домены с нулевым весом не ограничивают шаг (их остаток маршрутизируется в
MoE / LiveDelta — `AutoTransferGate`, вне этого модуля).
-/

namespace Hagi.Theory.MOPDSafeConsolidation

open InnerProductSpace Hagi.Unified.RepairShare

variable {X K : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype K]

/-- Взвешивание: SafeQP с `g_j = x_j • gbar_j` и `ε_j = x_j • ε` переносит единый допуск
`ε` на исходные градиенты всех доменов с положительным весом. -/
theorem safeQP_weighted_unified_eps (gbar : K → X) (x : K → ℝ) (ε : ℝ)
    (d : X) (hd : d ∈ Hagi.Step.safeSet (fun j => x j • gbar j) (fun j => x j * ε))
    (j : K) (hx : 0 < x j) : -ε ≤ ⟪gbar j, d⟫_ℝ := by
  have h := hd j
  simp only [Hagi.Step.safeSet, ge_iff_le, inner_smul_left] at h
  have hs : (starRingEnd ℝ) (x j) = x j := rfl
  rw [hs, ← mul_neg] at h
  exact le_of_mul_le_mul_left h hx
/-- Домены с нулевым весом не дают ограничения: `0 ∈ safeSet`-условие тривиально. -/
theorem safeQP_zero_weight_vacuous (gbar : K → X) (x : K → ℝ) (ε : ℝ)
    (d : X) (j : K) (hx : x j = 0) :
    -x j * ε ≤ ⟪x j • gbar j, d⟫_ℝ := by
  rw [hx]; simp

/-- **Мост RepairShare → SafeQP**: минимакс-профиль `share` даёт неотрицательные веса
с суммой `1`, поэтому `safeQP_weighted_unified_eps` применим к каждому домену с
положительным весом. -/
theorem share_weights_applicable (c r : ℝ) (hc : 0 < c) (Δ : ℕ → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (n : ℕ) (hn : 0 < n) (hrmin : ∀ i, r ≤ Δ i)
    (hsum : ∑ i : Fin n, share c (Δ i) r = 1) :
    (∀ i : Fin n, 0 ≤ share c (Δ i) r) ∧
      ∑ i : Fin n, share c (Δ i) r = 1 :=
  ⟨(Hagi.Unified.RepairShareOpt.share_is_minimax c hc Δ hΔ n hn r hrmin hsum).1,
    hsum⟩

end Hagi.Theory.MOPDSafeConsolidation
