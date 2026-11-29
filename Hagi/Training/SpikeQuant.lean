/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# Спайкинг входа SwiGLU — квантование с причинным порогом

HAGI_v2 `optimal_lm.py::_spike`: вход `h` скрытого слоя заменяется на
`round (h / V_th) · V_th`, `V_th = ‖h‖₁ / (ширина создания · k)`, `k = 3`,
градиент — прямой (STE). Здесь: ошибка компоненты `≤ V/2`, кратность порогу,
искажение вектора `≤ √d · V/2 = ‖h‖₁ / (2k√d)`. k — не выведено (BOUNDED).
-/

namespace Hagi.Training.SpikeQuant
/-- Спайкинг входа SwiGLU (HAGI_v2 `_spike`): `h ↦ round (h / V) · V`, градиент — STE.
Порог `V = ‖h‖₁ / (d·k)` причинный (по позиции), `k = 3`. -/
noncomputable def spikeQ (V h : ℝ) : ℝ := round (h / V) * V
theorem spikeQ_err (V h : ℝ) (hV : 0 < V) : |spikeQ V h - h| ≤ V / 2 := by
  have e : spikeQ V h - h = ((↑(round (h / V)) : ℝ) - h / V) * V := by
    unfold spikeQ; field_simp
  rw [e, abs_mul, abs_of_pos hV, abs_sub_comm]
  calc |h / V - ↑(round (h / V))| * V ≤ (1 / 2) * V :=
        mul_le_mul_of_nonneg_right (abs_sub_round (h / V)) hV.le
    _ = V / 2 := by ring
theorem spikeQ_mem_multiples (V h : ℝ) : ∃ n : ℤ, spikeQ V h = n * V := ⟨_, rfl⟩
/-- Искажение вектора: `∑ (q_i − h_i)² ≤ d·(V/2)²`, т.е. `‖q − h‖₂ ≤ √d · V/2`; при пороге
`V = ‖h‖₁/(d k)` это `‖h‖₁ / (2k√d)` — относительная ошибка падает как `1/√d`,
поэтому спайкинг дешевле у широких слоёв (HAGI_v2: +0.0014 nat при k = 3). -/
theorem spikeQ_sq_err (V : ℝ) (hV : 0 < V) (h : Fin d → ℝ) :
    ∑ i, (spikeQ V (h i) - h i) ^ 2 ≤ d * (V / 2) ^ 2 := by
  calc ∑ i, (spikeQ V (h i) - h i) ^ 2 = ∑ i, |spikeQ V (h i) - h i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [sq_abs]
    _ ≤ ∑ _i, (V / 2) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [spikeQ_err V (h i) hV, abs_nonneg (spikeQ V (h i) - h i), hV.le]
    _ = d * (V / 2) ^ 2 := by simp
end Hagi.Training.SpikeQuant
