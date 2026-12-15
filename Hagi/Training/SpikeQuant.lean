/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# Спайкинг входа SwiGLU — квантование с причинным порогом

HAGI_v2 `optimal_lm.py::_spike`: вход `h` скрытого слоя заменяется на
`round (h / V_th) · V_th`, `V_th = ‖h‖₁ / (ширина создания · k)`, `k = 3`,
градиент — прямой (STE). Здесь: ошибка компоненты `≤ V/2`, искажение вектора `≤ √d · V/2 = ‖h‖₁ / (2k√d)`. k — не выведено (BOUNDED).
-/

namespace Hagi.Training.SpikeQuant
/-- Квантование с порогом `V`: `round (h / V) · V`. -/
noncomputable def spikeQ (V h : ℝ) : ℝ := round (h / V) * V
theorem spikeQ_err (V h : ℝ) (hV : 0 < V) : |spikeQ V h - h| ≤ V / 2 := by
  have e : spikeQ V h - h = ((↑(round (h / V)) : ℝ) - h / V) * V := by
    unfold spikeQ; field_simp
  rw [e, abs_mul, abs_of_pos hV, abs_sub_comm]
  calc |h / V - ↑(round (h / V))| * V ≤ (1 / 2) * V :=
        mul_le_mul_of_nonneg_right (abs_sub_round (h / V)) hV.le
    _ = V / 2 := by ring
/-- Искажение вектора: `∑ (q_i − h_i)² ≤ d·(V/2)²`, т.е. `‖q − h‖₂ ≤ ‖h‖₁/(2k√d)`. -/
theorem spikeQ_sq_err (V : ℝ) (hV : 0 < V) (h : Fin d → ℝ) :
    ∑ i, (spikeQ V (h i) - h i) ^ 2 ≤ d * (V / 2) ^ 2 := by
  calc ∑ i, (spikeQ V (h i) - h i) ^ 2 = ∑ i, |spikeQ V (h i) - h i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [sq_abs]
    _ ≤ ∑ _i, (V / 2) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [spikeQ_err V (h i) hV, abs_nonneg (spikeQ V (h i) - h i), hV.le]
    _ = d * (V / 2) ^ 2 := by simp

theorem round_half_up (n : ℤ) (s : ℝ) (hs0 : 0 < s) (hs : s < 1) : round ((n:ℝ) + 1 / 2 + s) = n + 1 := by
  rw [round_eq]
  rw [show ((n : ℝ) + 1 / 2 + s) + 1 / 2 = ((n + 1 : ℤ) : ℝ) + s by push_cast; ring]
  rw [add_comm, Int.floor_add_intCast]
  have hf : ⌊s⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [hf]; linarith

theorem round_half_down (n : ℤ) (s : ℝ) (hs0 : 0 < s) (hs : s < 1) : round ((n:ℝ) + 1 / 2 - s) = n := by
  rw [round_eq]
  rw [show ((n : ℝ) + 1 / 2 - s) + 1 / 2 = ((n : ℤ) : ℝ) + (1 - s) by push_cast; ring]
  rw [add_comm, Int.floor_add_intCast]
  have hf : ⌊1 - s⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [hf]; linarith

/-- **Спайк-квантование разрывно:** в окрестности радиуса `ε < V` каждой точки `V/2 + n·V` есть входы
дают выходы ровно на `V` врозь. Оценка `spikeQ_err` (`≤ V/2`) глобальная — устойчивости
к малой разнице входов (пакетный и пошаговый пути) она не даёт. -/
theorem spikeQ_discontinuous (V : ℝ) (hV : 0 < V) (n : ℤ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε < V) :
    ∃ x y : ℝ, |x - (V / 2 + n * V)| < ε ∧ |y - (V / 2 + n * V)| < ε
      ∧ spikeQ V x - spikeQ V y = V := by
  refine ⟨V / 2 + n * V + ε / 3, V / 2 + n * V - ε / 3, ?_, ?_, ?_⟩
  · rw [show V / 2 + ↑n * V + ε / 3 - (V / 2 + ↑n * V) = ε / 3 from by ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [show V / 2 + ↑n * V - ε / 3 - (V / 2 + ↑n * V) = -ε / 3 from by ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · unfold spikeQ
    have hs : 0 < ε / 3 / V ∧ ε / 3 / V < 1 := by
      constructor
      · positivity
      · rw [div_lt_iff₀ hV]; linarith
    have h1 : (V / 2 + n * V + ε / 3) / V = (n : ℝ) + 1 / 2 + ε / 3 / V := by
      field_simp; ring
    have h2 : (V / 2 + n * V - ε / 3) / V = (n : ℝ) + 1 / 2 - ε / 3 / V := by
      field_simp; ring
    rw [h1, h2, round_half_up n _ hs.1 hs.2, round_half_down n _ hs.1 hs.2]
    push_cast
    ring

end Hagi.Training.SpikeQuant
