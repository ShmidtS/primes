import Mathlib.Tactic

/-!
# SigmaBatchEstimator — оценка шума батча по паре градиентов (аудит HAGI_v2 (коммит bd1d474))

Для двух стохастических градиентов `g = μ + ξ`, `g' = μ + ξ'` с независимым центрированным
шумом энергии `σ²` каждая: `E‖g − g'‖² = 2σ²`. Поэтому несмещённая по энергии оценка
`σ̂ = ‖g − g'‖/√2`; правило `‖g − g'‖/2` (комментарий «‖Δg‖ → 2σ») даёт `σ/√2` — занижает
шум на `1 − 1/√2 ≈ 29 %`. Занижение σ_batch означает, что порог `MUON_L_MIN_STEP`, при
котором секущая считается «чистым шумом», слишком мал: часть шумовых пар попадает в оценку
гладкости `L̂` (та самая «планка 2000»).
-/

namespace Hagi.Optimization.SigmaBatchEstimator

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)

/-- Математическое ожидание на конечном пространстве. -/
noncomputable def E (f : Ω → ℝ) : ℝ := ∑ ω, p ω * f ω

/-- **Энергия разности двух независимых шумов равна сумме энергий.** -/
theorem noise_pair_energy (σ : ℝ) (ξ ξ' : Ω → ℝ)
    (hξ : E p (fun ω => ξ ω ^ 2) = σ ^ 2) (hξ' : E p (fun ω => ξ' ω ^ 2) = σ ^ 2)
    (hindep : E p (fun ω => ξ ω * ξ' ω) = 0) :
    E p (fun ω => (ξ ω - ξ' ω) ^ 2) = 2 * σ ^ 2 := by
  unfold E
  have hexp : ∀ ω, p ω * (ξ ω - ξ' ω) ^ 2
      = p ω * ξ ω ^ 2 - 2 * (p ω * (ξ ω * ξ' ω)) + p ω * ξ' ω ^ 2 := fun ω => by ring
  rw [Finset.sum_congr rfl (fun ω _ => hexp ω)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ ω, 2 * (p ω * (ξ ω * ξ' ω)) = 2 * ∑ ω, p ω * (ξ ω * ξ' ω) := by
    rw [Finset.mul_sum]
  rw [h1]
  unfold E at hξ hξ' hindep
  rw [hξ, hξ', hindep]
  ring

/-- **Смещение оценки `/2`:** при энергии разности `2σ²` правило `σ̂ = ‖Δg‖/2` даёт в среднем
`σ/√2` — занижение на `1 − 1/√2`. -/
theorem pair_estimator_half_underestimates (σ : ℝ) (hσ : 0 ≤ σ) :
    Real.sqrt (2 * σ ^ 2) / 2 = σ / Real.sqrt 2 := by
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2), Real.sqrt_sq hσ]
  have h2 : (1:ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
  field_simp [(ne_of_gt (lt_trans (by norm_num) h2) : (Real.sqrt 2 : ℝ) ≠ 0)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Корректная оценка:** `σ̂ = ‖Δg‖/√2` несмещена по энергии (`(‖Δg‖/√2)² = σ²`). -/
theorem pair_estimator_sqrt2_unbiased (σ : ℝ) (hσ : 0 ≤ σ) :
    (Real.sqrt (2 * σ ^ 2) / Real.sqrt 2) ^ 2 = σ ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2),
    Real.sqrt_sq hσ]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- **Занижение на 29 %:** `σ/√2 < σ` при `σ > 0`. -/
theorem half_underestimates_lt (σ : ℝ) (hσ : 0 < σ) : σ / Real.sqrt 2 < σ := by
  have h2 : (1:ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
  have h3 : σ * 1 < σ * Real.sqrt 2 := mul_lt_mul_of_pos_left h2 hσ
  exact (div_lt_iff₀ (by positivity)).2 (by linarith)

end Hagi.Optimization.SigmaBatchEstimator
