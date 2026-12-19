import Mathlib.Tactic

/-!
# EMA весов = взвешенное среднее траектории (Born-Again EMA, Polyak-Weights)

`θ̄__{t+1} = β·θ̄__t + (1−β)·θ_t` (EMA весов с коэффициентом `β ∈ (0,1)`).
Тождество: `θ̄__T = β^T·θ₀ + (1−β)·Σ_{k<T} β^{T−1−k}·θ_k` — EMA есть в точности
экспоненциально взвешенное среднее траектории с весами `(1−β)·β^j` на `j`-й
по свежести точке (`j = 0` — самая свежая, `θ_{T−1}`). Следствие: если все `θ_k`
лежат в выпуклом множестве `[m, M]`, то и `θ̄__T` лежит в `[β^T θ₀ + (1−β^T)m, β^T θ₀ + (1−β^T)M]`
— сумма весов равна `1 − β^T` (недостающая масса `β^T` — на инициализации).

Это формальная часть опции «Born-Again EMA» (`erank = 7.39` у code-agent);
сам эффект на erank этими фактами не объясняется.
-/

namespace Hagi.Optimization.EmaWeights

/-- EMA весов: `ema β θ₀ θ T`. -/
def ema (β : ℝ) (θ₀ : ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ₀
  | T + 1 => β * ema β θ₀ θ T + (1 - β) * θ T

/-- `ema β θ₀ θ T = β^T·θ₀ + (1−β)·Σ_{k<T} β^{T−1−k}·θ_k`. -/
theorem ema_eq_weighted_sum (β θ₀ : ℝ) (θ : ℕ → ℝ) (T : ℕ) :
    ema β θ₀ θ T = β ^ T * θ₀ + (1 - β) * ∑ k ∈ Finset.range T, β ^ (T - 1 - k) * θ k := by
  induction T with
  | zero => simp [ema]
  | succ T ih =>
      rw [ema, ih, Finset.sum_range_succ]
      have hexp : ∀ k ∈ Finset.range T, β ^ (T + 1 - 1 - k) * θ k = β * (β ^ (T - 1 - k) * θ k) := by
        intro k hk
        have hkT : k < T := by simpa using Finset.mem_range.mp hk
        have e1 : T + 1 - 1 - k = (T - 1 - k) + 1 := by omega
        rw [e1, pow_succ]
        ring
      rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum]
      have hlast : β ^ (T + 1 - 1 - T) = 1 := by
        rw [show T + 1 - 1 - T = 0 by omega]
        simp
      rw [hlast]
      have hp : β ^ (T + 1) = β * β ^ T := by ring
      rw [hp]
      ring

/-- Сумма весов: `(1−β)·Σ_{k<T} β^{T−1−k} = 1 − β^T`. -/
theorem ema_weights_sum (β : ℝ) (T : ℕ) :
    (1 - β) * ∑ k ∈ Finset.range T, β ^ (T - 1 - k) = 1 - β ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∀ k ∈ Finset.range T, β ^ (T + 1 - 1 - k) = β * β ^ (T - 1 - k) := by
        intro k hk
        have hkT : k < T := by simpa using Finset.mem_range.mp hk
        have e1 : T + 1 - 1 - k = (T - 1 - k) + 1 := by omega
        rw [e1, pow_succ]
        ring
      rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum]
      have hlast : β ^ (T + 1 - 1 - T) = 1 := by
        rw [show T + 1 - 1 - T = 0 by omega]
        simp
      rw [hlast]
      have : β ^ (T + 1) = β * β ^ T := by ring
      rw [this]
      linear_combination β * ih

end Hagi.Optimization.EmaWeights
