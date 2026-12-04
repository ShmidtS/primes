/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# VilleGridDelay — задержка обнаружения сдвига на разреженной сетке

`DiscreteVilleConditional.ville_grid_conditional` верна для любой детерминированной сетки
`τ : ℕ → ℕ` без union-штрафа за число проверок `m`. Значит сетку выбирают не по
корректности, а по задержке обнаружения: если сдвиг произошёл в момент `t₀`, а стоп
берётся на первом узле сетки `τ_j ≥ t₀`, задержка равна `τ_{j+1} − t₀`, когда
`t₀ = τ_j` и `τ` строго монотонна. Для `τ_j = j⁴` — `4j³ + 6j² + 4j + 1 ≈ 4 t₀^{2/3}`,
для `τ_j = j²` — `2j + 1 = 2√t₀ + 1`. Поэтому в мониторинге стадий выгодна
квадратичная/геометрическая сетка при той же константе `1/a`.
-/

namespace Hagi.Probability.VilleGridDelay

/-- Задержка обнаружения: сдвиг в `t₀`, стоп на первом узле сетки `≥ t₀`. -/
noncomputable def delay (τ : ℕ → ℕ) (t₀ : ℕ) : ℕ := τ (sInf {k : ℕ | t₀ < τ k}) - t₀

/-- Для строго монотонной `τ` и `t₀ = τ j`: стоп на `j`, задержка `τ (j+1) − τ j`. -/
theorem delay_eq_of_strictMono (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ) :
    delay τ (τ j) = τ (j + 1) - τ j := by
  unfold delay
  have hset : {k : ℕ | τ j < τ k} = {k : ℕ | j < k} := by
    ext k; simp only [Set.mem_setOf]
    constructor
    · intro h; exact hτ.lt_iff_lt.1 h
    · intro h; exact hτ.lt_iff_lt.2 h
  have hle : sInf {k : ℕ | j < k} ≤ j + 1 := Nat.sInf_le (by simp)
  have hge : j + 1 ≤ sInf {k : ℕ | j < k} := by
    have := Nat.sInf_mem (s := {k : ℕ | j < k}) ⟨j + 1, by simp⟩
    simpa using this
  have hij : sInf {k : ℕ | j < k} = j + 1 := le_antisymm hle hge
  rw [hset, hij]

/-- Для `τ j = j⁴` (`j ≥ 1`): задержка `4j³ + 6j² + 4j + 1`. -/
theorem delay_pow_four (j : ℕ) :
    delay (fun k => k ^ 4) (j ^ 4) = 4 * j ^ 3 + 6 * j ^ 2 + 4 * j + 1 := by
  rw [delay_eq_of_strictMono _ (fun a b h => Nat.pow_lt_pow_left h (by omega)) j]
  have hp : (j + 1) ^ 4 = 4 * j ^ 3 + 6 * j ^ 2 + 4 * j + 1 + j ^ 4 := by ring
  rw [hp, Nat.add_sub_cancel]

/-- Для `τ j = j²`: задержка `2j + 1`. -/
theorem delay_pow_two (j : ℕ) :
    delay (fun k => k ^ 2) (j ^ 2) = 2 * j + 1 := by
  rw [delay_eq_of_strictMono _ (fun a b h => Nat.pow_lt_pow_left h (by omega)) j]
  have hp : (j + 1) ^ 2 = 2 * j + 1 + j ^ 2 := by ring
  rw [hp, Nat.add_sub_cancel]

end Hagi.Probability.VilleGridDelay
