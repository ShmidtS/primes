import Mathlib.Tactic
import Hagi.Probability.ReliabilityConfidenceFrontier

/-!
# DictionaryMinObservations: сколько наблюдений нужно, чтобы заявить надёжность словаря

Продолжение `ReliabilityConfidenceFrontier`. Надёжность словаря заявляется как `δ^(1/n)` при
`n` наблюдениях без отказов, с доверием `1 − δ`. Код требует не меньше трёх наблюдений на ключ
(`BYPASS_L_MIN = 3`, `BYPASS_T5_MIN = 3`), но **не выводит** этот порог и не пишет, какую
надёжность он тем самым позволяет заявить. Здесь порог выводится.

Из `r ≤ δ^(1/n)` (логарифмированием, обе части положительны) получаем `(1/n)·ln δ ≥ ln r`, то
есть `ln δ ≥ n·ln r`, и после деления на `ln r < 0` (знак меняется):

`n ≥ ln δ / ln r`.

Значит порог `n` — не свободная константа: он **определяется** заявкой `r` и параметром `δ`.

* `claim_iff_observations` — критерий: заявить `r` при `n` наблюдениях можно **тогда и только
  тогда**, когда `n ≥ ln δ / ln r`.
* `claim_grows_with_observations` — при фиксированной заявке `r` добавление наблюдений
  критерий не нарушает (заявка остаётся допустимой): порог — минимум, а не равенство.
Монотонность порога по заявке (чем выше `r`, тем больше нужно `n`) — прямое следствие
логарифмической формы и здесь отдельной теоремой не заявлена: она ничего не добавляет к
критерию.

Числово при `δ = 0.7`: порог `3` позволяет заявить не выше `0.8879`; заявка `0.9` требует `n ≥ 4`
(`3.385`), `0.95` требует `n ≥ 7` (`6.954`), `0.99` — `n ≥ 36` (`35.489`). То есть
`BYPASS_L_MIN = 3` и утверждение «словарь проверен» совместимы только с заявкой около `0.89`,
а не `0.95`.
-/

namespace Hagi.Probability.DictionaryMinObservations

open Real

/-- **Критерий заявки в произведении.** При `0 < δ < 1`, `0 < r < 1` заявка `r ≤ δ^(1/n)`
эквивалентна `n·ln r ≤ ln δ`. Деления нет: порог `n ≥ ln δ / ln r` получается из этой формы
делением на `ln r < 0` (знак меняется) и здесь отдельной теоремой не заявлен. -/
theorem claim_iff_observations {δ r : ℝ} (n : ℕ) (hδ0 : 0 < δ) (hr0 : 0 < r)
    (hn : 0 < (n : ℝ)) :
    r ≤ δ ^ ((n : ℝ))⁻¹ ↔ (n : ℝ) * Real.log r ≤ Real.log δ := by
  rw [Real.le_rpow_iff_log_le hr0 hδ0]
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn
  constructor
  · intro h
    calc (n : ℝ) * Real.log r ≤ (n : ℝ) * ((n : ℝ)⁻¹ * Real.log δ) :=
          mul_le_mul_of_nonneg_left h hn.le
      _ = Real.log δ := by
          rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  · intro h
    calc Real.log r ≤ (n : ℝ)⁻¹ * ((n : ℝ) * Real.log r) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
      _ ≤ (n : ℝ)⁻¹ * Real.log δ := by
          exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)

/-- **Допустимая заявка остаётся допустимой при большем числе наблюдений.** Если заявка `r`
прошла при `n₁` наблюдениях, а `n₁ ≤ n₂`, то она проходит и при `n₂`: порог из
`claim_iff_observations` — минимум, а не равенство, потому что `ln r < 0` и произведение
`n·ln r` убывает по `n`. -/
theorem claim_grows_with_observations {δ r : ℝ} {n₁ n₂ : ℕ} (hδ0 : 0 < δ) (hr0 : 0 < r)
    (hr1 : r < 1) (hn₁ : 0 < (n₁ : ℝ)) (hn₁₂ : (n₁ : ℝ) ≤ (n₂ : ℝ))
    (hclaim : r ≤ δ ^ ((n₁ : ℝ))⁻¹) :
    r ≤ δ ^ ((n₂ : ℝ))⁻¹ := by
  have hn₂ : 0 < (n₂ : ℝ) := lt_of_lt_of_le hn₁ hn₁₂
  have h1 := (claim_iff_observations n₁ hδ0 hr0 hn₁).mp hclaim
  have hrlog : Real.log r < 0 := Real.log_neg hr0 hr1
  have h2 : (n₂ : ℝ) * Real.log r ≤ (n₁ : ℝ) * Real.log r := by
    have := mul_le_mul_of_nonpos_left hn₁₂ hrlog.le
    linarith
  exact (claim_iff_observations n₂ hδ0 hr0 hn₂).mpr (le_trans h2 h1)

end Hagi.Probability.DictionaryMinObservations
