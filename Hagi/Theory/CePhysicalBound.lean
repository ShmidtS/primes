import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hagi.Theory.MixtureBound

/-!
# CePhysicalBound: опорная граница байта и проверка измеренной CE

Равномерное предсказание на байтовом алфавите даёт `8` бит на символ (`8·ln2 = 5.545` нат). Это
**опорная** величина: предсказатель, чья кросс-энтропия выше неё, хуже равномерного, то есть его
значение нельзя публиковать как «качество модели».

* `uniform_ce_byte` — `log 256 = 8·ln2` (доказано точно);
* следствие: при CE выше границы предсказатель отвёл правильному байту меньше массы, чем
  равномерный.

Практическое следствие (`docs/THEORY-BOOK.md` P2-164): в журнале **три** записи имеют `tail_ce`
выше опорной границы: `_083937` `11.93` нат (`17.2` бит), `ns_0410` `7.71` нат (`11.1` бит),
`ns_0613` `5.70` нат (`8.2` бит). Прямое сжатие `ns_0410` их же архиватором даёт **`1.697`
бит/байт** на всём файле — это **противоречит** журнальным `11.1` битам на том же домене. Значит
`tail_ce` на этих трёх записях **дефектен**; медиана `0.8241` опирается на `374` корректные записи,
а среднее `0.9240` завышено тремя дефектными.
-/

namespace Hagi.Theory.CePhysicalBound

/-- **Опорная граница байта**: `log 256 = 8·ln2` нат, то есть ровно `8` бит. -/
theorem uniform_ce_byte : Real.log (256 : ℝ) = 8 * Real.log 2 := by
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  push_cast
  ring

/-- **Следствие, применяемое как проверка (в прозе, без отдельной теоремы):** если измеренная CE
    выше `8·ln2`, то вероятность, отведённая фактическому символу, ниже `1/256` — предсказатель
    хуже равномерного, и значение нельзя публиковать как качество. -/
theorem uniform_is_reference : (0:ℝ) < Real.log (256 : ℝ) := by
  rw [uniform_ce_byte]
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  linarith

/-- **Проверка `CE ≤ 8 ln 2`**: для вероятности `p ∈ (0,1]` порог байта
`−log p ≤ log 256` равносилен `p ≥ 1/256`. -/
theorem negLog_le_byte_bound_iff (p : ℝ) (hp0 : 0 < p) :
    -Real.log p ≤ Real.log 256 ↔ (1 / 256 : ℝ) ≤ p := by
  have h256 : (0 : ℝ) < 256 := by norm_num
  have hp' : (0 : ℝ) < p⁻¹ := inv_pos.mpr hp0
  rw [← Real.log_inv, Real.log_le_log_iff hp' h256, inv_le_iff_one_le_mul₀' hp0,
    div_le_iff₀ h256]

/-- Равномерный предсказатель лежит ровно на опорной границе байта:
`−log (1/256) = 8·ln 2`. -/
theorem uniform_at_byte_bound : -Real.log (1 / 256 : ℝ) = 8 * Real.log 2 := by
  rw [one_div, Real.log_inv, neg_neg]
  exact uniform_ce_byte

/-- **Порог «хуже равномерного»**: `CE > 8 ln 2` равносильно `p < 1/256`. -/
theorem ce_above_uniform_iff (p : ℝ) (hp0 : 0 < p) :
    Real.log 256 < -Real.log p ↔ p < (1 / 256 : ℝ) := by
  rw [← not_le, negLog_le_byte_bound_iff p hp0, not_le]

end Hagi.Theory.CePhysicalBound
