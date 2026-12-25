/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Energy.Ternary
import Hagi.Architecture.LiveDelta
set_option linter.style.openClassical false

/-!
# Мост тернарной сатурации — глобальная ошибка фактического квантователя

Фактический тернарный квантователь `qTern` (округление к ближайшему узлу на
`{-1, 0, +1}·s`, с насыщением: `|x| > 3s/2` обрезается до `±s`) расщепляет
бюджет ошибки:

* координаты в диапазоне (`|x| ≤ 3s/2`): ошибка `≤ s/2`
 (`qTern_error_in`);
* координаты вне диапазона: ошибка в точности `|x| − s`
 (`qTern_error_out`), собираются в хвост насыщения
 `satTail`.

`ternary_split_bound` расщепляет полную квадратичную ошибку
точно; `quant_energy_bridge_saturation` даёт глобальную
оценку `ΔE ≤ κ·(√n·s/2 + √satTail)` без предположения о диапазоне;
`no_saturation_recover` выводит гипотезу полушага, когда
ничего не насыщается.
-/

namespace Hagi.Runtime

open Finset Real
open scoped Classical

/-! ## Фактический (насыщающий) квантователь и расщепление диапазона -/

/-- ФАКТИЧЕСКИЙ тернарный квантователь формата: округление к ближайшему узлу
на `{-1, 0, +1}` с масштабом группы `s`, с насыщением —
`qTern s x = s · roundTern (x / s)`, так что любое `x` с
`|x| > 3s/2` обрезается до `±s`. -/
noncomputable def qTern (s x : ℝ) : ℝ := s * ((roundTern (x / s) : ℝ))

/-- Координата **в диапазоне** для тернарной сетки при масштабе
`s`, когда округление к ближайшему узлу её покрывает: `|x| ≤ 3s/2` (в пределах
полушага от уровня конца `s`). -/
def ternInRange (s x : ℝ) : Prop := |x| ≤ 3 * s / 2

/-- **Хвост насыщения** — измеренная масса насыщения вектора
весов: сумма квадратов перелётов
`Σ_{|w i| > 3s/2} (|w i| − s)²` по координатам вне диапазона,
вычислимая из чекпоинта. -/
noncomputable def satTail (s : ℝ) {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => ¬ ternInRange s (w i)), (|w i| - s) ^ 2

/-! ## Поточечная ошибка: в диапазоне против насыщенных -/

/-- **Координаты в диапазоне** сохраняют гарантию полушага: при
`|x| ≤ 3s/2` ошибка насыщающего квантователя не больше `s/2`
(это `roundTern_error_scaled`, переформулированное для `qTern`). -/
theorem qTern_error_in (s x : ℝ) (hs : 0 < s) (hx : ternInRange s x) :
    |x - qTern s x| ≤ s / 2 :=
  roundTern_error_scaled s x hs hx

/-- При `|x| > 3s/2` квантователь обрезает до конца `±s`,
поэтому ошибка в точности `|x| - s`. -/
theorem qTern_error_out (s x : ℝ) (hs : 0 < s) (hx : ¬ ternInRange s x) :
    |x - qTern s x| = |x| - s := by
  have hout : 3 * s / 2 < |x| := not_le.mp hx
  simp only [qTern, roundTern]
  rcases lt_or_ge x 0 with hx0 | hx0
  · -- x < 0: clips to −s
    have hxlt : x < -3 * s / 2 := by
      rw [abs_of_neg hx0] at hout; linarith
    have hsx : x / s < -1 / 2 := by
      rw [div_lt_iff₀ hs]; linarith
    rw [ite_eq_right (by linarith : ¬ (1 / 2 < x / s)), ite_eq_left hsx]
    push_cast
    rw [show x - s * (-1 : ℝ) = x + s by ring,
      show |x| = -x from abs_of_neg hx0,
      abs_of_neg (by linarith : x + s < 0)]
    ring
  · -- 0 ≤ x, in fact x > 3s/2 > 0: clips to +s
    have hxgt : 3 * s / 2 < x := by
      rw [abs_of_nonneg hx0] at hout; linarith
    have hxpos : 0 < x := by linarith
    have hsx : 1 / 2 < x / s := by
      rw [lt_div_iff₀ hs]; linarith
    rw [ite_eq_left hsx]
    push_cast
    rw [show x - s * (1 : ℝ) = x - s by ring,
      show |x| = x from abs_of_pos hxpos,
      abs_of_nonneg (by linarith : 0 ≤ x - s)]

/-! ## Точное расщепление полной квадратичной ошибки -/

/-- Точное разложение полной квадратичной ошибки на
часть в диапазоне и хвост насыщения:
`∑ i, (w i - qTern s (w i)) ^ 2 = Σ_in … + satTail s w`. -/
theorem ternary_split_bound (s : ℝ) {n : ℕ} (hs : 0 < s) (w : Fin n → ℝ) :
    ∑ i, (w i - qTern s (w i)) ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i => ternInRange s (w i)),
          (w i - qTern s (w i)) ^ 2
        + satTail s w := by
  have h1 : ∀ i : Fin n, (if ternInRange s (w i) then (w i - qTern s (w i)) ^ 2 else 0)
        + (if ¬ ternInRange s (w i) then (w i - qTern s (w i)) ^ 2 else 0)
      = (w i - qTern s (w i)) ^ 2 := by
    intro i
    by_cases h : ternInRange s (w i)
    · simp [h]
    · simp [h]
  have h2 : ∑ i, (w i - qTern s (w i)) ^ 2
      = ∑ i, (if ternInRange s (w i) then (w i - qTern s (w i)) ^ 2 else 0)
        + ∑ i, (if ¬ ternInRange s (w i) then (w i - qTern s (w i)) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h1 i).symm
  rw [h2, ← Finset.sum_filter, ← Finset.sum_filter]
  -- насыщенные члены — в точности перелёты (qTern_error_out)
  have hout : ∀ i ∈ Finset.univ.filter (fun i => ¬ ternInRange s (w i)),
      (w i - qTern s (w i)) ^ 2 = (|w i| - s) ^ 2 := by
    intro i hi
    rw [← sq_abs (w i - qTern s (w i)),
      qTern_error_out s (w i) hs (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hout]
  unfold satTail
  rfl

/-- Часть в диапазоне не превосходит `n_in · (s/2)²`: каждая
координата в диапазоне даёт квадрат округления на полшага. -/
theorem ternary_inrange_bound (s : ℝ) {n : ℕ} (hs : 0 < s) (w : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => ternInRange s (w i)),
          (w i - qTern s (w i)) ^ 2
      ≤ (Finset.univ.filter (fun i => ternInRange s (w i))).card * (s / 2) ^ 2 := by
  have hsq : ∀ i ∈ Finset.univ.filter (fun i => ternInRange s (w i)),
      (w i - qTern s (w i)) ^ 2 ≤ (s / 2) ^ 2 := by
    intro i hi
    have hin : ternInRange s (w i) := (Finset.mem_filter.mp hi).2
    have hle := qTern_error_in s (w i) hs hin
    rw [abs_le] at hle
    nlinarith [hle.1, hle.2]
  calc ∑ i ∈ Finset.univ.filter (fun i => ternInRange s (w i)),
          (w i - qTern s (w i)) ^ 2
      ≤ ∑ i ∈ Finset.univ.filter (fun i => ternInRange s (w i)),
          (s / 2) ^ 2 := Finset.sum_le_sum hsq
    _ = (Finset.univ.filter (fun i => ternInRange s (w i))).card * (s / 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_filter, nsmul_eq_mul]

/-- Полная квадратичная ошибка не превосходит
`(n : ℝ) * (s / 2) ^ 2 + satTail s w`. -/
theorem ternary_split_le (s : ℝ) {n : ℕ} (hs : 0 < s) (w : Fin n → ℝ) :
    ∑ i, (w i - qTern s (w i)) ^ 2 ≤ (n : ℝ) * (s / 2) ^ 2 + satTail s w := by
  have hsplit := ternary_split_bound s hs w
  have hin := ternary_inrange_bound s hs w
  have hcard : (Finset.univ.filter (fun i => ternInRange s (w i))).card ≤ n := by
    calc (Finset.univ.filter (fun i => ternInRange s (w i))).card
        ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = n := by simp
  have hcard' : ((Finset.univ.filter (fun i => ternInRange s (w i))).card : ℝ)
      ≤ (n : ℝ) := by exact_mod_cast hcard
  have hmul : (Finset.univ.filter (fun i => ternInRange s (w i))).card * (s / 2) ^ 2
      ≤ (n : ℝ) * (s / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hcard' (sq_nonneg (s / 2))
  have hin' : ∑ i ∈ Finset.univ.filter (fun i => ternInRange s (w i)),
          (w i - qTern s (w i)) ^ 2 ≤ (n : ℝ) * (s / 2) ^ 2 :=
    le_trans hin hmul
  linarith

/-- Хвост насыщения неотрицателен (сумма квадратов). -/
theorem satTail_nonneg (s : ℝ) {n : ℕ} (w : Fin n → ℝ) :
    0 ≤ satTail s w := by
  unfold satTail
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Вспомогательное: `√` субаддитивна на `ℝ≥0` (у актуального семейства
`Real.sqrt_add` из Mathlib нет простой двухчленной формы). -/
private theorem sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : 0 ≤ Real.sqrt a * Real.sqrt b :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have e1 := Real.sq_sqrt ha
    have e2 := Real.sq_sqrt hb
    nlinarith [h1]
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = |Real.sqrt a + Real.sqrt b| := Real.sqrt_sq_eq_abs _
    _ = Real.sqrt a + Real.sqrt b :=
        abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ## Глобальный мост энергии -/

/-- Если `dE ≤ kappa * √(Σ quantization squares)`, то
`dE ≤ kappa * (√n * s / 2 + √(satTail s w))`: стоимость энергии
ограничена членом округления плюс хвост насыщения, без
предположения о диапазоне. -/
theorem quant_energy_bridge_saturation {n : ℕ} (w : Fin n → ℝ) (s kappa dE : ℝ)
    (hs : 0 < s) (hkappa : 0 ≤ kappa)
    (h_emp_lip : dE ≤ kappa * Real.sqrt (∑ i, (w i - qTern s (w i)) ^ 2)) :
    dE ≤ kappa * (Real.sqrt (n : ℝ) * s / 2 + Real.sqrt (satTail s w)) := by
  have hle := ternary_split_le s hs w
  have hnn : 0 ≤ (n : ℝ) * (s / 2) ^ 2 := by positivity
  have htail := satTail_nonneg s w
  have h1 : Real.sqrt (∑ i, (w i - qTern s (w i)) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * (s / 2) ^ 2 + satTail s w) :=
    Real.sqrt_le_sqrt hle
  have h2 := sqrt_add_le ((n : ℝ) * (s / 2) ^ 2) (satTail s w) hnn htail
  have h3 : Real.sqrt ((n : ℝ) * (s / 2) ^ 2)
      = Real.sqrt (n : ℝ) * (s / 2) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ)), Real.sqrt_sq_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < s / 2)]
  rw [h3] at h2
  have h4 : dE ≤ kappa * (Real.sqrt (n : ℝ) * (s / 2)
      + Real.sqrt (satTail s w)) :=
    le_trans h_emp_lip (mul_le_mul_of_nonneg_left (le_trans h1 h2) hkappa)
  linarith

/-! ## Оценка, когда ничего не насыщается -/

/-- Если все координаты в диапазоне, хвост насыщения
исчезает: оценка полушага `|w i - qTern s (w i)| ≤ s / 2`
выполняется для каждого `i`, и `dE ≤ kappa * √n * s / 2`. -/
theorem no_saturation_recover {n : ℕ} (w : Fin n → ℝ) (s kappa dE : ℝ)
    (hs : 0 < s) (hkappa : 0 ≤ kappa)
    (hall : ∀ i, ternInRange s (w i))
    (h_emp_lip : dE ≤ kappa * Real.sqrt (∑ i, (w i - qTern s (w i)) ^ 2)) :
    dE ≤ kappa * Real.sqrt (n : ℝ) * s / 2
      ∧ ∀ i, |w i - qTern s (w i)| ≤ s / 2 := by
  refine ⟨?_, fun i => qTern_error_in s (w i) hs (hall i)⟩
  -- хвост пуст: ни одна координата вне диапазона
  have hempty : satTail s w = 0 := by
    unfold satTail
    rw [Finset.sum_eq_zero]
    intro i hi
    exact absurd (hall i) (Finset.mem_filter.mp hi).2
  have h0 : Real.sqrt (satTail s w) = 0 := by rw [hempty]; norm_num
  have hmain := quant_energy_bridge_saturation w s kappa dE hs hkappa h_emp_lip
  rw [h0] at hmain
  have heq : kappa * Real.sqrt (n : ℝ) * s / 2
      = kappa * (Real.sqrt (n : ℝ) * s / 2 + 0) := by ring
  rw [heq]
  exact hmain

/-- Покоординатное тернарное округление
(qTern, в диапазоне) + L-липшицева цель (по сумме
координатных отклонений) оценивает ошибку цели через
`L·(m·s/2)` — конкретный вход округления для связки теоремы о траектории
слоя State (`Hagi.State.coord_err_bound`; конкретная
форма живёт рядом с `qTern`). -/
theorem ternary_coord_err {m : ℕ} (w w' : Fin m → ℝ) (s L : ℝ)
    (F : (Fin m → ℝ) → ℝ)
    (hs : 0 < s) (hin : ∀ i, ternInRange s (w i))
    (hw' : ∀ i, w' i = qTern s (w i))
    (hL : 0 ≤ L)
    (hLip : |F w' - F w| ≤ L * ∑ i, |w' i - w i|) :
    |F w' - F w| ≤ L * m * s / 2 := by
  have hcoord : ∀ i, |w' i - w i| ≤ s / 2 := by
    intro i
    rw [hw' i, abs_sub_comm]
    exact qTern_error_in s (w i) hs (hin i)
  calc |F w' - F w| ≤ L * ∑ i, |w' i - w i| := hLip
    _ ≤ L * ∑ i, (s / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun i _ => hcoord i)) hL
    _ = L * m * s / 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Hagi.Runtime

namespace Hagi
export Hagi.Runtime (qTern ternInRange qTern_error_in)
end Hagi

set_option linter.style.openClassical false

/-!
# Точный семантический кодек для пяти тернарных образцов

Пятиместная группа в этом кодеке имеет один общий вещественный масштаб `level`.
Масштаб группы — метаданные, общие для всей группы, а не лишний символ
в 8-битной полезной нагрузке алфавита. Сами пять символов кодируются
существующей инъективной `Hagi.Energy.tritEncode`; этот модуль не определяет
ещё один упаковочный полином по основанию 3.

Результаты касаются только этого фиксированного блочного представления: никаких утверждений
об оптимальности кучи/ABI/раскладки, задержки или размера модели. Декодирование восстанавливает каждое
квантованное `qTern level value`, а не сырой вещественный вход, и не приписывает
смысла неиспользуемым нагрузкам с 243 по 255.
-/

namespace Hagi.Runtime

open scoped Classical

/-- Закодировать точную ветку `Hagi.Energy.roundTern (value / level)` как
трёхзначный символ: отрицательное, среднее и положительное отображаются в `0`, `1`, `2`. -/
noncomputable def ternaryValueEncode (level value : ℝ) : Fin 3 :=
  if 1 / 2 < value / level then 2
  else if value / level < -1 / 2 then 0 else 1

/-- Декодировать символ как смещение от общего уровня группы. -/
noncomputable def ternaryValueDecode (level : ℝ) (code : Fin 3) : ℝ :=
  level * ((code.val : ℝ) - 1)

/-- Декодирование значения точно восстанавливает насыщающий квантователь, включая
его ветки при нулевом или отрицательном уровне; посылка положительности не нужна. -/
theorem ternaryValueDecode_encode (level value : ℝ) :
    ternaryValueDecode level (ternaryValueEncode level value) = qTern level value := by
  unfold ternaryValueDecode ternaryValueEncode qTern Hagi.Energy.roundTern
  by_cases hpos : (1 : ℝ) / 2 < value / level
  · rw [ite_eq_left hpos, ite_eq_left hpos]
    norm_num
  · rw [ite_eq_right hpos, ite_eq_right hpos]
    by_cases hneg : value / level < -(1 : ℝ) / 2
    · rw [ite_eq_left hneg, ite_eq_left hneg]
      norm_num
    · rw [ite_eq_right hneg, ite_eq_right hneg]
      norm_num

/-- Один бит не может отдельно закодировать все три тернарных символа. Это
утверждение об этом алфавите, а не общее утверждение о сжатии моделей. -/
theorem ternaryOneBit_impossible : ¬ ∃ f : Fin 3 → Fin 2, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcard := Fintype.card_le_of_injective f hf
  norm_num at hcard

/-- Существующее кодирование по основанию 3 пятисимвольного слова как восьмибитного слова. -/
def ternaryByteBlock (t : Fin 5 → Fin 3) : BitVec 8 :=
  BitVec.ofFin ⟨Hagi.Energy.tritEncode t, Hagi.Energy.tritEncode_lt t⟩

/-- Типизированный байтовый блок наследует инъективность от `tritEncode_injective`. -/
theorem ternaryByteBlock_injective : Function.Injective ternaryByteBlock := by
  intro t s h
  apply Hagi.Energy.tritEncode_injective
  exact congrArg (fun b : BitVec 8 => b.toFin.val) h

/-- Прочитать цифру по основанию 3 little-endian из числовой нагрузки. Оценка модуля
напрямую поставляет свидетель `Fin 3`. -/
def ternaryBlockDecode (payload : ℕ) : Fin 5 → Fin 3 :=
  fun i => ⟨payload / 3 ^ (i : ℕ) % 3, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
/-- Поиск цифры little-endian обращает существующий пяти тритный кодировщик. -/
theorem ternaryBlockDecode_encode (t : Fin 5 → Fin 3) (i : Fin 5) :
    ternaryBlockDecode (Hagi.Energy.tritEncode t) i = t i := by
  decide +revert

/-- Семибитные равномерные блоковые нагрузки не могут различить все 243 пятитритных
слов. Это ничего не говорит о произвольных схемах энтропии или сжатия. -/
theorem ternaryBlock_seven_bit_impossible :
    ¬ ∃ f : (Fin 5 → Fin 3) → Fin (2 ^ 7), Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcard := Fintype.card_le_of_injective f hf
  norm_num [Fintype.card_fun] at hcard

/-- Закодировать пять вещественных образцов с их общим уровнем в один байтовый блок.
Сам уровень — общие метаданные и не входит в байтовый алфавит. -/
noncomputable def packedTernarySamples (level : ℝ) (values : Fin 5 → ℝ) : BitVec 8 :=
  ternaryByteBlock (fun i => ternaryValueEncode level (values i))

/-- Поточечное блочное восстановление даёт квантованный образец, а не сырой вход. -/
theorem packedTernarySamples_decode_point (level : ℝ) (values : Fin 5 → ℝ)
    (i : Fin 5) :
    ternaryValueDecode level
      (ternaryBlockDecode ((packedTernarySamples level values).toFin.val) i) =
      qTern level (values i) := by
  change ternaryValueDecode level
    (ternaryBlockDecode (Hagi.Energy.tritEncode
      (fun j => ternaryValueEncode level (values j))) i) = qTern level (values i)
  rw [ternaryBlockDecode_encode, ternaryValueDecode_encode]

end Hagi.Runtime

/-!
# Выровненные по байту упакованные тернарные блоки с конечным диадическим масштабом

Блок несёт один из 255 конечных кодов масштаба и существующую пятитритную
нагрузку; код масштаба `k` обозначает в точности `(k.val + 1) / 128`; в
частности, код ноль обозначает `1 / 128`, а не ноль.  Неположительные уровни
и произвольные вещественные масштабы вне этого конечного семейства.

Логическая нагрузка выровнена по байту: младший байт — существующий
little-endian ординал по основанию 3 `Hagi.Energy.tritEncode`, а старший байт
— `k.val + 1`.  Декодер отклоняет отсутствующий (нулевой) старший байт и
зарезервированные тернарные байты с 243 по 255, а не приписывает им
выдуманный смысл.

Инъективность и результаты о ширине касаются только равномерных кодов фиксированной
ширины для этого именованного конечного семейства — а не утверждений об энтропии,
универсальном сжатии, раскладке ABI/RAM, скорости или задержке.  Аналогично,
`reference64BitCounter` — именованная эталонная модель ресурсов с 64 битами на вес,
а не свидетельство о физическом хранении.
-/

set_option linter.style.openClassical false

namespace Hagi.Runtime

/-- Конечный алфавит метаданных для положительных общих уровней. -/
abbrev DyadicScaleCode := Fin 255

/-- Точный вещественный общий уровень, представленный конечным кодом масштаба. -/
noncomputable def dyadicLevel (k : DyadicScaleCode) : ℝ :=
  ((k.val : ℝ) + 1) / 128

/-- Каждый уровень в этом конечном семействе строго положителен. -/
theorem dyadicLevel_pos (k : DyadicScaleCode) : 0 < dyadicLevel k := by
  unfold dyadicLevel
  positivity

/-- Код масштаба ноль обозначает `1 / 128`, но не ноль. -/
theorem dyadicLevel_zero : dyadicLevel (0 : DyadicScaleCode) = 1 / 128 := by
  norm_num [dyadicLevel]

/-- Логическая двухбайтовая нагрузка: существующий тернарный младший байт и ненулевой
старший байт масштаба. -/
def dyadicPayload (k : DyadicScaleCode) (word : Fin 5 → Fin 3) : ℕ :=
  Hagi.Energy.tritEncode word + 256 * (k.val + 1)

/-- Логическая нагрузка помещается ровно в шестнадцать бит. -/
theorem dyadicPayload_lt_two_pow_sixteen
    (k : DyadicScaleCode) (word : Fin 5 → Fin 3) :
    dyadicPayload k word < 2 ^ 16 := by
  have ht := Hagi.Energy.tritEncode_lt word
  have hk := k.isLt
  unfold dyadicPayload
  omega

/-- Упаковать метаданные масштаба и точную пятитритную нагрузку в шестнадцать бит. -/
def dyadicBlock (k : DyadicScaleCode) (word : Fin 5 → Fin 3) : BitVec 16 :=
  BitVec.ofFin ⟨dyadicPayload k word, dyadicPayload_lt_two_pow_sixteen k word⟩

set_option maxRecDepth 8192 in
/-- Пятитритный ординал занимает допустимый диапазон по основанию 3. -/
theorem tritEncode_lt_243 (word : Fin 5 → Fin 3) :
    Hagi.Energy.tritEncode word < 243 := by
  decide +revert

/-- Декодировать выровненный по байту блок только когда и метаданные, и тернарная нагрузка
валидны. -/
def dyadicBlockDecode (block : BitVec 16) :
    Option (DyadicScaleCode × (Fin 5 → Fin 3)) :=
  if hzero : block.toFin.val / 256 = 0 then
    none
  else if _hreserved : 243 ≤ block.toFin.val % 256 then
    none
  else
    some (⟨block.toFin.val / 256 - 1, by
      have hb : block.toFin.val < 65536 := by
        simpa using block.toFin.isLt
      omega⟩, ternaryBlockDecode (block.toFin.val % 256))

/-- Отсутствующий старший байт отклоняется; это включает каждую нагрузку ниже 256. -/
theorem dyadicBlockDecode_none_of_high_byte_zero (block : BitVec 16)
    (hzero : block.toFin.val / 256 = 0) : dyadicBlockDecode block = none := by
  rw [dyadicBlockDecode, dite_eq_left hzero]

/-- Зарезервированные значения младшего байта с 243 по 255 отклоняются. -/
theorem dyadicBlockDecode_none_of_reserved_ternary (block : BitVec 16)
    (hreserved : 243 ≤ block.toFin.val % 256) : dyadicBlockDecode block = none := by
  by_cases hzero : block.toFin.val / 256 = 0
  · exact dyadicBlockDecode_none_of_high_byte_zero block hzero
  · rw [dyadicBlockDecode, dite_eq_right hzero, dite_eq_left hreserved]

/-- Усечение блока до нагрузки только из восьми бит удаляет его масштаб и
поэтому отклоняется этим декодером. -/
theorem dyadicBlockDecode_none_of_lt_256 (block : BitVec 16)
    (h : block.toFin.val < 256) : dyadicBlockDecode block = none := by
  apply dyadicBlockDecode_none_of_high_byte_zero
  omega

set_option maxRecDepth 8192 in
/-- Кодирование с последующим декодированием восстанавливает и конечный общий масштаб, и
все пять тернарных символов. -/
theorem dyadicBlockDecode_encode (k : DyadicScaleCode) (word : Fin 5 → Fin 3) :
    dyadicBlockDecode (dyadicBlock k word) = some (k, word) := by
  have ht256 := Hagi.Energy.tritEncode_lt word
  have ht243 := tritEncode_lt_243 word
  have hdiv : dyadicPayload k word / 256 = k.val + 1 := by
    unfold dyadicPayload
    omega
  have hmod : dyadicPayload k word % 256 = Hagi.Energy.tritEncode word := by
    unfold dyadicPayload
    omega
  have hword : ternaryBlockDecode (Hagi.Energy.tritEncode word) = word := by
    funext i
    exact ternaryBlockDecode_encode word i
  have hval : (dyadicBlock k word).toFin.val = dyadicPayload k word := by
    simp only [dyadicBlock, BitVec.toFin_ofFin]
  rw [dyadicBlockDecode]
  simp only [hval, hdiv, hmod]
  rw [dite_eq_right (Nat.succ_ne_zero k.val),
    dite_eq_right (not_le_of_gt ht243)]
  apply congrArg some
  apply Prod.ext
  · apply Fin.ext
    rfl
  · exact hword

/-- Равенство логических блоков разделяет их данные старшего и младшего байта. -/
theorem dyadicPayload_injective :
    Function.Injective (fun p : DyadicScaleCode × (Fin 5 → Fin 3) =>
      dyadicPayload p.1 p.2) := by
  rintro ⟨k, word⟩ ⟨l, other⟩ h
  have ht := Hagi.Energy.tritEncode_lt word
  have ho := Hagi.Energy.tritEncode_lt other
  have hk := k.isLt
  have hl := l.isLt
  change dyadicPayload k word = dyadicPayload l other at h
  unfold dyadicPayload at h
  have htrit : Hagi.Energy.tritEncode word = Hagi.Energy.tritEncode other := by
    omega
  have hscale : k.val = l.val := by omega
  apply Prod.ext
  · exact Fin.ext hscale
  · exact Hagi.Energy.tritEncode_injective htrit

/-- Шестнадцатибитное вложение инъективно на всём именованном
конечном семействе. -/
theorem dyadicBlock_injective :
    Function.Injective (fun p : DyadicScaleCode × (Fin 5 → Fin 3) =>
      dyadicBlock p.1 p.2) := by
  intro p q h
  apply dyadicPayload_injective
  exact congrArg (fun b : BitVec 16 => b.toFin.val) h

/-- Ни один равномерный пятнадцатибитный код не может различить все `255 * 3^5 = 61965`
пар масштаб/слово.  Это оптимальность фиксированной ширины только для этого семейства. -/
theorem dyadicBlock_fifteen_bit_impossible :
    ¬ ∃ f : DyadicScaleCode × (Fin 5 → Fin 3) → Fin (2 ^ 15),
      Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcard := Fintype.card_le_of_injective f hf
  norm_num [DyadicScaleCode, Fintype.card_fun] at hcard

/-- В частности, отбрасывание или усечение метаданных до нагрузки только из восьми бит
означает, что равномерный код не может представить это конечное семейство. -/
theorem dyadicBlock_eight_bit_impossible :
    ¬ ∃ f : DyadicScaleCode × (Fin 5 → Fin 3) → Fin (2 ^ 8),
      Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcard := Fintype.card_le_of_injective f hf
  norm_num [DyadicScaleCode, Fintype.card_fun] at hcard

/-- Невырожденный образец, содержащий положительную, отрицательную, среднюю и две
ветки нулей-заполнителей. -/
def knownSampleWord : Fin 5 → Fin 3 := ![2, 0, 1, 1, 1]

/-- Код масштаба, точный общий уровень которого равен одной четверти. -/
def knownSampleScale : DyadicScaleCode := ⟨31, by decide⟩

/-- Известный масштаб декодируется в точности в `1 / 4`. -/
theorem knownSampleScale_level : dyadicLevel knownSampleScale = 1 / 4 := by
  norm_num [dyadicLevel, knownSampleScale]

/-- Существующий пятиместный little-endian ординал известного слова. -/
theorem knownSample_trit_payload : Hagi.Energy.tritEncode knownSampleWord = 119 := by
  decide

/-- Комбинированная логическая нагрузка равна `119 + 32 * 256 = 8311`. -/
theorem knownSample_payload : dyadicPayload knownSampleScale knownSampleWord = 8311 := by
  norm_num [dyadicPayload, knownSampleScale, knownSample_trit_payload]

/-- Поточечное использование существующего декодера значений даёт точный вещественный вектор,
включая явные ветки среднего и нулей-заполнителей. -/
theorem knownSample_reconstruction :
    (fun i => ternaryValueDecode (dyadicLevel knownSampleScale) (knownSampleWord i)) =
      ![1 / 4, -1 / 4, 0, 0, 0] := by
  funext i
  fin_cases i <;>
    norm_num [ternaryValueDecode, dyadicLevel, knownSampleScale, knownSampleWord]

/-- Декодирование упакованного известного образца восстанавливает его точные значения общего уровня;
результат `Option` остаётся видимым, и никакой образец fallback не выдумывается. -/
theorem knownSample_decode_reconstruction :
    (dyadicBlockDecode (dyadicBlock knownSampleScale knownSampleWord)).map
      (fun p => fun i => ternaryValueDecode (dyadicLevel p.1) (p.2 i)) =
        some ![1 / 4, -1 / 4, 0, 0, 0] := by
  rw [dyadicBlockDecode_encode]
  exact congrArg some knownSample_reconstruction

/-- Эталонный счётчик, начисляющий 64 бита за каждый из пяти весов. -/
def reference64BitCounter : ℕ := 5 * 64

/-- Именованный эталонный счётчик равен 320 бит. -/
theorem reference64BitCounter_eq : reference64BitCounter = 320 := by
  norm_num [reference64BitCounter]

/-- Шестнадцатибитный блок меньше именованного эталонного счётчика; это
только сравнение внутри документированной эталонной модели ресурсов. -/
theorem sixteen_lt_reference64BitCounter : 16 < reference64BitCounter := by
  norm_num [reference64BitCounter]

end Hagi.Runtime


/-!
# Квантизация свёрнутых живых весов

Сертификат для фазы упаковки LiveDelta: когда принятые
низкоранговые блоки сворачиваются в базу и база
перквантизуется на троичной сетке, по-элементная ошибка
ограничена s/2 (для в-диапазоне элементов, qTern_error_in),
а суммарная квадратичная ошибка — n·m·(s/2)².

Вне-диапазонные (сатурированные) элементы исключены
гипотезой; их хвост учитывается отдельным насыщением
(satTail в Runtime.TernaryExact). Ничего о качестве модели
не утверждается — только арифметика квантизации.
-/

open Finset Real Matrix

namespace Hagi.Runtime

variable {m n r : Type} [Fintype m] [Fintype n] [Fintype r]

/-- Поточечная тернарная квантизация матрицы на сетке шага s. -/
noncomputable def quantMat (s : ℝ) (M : Matrix m n ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j => qTern s (M i j)

/-- Поточечная гарантия: в-диапазоне элементы матрицы
квантизуются с ошибкой ≤ s/2 (qTern_error_in). -/
theorem quantMat_entry (s : ℝ) (hs : 0 < s) (M : Matrix m n ℝ)
    (i : m) (j : n) (hin : ternInRange s (M i j)) :
    |M i j - quantMat s M i j| ≤ s / 2 :=
  qTern_error_in s (M i j) hs hin

/-- Суммарная квадратичная ошибка квантизации в-диапазонной
матрицы: ∑_{i,j} |M_ij − Q_ij|² ≤ (m·n)·(s/2)². -/
theorem quantMat_sq_bound (s : ℝ) (hs : 0 < s) (M : Matrix m n ℝ)
    (hin : ∀ i j, ternInRange s (M i j)) :
    ∑ i, ∑ j, (M i j - quantMat s M i j) ^ 2
      ≤ (Fintype.card m * Fintype.card n) * (s / 2) ^ 2 := by
  have hle : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ,
      (M i j - quantMat s M i j) ^ 2 ≤ (s / 2) ^ 2 := by
    intro i _ j _
    have h := quantMat_entry s hs M i j (hin i j)
    have e2 : (M i j - quantMat s M i j) ^ 2
        = |M i j - quantMat s M i j| ^ 2 := (sq_abs _).symm
    rw [e2, pow_two, pow_two]
    have hs2 : 0 ≤ s / 2 := by positivity
    exact mul_le_mul h h (abs_nonneg _) hs2
  calc ∑ i, ∑ j, (M i j - quantMat s M i j) ^ 2
      ≤ ∑ i, ∑ j ∈ Finset.univ, (s / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => hle i (Finset.mem_univ i) j (Finset.mem_univ j)
    _ = (Fintype.card m * Fintype.card n) * (s / 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ,
          Finset.sum_const, Finset.card_univ]
        ring

end Hagi.Runtime

/-! ## Оптимальный масштаб для фиксированных тернарных уровней

Код _best_mse_scale (`hagi/models/quantized.py`) перебирает кандидатов масштаба и берёт
минимум ошибки. Здесь доказано, что для фиксированных уровней оптимум выражается явно:
`sopt = Σqᵢwᵢ / Σqᵢ²`, а для уровней-знаков это среднее модулей активных весов. -/

open Finset SignType

namespace Hagi.Runtime

/-- **Ошибка квантования как парабола по масштабу.** `E(s) = Σ(wᵢ − qᵢ·s)² =
Σwᵢ² − 2s·Σqᵢwᵢ + s²·Σqᵢ²`. -/
theorem quant_error_parabola {ι : Type*} [Fintype ι] (w q : ι → ℝ) (s : ℝ) :
    ∑ i, (w i - q i * s) ^ 2
      = ∑ i, (w i) ^ 2 - 2 * s * (∑ i, q i * w i) + s ^ 2 * ∑ i, (q i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Оптимальный масштаб — стационарная точка наименьших квадратов.** При `Σqᵢ² > 0`
ошибка `E(s) = Σ (wᵢ − qᵢ·s)²` минимальна в `sopt = Σ qᵢwᵢ / Σ qᵢ²`; разница
`E(s) − E(sopt) = (Σqᵢ²)·(s − sopt)²`. -/
theorem quant_scale_least_squares {ι : Type*} [Fintype ι] (w q : ι → ℝ)
    (hq : 0 < ∑ j, (q j) ^ 2) (s : ℝ) :
    (∑ i, (w i - q i * s) ^ 2)
        - (∑ i, (w i - q i * ((∑ j, q j * w j) / ∑ j, (q j) ^ 2)) ^ 2)
      = (∑ j, (q j) ^ 2) * (s - (∑ j, q j * w j) / ∑ j, (q j) ^ 2) ^ 2 := by
  rw [quant_error_parabola, quant_error_parabola]
  field_simp [ne_of_gt hq]
  ring

/-- **Для уровней-знаков оптимум — среднее модулей активных весов.** Если все веса ненулевые
и `qᵢ = sign wᵢ`, то `Σqᵢwᵢ = Σ|wᵢ|` и `Σqᵢ² = n`, поэтому
`sopt = (Σ|wᵢ|)/n = mean|w|` — один из кандидатов _best_mse_scale. -/
theorem quant_scale_sign_is_mean_abs {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (h : ∀ i, w i ≠ 0) :
    (∑ j, (sign (w j) : ℝ) * w j) / ∑ j, ((sign (w j) : ℝ)) ^ 2
      = (∑ j, |w j|) / (Fintype.card ι : ℝ) := by
  have h1 : ∀ i, ((sign (w i) : ℝ)) ^ 2 = 1 := by
    intro i
    rcases lt_or_gt_of_ne (h i) with hl | hg
    · rw [sign_neg hl]; norm_num
    · rw [sign_pos hg]; norm_num
  have h2 : ∀ i, |w i| = (sign (w i) : ℝ) * w i := by
    intro i
    have hs := sign_mul_abs (w i)
    calc |w i| = ((sign (w i) : ℝ) ^ 2) * |w i| := by rw [h1 i, one_mul]
      _ = (sign (w i) : ℝ) * ((sign (w i) : ℝ) * |w i|) := by rw [pow_two]; exact mul_assoc _ _ _
      _ = (sign (w i) : ℝ) * w i := by rw [hs]
  simp_rw [h1, h2]
  simp

end Hagi.Runtime

/-! ## Необъяснённая доля одной стадии знакового квантования -/

open Finset
open SignType

namespace Hagi.Runtime

/-- **Одна стадия знакового квантования оставляет дефект Коши–Буняковского.** Для ненулевых
весов `w` и оптимального масштаба при уровнях-знаках отношение остаточной ошибки к исходной
равно `1 − (Σ|wᵢ|)² / (n·Σwᵢ²)`. Это доля дисперсии, не объясняемая знаковым предиктором:
она равна нулю, только если все `|wᵢ|` равны, и стремится к единице для тяжёлых весов. -/
theorem quant_sign_stage_unexplained {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (h : ∀ i, w i ≠ 0) :
    (∑ i, (w i - (sign (w i) : ℝ) * ((∑ j, |w j|) / Fintype.card ι)) ^ 2)
        / (∑ i, (w i) ^ 2)
      = 1 - (∑ i, |w i|) ^ 2 / ((Fintype.card ι : ℝ) * ∑ i, (w i) ^ 2) := by
  have hsign1 : ∀ i, ((sign (w i) : ℝ)) ^ 2 = 1 := by
    intro i
    rcases lt_or_gt_of_ne (h i) with hl | hg
    · rw [sign_neg hl]; norm_num
    · rw [sign_pos hg]; norm_num
  have habs : ∀ i, (sign (w i) : ℝ) * w i = |w i| := by
    intro i
    have hs := sign_mul_abs (w i)
    calc (sign (w i) : ℝ) * w i = (sign (w i) : ℝ) * ((sign (w i) : ℝ) * |w i|) := by rw [hs]
      _ = ((sign (w i) : ℝ) ^ 2) * |w i| := by rw [pow_two]; exact (mul_assoc ((sign (w i) : ℝ)) ((sign (w i) : ℝ)) |w i|).symm
      _ = |w i| := by rw [hsign1 i, one_mul]
  have hS : ∑ i, (sign (w i) : ℝ) * w i = ∑ i, |w i| := by
    apply Finset.sum_congr rfl; intro i _; exact habs i
  have hQ : ∑ i, ((sign (w i) : ℝ)) ^ 2 = Fintype.card ι := by
    simp [hsign1]
  have hE0 : 0 < ∑ i, (w i) ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_ne_zero (h i)) Finset.univ_nonempty
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [quant_error_parabola]
  simp_rw [hS, hQ]
  field_simp [ne_of_gt hE0, hn]
  ring

/-- **Остаточная ошибка не превосходит исходную.** Доля `1 − (Σ|wᵢ|)²/(n·Σwᵢ²)` лежит
в `[0, 1]` — это неравенство Коши–Буняковского для вектора единиц и вектора модулей. -/
theorem quant_sign_stage_unexplained_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (h : ∀ i, w i ≠ 0) :
    0 ≤ 1 - (∑ i, |w i|) ^ 2 / ((Fintype.card ι : ℝ) * ∑ i, (w i) ^ 2) := by
  have hE0 : 0 < ∑ i, (w i) ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_ne_zero (h i)) Finset.univ_nonempty
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcs : (∑ i, |w i|) ^ 2 ≤ ((Fintype.card ι : ℝ)) * ∑ i, (w i) ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ, ((1 : ℝ) * |w i|) = ∑ i, |w i| := by
      apply Finset.sum_congr rfl; intro i _; exact one_mul _
    have h2 : (∑ _i : ι, ((1 : ℝ)) ^ 2) = (Fintype.card ι : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun (_ : ι) => (1 : ℝ)) (fun i => |w i|)
    rw [h1, h2] at this
    have hsq : ∑ i, |w i| ^ 2 = ∑ i, (w i) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; exact sq_abs (w i)
    rw [hsq] at this
    exact this
  have : (∑ i, |w i|) ^ 2 / ((Fintype.card ι : ℝ) * ∑ i, (w i) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hcs
  linarith

end Hagi.Runtime
