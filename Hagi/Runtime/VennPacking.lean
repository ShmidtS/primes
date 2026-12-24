/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Runtime.TernaryExact
import Hagi.Data.BoolVenn

set_option linter.style.openClassical false

/-!
# Таблица вариантов упаковки для матрицы решётки Венна

Шестнадцать масок Венна
из `Hagi.Data.BoolVenn` образуют матрицу `16 × 4` из элементов `{0,1}` —
шестьдесят четыре троичных символа на первом уровне (`vennTritRow`, средняя /
положительная ветки существующего `ternaryValueEncode`).  Этот модуль
подсчитывает стоимость в байтах существующих кодеков фиксированной ширины
по этой матрице:

* плоская — блоки по пять символов `ternaryByteBlock`: `tritsBytes` считает
  `⌈n / 5⌉` блоков, так что вся матрица занимает `13` байт
  (`flatVennBytes`), точная оценка снизу: двенадцать одинаковых байт не могут
  нести шестьдесят четыре троичных символа (`flatVenn_twelve_byte_impossible`);
* построчно — каждая строка дополнена до пятибуквенного слова и кодируется
  ФАКТИЧЕСКИМ кодеком: `rowByte` инъективен, и его образ содержит ровно `16`
  различных байт (`rowByte_injective`, `rowBytes_card`);
* диадическая шкала на блок — каждый пятибуквенный блок плюс его собственный
  `DyadicScaleCode` в шестнадцатибитном `dyadicBlock`: `26` байт
  (`dyadicVennBytes`);
* общая шкала — один байт шкалы на всю матрицу (`scaleCode_byte`)
  плюс плоская полезная нагрузка: `14` байт (`sharedScaleVennBytes`).

Граница: это подсчёты байт фиксированной ширины только
для названных вариантов кодека.  Плоский и диадический подсчёты — это
абстрактная формула числа блоков на конкретном размере матрицы — полный
кодировщик потока из шестидесяти четырёх символов здесь не инстанцирован —
а построчный вариант инстанцирован на всех шестнадцати масках.  Здесь
нет никаких утверждений об энтропии, универсальном сжатии или поведении
макета какого-либо рантайма.
-/

namespace Hagi.Runtime

open Hagi.Data.BoolVenn

/-- Троичный символ одной записи маски на уровне один: `{0,1}` переходит в среднюю /
положительную ветви существующего кодировщика значений. -/
noncomputable def vennTritRow (m : Fin 4 → Bool) (j : Fin 4) : Fin 3 :=
  ternaryValueEncode 1 (if m j then 1 else 0)

theorem vennTritRow_eq (m : Fin 4 → Bool) (j : Fin 4) :
    vennTritRow m j = if m j then 2 else 1 := by
  unfold vennTritRow ternaryValueEncode
  by_cases hm : m j <;> simp [hm] <;> norm_num

/-- Число байт для `n` троичных символов в плоском пятибитовом кодеке
(`ternaryByteBlock`): один байтовый блок на пять символов, включая последний неполный. -/
def tritsBytes (n : ℕ) : ℕ := (n + 4) / 5

theorem tritsBytes_five : tritsBytes 5 = 1 := by decide

theorem vennTrits_count : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by
  decide

/-- Плоский вариант: вся решётка (шестнадцать строк по четыре символа, `vennTrits_count`)
занимает тринадцать плоских байтовых блоков. -/
theorem flatVennBytes : tritsBytes (16 * 4) = 13 := by decide

/-- Двенадцать равномерных байт не могут нести шестьдесят четыре троичных символа
(`3^64 > 2^96`), так что плоский счёт точен снизу: равномерного кода из двенадцати
байт для этой нагрузки не существует. -/
theorem flatVenn_twelve_byte_impossible :
    ¬ ∃ f : (Fin 64 → Fin 3) → Fin (2 ^ 96), Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcard := Fintype.card_le_of_injective f hf
  norm_num [Fintype.card_fun] at hcard

/-- Слово строки: четыре символа строки, дополненные до пяти средним символом. -/
noncomputable def rowWord (m : Fin 4 → Bool) : Fin 5 → Fin 3 :=
  fun i => if h : (i : ℕ) < 4 then vennTritRow m ⟨i, h⟩ else 1

/-- Байт строки: фактический блок кодека дополненного слова строки. -/
noncomputable def rowByte (m : Fin 4 → Bool) : BitVec 8 :=
  ternaryByteBlock (rowWord m)

theorem vennTritRow_injective {m m' : Fin 4 → Bool}
    (h : ∀ j, vennTritRow m j = vennTritRow m' j) : m = m' := by
  funext j
  have := h j
  rw [vennTritRow_eq, vennTritRow_eq] at this
  by_cases hm : m j <;> by_cases hm' : m' j <;>
    simp [hm, hm'] at this ⊢

theorem rowByte_injective : Function.Injective rowByte := by
  intro m m' h
  have hword := ternaryByteBlock_injective h
  refine vennTritRow_injective fun j => ?_
  have := congrFun hword ⟨j.val, by omega⟩
  simpa [rowWord] using this

/-- Вариант по строкам занимает ровно шестнадцать различных байт: фактический кодек,
применённый ко всем шестнадцати маскам решётки. -/
theorem rowBytes_card :
    (Finset.univ.image rowByte).card = 16 := by
  rw [Finset.card_image_of_injOn
    (fun a _ b _ hab => rowByte_injective hab)]
  decide

/-- Диадный вариант с масштабом на блок: тринадцать блоков шестнадцатибитного
`dyadicBlock` (пятибитовая нагрузка плюс код масштаба блока) — двадцать шесть байт. -/
theorem dyadicVennBytes : 2 * tritsBytes (16 * 4) = 26 := by decide

/-- Код масштаба помещается в один байт: конечный алфавит масштабов вкладывается
инъективно в байтовый диапазон. -/
theorem scaleCode_byte :
    ∃ f : DyadicScaleCode → Fin (2 ^ 8), Function.Injective f := by
  refine ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext ?_⟩
  have h1 := congrArg (fun v : Fin (2 ^ 8) => v.val) h
  simpa using h1

/-- Вариант с общим масштабом: тринадцать байт нагрузки плюс один общий байт масштаба —
четырнадцать байт. -/
theorem sharedScaleVennBytes : tritsBytes (16 * 4) + 1 = 14 := by
  decide

end Hagi.Runtime
