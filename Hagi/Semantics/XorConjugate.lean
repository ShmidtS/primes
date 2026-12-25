import Mathlib.Tactic

/-!
# XorConjugate — XOR-сопряжённые аффинные законы над Z_256 (Tier-2 HAGI-Prime)

Семейство `T_{k,c}(x) = ((x ⊕ k) + c) ⊕ k` — XOR-сопряжённые аффинные законы над
байтами (гипотеза Tier-2, P2-41). Ранее здесь стояла ссылка на
`symbolic_core.py: discover_periodic_laws` — такого кода в HAGI_v2 нет;
реестр законов ведёт `hagi/data/law_critique.py`. Теоремы ниже — о самой
конструкции `T_{k,c}` и от кода не зависят. Здесь доказано:
* нейтральный элемент `T_{0,0} = id`;
* семейство НЕ замкнуто по композиции (контрпример `T_{1,1} ∘ T_{2,2}`), поэтому
  «Conjugate Group» — множество поиска, не алгебраическая группа;
* закон домена `xor_shifted` `i ↦ (3·i mod 256) ⊕ 0x5A` НЕ представим элементом
  семейства — заявление аудита HAGI-Prime об «эквивалентной формуле
  `(((x ⊕ 37) + 253) mod 256) ⊕ 37`» ложно (i = 0: 90 ≠ 7).
-/


namespace Hagi.Semantics.XorConjugate

local notation:50 a " ⊕ " b => Nat.xor a b

/-- Трансформация семейства: `T_{k,c}(x) = ((x ⊕ k) + c) ⊕ k` над байтами. -/
def T (k c : Fin 256) (x : Fin 256) : Fin 256 :=
  ⟨((((x.val ⊕ k.val) + c.val) % 256) ⊕ k.val), by
    have e : (2 : ℕ) ^ 8 = 256 := by norm_num
    have h : (((x.val ⊕ k.val) + c.val) % 256) < (2 : ℕ) ^ 8 := by
      rw [e]; exact Nat.mod_lt _ (by norm_num)
    have hk : (k.val : ℕ) < (2 : ℕ) ^ 8 := by rw [e]; exact k.isLt
    exact Nat.xor_lt_two_pow h hk⟩

/-- Нейтральный элемент: `k = 0`, `c = 0`. -/
theorem T_id (x : Fin 256) : T 0 0 x = x := by
  apply Fin.ext; simp [T]

/-- Заявленная в аудите формула `T_{37,253}` закону `i ↦ (3·i mod 256) ⊕ 0x5A` не равна:
при i = 0 она даёт 7, закон — 90. -/
theorem T_37_253_ne_xor_shifted :
    (T 37 253 0).val = 7 ∧ (((3 * (0 : Fin 256).val) % 256) ⊕ 90) = 90 := by
  decide

/-! ## Незамкнутость по композиции — доказано в ядре

Раньше факт был только комментарием («проверено перебором вне ядра»). Здесь
он теорема: ядро само перебирает все 256² пар `(k, c)` и убеждается, что
ни одна не совпадает с композицией в трёх точках `0, 1, 2`. Без
`native_decide`; доверенная база не растёт. Метод — Španěl,
*To recognize one, we must count to two*: конечный сертификат проверяется
целиком, а не «по частям вне ядра». -/

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-- Композиция-контрпример `T_{1,1} ∘ T_{2,2}`. -/
def comp (x : Fin 256) : Fin 256 := T 1 1 (T 2 2 x)

/-- Значения композиции в точках `0, 1, 2` — `9, 6, 3` (ядро). -/
theorem comp_zero_one_two :
    (comp 0).val = 9 ∧ (comp 1).val = 6 ∧ (comp 2).val = 3 := by decide

/-- **Срез (проверен ядром, все 256² пар):** ни одна пара `(k, c)` не даёт
`T_{k,c}(0) = 9`, `T_{k,c}(1) = 6`, `T_{k,c}(2) = 3` одновременно. Трёх точек
достаточно, чтобы отбросить всё семейство. -/
theorem slice_three_points :
    ¬ ∃ k c : Fin 256, (T k c 0).val = 9 ∧ (T k c 1).val = 6 ∧ (T k c 2).val = 3 := by
  decide

/-- **Незамкнутость семейства `T` по композиции.**
Не существует `k c`, для которых `T_{k,c} = T_{1,1} ∘ T_{2,2}` всюду. -/
theorem not_closed_under_composition :
    ¬ ∃ k c : Fin 256, ∀ x, T k c x = comp x := by
  rintro ⟨k, c, h⟩
  obtain ⟨h0, h1, h2⟩ := comp_zero_one_two
  refine slice_three_points ⟨k, c, ?_, ?_, ?_⟩
  · rw [← h0]; exact congrArg Fin.val (h 0)
  · rw [← h1]; exact congrArg Fin.val (h 1)
  · rw [← h2]; exact congrArg Fin.val (h 2)

/-- **Все 256 пар `(k, 0)` — одна функция, тождественная.** `T_{k,0}(x) = x` при любом
`k`: параметризация `(k, c)` вырождена на оси `c = 0`. Численно: всего 10924 различных
функций на 65536 пар; размеры классов — степени двойки. -/
theorem T_c_zero_is_id (k : Fin 256) (x : Fin 256) : T k 0 x = x := by
  apply Fin.ext
  have hx : x.val < 2 ^ 8 := by omega
  have hk : k.val < 2 ^ 8 := by omega
  have hxk : Nat.xor x.val k.val < 256 := by
    have := Nat.xor_lt_two_pow (n := 8) hx hk
    omega
  simp only [T, Fin.val_zero, Nat.add_zero]
  rw [Nat.mod_eq_of_lt hxk]
  calc Nat.xor (Nat.xor x.val k.val) k.val
      = Nat.xor x.val (Nat.xor k.val k.val) := Nat.xor_assoc x.val k.val k.val
    _ = Nat.xor x.val 0 := by rw [show Nat.xor k.val k.val = 0 from Nat.xor_self k.val]
    _ = x.val := Nat.xor_zero x.val

/-- **256 пар задают одну функцию.** -/
theorem c_zero_collapses : ∀ k k' : Fin 256, T k 0 = T k' 0 := by
  intro k k'
  funext x
  rw [T_c_zero_is_id k, T_c_zero_is_id k']

end Hagi.Semantics.XorConjugate
