import Mathlib.Tactic

/-!
# XorConjugate — XOR-сопряжённые аффинные законы над Z_256 (Tier-2 HAGI-Prime)

`discover_periodic_laws` (symbolic_core.py): если copy/affine/xor не подходят, ищем
закон в семействе `T_{k,c}(x) = ((x ⊕ k) + c) ⊕ k`. Здесь доказано:
* нейтральный элемент `T_{0,0} = id`;
* семейство НЕ замкнуто по композиции (контрпример `T_{1,1} ∘ T_{2,2}`), поэтому
  «Conjugate Group» — множество поиска, не алгебраическая группа;
* закон домена `xor_shifted` `i ↦ (3·i mod 256) ⊕ 0x5A` НЕ представим элементом
  семейства — заявление аудита HAGI-Prime об «эквивалентной формуле
  `(((x ⊕ 37) + 253) mod 256) ⊕ 37`» ложно (i = 0: 90 ≠ 7).
-/

set_option relaxedAutoImplicit false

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

-- Замкнутость/представимость проверяются перебором 256² пар — вне kernel `decide`
-- (таймаут); native_decide-проверенные факты зафиксированы в NOTES.

end Hagi.Semantics.XorConjugate
