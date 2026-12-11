/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Batteries.Data.BitVec.Lemmas
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
Конечные каналы со связанным XOR на сырых булевых плоскостях. Необязательная
операция без изменения и маски, связанные с якорем, задают настоящие атомарные
события. Нормализованное распределение на масках переводит каждый вход через эти события. Сохранение
равномерного закона не означает ни равномерности эмпирических данных, ни перемешивания цепочки.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Probability.LinkedFlip

/-- Сырое булево семейство; его конечный индекс предоставляет любую выбранную геометрию. -/
abbrev Plane (I : Type*) := I → Bool

-- Mathlib has no automatic Bool or pointwise Xor instances here.
local instance : XorOp Bool := ⟨Bool.xor⟩
local instance : Zero Bool := ⟨false⟩
local instance : LawfulXor Bool where
  xor_assoc := Bool.xor_assoc
  xor_self := Bool.xor_self
  xor_zero := Bool.xor_false
  xor_comm := Bool.xor_comm

local instance {I : Type*} : XorOp (I → Bool) := ⟨fun x y i => x i ^^^ y i⟩
local instance {I : Type*} : LawfulXor (I → Bool) where
  xor_assoc x y z := funext fun i => Bool.xor_assoc (x i) (y i) (z i)
  xor_self x := funext fun i => Bool.xor_self (x i)
  xor_zero x := funext fun i => Bool.xor_false (x i)
  xor_comm x y := funext fun i => Bool.xor_comm (x i) (y i)

/-- Поточечный булев XOR на сырой плоскости. -/
def flip {I : Type*} (x m : Plane I) : Plane I := fun i => Bool.xor (x i) (m i)

theorem flip_comm {I : Type*} (x m : Plane I) : flip x m = flip m x := by
  exact xor_comm x m

/-- Применение одной и той же маски дважды восстанавливает вход. -/
theorem flip_flip {I : Type*} (x m : Plane I) : flip (flip x m) m = x := by
  funext i
  simp [flip]

/-- Маска тождественного преобразования — явное событие, ничего не меняющее. -/
def zeroMask (I : Type*) : Plane I := fun _ => false

theorem flip_zero {I : Type*} (x : Plane I) : flip x (zeroMask I) = x := by
  funext i
  simp [flip, zeroMask]

section Support

variable {I : Type*} [Fintype I]

/-- Конечный носитель булевой маски. -/
noncomputable def support (m : Plane I) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => m i)

/-- Конечное число координат, различающихся между двумя плоскостями. -/
noncomputable def changedCount (x y : Plane I) : ℕ :=
  (Finset.univ.filter (fun i => x i != y i)).card

/-- Изменённые под действием маски координаты — в точности её носитель. -/
theorem changedCount_flip (x m : Plane I) :
    changedCount x (flip x m) = (support m).card := by
  unfold changedCount support flip
  congr 1
  ext i
  cases hx : x i <;> cases hm : m i <;> simp [hm]

/-- Вне носителя атомарное событие оставляет входной бит неизменным. -/
theorem flip_outside_support (x m : Plane I) {i : I} (hi : i ∉ support m) :
    flip x m i = x i := by
  cases hm : m i
  · simp [flip, hm]
  · exfalso
    exact hi (by simp [support, hm])

/-- Маска, содержащая якорь и заданных связанных с ним соседей. -/
noncomputable def linkedMask {I : Type*} [DecidableEq I]
    (neighbors : I → Finset I) (a : I) : Plane I :=
  fun i => decide (i = a ∨ i ∈ neighbors a)

/-- Необязательная операция без изменения или одно настоящее событие, связанное с якорем. -/
noncomputable def eventMask {I : Type*} [DecidableEq I]
    (neighbors : I → Finset I) (event : Option I) : Plane I :=
  match event with
  | none => zeroMask I
  | some a => linkedMask neighbors a

theorem linkedMask_anchor {I : Type*} [DecidableEq I]
    (neighbors : I → Finset I) (a : I) : linkedMask neighbors a a = true := by
  simp [linkedMask]

theorem linkedMask_neighbor {I : Type*} [DecidableEq I]
    (neighbors : I → Finset I) {a i : I}
    (hi : i ∈ neighbors a) : linkedMask neighbors a i = true := by
  simp [linkedMask, hi]

/-- Каждое событие, связанное с якорем, меняет свой якорь при любом входном бите. -/
theorem flip_linkedMask_anchor_ne {I : Type*} [DecidableEq I]
    (neighbors : I → Finset I) (x : Plane I) (a : I) :
    flip x (linkedMask neighbors a) a ≠ x a := by
  cases hx : x a <;> simp [flip, linkedMask, hx]

/-- Каждая заданная связанная координата меняется в том же атомарном событии. -/
theorem flip_linkedMask_neighbor_ne {I : Type*} [DecidableEq I]
    (neighbors : I → Finset I) (x : Plane I) {a i : I}
    (hi : i ∈ neighbors a) : flip x (linkedMask neighbors a) i ≠ x i := by
  cases hx : x i <;> simp [flip, linkedMask, hi, hx]

/-- Носитель связанной маски — в точности объединение якоря и соседей;
дубликаты естественно схлопываются конечным множеством. -/
theorem support_linkedMask {I : Type*} [Fintype I] [DecidableEq I]
    (neighbors : I → Finset I) (a : I) :
    support (linkedMask neighbors a) = {a} ∪ neighbors a := by
  ext i
  simp [support, linkedMask]

theorem support_linkedMask_card_le {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (neighbors : I → Finset I)
    (hbound : ∀ a, (neighbors a).card ≤ k) (a : I) :
    (support (linkedMask neighbors a)).card ≤ k + 1 := by
  rw [support_linkedMask]
  calc
    ({a} ∪ neighbors a).card ≤ ({a} : Finset I).card + (neighbors a).card :=
      Finset.card_union_le _ _
    _ = 1 + (neighbors a).card := by simp
    _ ≤ 1 + k := Nat.add_le_add_left (hbound a) 1
    _ = k + 1 := Nat.add_comm _ _

theorem changedCount_linkedMask_le {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (neighbors : I → Finset I)
    (hbound : ∀ a, (neighbors a).card ≤ k) (x : Plane I) (a : I) :
    changedCount x (flip x (linkedMask neighbors a)) ≤ k + 1 := by
  rw [changedCount_flip]
  exact support_linkedMask_card_le neighbors hbound a

/-- Включая явную операцию без изменения, каждое событие меняет не более k+1 битов. -/
theorem changedCount_eventMask_le {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (neighbors : I → Finset I)
    (hbound : ∀ a, (neighbors a).card ≤ k) (x : Plane I) (event : Option I) :
    changedCount x (flip x (eventMask neighbors event)) ≤ k + 1 := by
  cases event with
  | none =>
      simp [eventMask, zeroMask, changedCount, flip]
  | some a =>
      exact changedCount_linkedMask_le neighbors hbound x a

/-- Мощность общей конечной булевой плоскости; пустые индексы имеют одно состояние. -/
theorem card_plane (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (Plane I) = 2 ^ Fintype.card I := by
  simp only [Plane, Fintype.card_fun, Fintype.card_bool]

end Support

section ByteView

/-- Точно ограниченная строка сырых байтов, а не утверждение о встроенных тензорах. -/
abbrev ByteRows (T : ℕ) := Fin T → BitVec 8

/-- Булева версия ограниченной байтовой строки с битовой индексацией. -/
abbrev BytePlane (T : ℕ) := Fin T → Fin 8 → Bool

/-- Преобразует каждую восьмибитную булеву строку в байт без потери информации. -/
def encodeBytePlane {T : ℕ} (p : BytePlane T) : ByteRows T :=
  fun t => BitVec.ofFnLE (p t)

/-- Представляет каждый байт как восемь его индексированных булевых битов. -/
def decodeByteRows {T : ℕ} (bytes : ByteRows T) : BytePlane T :=
  fun t b => (bytes t).getLsb b

theorem decodeByteRows_encodeBytePlane {T : ℕ} (p : BytePlane T) :
    decodeByteRows (encodeBytePlane p) = p := by
  funext t b
  simp [decodeByteRows, encodeBytePlane]

theorem encodeBytePlane_decodeByteRows {T : ℕ} (bytes : ByteRows T) :
    encodeBytePlane (decodeByteRows bytes) = bytes := by
  funext t
  ext b
  simp [decodeByteRows, encodeBytePlane]

/-- Логическая мощность ограниченного представления сырых битов. -/
theorem card_bytePlane (T : ℕ) : Fintype.card (BytePlane T) = 2 ^ (8 * T) := by
  simp only [BytePlane, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, ← Nat.pow_mul]

end ByteView

section Channel

variable {I : Type*} [DecidableEq I]

/-- Нормализованный конечный канал связанного шума. Общий закон событий
сначала переносится на обычный закон масок; это не независимая порча битов,
действующая на каждый бит по отдельности. -/
noncomputable def linkedChannel (neighbors : I → Finset I)
    (ν : PMF (Option I)) (x : Plane I) : PMF (Plane I) :=
  (ν.map (eventMask neighbors)).map (flip x)

/-- Точный элемент стохастического ядра связанных переворотов. -/
theorem linkedChannel_apply (neighbors : I → Finset I)
    (ν : PMF (Option I)) (x y : Plane I) :
    linkedChannel neighbors ν x y =
      (ν.map (eventMask neighbors)) (x ^^^ y) := by
  classical
  rw [linkedChannel, PMF.map_apply]
  calc
    (∑' m, if y = x ^^^ m then (ν.map (eventMask neighbors)) m else 0) =
        (if y = x ^^^ (x ^^^ y) then (ν.map (eventMask neighbors)) (x ^^^ y)
          else 0) := by
      apply tsum_eq_single
      intro m hm
      have hne : y ≠ x ^^^ m := by
        intro heq
        apply hm
        have h := congrArg (fun z => x ^^^ z) heq
        simpa using h.symm
      simp [hne]
    _ = (ν.map (eventMask neighbors)) (x ^^^ y) := by simp

/-- Симметрия ядра не требует гипотезы симметрии отношения соседства. -/
theorem linkedChannel_comm (neighbors : I → Finset I)
    (ν : PMF (Option I)) (x y : Plane I) :
    linkedChannel neighbors ν x y = linkedChannel neighbors ν y x := by
  rw [linkedChannel_apply, linkedChannel_apply, xor_comm x y]

/-- Событие без изменения, выбранное с вероятностью один, — это тождественный канал. -/
theorem linkedChannel_pure_none (neighbors : I → Finset I) (x : Plane I) :
    linkedChannel neighbors (PMF.pure none) x = PMF.pure x := by
  simp only [linkedChannel, eventMask, PMF.pure_map, flip_zero]

/-- Событие-точечная масса для якоря даёт в точности этот атомарный связанный переворот. -/
theorem linkedChannel_pure_some (neighbors : I → Finset I) (x : Plane I) (a : I) :
    linkedChannel neighbors (PMF.pure (some a)) x =
      PMF.pure (flip x (linkedMask neighbors a)) := by
  simp only [linkedChannel, eventMask, PMF.pure_map]

end Channel

section Uniform

/-- Равномерная вероятность на конечном непустом носителе. -/
noncomputable def uniformPlane (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    have hcard : (Fintype.card α : ENNReal) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos).ne'
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hcard (by simp))

/-- Равномерная конечная плоскость остаётся равномерной после шума со связанным XOR.
Это лишь стационарность, а не достижение равномерности из произвольных данных. -/
theorem uniformPlane_bind {I : Type*} [Fintype I] [DecidableEq I]
    (neighbors : I → Finset I) (ν : PMF (Option I)) :
    (uniformPlane (Plane I)).bind (linkedChannel neighbors ν) = uniformPlane (Plane I) := by
  classical
  apply PMF.ext
  intro y
  have hsum : ∑ m, (ν.map (eventMask neighbors)) m = 1 := by
    simpa only [tsum_fintype] using PMF.tsum_coe (ν.map (eventMask neighbors))
  rw [PMF.bind_apply, tsum_fintype]
  simp only [uniformPlane, PMF.ofFintype_apply, linkedChannel_apply]
  rw [← Finset.mul_sum]
  calc
    (Fintype.card (Plane I) : ENNReal)⁻¹ *
        ∑ x, (ν.map (eventMask neighbors)) (x ^^^ y) =
      (Fintype.card (Plane I) : ENNReal)⁻¹ *
        ∑ m, (ν.map (eventMask neighbors)) m := by
        congr 1
        apply Fintype.sum_equiv (Equiv.xor y)
        intro x
        rw [Equiv.xor_apply, xor_comm x y]
    _ = (Fintype.card (Plane I) : ENNReal)⁻¹ := by
      rw [hsum, mul_one]

end Uniform

end Hagi.Probability.LinkedFlip
