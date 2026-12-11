/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Budget.BitAlloc

/-!
# BitAllocTermination — цикл жадного обмена
ЗАВЕРШАЕТСЯ

`BitAlloc.two_layer_equalize` доказано, что балансировка не вредит, а
`imbalance_yields_gain` доказано, что нарушение фактора 2 строго
улучшает; завершаемость — не конструкция, а аргумент конечности.

Аргумент завершаемости не требует потенциальной функции
на действительных числах: при ФИКСИРОВАННОМ общем бюджете B пространство
распределений КОНЕЧНО (каждая запись ≤ B, поэтому распределения живут
в (Fin (B+1))^n), а строго улучшающая цепочка
инъективно отображается в конечное множество — невозможно.

* `error_chain_descends` — строго улучшающие цепочки имеют
строго убывающие ошибки на ЛЮБЫХ двух упорядоченных моментах;
* `improving_chain_injective` — такая цепочка никогда не повторяет
распределение;
* `no_infinite_improving_chain` — ГЛАВНЫЙ РЕЗУЛЬТАТ О ЗАВЕРШАЕМОСТИ:
не существует бесконечной строго улучшающей последовательности
распределений с фиксированным бюджетом; любой жадный цикл, который делает
только строго улучшающие переносы, должен остановиться, и в точке остановки
`stable_factor_two` сертифицирует баланс фактора 2.
-/

open scoped BigOperators

namespace Hagi.Budget

/-- При общем бюджете B каждая запись распределения не превосходит
B (один слой не может вместить больше, чем весь
бюджет). -/
theorem alloc_entry_le {n : ℕ} (f : Fin n → ℕ) (B : ℕ)
    (hsum : ∑ i, f i = B) (i : Fin n) : f i ≤ B := by
  have := Finset.single_le_sum (f := f)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hsum] at this
  exact this

/-- **Ошибки убывают вдоль всей цепочки**: строгое
пошаговое убывание компонуется в строгое убывание между любыми двумя
упорядоченными моментами. -/
theorem error_chain_descends {n : ℕ} (c : Fin n → ℝ)
    (seq : ℕ → (Fin n → ℕ))
    (hdec : ∀ t, totalError c (seq (t + 1)) < totalError c (seq t))
    (m k : ℕ) (hmk : m < k) :
    totalError c (seq k) < totalError c (seq m) := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_or_ge m k with hlt | hge
      · have hk := hdec k
        linarith [ih hlt]
      · have heq : m = k := by omega
        rw [heq]
        exact hdec k

/-- **Строго улучшающая цепочка никогда не повторяет
распределение**: строго убывающие ошибки разделяют любые два
различных момента (равные распределения имели бы равную ошибку). -/
theorem improving_chain_injective {n : ℕ} (c : Fin n → ℝ)
    (seq : ℕ → (Fin n → ℕ))
    (hdec : ∀ t, totalError c (seq (t + 1)) < totalError c (seq t)) :
    Function.Injective seq := by
  intro t t' h
  by_contra hne
  rcases lt_trichotomy t t' with hlt | heq | hlt
  · have h1 := error_chain_descends c seq hdec t t' hlt
    rw [h] at h1
    exact lt_irrefl _ h1
  · exact hne heq
  · have h1 := error_chain_descends c seq hdec t' t hlt
    rw [← h] at h1
    exact lt_irrefl _ h1

/-- **ГЛАВНЫЙ РЕЗУЛЬТАТ О ЗАВЕРШАЕМОСТИ**: не существует бесконечной
строго улучшающей последовательности распределений битов с фиксированным
бюджетом. Любой жадный цикл, который выполняет только строго улучшающие
переносы, должен дойти до точки без выигрыша — там
`stable_factor_two` сертифицирует баланс фактора 2.

Доказательство: каждое распределение отображается в конечный тип
(Fin (B+1))^n (записи ограничены бюджетом), улучшающая
цепочка инъективна, а первые N+1 образов попарно
различны — N+1 различных элементов конечного типа размера
(B+1)^n, противоречие при N ≥ (B+1)^n.
-/
theorem no_infinite_improving_chain {n : ℕ} (c : Fin n → ℝ)
    (B : ℕ) (seq : ℕ → (Fin n → ℕ))
    (hsum : ∀ t, ∑ i, seq t i = B)
    (hdec : ∀ t, totalError c (seq (t + 1)) < totalError c (seq t)) :
    False := by
  -- encode each allocation into the finite pi type
  -- (entries bounded by the budget via alloc_entry_le)
  have henc : ∀ t : ℕ, ∀ i : Fin n,
      (⟨seq t i, Nat.lt_succ_of_le
        (alloc_entry_le (seq t) B (hsum t) i)⟩ : Fin (B + 1))
      = (⟨seq t i, Nat.lt_succ_of_le
        (alloc_entry_le (seq t) B (hsum t) i)⟩ : Fin (B + 1)) :=
    fun t i => rfl
  -- the encoded chain is injective: equal encodings give
  -- equal entries (Fin.ext), and the raw chain is injective
  have hcodeinj : ∀ t t' : ℕ,
      (∀ i : Fin n,
        (⟨seq t i, Nat.lt_succ_of_le
          (alloc_entry_le (seq t) B (hsum t) i)⟩ : Fin (B + 1))
        = (⟨seq t' i, Nat.lt_succ_of_le
          (alloc_entry_le (seq t') B (hsum t') i)⟩ : Fin (B + 1)))
      → seq t = seq t' := by
    intro t t' hall
    funext i
    exact congrArg Fin.val (hall i)
  -- injective ℕ-chain into the Fintype is impossible
  set g : ℕ → (Fin n → Fin (B + 1)) := fun t i =>
    ⟨seq t i, Nat.lt_succ_of_le
      (alloc_entry_le (seq t) B (hsum t) i)⟩ with hg
  have hinj : Function.Injective g := by
    intro t t' h
    by_contra hne
    have hinj' := improving_chain_injective c seq hdec
    exact hne (hinj' (hcodeinj t t' (funext_iff.mp h)))
  let N := Fintype.card (Fin n → Fin (B + 1))
  have hset : ((Finset.range (N + 1)).image g).card = N + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ hab
      exact hinj hab
  have hle : ((Finset.range (N + 1)).image g).card
      ≤ Fintype.card (Fin n → Fin (B + 1)) :=
    Finset.card_le_univ _
  omega


end Hagi.Budget
