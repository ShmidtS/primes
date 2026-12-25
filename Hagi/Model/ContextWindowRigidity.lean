import Mathlib

namespace Hagi.Model

/-! ## Жёсткость окна контекста: что определяется поведением

В коде (`optimal_lm.py:731–759`) окно `k` — число последних байтов, которые модель
видит; `k` сохраняется в чекпоинт (`unified.py:3221`) как данные. Вопрос: определяется
ли `k` поведением? Точный ответ для модели `windowFn k φ = φ ∘ (последние k)`:

* `windowFn_eq_of_short`: на входах длины `≤ k` окно ничего не отбрасывает.
* `narrow_glues`: узкое окно `k'` не различает входы, совпадающие в последних `k'`.
* `wide_separates`: широкое окно `k` различает их, если `φ` различает полные входы.

Вместе: наблюдатель с входами длины `≤ k'` не может восстановить `k > k'`; `k`
определяется поведением только на входах длины `≥ k`. Численно: `k' = 2`, `k = 4`,
xor — окна неразличимы на длинах ≤ 2 и различаются на 54 из 81 входов длины 4. -/

variable {α β : Type*}

/-- Модель с окном `k`: `φ`, применённая к последним `k` элементам. -/
def windowFn (k : ℕ) (φ : List α → β) (x : List α) : β := φ (x.drop (x.length - k))

/-- **На коротких входах окно ничего не отбрасывает.** -/
theorem windowFn_eq_of_short (k : ℕ) (φ : List α → β) (x : List α) (hx : x.length ≤ k) :
    windowFn k φ x = φ x := by
  unfold windowFn
  have hk : x.length - k = 0 := Nat.sub_eq_zero_of_le hx
  simp [hk]

/-- **Узкое окно склеивает.** Если `y, z` длины `k` совпадают в последних `k'`
элементах, то окно `k'` даёт на них одинаковый ответ. -/
theorem narrow_glues (k' k : ℕ) (φ : List α → β) (y z : List α)
    (hy : y.length = k) (hz : z.length = k)
    (htail : y.drop (k - k') = z.drop (k - k')) :
    windowFn k' φ y = windowFn k' φ z := by
  unfold windowFn
  rw [hy, hz, htail]

/-- **Широкое окно различает.** На входе длины `k` окно `k` равно `φ` на всём входе. -/
theorem wide_separates (k : ℕ) (φ : List α → β) (y : List α) (hy : y.length = k) :
    windowFn k φ y = φ y :=
  windowFn_eq_of_short k φ y hy.le

/-- **Наблюдатель с короткими входами не различает окна.** Каков бы ни был набор
входов `T` длины `≤ min k k'`, модели с окнами `k` и `k'` дают на нём одинаковые
ответы. Потому по поведению на таких входах `k` **не восстанавливается**: каждое
`k'` с `min k k' ≥ max (map length T)` ему эквивалентно. -/
theorem short_observer_blind (k k' : ℕ) (φ : List α → β) (T : List (List α))
    (hT : ∀ x ∈ T, x.length ≤ min k k') :
    ∀ x ∈ T, windowFn k φ x = windowFn k' φ x := by
  intro x hx
  rw [windowFn_eq_of_short k φ x (le_trans (hT x hx) (min_le_left k k')),
    windowFn_eq_of_short k' φ x (le_trans (hT x hx) (min_le_right k k'))]

/-- **Свидетель восстанавливает `k`.** Если `y, z` длины `k` совпадают в последних `k'`
элементах, но `φ y ≠ φ z`, то вход `y` **или** вход `z` различает окна `k` и `k'`.
Одного `y` может не хватить (контрпример: `y = 0000`, `z = 0100`, `φ = xor`: окна `4`
и `2` на `y` совпадают), но оба совпасть не могут: тогда `φ y = k'(y) = k'(z) = φ z`. -/
theorem witness_restores (k' k : ℕ) (φ : List α → β) (y z : List α)
    (hy : y.length = k) (hz : z.length = k)
    (htail : y.drop (k - k') = z.drop (k - k')) (hφ : φ y ≠ φ z) :
    windowFn k φ y ≠ windowFn k' φ y ∨ windowFn k φ z ≠ windowFn k' φ z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e1, e2⟩ := hcon
  apply hφ
  calc φ y = windowFn k φ y := (wide_separates k φ y hy).symm
    _ = windowFn k' φ y := e1
    _ = windowFn k' φ z := narrow_glues k' k φ y z hy hz htail
    _ = windowFn k φ z := e2.symm
    _ = φ z := wide_separates k φ z hz

end Hagi.Model
