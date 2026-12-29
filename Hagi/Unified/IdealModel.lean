/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# IdealModel — оси бюджета и доминирование

«Идеальная модель при бюджете» формулируется как недоминируемость по осям
(качество, риск, байты; в `IdealModel4` — ещё FLOPs). Здесь только определения:
`Axes`, `Dominates`, `Pareto`. Раньше здесь стояли три леммы и `GuaranteeClass`,
которые лишь повторяли определение `Pareto` в посылке; они удалены — содержательное
утверждение о существовании Парето-точки доказано один раз, в
`IdealModel4.designopt_rank_is_pareto4`.
-/

namespace Hagi.Unified.IdealModel

variable {S : Type*}

/-- Три оси бюджета: целевая функция, затраченный риск, байты экспорта. -/
structure Axes (S : Type*) where
  obj : S → ℝ
  risk : S → ℝ
  bytes : S → ℝ

/-- `Q` доминирует `P`: не хуже по всем осям и строго лучше хотя бы по одной. -/
def Dominates (ax : Axes S) (P Q : S) : Prop :=
  ax.obj Q ≤ ax.obj P ∧ ax.risk Q ≤ ax.risk P ∧ ax.bytes Q ≤ ax.bytes P
    ∧ (ax.obj Q < ax.obj P ∨ ax.risk Q < ax.risk P ∨ ax.bytes Q < ax.bytes P)

/-- Парето-точка относительно осей: никто не доминирует. -/
def Pareto (ax : Axes S) (P : S) : Prop := ∀ Q : S, ¬ Dominates ax P Q


/-! ## Свойства доминирования
/-- **Бесплатное усечение доминирует**: если качество и риск равны, а объём строго меньше, то
Доминирование **иррефлексивно** (`not_dominates_self`) и **транзитивно** (`dominates_trans`), но
**не является полным порядком** (`not_total_order`): существуют несравнимые точки. Последнее и есть
причина, по которой выбор между качеством и объёмом есть **решение**, а не следствие — на этом
стоит P2-174.
-/

    вариант `Q` Парето-доминирует `P`. Это формальная запись измеренного факта: усечение защищённых
    базисов (`docs/PRIORITY-FIXES.md` P2-213, P2-218) не меняет CE на инференсе, но уменьшает объём
    (`0.65 → 0.25` даёт `−1.478` МБ), то есть является **строгим улучшением**, а не компромиссом. -/
theorem dominates_of_free_truncation (ax : Axes S) {P Q : S}
    (hobj : ax.obj Q = ax.obj P) (hrisk : ax.risk Q = ax.risk P) (hb : ax.bytes Q < ax.bytes P) :
    Dominates ax P Q := by
  refine ⟨by rw [hobj], by rw [hrisk], le_of_lt hb, ?_⟩
  exact Or.inr (Or.inr hb)


/-- **Доминирование иррефлексивно**: точка не доминирует сама себя. -/
theorem not_dominates_self (ax : Axes S) (P : S) : ¬ Dominates ax P P := by
  unfold Dominates
  intro h
  obtain ⟨_, _, _, h | h | h⟩ := h <;> linarith

/-- **Доминирование транзитивно.** -/
theorem dominates_trans (ax : Axes S) {P Q R : S}
    (h1 : Dominates ax P Q) (h2 : Dominates ax Q R) : Dominates ax P R := by
  unfold Dominates at *
  obtain ⟨a1, b1, c1, _⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  refine ⟨le_trans a2 a1, le_trans b2 b1, le_trans c2 c1, ?_⟩
  rcases d2 with d2 | d2 | d2
  · exact Or.inl (lt_of_lt_of_le d2 a1)
  · exact Or.inr (Or.inl (lt_of_lt_of_le d2 b1))
  · exact Or.inr (Or.inr (lt_of_lt_of_le d2 c1))

/-- **Доминирование не является полным порядком**: есть несравнимые точки, поэтому выбор между
    осями (качество / риск / объём) — решение, а не следствие. -/
theorem not_total_order :
    ∃ (ax : Axes (Fin 2)), ¬ Dominates ax 0 1 ∧ ¬ Dominates ax 1 0 := by
  refine ⟨⟨fun i => if i = 0 then (0:ℝ) else 1,
           fun _ => 0, fun i => if i = 0 then (1:ℝ) else 0⟩, ?_, ?_⟩
  · unfold Dominates; simp
  · unfold Dominates; simp

end Hagi.Unified.IdealModel
