import Mathlib.Tactic

/-!
# Предикат приёма для `Option ℝ` — конечность как условие (слой 0)

Численные сертификаты принимают результат только при **конечном** значении: `NaN` и
`±∞` должны быть отброшены до сравнения с порогом. Иначе `NaN ≤ thr` в `Float` даёт
`false`, а знак сравнения для `∞` проходит как обычное число, и сертификат «принимает»
то, чего не считал.

Предикат `admitOption` — минимальная форма этого правила: `none ⇒ отказ`, `some v ⇒
решение по порогу`. Он стоял внутри `Optimization/PolarExpressCert.lean` рядом с
сертификатами `polarex`, то есть не по теме (сертификат многочлена и защита от `NaN` —
разные предметы). Перенесён на **низший слой** (`Math`, 0), потому что предикат нужен
всем слоям 1…8: `LayerLint` разрешает импорт только из **строго** нижнего слоя, поэтому
`Runtime` (слой 3) для `Optimization` (слой 3) не подошёл бы, а `Math` подходит всем.
-/

namespace Hagi.Math.Foundations.FiniteGuard

/-- Предикат приёма для `Option ℝ`: `none` ⇒ отказ; порог сравнивается только с
конечным значением. -/
noncomputable def admitOption (thr : ℝ) : Option ℝ → Bool
  | none => false
  | some v => decide (thr ≤ v)

/-- Отсутствие значения (`none`) всегда даёт отказ — при любом пороге. -/
theorem admitOption_none (thr : ℝ) : admitOption thr none = false := rfl

/-- Приём возможен только для **имеющегося** значения: если предикат вернул `true`,
то `x.isSome = true`. Это и есть гарантия «нет сертификата без числа». -/
theorem admitOption_isSome {thr : ℝ} {x : Option ℝ} (h : admitOption thr x = true) :
    x.isSome = true := by
  cases x with
  | none => simp [admitOption] at h
  | some v => rfl

/-- Приём сильнее отказа: если значение отклонено (`false`), то его либо нет, либо
оно ниже порога. -/
theorem admitOption_false {thr : ℝ} {x : Option ℝ} (h : admitOption thr x = false) :
    x = none ∨ ∃ v, x = some v ∧ ¬ thr ≤ v := by
  cases x with
  | none => exact Or.inl rfl
  | some v =>
      refine Or.inr ⟨v, rfl, ?_⟩
      intro hle                                  -- предположим, что порог всё-таки достигнут
      have : admitOption thr (some v) = true := by
        simp only [admitOption, decide_eq_true_eq]; exact hle
      rw [h] at this                              -- приём и отказ одновременно
      exact Bool.noConfusion this

end Hagi.Math.Foundations.FiniteGuard