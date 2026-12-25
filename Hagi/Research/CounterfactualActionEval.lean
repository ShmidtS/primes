import Mathlib

open MeasureTheory

namespace Hagi.Causality.CounterfactualEval

/-! ## Оценка лучшего из кандидатов: смещение отбора

При выборе лучшего из `K` кандидатов **по выборочной оценке** на одном батче
оценка выигравшего систематически оптимистична (winner's curse). Численно:
`K = 64`, батч `64`, истинный разброс выигрышей `0.02`, шум оценки `0.5/√B` —
средняя оценка выигравшего `+0.154` против истинного `+0.014`. Ниже — точная
нижняя граница: ожидание максимума не меньше ожидания любого отдельного
кандидата. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **Максимум конечного семейства интегрируемых функций интегрируем.** -/
theorem integrable_finset_sup' {s : Finset ι} (hs : s.Nonempty) (Y : ι → Ω → ℝ)
    (hY : ∀ i ∈ s, Integrable (Y i) μ) :
    Integrable (fun ω => s.sup' hs fun i => Y i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (Finset.not_nonempty_empty)
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with h0 | hne
    · subst h0
      have : (fun ω => (insert a (∅ : Finset ι)).sup' (Finset.insert_nonempty a ∅) fun i => Y i ω)
          = Y a := by
        funext ω
        simp
      rw [this]
      exact hY a (Finset.mem_insert_self a _)
    · have h1 : Integrable (fun ω => s.sup' hne fun i => Y i ω) μ :=
        ih hne (fun i hi => hY i (Finset.mem_insert_of_mem hi))
      have h2 := hY a (Finset.mem_insert_self a s)
      have : (fun ω => (insert a s).sup' (Finset.insert_nonempty a s) fun i => Y i ω)
          = (fun ω => Y a ω) ⊔ (fun ω => s.sup' hne fun i => Y i ω) := by
        funext ω
        exact Finset.sup'_insert hne (fun i => Y i ω)
      rw [this]
      exact h2.sup h1

/-- **Выбор максимума не хуже любого фиксированного кандидата в среднем.**
Если `Y i` — выборочная оценка кандидата `i`, то ожидание максимума по кандидатам
не меньше ожидания любого отдельного `Y j`. Равенство — только если `j` почти всюду
максимален. -/
theorem max_expectation_ge_fixed (Y : ι → Ω → ℝ) (hY : ∀ i, Integrable (Y i) μ) (j : ι)
    (hne : (Finset.univ : Finset ι).Nonempty) :
    ∫ ω, (Finset.univ.sup' hne fun i => Y i ω) ∂μ ≥ ∫ ω, Y j ω ∂μ := by
  have hmax := integrable_finset_sup' hne Y (fun i _ => hY i)
  apply integral_mono_ae (hY j) hmax
  filter_upwards with ω
  exact Finset.le_sup' (fun i => Y i ω) (Finset.mem_univ j)

end Hagi.Causality.CounterfactualEval
