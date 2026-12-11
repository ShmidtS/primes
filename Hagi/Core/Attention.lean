/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false


/-!
# Гашение ошибки с softmax-весами

Для весов `p i ≥ 0` отклонение взвешенного выхода
`∑ i, p i • (v i + e i)` от точного выхода `∑ i, p i • v i`
ограничено взвешенным средним `∑ i, p i * ‖e i‖` норм
ошибок (`attention_error_damped_sum`), а когда `p` —
распределение вероятностей, их максимумом (`attention_error_damped`).
-/

namespace Hagi.Core

/-- Гашение ошибки, взвешенная форма: отклонение выхода с softmax-весами
`∑ i, p i • (v i + e i)` от точного выхода `∑ i, p i • v i`
ограничено взвешенным средним `∑ i, p i * ‖e i‖` норм ошибок. -/
theorem attention_error_damped_sum {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → ℝ) (v e : ι → E)
    (hp : ∀ i, 0 ≤ p i) :
    ‖(∑ i, p i • (v i + e i)) - ∑ i, p i • v i‖ ≤ ∑ i, p i * ‖e i‖ := by
  have key : (∑ i, p i • (v i + e i)) - ∑ i, p i • v i = ∑ i, p i • e i := by
    rw [← Finset.sum_sub_distrib]
    simp [add_sub_cancel_left]
  rw [key]
  calc ‖∑ i, p i • e i‖ ≤ ∑ i, ‖p i • e i‖ := norm_sum_le Finset.univ (fun i => p i • e i)
    _ ≤ ∑ i, p i * ‖e i‖ :=
        Finset.sum_le_sum fun i _ =>
          le_of_eq (by rw [norm_smul, Real.norm_of_nonneg (hp i)])

/-- Гашение ошибки, максимальная форма: если p — распределение
вероятностей, отклонение выхода с softmax-весами от точного выхода
не превосходит наибольшей индивидуальной нормы ошибки `‖e i‖`. -/
theorem attention_error_damped {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → ℝ) (v e : ι → E)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖(∑ i, p i • (v i + e i)) - ∑ i, p i • v i‖ ≤
      Finset.univ.sup'
        (by
          by_contra h
          have h0 : ∑ i, p i = 0 :=
            Finset.sum_eq_zero fun i _ => (h ⟨i, Finset.mem_univ i⟩).elim
          rw [h0] at hp1
          exact zero_ne_one hp1)
        fun i => ‖e i‖ := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    have h0 : ∑ i, p i = 0 :=
      Finset.sum_eq_zero fun i _ => (h ⟨i, Finset.mem_univ i⟩).elim
    rw [h0] at hp1
    exact zero_ne_one hp1
  calc ‖(∑ i, p i • (v i + e i)) - ∑ i, p i • v i‖ ≤ ∑ i, p i * ‖e i‖ :=
        attention_error_damped_sum p v e hp
    _ ≤ ∑ i, p i * Finset.univ.sup' hne (fun i => ‖e i‖) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => ‖e i‖) (Finset.mem_univ i)) (hp i)
    _ = Finset.univ.sup' hne (fun i => ‖e i‖) := by
        rw [← Finset.sum_mul, hp1, one_mul]

end Hagi.Core

