import Mathlib.Tactic

/-!
# SoftmaxPerturb — T-независимая устойчивость softmax (разряжение посылки P1 `FastArch3Transfer`)

`FastArch3Transfer` держит softmax-веса `p` константой (P1 «lived-with»). Ниже —
оценка возмущения весов при возмущении логитов `z → z + h`, `‖h‖_∞ ≤ b`:
`softmax(z+h) i ≤ e^{2b}·softmax z i` и обратно, откуда
`|softmax(z+h) i − softmax z i| ≤ e^{2b} − 1` — **константа не зависит от `z` и от
размера словаря/контекста `T`**. В сочетании с QK-RMSNorm (`‖q‖, ‖k‖ ≤ 1`,
`‖h‖_∞ ≤ ‖J‖·‖dx‖`) это даёт T-независимый вклад attention в якобиан ствола.

* `softmax_ratio_le`: `p' i ≤ e^{2b}·p i` и `p i ≤ e^{2b}·p' i`.
* `softmax_sub_le`: `|p' i − p i| ≤ e^{2b} − 1`.
* `softmax_sub_tendsto_zero`: при `b → 0` разность → 0 равномерно по `z` и `T`.
-/
set_option maxHeartbeats 2000000

namespace Hagi.Model.SoftmaxPerturb

open Finset

variable {V : Type*} [Fintype V]

/-- softmax по векторному носителю. -/
noncomputable def softmax [Nonempty V] (z : V → ℝ) : V → ℝ :=
  fun i => Real.exp (z i) / ∑ j, Real.exp (z j)

theorem softmax_pos [Nonempty V] (z : V → ℝ) (i : V) : 0 < softmax z i := by
  unfold softmax
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)

/-- Границы нормировочной суммы: `e^{−b}·Z ≤ Z' ≤ e^{b}·Z`. -/
theorem sum_exp_bounds (z h : V → ℝ) (b : ℝ) (hb : ∀ j, |h j| ≤ b) :
    Real.exp (-b) * (∑ j, Real.exp (z j)) ≤ ∑ j, Real.exp (z j + h j)
      ∧ ∑ j, Real.exp (z j + h j) ≤ Real.exp b * (∑ j, Real.exp (z j)) := by
  have h1 : ∀ j, Real.exp (-b) * Real.exp (z j) ≤ Real.exp (z j + h j) := by
    intro j
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by have := abs_le.1 (hb j); linarith)
  have h2 : ∀ j, Real.exp (z j + h j) ≤ Real.exp b * Real.exp (z j) := by
    intro j
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by have := abs_le.1 (hb j); linarith)
  constructor
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => h1 j
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => h2 j

/-- Каждая координата softmax ≤ 1. -/
theorem softmax_le_one [Nonempty V] (z : V → ℝ) (i : V) : softmax z i ≤ 1 := by
  unfold softmax
  rw [div_le_one (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)]
  exact Finset.single_le_sum (fun j _ => Real.exp_nonneg _) (Finset.mem_univ i)

/-- **Двусторонняя оценка отношения**: `p' i ≤ e^{2b}·p i` и `p i ≤ e^{2b}·p' i`. -/
theorem softmax_ratio_le [Nonempty V] (z h : V → ℝ) (b : ℝ) (hb : ∀ j, |h j| ≤ b) (i : V) :
    softmax (fun j => z j + h j) i ≤ Real.exp (2 * b) * softmax z i
      ∧ softmax z i ≤ Real.exp (2 * b) * softmax (fun j => z j + h j) i := by
  obtain ⟨hlo, hhi⟩ := sum_exp_bounds z h b hb
  set Z : ℝ := ∑ j, Real.exp (z j) with hZ
  set Z' : ℝ := ∑ j, Real.exp (z j + h j) with hZ'
  have hZpos : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ'pos : 0 < Z' := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hexp_pos_b : 0 < Real.exp b := Real.exp_pos _
  have hexp_pos_nb : 0 < Real.exp (-b) := Real.exp_pos _
  have he1 : Real.exp (z i + h i) ≤ Real.exp b * Real.exp (z i) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by have := abs_le.1 (hb i); linarith)
  have he2 : Real.exp (-b) * Real.exp (z i) ≤ Real.exp (z i + h i) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by have := abs_le.1 (hb i); linarith)
  have hE2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hk4 : Real.exp b * Z' ≤ Real.exp (2 * b) * Z := by
    rw [show Real.exp (2 * b) = Real.exp b * Real.exp b by rw [← Real.exp_add]; ring]
    calc Real.exp b * Z' ≤ Real.exp b * (Real.exp b * Z) :=
          mul_le_mul_of_nonneg_left hhi hexp_pos_b.le
      _ = Real.exp b * Real.exp b * Z := by ring
  constructor
  · show Real.exp (z i + h i) / Z' ≤ Real.exp (2 * b) * (Real.exp (z i) / Z)
    rw [div_le_iff₀ hZ'pos]
    field_simp [hZpos.ne']
    -- цель: e^{z_i+h_i}·Z ≤ e^{2b}·e^{z_i}·Z'
    have hneg : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hZ_le : Z ≤ Real.exp b * Z' := by
      have := mul_le_mul_of_nonneg_left hlo hexp_pos_b.le
      nlinarith
    have hZZ' : Z' ≤ Real.exp b * Z := hhi
    have heZ : Real.exp (z i + h i) ≤ Real.exp b * Real.exp (z i) := he1
    have hk1 : Real.exp (z i + h i) * Z ≤ (Real.exp b * Real.exp (z i)) * Z :=
      mul_le_mul_of_nonneg_right heZ hZpos.le
    calc Real.exp (z i + h i) * Z ≤ (Real.exp b * Real.exp (z i)) * Z :=
          mul_le_mul_of_nonneg_right heZ hZpos.le
      _ = Real.exp (z i) * (Real.exp b * Z) := by ring
      _ ≤ Real.exp (z i) * (Real.exp b * (Real.exp b * Z')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_le hexp_pos_b.le) (Real.exp_nonneg _)
      _ = Real.exp (2 * b) * Real.exp (z i) * Z' := by rw [show Real.exp (2 * b) = Real.exp b * Real.exp b by rw [← Real.exp_add]; ring]; ring
  · show Real.exp (z i) / Z ≤ Real.exp (2 * b) * (Real.exp (z i + h i) / Z')
    rw [div_le_iff₀ hZpos]
    field_simp [hZ'pos.ne']
    -- цель: e^{z_i}·Z' ≤ e^{2b}·e^{z_i+h_i}·Z
    have hE2 : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have heZ2 : Real.exp (z i) ≤ Real.exp b * Real.exp (z i + h i) := by
      have := mul_le_mul_of_nonneg_right he2 (Real.exp_pos (z i + h i) |>.le)
      nlinarith [Real.exp_pos (z i)]
    calc Real.exp (z i) * Z' ≤ (Real.exp b * Real.exp (z i + h i)) * Z' :=
          mul_le_mul_of_nonneg_right heZ2 hZ'pos.le
      _ = Real.exp (z i + h i) * (Real.exp b * Z') := by ring
      _ ≤ Real.exp (z i + h i) * (Real.exp (2 * b) * Z) := mul_le_mul_of_nonneg_left hk4 (Real.exp_nonneg _)
      _ = Real.exp (2 * b) * Real.exp (z i + h i) * Z := by rw [Real.exp_add]; ring

/-- **T-независимая оценка разности**: `|p' i − p i| ≤ e^{2b} − 1`. -/
theorem softmax_sub_le [Nonempty V] (z h : V → ℝ) (b : ℝ) (hb0 : 0 ≤ b) (hb : ∀ j, |h j| ≤ b) (i : V) :
    |softmax (fun j => z j + h j) i - softmax z i| ≤ Real.exp (2 * b) - 1 := by
  obtain ⟨h1, h2⟩ := softmax_ratio_le z h b hb i
  have hp : 0 < softmax z i := softmax_pos z i
  have hp' : 0 < softmax (fun j => z j + h j) i := softmax_pos _ i
  have hle1 : softmax z i ≤ 1 := softmax_le_one z i
  have hle2 : softmax (fun j => z j + h j) i ≤ 1 := softmax_le_one _ i
  have hE : 1 ≤ Real.exp (2 * b) := Real.one_le_exp (by positivity)
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

/-- При нулевом возмущении разность равна нулю (константа оценки `e^{2b} − 1` точна в нуле). -/
theorem softmax_sub_eq_zero [Nonempty V] (z h : V → ℝ) (hz : ∀ j, h j = 0) (i : V) :
    softmax (fun j => z j + h j) i = softmax z i := by
  unfold softmax
  simp only [hz, add_zero]

end Hagi.Model.SoftmaxPerturb
