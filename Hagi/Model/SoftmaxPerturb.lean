import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2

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

section CEGradBound

/-- **Градиент CE по логитам ограничен `√2` (L2).** Для вероятностного `p` (`p ≥ 0`,
`Σ p = 1`) и one-hot `y`: `‖p − e_y‖₂² = Σ p_j² − 2·p_y + 1 ≤ Σ p_j − 2·p_y + 1 = 2·(1 − p_y) ≤ 2`.
Это **теоретическая** константа Липшица CE по логитам — заменяет h_emp_lip для
softmax-слоя: `κ_layer ≤ √2·‖X‖₂ → ℝ`-часть, измерять нужно только норму входа. -/
theorem ce_grad_l2_sq_le_two {V : Type} [Fintype V] [DecidableEq V] (p : V → ℝ) (y : V)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) :
    ∑ j, (p j - if j = y then 1 else 0) ^ 2 ≤ 2 := by
  have hle1 : ∀ j, p j ≤ 1 := by
    intro j
    have : p j ≤ ∑ k, p k := Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j)
    rw [hps] at this
    exact this
  have hsq : ∀ j, (p j) ^ 2 ≤ p j := by
    intro j
    have h := mul_le_mul_of_nonneg_left (hle1 j) (hp j)
    nlinarith
  have hsumsq : ∑ j, (p j) ^ 2 ≤ ∑ j, p j := Finset.sum_le_sum fun j _ => hsq j
  have hsplit : ∑ j, (p j - if j = y then 1 else 0) ^ 2
      = ∑ j, (p j) ^ 2 - 2 * p y + 1 := by
    have h1 : ∀ j, ((p j - if j = y then 1 else 0) ^ 2 : ℝ)
        = (p j) ^ 2 - 2 * p j * (if j = y then 1 else 0) + (if j = y then 1 else 0) ^ 2 := by
      intro j
      split <;> ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : (∑ j, (2 * p j * (if j = y then 1 else 0) : ℝ)) = 2 * p y := by
      simpa using Finset.sum_eq_single (f := fun j => 2 * p j * (if j = y then 1 else 0)) y
        (fun j _ hj => by rw [if_neg hj]; ring) (fun h => absurd (Finset.mem_univ y) h)
    have h3 : (∑ j, ((if j = y then 1 else 0) ^ 2 : ℝ)) = 1 := by
      simpa using Finset.sum_eq_single (f := fun j => ((if j = y then 1 else 0) ^ 2 : ℝ)) y
        (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ y) h)
    rw [h2, h3]
  rw [hsplit]
  have h2 := hsumsq
  rw [hps] at h2
  have hy : 0 ≤ p y := hp y
  linarith

end CEGradBound

section Popoviciu

/-- **Поповичу (дискретный):** для `x_i ∈ [m, M]` и вероятностного `p`:
`Var_p(x) = Σ p_i (x_i − μ)² ≤ (M − m)²/4`, где `μ = Σ p_i x_i`. -/
theorem popoviciu_disc {V : Type} [Fintype V] (p x : V → ℝ) (m M : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) (hx : ∀ j, m ≤ x j ∧ x j ≤ M) :
    let μ : ℝ := ∑ j, p j * x j
    (∑ j, p j * (x j - μ) ^ 2) ≤ (M - m) ^ 2 / 4 := by
  intro μ
  have hkey : ∀ j, (x j) ^ 2 ≤ (M + m) * x j - M * m := by
    intro j
    have h := sub_nonneg.2 (hx j).1
    have h2 := sub_nonneg.2 (hx j).2
    nlinarith [mul_nonneg h h2]
  have hE2 : (∑ j, p j * (x j) ^ 2) ≤ (M + m) * μ - M * m := by
    calc ∑ j, p j * (x j) ^ 2 ≤ ∑ j, p j * ((M + m) * x j - M * m) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hkey j) (hp j)
      _ = (M + m) * μ - M * m := by
          have hsplit : (∑ j, p j * ((M + m) * x j - M * m))
              = (∑ j, p j * ((M + m) * x j)) - (∑ j, p j * (M * m)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          have h1 : (∑ j, p j * ((M + m) * x j)) = (M + m) * (∑ j, p j * x j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : (∑ j, p j * (M * m)) = M * m := by
            rw [← Finset.sum_mul, hps, one_mul]
          rw [hsplit, h1, h2]
  have hvar : (∑ j, p j * (x j - μ) ^ 2) = (∑ j, p j * (x j) ^ 2) - μ ^ 2 := by
    have : ∀ j, p j * (x j - μ) ^ 2 = p j * (x j) ^ 2 - 2 * μ * (p j * x j) + (μ ^ 2) * p j := by
      intro j
      ring
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ j, 2 * μ * (p j * x j)) = 2 * μ * (∑ j, p j * x j) := by
      simp only [Finset.mul_sum]
    have h2 : (∑ j, (μ ^ 2) * p j) = (∑ j, p j) * μ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, hps, one_mul]
    ring
  rw [hvar]
  have hbounds : m ≤ μ ∧ μ ≤ M := by
    constructor
    · have : (∑ j, p j * m) ≤ ∑ j, p j * x j := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hx j).1 (hp j)
      rw [← Finset.sum_mul, hps, one_mul] at this
      exact this
    · have : (∑ j, p j * x j) ≤ ∑ j, p j * M := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hx j).2 (hp j)
      rw [← Finset.sum_mul, hps, one_mul] at this
      exact this
  -- (M−μ)(μ−m) ≤ (M−m)²/4
  have hamgm : (M - μ) * (μ - m) ≤ ((M - μ) + (μ - m)) ^ 2 / 4 := by
    have h := sq_nonneg ((M - μ) - (μ - m))
    have h2 : (M - μ) + (μ - m) = M - m := by ring
    nlinarith
  nlinarith [hE2, hamgm, hbounds.1, hbounds.2]

/-- **Гессиан softmax-CE имеет λ_max ≤ 1.** Для `x` с `‖x‖₂ = 1`:
`xᵀ(diag p − ppᵀ)x = Var_p(x) ≤ (M − m)²/4 ≤ (2(M² + m²))/4 ≤ 1` (Поповичу + `M², m² ≤ Σx²`).
(Точная константа — ½, но она требует аргумента Bhatia о центрировании; здесь
достаточная **теоретическая L-гладкость** softmax-CE по логитам, заменяющая
h_emp_smooth для softmax-головы: `L_CE = 1·σ_max(X)²`.) -/
theorem ce_hessian_rayleigh_le_one {V : Type} [Fintype V] [Nonempty V] (p x : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) (hn : ∑ j, (x j) ^ 2 = 1) :
    let μ : ℝ := ∑ j, p j * x j
    (∑ j, p j * (x j) ^ 2) - μ ^ 2 ≤ 1 := by
  intro μ
  classical
  -- M = max |x|, m = −M: тогда m ≤ x ≤ M и M² ≤ Σx² = 1 ⇒ (M − m)² = 4M² ≤ 4… нужно ≤ 2
  -- точнее: берём M = max x, m = min x; (M − m)² ≤ 2(M² + m²) ≤ 2·Σx² = 2
  set M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty x with hM
  set m : ℝ := -Finset.sup' Finset.univ Finset.univ_nonempty (fun j => -x j) with hm
  have hxM : ∀ j, x j ≤ M := fun j => Finset.le_sup' x (Finset.mem_univ j)
  have hxm : ∀ j, m ≤ x j := by
    intro j
    have h := Finset.le_sup' (fun j => -x j) (Finset.mem_univ j)
    dsimp only [m]
    linarith
  have hpop := popoviciu_disc p x m M hp hps (fun j => ⟨hxm j, hxM j⟩)
  have hM2 : M ^ 2 ≤ ∑ j, (x j) ^ 2 := by
    obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hMj : M = x j0 := by
      apply le_antisymm
      · exact Finset.sup'_le_iff _ _ |>.2 fun j _ => hj0 j (Finset.mem_univ j)
      · exact Finset.le_sup' x (Finset.mem_univ j0)
    rw [hMj]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j0)
  have hm2 : m ^ 2 ≤ ∑ j, (x j) ^ 2 := by
    obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => -x j) Finset.univ_nonempty
    have hmj : m = x j0 := by
      unfold m
      have : Finset.sup' Finset.univ Finset.univ_nonempty (fun j => -x j) = -x j0 := by
        apply le_antisymm
        · exact Finset.sup'_le_iff _ _ |>.2 fun j _ => hj0 j (Finset.mem_univ j)
        · exact Finset.le_sup' (fun j => -x j) (Finset.mem_univ j0)
      rw [this]
      ring
    rw [hmj]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j0)
  have hrange : (M - m) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (M + m), hM2, hm2, hn]
  have hvar : (∑ j, p j * (x j - μ) ^ 2) = (∑ j, p j * (x j) ^ 2) - μ ^ 2 := by
    have h1 : (∑ j, 2 * μ * (p j * x j)) = 2 * μ * (∑ j, p j * x j) := by
      simp only [Finset.mul_sum]
    have h2 : (∑ j, (μ ^ 2) * p j) = (∑ j, p j) * μ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have : ∀ j, p j * (x j - μ) ^ 2 = p j * (x j) ^ 2 - 2 * μ * (p j * x j) + (μ ^ 2) * p j := by
      intro j
      ring
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, hps, one_mul]
    ring
  dsimp only at hpop
  rw [show (∑ j, p j * (x j - μ) ^ 2) = (∑ j, p j * (x j) ^ 2) - μ ^ 2 from hvar] at hpop
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)] at hpop
  linarith

end Popoviciu

section PriorInit


/-- **Гессиан softmax-CE положительно полуопределён (выпуклость CE по логитам).**
Для любого направления `d`: `dᵀ(diag p − ppᵀ)d = Var_p(d) ≥ 0`, где `p = softmax z`
(`p ≥ 0`, `∑ p = 1`). Отсюда точка Ньютона по масштабам волокон (код: K×K Newton) —
глобальный минимум, а не седло. Числа: `Var_p(JD)/(R²/4)` — медиана `0.036`, max `0.42`
(поповичиу-потолок консервативен в ~28 раз), нижняя граница `0` точна: достигается
на `d = c·1` (сдвиг логитов). Посылка `∑ p = 1` существенна: при `∑ p = 2` и `d ≡ 1`
выражение равно `2 − 4 < 0`. -/
theorem ce_hessian_rayleigh_nonneg {V : Type} [Fintype V] (p d : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) :
    0 ≤ (∑ j, p j * (d j) ^ 2) - (∑ j, p j * d j) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => Real.sqrt (p j) * 1) (fun j => Real.sqrt (p j) * d j)
  have e1 : ∀ j, (Real.sqrt (p j) * 1) * (Real.sqrt (p j) * d j) = p j * d j := by
    intro j
    rw [mul_one, ← mul_assoc, ← Real.sqrt_mul (hp j), ← pow_two, Real.sqrt_sq (hp j)]
  have e2 : ∀ j, (Real.sqrt (p j) * 1) ^ 2 = p j := by
    intro j; rw [mul_one, Real.sq_sqrt (hp j)]
  have e3 : ∀ j, (Real.sqrt (p j) * d j) ^ 2 = p j * (d j) ^ 2 := by
    intro j
    rw [mul_pow, Real.sq_sqrt (hp j)]
  simp only [e1, e2, e3] at h
  rw [hps, one_mul] at h
  exact sub_nonneg.2 h

/-- **Разложение дефекта гессиана.** Для двух позиций с распределениями `p q` на `V`
и направлений `d e`: «произведение сумм» `E₂ - (m_p d + m_q d)(m_p e + m_q e)` равно
сумме ковариаций по позициям **минус перекрёстный член** `m_p d · m_q e + m_q d · m_p e`.
Перекрёстный член — единственное отличие формулы кода от гессиана; он обращается
в ноль при одной позиции или при нулевых средних. -/
theorem cov_split_two_positions {V : Type} [Fintype V] (p q d e : V → ℝ) :
    (∑ v, p v * d v * e v + ∑ v, q v * d v * e v)
        - ((∑ v, p v * d v) + ∑ v, q v * d v) * ((∑ v, p v * e v) + ∑ v, q v * e v)
      = ((∑ v, p v * d v * e v) - (∑ v, p v * d v) * (∑ v, p v * e v))
        + ((∑ v, q v * d v * e v) - (∑ v, q v * d v) * (∑ v, q v * e v))
        - ((∑ v, p v * d v) * (∑ v, q v * e v) + (∑ v, q v * d v) * (∑ v, p v * e v)) := by
  set A := ∑ v, p v * d v
  set B := ∑ v, q v * d v
  set C := ∑ v, p v * e v
  set D := ∑ v, q v * e v
  set P := ∑ v, p v * d v * e v
  set Q := ∑ v, q v * d v * e v
  ring


/-- **Следствие: гессиан кода занижен.** Если в обеих позициях средние `d` и `e` строго
положительны, то «произведение сумм» строго меньше суммы ковариаций — матрица кода
систематически сдвинута вниз (и потому не PSD, когда ковариации малы). -/
theorem cov_code_lt_true {V : Type} [Fintype V] (p q d e : V → ℝ)
    (hd1 : 0 < ∑ v, p v * d v) (hd2 : 0 < ∑ v, q v * d v)
    (he1 : 0 < ∑ v, p v * e v) (he2 : 0 < ∑ v, q v * e v) :
    (∑ v, p v * d v * e v + ∑ v, q v * d v * e v)
        - ((∑ v, p v * d v) + ∑ v, q v * d v) * ((∑ v, p v * e v) + ∑ v, q v * e v)
      < ((∑ v, p v * d v * e v) - (∑ v, p v * d v) * (∑ v, p v * e v))
        + ((∑ v, q v * d v * e v) - (∑ v, q v * d v) * (∑ v, q v * e v)) := by
  have h := cov_split_two_positions (V := V) p q d e
  set A := ∑ v, p v * d v
  set B := ∑ v, q v * d v
  set C := ∑ v, p v * e v
  set D := ∑ v, q v * e v
  rw [h]
  have : 0 < A * D + B * C := add_pos (mul_pos hd1 he2) (mul_pos hd2 he1)
  linarith
/-- **PriorInit: лог-униграммный prior даёт ровно униграммное распределение.**
`softmax (log π) = π` для вероятностного `π > 0` — поэтому инициализация смещения
выходного слоя `b_out = log π` (при нулевых весах) стартует с модели, предсказывающей
униграммы точно. -/
theorem softmax_log_eq {V : Type} [Fintype V] [Nonempty V] (p : V → ℝ)
    (hp : ∀ x, 0 < p x) (hps : ∑ x, p x = 1) :
    softmax (fun x => Real.log (p x)) = p := by
  funext x
  unfold softmax
  have hsum : (∑ j : V, Real.exp (Real.log (p j))) = 1 := by
    rw [Finset.sum_congr rfl fun j _ => Real.exp_log (hp j)]
    exact hps
  rw [Real.exp_log (hp x), hsum, div_one]

/-- **Стартовый CE при PriorInit равен униграммной энтропии** `H(π) = Σ π·(−log π)`,
и `H(π) ≤ ln|V|` (Jensen): мгновенное падение стартового CE с `ln|V|` (uniform init,
`b_out = 0`) до `H(π)` без единого матричного умножения. -/
theorem prior_init_start_ce {V : Type} [Fintype V] [Nonempty V] (p : V → ℝ)
    (hp : ∀ x, 0 < p x) (hps : ∑ x, p x = 1) :
    (∑ x, p x * (-Real.log (softmax (fun x => Real.log (p x)) x)))
      = ∑ x, p x * (-Real.log (p x)) ∧
    (∑ x, p x * (-Real.log (p x))) ≤ Real.log (Fintype.card V) := by
  refine ⟨by rw [softmax_log_eq p hp hps], ?_⟩
  have hV : (0:ℝ) < Fintype.card V := by positivity
  -- H(p) − ln|V| = Σ p·ln(1/(V·p)) ≤ Σ p·(1/(V·p) − 1) = 1 − 1 = 0
  have hper : ∀ x, p x * (-Real.log (p x)) - p x * Real.log (Fintype.card V)
      = p x * Real.log (1 / ((Fintype.card V : ℝ) * p x)) := by
    intro x
    have hVp : (Fintype.card V : ℝ) * p x ≠ 0 := mul_ne_zero (ne_of_gt hV) (ne_of_gt (hp x))
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) hVp, Real.log_one,
      Real.log_mul (ne_of_gt hV) (ne_of_gt (hp x))]
    ring
  have hsum : (∑ x, (p x * (-Real.log (p x)) - p x * Real.log (Fintype.card V)))
      = (∑ x, p x * (-Real.log (p x))) - Real.log (Fintype.card V) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul]
  have hbound : ∀ x, p x * Real.log (1 / ((Fintype.card V : ℝ) * p x))
      ≤ p x * (1 / ((Fintype.card V : ℝ) * p x) - 1) :=
    fun x => mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos hV (hp x)))) (hp x).le
  have hsumbound : (∑ x, p x * (1 / ((Fintype.card V : ℝ) * p x) - 1)) = 0 := by
    have h1 : ∀ x, p x * (1 / ((Fintype.card V : ℝ) * p x) - 1) = 1 / (Fintype.card V : ℝ) - p x := by
      intro x
      field_simp [ne_of_gt (hp x), ne_of_gt hV]
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hps]
    have hV' : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hV
    field_simp [hV']
    ring
  have hmain : (∑ x, (p x * (-Real.log (p x)) - p x * Real.log (Fintype.card V))) ≤ 0 := by
    calc (∑ x, (p x * (-Real.log (p x)) - p x * Real.log (Fintype.card V)))
        = ∑ x, p x * Real.log (1 / ((Fintype.card V : ℝ) * p x)) := Finset.sum_congr rfl fun x _ => hper x
      _ ≤ ∑ x, p x * (1 / ((Fintype.card V : ℝ) * p x) - 1) := Finset.sum_le_sum fun x _ => hbound x
      _ = 0 := hsumbound
  linarith [hsum, hmain]

end PriorInit


section CELipschitz

variable [Nonempty V] [DecidableEq V]

/-- `logsumexp`. -/
noncomputable def lse (z : V → ℝ) : ℝ := Real.log (∑ j, Real.exp (z j))

/-- `logsumexp` монотонен по поточечному порядку. -/
theorem lse_mono (z w : V → ℝ) (h : ∀ i, z i ≤ w i) : lse z ≤ lse w := by
  unfold lse
  exact Real.log_le_log (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
    (Finset.sum_le_sum fun j _ => Real.exp_le_exp.2 (h j))

theorem sum_exp_pos (z : V → ℝ) : 0 < ∑ j, Real.exp (z j) :=
  Finset.sum_pos (fun _j _ => Real.exp_pos _) Finset.univ_nonempty

/-- **Сдвиг всех логитов на константу:** `lse (z + c) = lse z + c`. -/
theorem lse_add_const (z : V → ℝ) (c : ℝ) : lse (fun i => z i + c) = lse z + c := by
  unfold lse
  simp only []
  have hs : ∑ j, Real.exp (z j + c) = Real.exp c * ∑ j, Real.exp (z j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Real.exp_add (z j) c).trans (mul_comm _ _)
  rw [hs, Real.log_mul (Real.exp_pos c).ne' (sum_exp_pos z).ne', Real.log_exp, add_comm]

/-- **Односторонняя оценка `logsumexp`:** если `w i − z i ≤ b` для всех `i`, то
`lse w − lse z ≤ b`. -/
theorem lse_sub_le_of_bound (z w : V → ℝ) (b : ℝ) (h : ∀ i, w i - z i ≤ b) :
    lse w - lse z ≤ b := by
  have h1 : lse w ≤ lse (fun i => z i + b) := lse_mono w _ (fun i => by have := h i; linarith)
  rw [lse_add_const] at h1
  linarith

/-- **`logsumexp` 1-Lipschitz по равномерной норме:** `|lse w − lse z| ≤ max_i |w i − z i|`. -/
theorem lse_lipschitz_inf (z w : V → ℝ) (b : ℝ) (hb : ∀ i, |w i - z i| ≤ b) :
    |lse w - lse z| ≤ b := by
  have hlo : ∀ i, w i - z i ≤ b := fun i => (abs_le.mp (hb i)).2
  have hhi : ∀ i, z i - w i ≤ b := fun i => by have := (abs_le.mp (hb i)).1; linarith
  rw [abs_le]
  constructor
  · have := lse_sub_le_of_bound w z b hhi
    linarith
  · have := lse_sub_le_of_bound z w b hlo
    linarith

/-- CE с one-hot меткой `y`: `CE z = lse z − z y`. -/
noncomputable def ceOneHot (y : V) (z : V → ℝ) : ℝ := lse z - z y

/-- **CE 2-Lipschitz по логитам в равномерной норме** (`Lc ≤ 2`; точнее —
`|ΔCE| ≤ |Δlse| + |Δz_y| ≤ 2·‖h‖_∞`). -/
theorem ce_lipschitz_inf_two (y : V) (z h : V → ℝ) (b : ℝ) (hb : ∀ i, |h i| ≤ b) :
    |ceOneHot y (fun i => z i + h i) - ceOneHot y z| ≤ 2 * b := by
  unfold ceOneHot
  have h1 : |lse (fun i => z i + h i) - lse z| ≤ b := by
    rw [abs_sub_comm]; exact lse_lipschitz_inf (fun i => z i + h i) z b (fun i => by simpa using hb i)
  have h2 : |h y| ≤ b := hb y
  have heq : (lse (fun i => z i + h i) - (fun i => z i + h i) y) - (lse z - z y)
      = (lse (fun i => z i + h i) - lse z) - h y := by ring
  simp only []
  rw [heq]
  calc |(lse (fun i => z i + h i) - lse z) - h y| ≤ |lse (fun i => z i + h i) - lse z| + |h y| :=
        abs_sub _ _
    _ ≤ b + b := add_le_add h1 h2
    _ = 2 * b := by ring

end CELipschitz

/-- **Редкая строка всё же вредит: точная нижняя граница.** Если логит класса `j` сдвинут
вверх на `d ≥ 0` при неизменных прочих логитах, `lse` растёт не меньше чем на
`log (1 + p_j (e^d − 1))`, где `p_j` — вероятность класса `j` до сдвига. Рост
экспоненциален по `d`: при `d = 10` даже `p_j = 10⁻⁴` даёт `Δlse ≥ 1.16` nat. Поэтому
«редкая строка не даёт вклада» верно лишь пока остаток её логита мал. -/
theorem lse_shift_lower_bound {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (z : V → ℝ) (j : V) (d : ℝ) (hd : 0 ≤ d) :
    lse z + Real.log (1 + softmax z j * (Real.exp d - 1))
      ≤ lse (fun i => if i = j then z j + d else z i) := by
  have hS : 0 < ∑ i, Real.exp (z i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hed : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr hd
  set S : ℝ := ∑ i, Real.exp (z i) with hSdef
  have hform : Real.exp (z j) / S * (Real.exp d - 1)
      = Real.exp (z j) * (Real.exp d - 1) / S := by rw [div_eq_mul_inv]; ring
  have hsplit : S + Real.exp (z j) * (Real.exp d - 1)
      = S * (1 + Real.exp (z j) * (Real.exp d - 1) / S) := by
    field_simp [ne_of_gt hS]
  have hsum : ∑ i, Real.exp (if i = j then z j + d else z i)
      = (∑ i, Real.exp (z i)) + Real.exp (z j) * (Real.exp d - 1) := by
    have hsplit : ∀ i, Real.exp (if i = j then z j + d else z i)
        = (if i = j then Real.exp (z j + d) - Real.exp (z j) else 0) + Real.exp (z i) := by
      intro i; by_cases h : i = j
      · subst h; simp
      · simp [h]
    simp only [hsplit, Finset.sum_add_distrib, Real.exp_add]
    simp
    ring
  have hp : 0 ≤ softmax z j * (Real.exp d - 1) :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hS.le) (sub_nonneg.mpr hed)
  have h1 : 0 < 1 + softmax z j * (Real.exp d - 1) := by positivity
  unfold lse softmax
  rw [hsum]
  have h1' : 0 < 1 + Real.exp (z j) * (Real.exp d - 1) / S := by
    unfold softmax at h1
    rw [hform] at h1; exact h1
  rw [hform, hsplit, Real.log_mul (ne_of_gt hS) (ne_of_gt h1')]



section ScalarResidual

/-! ### Скалярный остаток не мажорирует остаток Якобиана

Внешний отчёт («цикл 2», закон `ScalarTR-BH`): кривизна шага оценивается по скалярному
остатку CE одного шага `Δ_nl = (ce_post − ce_pre) − линейная часть`, `ρ_scalar = Δ_nl/(2η²‖u‖²)`.
Скалярный остаток — это проекция векторного остатка на направление `softmax − δ`;
сдвиг всех логитов на константу даёт нулевую проекцию при сколь угодно большой
суп-норме остатка (`lse_residual_shift_zero`). Поэтому `ρ_scalar` не является
мажорантой `ρ_sup` из `BennettNonlinear` и сам по себе шаг не сертифицирует.
-/

open scoped Classical in
/-- **CE-Липшиц по ширине возмущения (точнее `2·‖h‖∞`).** CE инвариантен к общему сдвигу
логитов, поэтому ошибка зависит только от ширины `max h − min h`:
`|CE(z + h) − CE(z)| ≤ max h − min h`, и `max h − min h ≤ 2·‖h‖∞`. -/
theorem ce_lipschitz_width [Nonempty V] (y : V) (z h : V → ℝ) :
    |ceOneHot y (fun i => z i + h i) - ceOneHot y z|
      ≤ Finset.sup' Finset.univ Finset.univ_nonempty h
        - Finset.inf' Finset.univ Finset.univ_nonempty h := by
  have hup : lse (fun i => z i + h i) - lse z
      ≤ Finset.sup' Finset.univ Finset.univ_nonempty h :=
    lse_sub_le_of_bound z (fun i => z i + h i) _ (fun i => by
      linarith [Finset.le_sup' h (b := i) (Finset.mem_univ i)])
  have hlo : lse z - lse (fun i => z i + h i)
      ≤ -Finset.inf' Finset.univ Finset.univ_nonempty h :=
    lse_sub_le_of_bound (fun i => z i + h i) z _ (fun i => by
      linarith [Finset.inf'_le h (b := i) (Finset.mem_univ i)])
  have hy1 : -h y ≤ -Finset.inf' Finset.univ Finset.univ_nonempty h :=
    neg_le_neg (Finset.inf'_le h (b := y) (Finset.mem_univ y))
  have hy2 : h y ≤ Finset.sup' Finset.univ Finset.univ_nonempty h :=
    Finset.le_sup' h (b := y) (Finset.mem_univ y)
  rw [abs_le]
  constructor
  · unfold ceOneHot
    linarith [hup, hlo, hy1, hy2]
  · unfold ceOneHot
    linarith [hup, hlo, hy1, hy2]

/-- **Сертификат INT-квантования связанной головы (weight tying).** Если каждая строка
матрицы ошибки `E = W − W'` имеет `ℓ₂`-норму `≤ ρ`, то возмущение логитов `δ = E·h`
имеет ширину `≤ 2ρ·‖h‖₂` и `CE(z + E·h) ≤ CE(z) + 2ρ·‖h‖₂`. -/
theorem ce_quant_le_of_row_err {V D : Type} [Fintype V] [Nonempty V] [Fintype D] (y : V)
    (z : V → ℝ) (E : V → D → ℝ) (h : D → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, ∑ j, E i j ^ 2 ≤ ρ ^ 2) :
    ceOneHot y (fun i => z i + ∑ j, E i j * h j)
      ≤ ceOneHot y z + 2 * ρ * Real.sqrt (∑ j, h j ^ 2) := by
  have hpt : ∀ i, |∑ j, E i j * h j| ≤ ρ * Real.sqrt (∑ j, h j ^ 2) := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) h
    have hE : (∑ j, E i j ^ 2) ≤ ρ ^ 2 := hρ i
    have hhs : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2 : (∑ j, E i j * h j) ^ 2 ≤ ρ ^ 2 * ∑ j, h j ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hE hhs)
    have h3 : Real.sqrt ((∑ j, E i j * h j) ^ 2) ≤ Real.sqrt (ρ ^ 2 * ∑ j, h j ^ 2) :=
      Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0] at h3
    exact h3
  have hw := ce_lipschitz_width y z (fun i => ∑ j, E i j * h j)
  have hlo : -(ρ * Real.sqrt (∑ j, h j ^ 2))
      ≤ Finset.inf' Finset.univ Finset.univ_nonempty (fun i => ∑ j, E i j * h j) :=
    Finset.le_inf' (s := Finset.univ) (H := Finset.univ_nonempty)
      (f := fun i => ∑ j, E i j * h j) (a := -(ρ * Real.sqrt (∑ j, h j ^ 2)))
      (fun i _ => neg_le_of_abs_le (hpt i))
  have hup : Finset.sup' Finset.univ Finset.univ_nonempty (fun i => ∑ j, E i j * h j)
      ≤ ρ * Real.sqrt (∑ j, h j ^ 2) :=
    Finset.sup'_le (s := Finset.univ) (H := Finset.univ_nonempty)
      (f := fun i => ∑ j, E i j * h j) (a := ρ * Real.sqrt (∑ j, h j ^ 2))
      (fun i _ => le_of_abs_le (hpt i))
  rw [abs_le] at hw
  linarith

/-- **Полный сертификат weight tying (вход + выход).** Ошибка `E` входит в логиты дважды:
на выходе (`E·h`) и через возмущение скрытого состояния `η`, внесённое квантованием
эмбеддинга на входе и распространённое стволом. Если `‖E_i‖₂ ≤ ρ`, то
`CE(z + E·(h + η)) ≤ CE(z) + 2ρ·(‖h‖₂ + ‖η‖₂)`: ширина аддитивна,
`width(E h + E η) ≤ 2ρ‖h‖ + 2ρ‖η‖`. -/
theorem ce_quant_tied_le {V D : Type} [Fintype V] [Nonempty V] [Fintype D] (y : V)
    (z : V → ℝ) (E : V → D → ℝ) (h η : D → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, ∑ j, E i j ^ 2 ≤ ρ ^ 2) :
    ceOneHot y (fun i => z i + ∑ j, E i j * (h j + η j))
      ≤ ceOneHot y z + 2 * ρ * Real.sqrt (∑ j, h j ^ 2) + 2 * ρ * Real.sqrt (∑ j, η j ^ 2) := by
  have key := ce_quant_le_of_row_err y (fun i => z i + ∑ j, E i j * h j) E η ρ hρ0 hρ
  have base := ce_quant_le_of_row_err y z E h ρ hρ0 hρ
  have hsplit : (fun i => (z i + ∑ j, E i j * h j) + ∑ j, E i j * η j)
      = (fun i => z i + ∑ j, E i j * (h j + η j)) := by
    funext i; simp only [mul_add, Finset.sum_add_distrib, add_assoc]
  rw [hsplit] at key
  linarith

/-- **Рост входной ошибки по глубине (чистая комбинаторика произведений).** Если
возмущение скрытого состояния на слое `l` растёт не более чем в `s l > 0` раз,
то после `n` слоёв `η_n ≤ (∏ s) · η_0`. Теорема ничего не говорит о том, чему равен
`s l`: это её аргумент. (ИСПРАВЛЕНИЕ: ранее здесь стояло «оп-норма веса ×
липшицева константа активации; с `σ_max < 1` ошибка гасится» — для ствола с
нормировкой перед слоем это неверно: множитель слоя зависит от `‖g‖∞`, а не от
`σ_max` весов, и малый `σ_max` относительную ошибку не гасит.) -/
theorem err_grow_prod {n : ℕ} (s : ℕ → ℝ) (η : ℕ → ℝ)
    (hs : ∀ l, 0 < s l) (hstep : ∀ l, η (l + 1) ≤ s l * η l) :
    η n ≤ (∏ l ∈ Finset.range n, s l) * η 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : η (k + 1) ≤ s k * η k := hstep k
    have h2 : s k * η k ≤ s k * ((∏ l ∈ Finset.range k, s l) * η 0) :=
      mul_le_mul_of_nonneg_left ih (le_of_lt (hs k))
    have h3 : s k * ((∏ l ∈ Finset.range k, s l) * η 0)
        = (∏ l ∈ Finset.range (k + 1), s l) * η 0 := by
      rw [Finset.prod_range_succ]
      ring
    exact h1.trans (h2.trans_eq h3)

/-- **Следствие: одинаковые слои.** При `s l = s` для всех `l` усиление за `n` слоёв
равно `s ^ n`: контракция (`s < 1`) гасит ошибку квантования, `s > 1` — усиливает
экспоненциально (числа: `1.1 ^ 16 = 4.6`, `1.25 ^ 16 = 36`). -/
theorem err_grow_const {n : ℕ} {s : ℝ} (η : ℕ → ℝ) (hs : 0 < s)
    (hstep : ∀ l, η (l + 1) ≤ s * η l) :
    η n ≤ s ^ n * η 0 := by
  have h := err_grow_prod (n := n) (fun _ => s) η (fun l => hs) (fun l => by simpa using hstep l)
  rwa [Finset.prod_const, Finset.card_range] at h

/-- **Чувствительность нормировки к возмущению.** Для `x/s − y/t` (выход слоя с
нормировкой `·/s` при возмущении входа `y = x + η` и возмущении нормы `t`):
`‖x/s − y/t‖ ≤ ‖x − y‖/t + ‖x‖·|s − t|/(s·t)` при `s, t > 0`. Ядро оценки входной
ошибки квантования через RMSNorm: нормировка не даёт ей расти по глубине. -/
theorem div_perturb_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    ‖s⁻¹ • x - t⁻¹ • y‖ ≤ ‖x - y‖ / t + ‖x‖ * |s - t| / (s * t) := by
  have hsplit : s⁻¹ • x - t⁻¹ • y = t⁻¹ • (x - y) + (s⁻¹ - t⁻¹) • x := by
    simp only [smul_sub, sub_smul]; abel
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have h1 : ‖t⁻¹ • (x - y)‖ ≤ ‖x - y‖ / t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), div_eq_mul_inv]
    ring_nf
    exact le_rfl
  have hinv : |s⁻¹ - t⁻¹| = |s - t| / (s * t) := by
    rw [show s⁻¹ - t⁻¹ = -(s - t) / (s * t) from by field_simp; ring]
    rw [abs_div, abs_neg, abs_of_pos (mul_pos hs ht)]
  have h2 : ‖(s⁻¹ - t⁻¹) • x‖ ≤ ‖x‖ * |s - t| / (s * t) := by
    rw [norm_smul, Real.norm_eq_abs, hinv, div_eq_mul_inv]
    ring_nf
    exact le_rfl
  have := add_le_add h1 h2
  ring_nf at this ⊢
  linarith

variable {D : Type} [Fintype D] [Nonempty D]

/-- Поточечный масштаб как отображение `N(x)_i = g_i · x_i` на `EuclideanSpace`. -/
noncomputable def scaleMap (g : D → ℝ) (x : EuclideanSpace ℝ D) : EuclideanSpace ℝ D :=
  (EuclideanSpace.equiv D ℝ).symm (fun i => g i * x i)

omit [Fintype D] [Nonempty D] in
theorem scaleMap_zero (g : D → ℝ) : scaleMap g 0 = 0 := by
  unfold scaleMap
  have h : (fun i => g i * (0 : EuclideanSpace ℝ D) i) = 0 := by
    funext i; simp
  rw [h]; exact map_zero _

/-- **`N` — `G`-Липшиц при `|g_i| ≤ G`** (в `ℓ₂`: `Σ g_i² (a_i−b_i)² ≤ G² Σ (a_i−b_i)²`). -/
theorem scaleMap_lipschitz (g : D → ℝ) (G : ℝ) (hG : ∀ i, |g i| ≤ G)
    (a b : EuclideanSpace ℝ D) : ‖scaleMap g a - scaleMap g b‖
      ≤ G * ‖a - b‖ := by
  have hG0 : 0 ≤ G := by
    exact le_trans (norm_nonneg (g (Classical.arbitrary D))) (hG (Classical.arbitrary D))
  have hc : ∀ i, (scaleMap g a - scaleMap g b) i = g i * a i - g i * b i := fun i => rfl
  have hd : ∀ i, (a - b) i = a i - b i := fun i => rfl
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, hc, hd, sq_abs]
  have hsq : ∀ i, (g i * a i - g i * b i) ^ 2 ≤ G ^ 2 * (a i - b i) ^ 2 := by
    intro i
    have hab := abs_le.1 (hG i)
    have hg : (g i) ^ 2 ≤ G ^ 2 := by nlinarith [sq_nonneg (g i - G), sq_nonneg (g i + G)]
    have hv := sq_nonneg (a i - b i)
    have e1 : g i * a i - g i * b i = g i * (a i - b i) := by ring
    rw [e1, sq]
    nlinarith [mul_le_mul_of_nonneg_right hg hv]
  have hsum : (∑ i, (g i * a i - g i * b i) ^ 2) ≤ G ^ 2 * ∑ i, (a i - b i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hsq i, sq_nonneg (a i - b i)]
  have h1 : Real.sqrt (∑ i, (g i * a i - g i * b i) ^ 2)
      ≤ Real.sqrt (G ^ 2 * ∑ i, (a i - b i) ^ 2) := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG0] at h1
  exact h1

/-- Скалярное ядро оценки: `A·d/(s·t) ≤ 3·G·e/t` при `A ≤ (3/2)G t`, `d ≤ e`,
`e ≤ t/2`, `t/2 ≤ s`. Точна (равенство при `s = t/2`). -/
theorem scalar_t2 (A G s t e d : ℝ) (hG : 0 ≤ G) (hA : A ≤ (3 / 2 : ℝ) * G * t)
    (hd : d ≤ e) (_he : e ≤ t / 2) (hs : t / 2 ≤ s) (ht : 0 < t) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) :
    A * d / (s * t) ≤ 3 * G * e / t := by
  rw [div_le_div_iff₀ (by nlinarith [hs, ht]) ht]
  have hb : 0 ≤ (3 / 2 : ℝ) * G * t := by nlinarith [hG, ht]
  have h1 : A * d ≤ (3 / 2 : ℝ) * G * t * e := mul_le_mul hA hd hd0 hb
  have h2 : A * d * t ≤ ((3 / 2 : ℝ) * G * t * e) * t :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt ht)
  have hge : 0 ≤ G * e := mul_nonneg hG he0
  have h3 : (3 / 2 : ℝ) * G * t * e * t ≤ 3 * G * e * (s * t) := by
    have hk : ((3 / 2 : ℝ) * G * t * e * t) = ((3 : ℝ) * G * e * t) * (t / 2) := by ring
    have hk2 : 3 * G * e * (s * t) = ((3 : ℝ) * G * e * t) * s := by ring
    rw [hk, hk2]
    exact mul_le_mul_of_nonneg_left hs (by nlinarith [hge, ht])
  linarith

/-- **Возмущение масштабированной нормировки (ядро RMSNorm).** `N(x) = g ⊙ (x/‖x‖₂)`
(код: `rms_norm(x, g) = x·rsqrt(mean(x²)+ε)·g`). При `‖η‖₂ ≤ ‖x‖₂/2` и
`|g_i| ≤ G`:
`‖N(x+η)/‖x+η‖ − N(x)/‖x‖‖₂ ≤ (11/2)·G·‖η‖₂/‖x‖₂` — нормированный вход связывает
**относительную** ошибку одного шага нормировки константой, зависящей только от
`‖g‖∞` и не зависящей от масштаба `x`. Произведение `∏ σ_max(W_l)` весов в эту
границу не входит: `σ_max` относится к абсолютной ошибке весового слоя, а следующий
шаг нормировки снова делает ошибку относительной. Вид множителя слоя `c_l` для
рекурсии по глубине этой леммой НЕ задаётся (ИСПРАВЛЕНИЕ: ранее здесь стояло
`∏ (G_l·σ_max(W_l)/√d)·(11/2)` — формула смешивала относительную и абсолютную
ошибку и численно не подтвердилась). -/
theorem rms_perturb_le (x η : EuclideanSpace ℝ D) (g : D → ℝ) (G : ℝ)
    (hx : 0 < ‖x‖) (hη : ‖η‖ ≤ ‖x‖ / 2) (hG : ∀ i, |g i| ≤ G) :
    ‖(‖x + η‖⁻¹ • scaleMap g (x + η)) - (‖x‖⁻¹ • scaleMap g x)‖
      ≤ (11 / 2 : ℝ) * G * ‖η‖ / ‖x‖ := by
  have hG0 : 0 ≤ G := by
    exact le_trans (norm_nonneg (g (Classical.arbitrary D))) (hG (Classical.arbitrary D))
  have key : x + η - x = η := by abel
  have h := abs_norm_sub_norm_le (x + η) x
  rw [key, abs_le] at h
  have hsn : -‖η‖ ≤ ‖x + η‖ - ‖x‖ := h.1
  have hns : ‖x + η‖ - ‖x‖ ≤ ‖η‖ := h.2
  have hs : ‖x‖ / 2 ≤ ‖x + η‖ := by linarith
  have hs0 : 0 < ‖x + η‖ := lt_of_lt_of_le (by linarith) hs
  have hlip := scaleMap_lipschitz g G hG (x + η) x
  rw [key] at hlip
  have hA : ‖scaleMap g (x + η)‖ ≤ (3 / 2 : ℝ) * G * ‖x‖ := by
    have h1 := scaleMap_lipschitz g G hG (x + η) 0
    rw [scaleMap_zero] at h1
    have h1' : ‖scaleMap g (x + η)‖ ≤ G * ‖x + η‖ := by simpa using h1
    have hm := mul_le_mul_of_nonneg_left (show ‖x + η‖ ≤ (3 / 2 : ℝ) * ‖x‖ by linarith) hG0
    nlinarith [h1', hm]
  have h0 := div_perturb_le (scaleMap g (x + η)) (scaleMap g x) (‖x + η‖) (‖x‖) hs0 hx
  have hab : |‖x + η‖ - ‖x‖| ≤ ‖η‖ := abs_le.2 ⟨hsn, hns⟩
  have ht1 : ‖scaleMap g (x + η) - scaleMap g x‖ / ‖x‖ ≤ 2 * G * ‖η‖ / ‖x‖ := by
    rw [div_le_div_iff₀ hx hx]
    have hm : G * ‖η‖ ≤ 2 * (G * ‖η‖) := by nlinarith [mul_nonneg hG0 (norm_nonneg η)]
    nlinarith [hlip, hm]
  have ht2 : ‖scaleMap g (x + η)‖ * |‖x + η‖ - ‖x‖| / (‖x + η‖ * ‖x‖)
      ≤ 3 * G * ‖η‖ / ‖x‖ :=
    scalar_t2 (‖scaleMap g (x + η)‖) G (‖x + η‖) (‖x‖) (‖η‖) (|‖x + η‖ - ‖x‖|)
      hG0 hA hab (show ‖η‖ ≤ ‖x‖ / 2 from hη) hs hx (abs_nonneg _)
      (norm_nonneg η)
  have hle : ‖(‖x + η‖⁻¹ • scaleMap g (x + η)) - (‖x‖⁻¹ • scaleMap g x)‖
      ≤ (2 * G * ‖η‖ + 3 * G * ‖η‖) / ‖x‖ := by
    rw [add_div]
    exact h0.trans (add_le_add ht1 ht2)
  have hlt : (2 * G * ‖η‖ + 3 * G * ‖η‖) / ‖x‖ ≤ (11 / 2 : ℝ) * G * ‖η‖ / ‖x‖ := by
    rw [div_le_div_iff₀ hx hx]
    nlinarith [mul_nonneg hG0 (norm_nonneg η)]
  exact hle.trans hlt

/-- **Сертификат CE при квантовании связанного `emb`, `L`-слойный ствол.** Ошибка `E`
(`‖E_i‖₂ ≤ ρ`) входит на выходе (`E·h`) и через входное возмущение скрытого состояния
`η_L`, распространённое по глубине: `η_{l+1} ≤ c_l·η_l`; множители `c_l` — аргумент
теоремы, их вид должен быть обоснован отдельно. (ИСПРАВЛЕНИЕ: ранее здесь
утверждалось `c_l = (11/2)·G_l·σ_max(W_l)` из `rms_perturb_le`; это неверно —
лемма оценивает относительную ошибку с множителем `K·G` без `σ_max`, а граница с
`K·G·σ_max` при `σ_max < 1` уже истины.) Тогда
`CE_q ≤ CE + 2ρ·‖h‖₂ + 2ρ·(∏ c_l)·η_0`. -/
theorem ce_quant_cert_depth {V D : Type} [Fintype V] [Nonempty V] [Fintype D] {L : ℕ}
    (y : V) (z : V → ℝ) (E : V → D → ℝ) (h η : D → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, ∑ j, E i j ^ 2 ≤ ρ ^ 2) (c : ℕ → ℝ) (ηn : ℕ → ℝ)
    (hs : ∀ l, 0 < c l) (hstep : ∀ l, ηn (l + 1) ≤ c l * ηn l)
    (heta : Real.sqrt (∑ j, η j ^ 2) ≤ ηn L) :
    ceOneHot y (fun i => z i + ∑ j, E i j * (h j + η j))
      ≤ ceOneHot y z + 2 * ρ * Real.sqrt (∑ j, h j ^ 2)
        + 2 * ρ * ((∏ l ∈ Finset.range L, c l) * ηn 0) := by
  have hmain := ce_quant_tied_le y z E h η ρ hρ0 hρ
  have hprod := err_grow_prod (n := L) c ηn hs hstep
  have hη : Real.sqrt (∑ j, η j ^ 2) ≤ (∏ l ∈ Finset.range L, c l) * ηn 0 :=
    heta.trans hprod
  have hmul : 2 * ρ * Real.sqrt (∑ j, η j ^ 2)
      ≤ 2 * ρ * ((∏ l ∈ Finset.range L, c l) * ηn 0) :=
    mul_le_mul_of_nonneg_left hη (mul_nonneg (by norm_num) hρ0)
  linarith

open scoped RealInnerProductSpace

/-- **Скалярное ядро леммы о нормировке (точная константа).** Для `a = ‖x‖`, `b = ‖y‖ > 0`:
`‖x/a − y/b‖² ≤ 4‖x − y‖²/(a+b)²`, т.е. `‖x/a − y/b‖ ≤ 2‖x−y‖/(a+b)`.
Точная константа (числа: отношение ровно `1.000000` на 200000 розыгрышей;
форма `‖x−y‖/max(a,b)` ложна — `1.68`). -/
theorem norm_div_two_over_sum_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxy : ⟪x, y⟫ ≤ a * b) (hyx : -(a * b) ≤ ⟪x, y⟫)
    (hx : ‖x‖ = a) (hy : ‖y‖ = b) :
    ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 ≤ (4 * ‖x - y‖ ^ 2) / (a + b) ^ 2 := by
  have hna : ‖a⁻¹ • x‖ = 1 := by
    rw [norm_smul, hx, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
    field_simp
  have hnb : ‖b⁻¹ • y‖ = 1 := by
    rw [norm_smul, hy, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb)]
    field_simp
  have hinner : ⟪a⁻¹ • x, b⁻¹ • y⟫ = ⟪x, y⟫ / (a * b) := by
    rw [inner_smul_left, inner_smul_right]
    simp only [map_inv₀, conj_trivial]
    field_simp
  have key : ∀ u v : E, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫ := by
    intro u v
    have h := norm_sub_sq_real u v
    nlinarith [h]
  rw [key (a⁻¹ • x) (b⁻¹ • y), hna, hnb, hinner, key x y, hx, hy]
  rw [le_div_iff₀ (sq_pos_of_pos (add_pos ha hb))]
  have hab : 0 < a * b := mul_pos ha hb
  have hge : 0 ≤ a * b - ⟪x, y⟫ := sub_nonneg.2 hxy
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have hle : 0 ≤ a * b + ⟪x, y⟫ := by linarith
  have hm1 : 0 ≤ (a * b - ⟪x, y⟫) * (a - b) ^ 2 := mul_nonneg hge hsq
  have hm2 : 0 ≤ (a * b + ⟪x, y⟫) * (a - b) ^ 2 := mul_nonneg hle hsq
  have hab2 : 0 < a * b * (a + b) ^ 2 := mul_pos hab (sq_pos_of_pos (add_pos ha hb))
  apply le_of_mul_le_mul_left _ hab2
  field_simp
  nlinarith [hm1, hm2, sq_nonneg (a + b), mul_pos hab hab]

omit [Fintype D] [Nonempty D] in
/-- `scaleMap` перестановочен со скаляром: `c • N(v) = N(c • v)`. -/
theorem scaleMap_smul (g : D → ℝ) (c : ℝ) (v : EuclideanSpace ℝ D) :
    c • scaleMap g v = scaleMap g (c • v) := by
  ext i
  simp [scaleMap, smul_eq_mul, mul_left_comm]

open scoped RealInnerProductSpace in
omit [Fintype D] [Nonempty D] in
/-- **Кирпич свидетеля:** при константном весе `g ≡ G` масштаб `scaleMap g` — это
умножение на `G`. -/
theorem scaleMap_const [DecidableEq D] (G : ℝ) (g : D → ℝ) (hg : ∀ i, g i = G)
    (v : EuclideanSpace ℝ D) :
    scaleMap g v = G • v := by
  ext i
  simp only [scaleMap, PiLp.continuousLinearEquiv_symm_apply, hg i]
  simp

omit [Nonempty D] in
/-- **Свидетель: множитель ошибки нормированного слоя не содержит `σ_max` весов.**
Для `x = e_a`, возмущения `η = ε • e_b` (`b ≠ a`), константного веса `g ≡ G` и
нормированного слоя `N(x) = scaleMap g (x / ‖x‖)` квадрат разности
`‖N(x + η) - N(x)‖²` равен `G² (2 - 2/√(1 + ε²))`, а относительная ошибка
`‖N(x+η) - N(x)‖ / ‖N(x)‖` равна `√(2 - 2/√(1 + ε²)) ≈ ε` и **не зависит от `G`**.
Масштаб весов сокращается: ошибка этого шага от `σ_max` не зависит, поэтому
«`σ_max < 1` гасит ошибку» и множитель `K • G • σ_max` в относительной ошибке — неверно. -/
theorem rms_rel_err_witness [DecidableEq D] (a b : D) (hab : a ≠ b) (G ε : ℝ) (g : D → ℝ)
    (hg : ∀ i, g i = G) :
    ‖scaleMap g ((‖EuclideanSpace.single a (1 : ℝ) + ε • EuclideanSpace.single b (1 : ℝ)‖ ⁻¹) •
        (EuclideanSpace.single a (1 : ℝ) + ε • EuclideanSpace.single b (1 : ℝ)))
      - scaleMap g ((‖(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ D)‖ ⁻¹) •
        EuclideanSpace.single a (1 : ℝ))‖ ^ 2
      = G ^ 2 * (2 - 2 / Real.sqrt (1 + ε ^ 2)) := by
  have h1 : ‖(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ D)‖ = 1 := by simp
  have hsq : ‖(EuclideanSpace.single a (1 : ℝ) + ε • EuclideanSpace.single b (1 : ℝ) :
      EuclideanSpace ℝ D)‖ ^ 2 = 1 + ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp [hab]
    ring
  have hnorm : ‖(EuclideanSpace.single a (1 : ℝ) + ε • EuclideanSpace.single b (1 : ℝ) :
      EuclideanSpace ℝ D)‖ = Real.sqrt (1 + ε ^ 2) := by
    rw [← hsq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [← scaleMap_smul, ← scaleMap_smul, h1, inv_one, one_smul, scaleMap_const G g hg,
    scaleMap_const G g hg, hnorm]
  set c : ℝ := G * (Real.sqrt (1 + ε ^ 2))⁻¹ with hc
  rw [smul_smul, mul_comm]
  set v : EuclideanSpace ℝ D :=
    EuclideanSpace.single a (1 : ℝ) + ε • EuclideanSpace.single b (1 : ℝ) with hv
  have hv2 : ‖v‖ ^ 2 = 1 + ε ^ 2 := by
    rw [hv]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp [hab]
    ring
  have hs : Real.sqrt (1 + ε ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  rw [norm_sub_sq_real]
  rw [show ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]]
  rw [hv2]
  rw [show ‖G • EuclideanSpace.single a (1:ℝ)‖ ^ 2 = G ^ 2 by
    simp [norm_smul, Real.norm_eq_abs, sq_abs]]
  simp only [inner_smul_right, EuclideanSpace.inner_single_right]
  have hco : v.ofLp a = 1 := by
    rw [hv]
    simp [hab]
  have hco2 : (c • v).ofLp a = c := by
    simp [hco]
  rw [hco2]
  rw [hc]
  simp only [starRingEnd_apply, one_mul]
  have hs2 : Real.sqrt (1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  simp only [star_trivial]
  rw [hs2]
  field_simp [hs]
  rw [hs2]
  ring

/-- **Точная чувствительность масштабированной нормировки (RMSNorm).** Для
`N(x) = g ⊙ (x/‖x‖₂)` при `‖η‖₂ ≤ ‖x‖₂/2` и `|g_i| ≤ G`:
`‖N(x+η) − N(x)‖₂ ≤ (4/3)·G·‖η‖₂/‖x‖₂` — в `4.1` раза точнее `rms_perturb_le`
(`11/2`); числа: отношение стремится к `1` при `‖η‖/‖x‖ → 0`. -/
theorem rms_perturb_le_tight (x η : EuclideanSpace ℝ D) (g : D → ℝ) (G : ℝ)
    (hx : 0 < ‖x‖) (hη : ‖η‖ ≤ ‖x‖ / 2) (hG : ∀ i, |g i| ≤ G) :
    ‖(‖x + η‖⁻¹ • scaleMap g (x + η)) - (‖x‖⁻¹ • scaleMap g x)‖
      ≤ (4 / 3 : ℝ) * G * ‖η‖ / ‖x‖ := by
  have hG0 : 0 ≤ G := by
    exact le_trans (norm_nonneg (g (Classical.arbitrary D))) (hG (Classical.arbitrary D))
  have key : x + η - x = η := by abel
  have h := abs_norm_sub_norm_le (x + η) x
  rw [key, abs_le] at h
  have hs : ‖x‖ / 2 ≤ ‖x + η‖ := by linarith
  have hs0 : 0 < ‖x + η‖ := lt_of_lt_of_le (by linarith) hs
  have hcs1 : ⟪x + η, x⟫ ≤ ‖x + η‖ * ‖x‖ := real_inner_le_norm (x + η) x
  have hcs2 : -(‖x + η‖ * ‖x‖) ≤ ⟪x + η, x⟫ := by
    have hn := real_inner_le_norm (-(x + η)) x
    simp only [inner_neg_left, norm_neg] at hn
    linarith
  have hsq := norm_div_two_over_sum_sq (x + η) x (‖x + η‖) (‖x‖) hs0 hx hcs1 hcs2 rfl rfl
  rw [key] at hsq
  -- без извлечения корня: A^2 <= B^2 при A, B >= 0  =>  A <= B
  have hB : 0 ≤ 2 * ‖η‖ / (‖x + η‖ + ‖x‖) := by positivity
  have hBsq : (2 * ‖η‖ / (‖x + η‖ + ‖x‖)) ^ 2 = 4 * ‖η‖ ^ 2 / (‖x + η‖ + ‖x‖) ^ 2 := by
    field_simp
    ring
  have hnorm : ‖(‖x + η‖⁻¹ • (x + η)) - (‖x‖⁻¹ • x)‖ ≤ 2 * ‖η‖ / (‖x + η‖ + ‖x‖) := by
    rw [← hBsq] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) hB).mp hsq
  have hscale : ‖scaleMap g ((‖x + η‖⁻¹ • (x + η))) - scaleMap g (‖x‖⁻¹ • x)‖
      ≤ G * ‖(‖x + η‖⁻¹ • (x + η)) - (‖x‖⁻¹ • x)‖ :=
    scaleMap_lipschitz g G hG _ _
  have hsplit : (‖x + η‖⁻¹ • scaleMap g (x + η)) - (‖x‖⁻¹ • scaleMap g x)
      = scaleMap g ((‖x + η‖⁻¹ • (x + η))) - scaleMap g (‖x‖⁻¹ • x) := by
    rw [← scaleMap_smul, ← scaleMap_smul]
  have hfrac : 2 / (‖x + η‖ + ‖x‖) ≤ (4 / 3 : ℝ) / ‖x‖ := by
    rw [div_le_div_iff₀ (by linarith) hx]
    nlinarith [hs, hx]
  have e1 : 2 * ‖η‖ / (‖x + η‖ + ‖x‖) = ‖η‖ * (2 / (‖x + η‖ + ‖x‖)) := by ring
  have e2 : (4 / 3 : ℝ) * ‖η‖ / ‖x‖ = ‖η‖ * ((4 / 3 : ℝ) / ‖x‖) := by ring
  have hmul : G * (2 * ‖η‖ / (‖x + η‖ + ‖x‖)) ≤ G * ((4 / 3 : ℝ) * ‖η‖ / ‖x‖) := by
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (norm_nonneg η)) hG0
  rw [hsplit]
  calc ‖scaleMap g ((‖x + η‖⁻¹ • (x + η))) - scaleMap g (‖x‖⁻¹ • x)‖
      ≤ G * ‖(‖x + η‖⁻¹ • (x + η)) - (‖x‖⁻¹ • x)‖ := hscale
    _ ≤ G * (2 * ‖η‖ / (‖x + η‖ + ‖x‖)) := mul_le_mul_of_nonneg_left hnorm hG0
    _ ≤ G * ((4 / 3 : ℝ) * ‖η‖ / ‖x‖) := hmul
    _ = (4 / 3 : ℝ) * G * ‖η‖ / ‖x‖ := by ring

/-- **Мост «закон → логиты» (C-движок `logic_bridge.apply_law_bridge`): точный выигрыш.**
На позиции, где закон верен (истинный класс `y` допустим), маскирование вероятностей
с перенормировкой уменьшает CE ровно на `−log S`, где `S` — суммарная масса
допустимых классов (`S ≤ 1`): `CE_masked = CE + log S ≤ CE` (выигрыш `−log S`). Числа: при средней
убранной массе `m ≈ 0.5` выигрыш `0.73 nat` (замер кода: `0.943 → 0.754`). -/
theorem ce_mask_eq_of_valid {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (p : V → ℝ) (y : V) (A : V → Prop) [DecidablePred A] (hp0 : 0 < p y)
    (hy : A y) (hS : 0 < ∑ i, (if A i then p i else 0)) :
    -Real.log ((if A y then p y else 0) / ∑ i, (if A i then p i else 0))
      = -Real.log (p y) + Real.log (∑ i, (if A i then p i else 0)) := by
  rw [ite_eq_left hy, Real.log_div (ne_of_gt hp0) (ne_of_gt hS)]
  ring

/-- **Уязвимость моста: закон ошибся на позиции.** Если истинный класс `y` недопустим
(`¬ A y`), маскированная вероятность равна нулю и CE обращается в бесконечность
(в коде — `−log 1e-30 ≈ 69 nat` на такой позиции). Закон «верен на 100 % наблюдений
своей фазы» — эмпирический факт конечной выборки; при доле ошибок `α > 0` средний CE
моста равен `+∞`. Числа: `α = 0.001` уже даёт `ΔCE = +∞`; мягкий вариант
(умножать недопустимые на `α`, а не на `0`) при `α = 0.05` всё ещё даёт `−0.53 nat`. -/
theorem ce_mask_invalid_eq_zero {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (p : V → ℝ) (y : V) (A : V → Prop) [DecidablePred A]
    (hy : ¬ A y) :
    (if A y then p y else 0) / ∑ i, (if A i then p i else 0) = 0 := by
  rw [ite_eq_right hy, zero_div]

/-- **Мягкий мост «закон → логиты»: точная формула (общий случай).** Недопустимые классы умножаются
на `α > 0` вместо `0`, затем перенормировка (`S` — масса допустимых). Формула
верна и при верном, и при ошибочном законе: множитель `if A y then 1 else α`
попадает в CE как `−log` от него. При верном законе: `CE_soft = CE + log (S + α·(1−S))`;
при ошибочном закон конечен: `CE_soft = CE − log α + log (…)`. При `α = 1` мост
ничего не меняет. Числа (`S ≈ 0.5`):
`α = 10⁻⁴` даёт `−0.732 nat` против `−0.733` у жёсткого моста. -/
theorem ce_soft_mask_eq_of_valid {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (p : V → ℝ) (y : V) (A : V → Prop) [DecidablePred A] (α : ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : 0 < α)
    (hS : 0 < ∑ i, (if A i then p i else 0)) :
    -Real.log ((p y * (if A y then 1 else α)) / (∑ i, p i * (if A i then 1 else α)))
      = -Real.log (p y) - Real.log (if A y then 1 else α)
        + Real.log (∑ i, (if A i then p i else 0) + α * (1 - ∑ i, (if A i then p i else 0))) := by
  have hsplit : ∑ i, p i * (if A i then 1 else α)
      = (∑ i, (if A i then p i else 0)) + α * (1 - ∑ i, (if A i then p i else 0)) := by
    have h1 : ∑ i, p i * (if A i then 1 else α)
        = (∑ i, (if A i then p i else 0)) + α * ∑ i, (if A i then 0 else p i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split <;> ring
    have h2 : (∑ i, (if A i then 0 else p i)) = 1 - ∑ i, (if A i then p i else 0) := by
      have h3 : (∑ i, (if A i then p i else 0)) + (∑ i, (if A i then 0 else p i)) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i, ((if A i then p i else 0) + (if A i then 0 else p i)) = ∑ i, p i :=
              Finset.sum_congr rfl fun i _ => by split <;> simp
          _ = 1 := hsum
      linarith [h3]
    rw [h1, h2]
  have hS1 : ∑ i, (if A i then p i else 0) ≤ 1 := by
    have h3 : (∑ i, (if A i then p i else 0)) + (∑ i, (if A i then 0 else p i)) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i, ((if A i then p i else 0) + (if A i then 0 else p i)) = ∑ i, p i :=
            Finset.sum_congr rfl fun i _ => by split <;> simp
        _ = 1 := hsum
    have hnn : 0 ≤ ∑ i, (if A i then 0 else p i) :=
      Finset.sum_nonneg fun i _ => by split <;> [exact le_refl 0; exact (hp i).le]
    linarith [h3]
  have hden : 0 < (∑ i, (if A i then p i else 0)) + α * (1 - ∑ i, (if A i then p i else 0)) := by
    have hnn : 0 ≤ α * (1 - ∑ i, (if A i then p i else 0)) :=
      mul_nonneg hα.le (by linarith [hS1])
    linarith [hS]
  rw [hsplit, Real.log_div (mul_pos (hp y) (by split <;> positivity)).ne' (ne_of_gt hden)]
  rw [Real.log_mul (hp y).ne' (by split <;> positivity)]
  ring

/-- `log (1 + x) ≤ x` для `x ≥ 0` (через `log y ≤ y − 1`). -/
theorem log_one_add_le (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

/-- **Цена мягкости моста.** При верном законе мягкий мост проигрывает жёсткому
ровно `log (S + α(1−S)) − log S = log (1 + α(1−S)/S) ≤ α·(1−S)/S`. Числа
(`α = 10⁻⁴`): максимум `2.92·10⁻³ nat`, граница `2.93·10⁻³` — точна. -/
theorem ce_soft_mask_price_le (S α : ℝ) (hS0 : 0 < S) (hS1 : S ≤ 1) (hα : 0 ≤ α) :
    Real.log (S + α * (1 - S)) - Real.log S ≤ α * (1 - S) / S := by
  have hnum : 0 ≤ α * (1 - S) := mul_nonneg hα (by linarith)
  have hratio : (S + α * (1 - S)) / S = 1 + α * (1 - S) / S := by
    field_simp
  have hstep1 : Real.log (S + α * (1 - S)) - Real.log S = Real.log ((S + α * (1 - S)) / S) :=
    (Real.log_div (by linarith) (ne_of_gt hS0)).symm
  have hstep2 : Real.log ((S + α * (1 - S)) / S) = Real.log (1 + α * (1 - S) / S) := by
    rw [hratio]
  have hstep3 : Real.log (1 + α * (1 - S) / S) ≤ α * (1 - S) / S :=
    log_one_add_le _ (div_nonneg hnum hS0.le)
  linarith

/-- **Сдвиг всех логитов на константу невидим для скалярной невязки.** Линейная часть
остатка CE по `softmax` равна `Σ p_i·r_i`; при `r = const` точный остаток
`lse (z + r) − lse z − Σ p_i r_i` равен нулю — при сколь угодно большой `‖r‖_∞`.
Следовательно скалярный остаток по одному шагу (`ρ_scalar` внешнего отчёта) НЕ
мажорирует суп-норму остатка Якобиана: он может быть нулевым при непустом
нелинейном сдвиге. -/
theorem lse_residual_shift_zero [Fintype V] [DecidableEq V] [Nonempty V] (z : V → ℝ) (c : ℝ) :
    lse (fun i => z i + c) - lse z - ∑ i, softmax z i * c = 0 := by
  rw [lse_add_const]
  have hs : ∑ i, softmax z i = 1 := by
    unfold softmax
    rw [← Finset.sum_div]
    exact div_self (sum_exp_pos z).ne'
  rw [← Finset.sum_mul, hs, one_mul]
  ring

end ScalarResidual

section FBias

/-- **Доменный сдвиг частот при замороженном выходном смещении.** `b_out = log p`
(защищено: частоты старых доменов), `F_bias = log q − log p` — добавка только на пути
нового домена. Тогда `b_out + F_bias = log q`: новый домен стартует со своим априором
(softmax равна `q`), а старые домены, где `F_bias` не применяется, продолжают видеть `p`. -/
theorem f_bias_switches_prior {V : Type} [Fintype V] [Nonempty V] (p q : V → ℝ)
    (hp : ∀ x, 0 < p x) (hps : ∑ x, p x = 1) (hq : ∀ x, 0 < q x) (hqs : ∑ x, q x = 1) :
    softmax (fun x => Real.log (p x) + (Real.log (q x) - Real.log (p x))) = q
      ∧ softmax (fun x => Real.log (p x) + 0) = p := by
  constructor
  · rw [show (fun x => Real.log (p x) + (Real.log (q x) - Real.log (p x))) = (fun x => Real.log (q x))
      by funext x; ring]
    exact softmax_log_eq q hq hqs
  · rw [show (fun x => Real.log (p x) + 0) = (fun x => Real.log (p x)) by funext x; ring]
    exact softmax_log_eq p hp hps

/-- **Сдвиг всех логитов на константу не меняет распределения** — поэтому `F_bias`
обязана быть неконстантной по словарю, иначе она ничего не переключает. -/
theorem f_bias_const_inert {V : Type} [Fintype V] [Nonempty V] (z : V → ℝ) (c : ℝ) :
    softmax (fun x => z x + c) = softmax z := by
  funext x
  unfold softmax
  simp only [Real.exp_add]
  rw [← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

end FBias

variable {ι : Type}

/-! ## Дедупликация контекстов батча: точная идентичность градиента -/

/-- Вспомогательное тождество перегруппировки: для любой функции `g : C → V → M`
выполнено `∑ i ∈ s, g (c i) (y i) = ∑ k, ∑_{i ∈ s, c i = k} g k (y i)`
(пустые волокна дают ноль). -/
theorem sum_context_fiberwise {V C M : Type} [Fintype C] [DecidableEq C] [AddCommMonoid M]
    (s : Finset ι) (c : ι → C) (y : ι → V) (g : C → V → M) :
    ∑ i ∈ s, g (c i) (y i) = ∑ k, ∑ i ∈ s with c i = k, g k (y i) := by
  have h := Finset.sum_fiberwise (s := s) (g := c) (f := fun i => g (c i) (y i))
  refine h.symm.trans ?_
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- **Exact Identical-Table Gradient Fusion.** Батчевый градиент CE по логитам —
сумма по образцам `softmax (z (c i)) − e_{y i}` (контекст `c i` задаёт логиты `z`,
цель — `y i`). Логиты зависят только от контекста, поэтому сумма перегруппируется
по контекстам: на каждый УНИКАЛЬНЫЙ контекст нужен один `softmax (z k)` и
накопленные цели `∑_{i : c i = k} e_{y i}`. Градиент В ТОЧНОСТИ тот же (не
приближение); число forward-проходов падает с `#s` до `#(s.image c)`. -/
theorem batch_grad_fusion {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    [DecidableEq C] [DecidableEq V] (s : Finset ι) (c : ι → C) (y : ι → V) (z : C → V → ℝ) :
    (fun v => ∑ i ∈ s, (softmax (z (c i)) v - if y i = v then 1 else 0))
      = fun v => ∑ k, ∑ i ∈ s with c i = k, (softmax (z k) v - if y i = v then 1 else 0) := by
  funext v
  exact sum_context_fiberwise s c y (fun k t => softmax (z k) v - if t = v then 1 else 0)

/-- Число forward-проходов после дедупликации — число уникальных контекстов,
оно не превосходит размера батча. -/
theorem unique_contexts_card_le {C : Type} [DecidableEq C]
    (s : Finset ι) (c : ι → C) : (s.image c).card ≤ s.card :=
  Finset.card_image_le

end Hagi.Model.SoftmaxPerturb
