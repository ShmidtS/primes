/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Growth.Grow
import Hagi.Model.SoftmaxPerturb

/-! ## У CE-головы нет глобального PL: градиент ограничен, потеря нет -/

open scoped BigOperators

namespace Hagi

/-- **Нет глобального PL при ограниченном градиенте.** Если градиент ограничен
(`‖g w‖² ≤ G²` всюду), а потеря принимает сколь угодно большие значения, то ни при каком
`μ > 0` PL-неравенство `μ·(L − L*) ≤ ‖g‖²/2` не может выполняться везде: достаточно взять
точку, где `L − L*` превышает `G²/(2μ)`. -/
theorem no_global_pl_of_bounded_gradient {W : Type} (L Lstar : ℝ) (mu G : ℝ)
    (hmu : 0 < mu) (hG : 0 ≤ G)
    (hbig : Lstar + G ^ 2 / (2 * mu) < L) :
    ¬ (mu * (L - Lstar) ≤ G ^ 2 / 2) := by
  intro h
  have hmu2 : 0 < 2 * mu := by linarith
  have hkey : G ^ 2 / 2 < mu * (L - Lstar) := by
    have h1 : G ^ 2 / (2 * mu) < L - Lstar := by linarith
    have h2 := (div_lt_iff₀ hmu2).1 h1
    have h3 : G ^ 2 = 2 * (G ^ 2 / 2) := by ring
    nlinarith
  linarith

/-- **PL для CE-головы требует ограниченной области.** Градиент CE по логитам ограничен:
`‖∇CE‖² ≤ 2` (`ce_grad_l2_sq_le_two`). Если CE на некоторой точке превышает `L* + 1/μ`,
то в этой точке PL-неравенство `μ·(CE − L*) ≤ ‖∇CE‖²/2` нарушается. Значит h_emp_pl
для softmax-головы верен только внутри области, где CE не превосходит `L* + 1/μ`. -/
theorem ce_pl_needs_bounded_region {V : Type} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (y : V) (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1)
    (Lstar mu ce : ℝ) (hmu : 0 < mu)
    (hce : Lstar + 2 / (2 * mu) < ce) :
    ¬ (mu * (ce - Lstar) ≤ (∑ j, (p j - if j = y then 1 else 0) ^ 2) / 2) := by
  intro h
  have hgrad : (∑ j, (p j - if j = y then 1 else 0) ^ 2) / 2 ≤ 1 := by
    have := Hagi.Model.SoftmaxPerturb.ce_grad_l2_sq_le_two p y hp hps
    linarith
  have hmu2 : 0 < 2 * mu := by linarith
  have hkey : 1 < mu * (ce - Lstar) := by
    have h1 : 2 / (2 * mu) < ce - Lstar := by linarith
    have h2 := (div_lt_iff₀ hmu2).1 h1
    nlinarith
  linarith

end Hagi
