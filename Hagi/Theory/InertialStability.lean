import Mathlib

/-!
# InertialStability: граница устойчивости NAG **строже** границы heavy-ball при `m > 0`

Характеристические полиномы шага с моментом `m` и скоростью `η` на моде кривизны `λ`:

* heavy-ball: `z² − p z + q`, `p = 1 + m − ηλ`, `q = m`; по Джури
  `|m| < 1 ∧ 0 < ηλ < 2(1+m)`;
* Nesterov: `p = (1+m)(1−ηλ)`, `q = m(1−ηλ)`; по Джури
  `|m| < 1 ∧ 0 < ηλ < 2(1+m)/(1+2m)`.

**Содержание.** При `m > 0` верхняя граница NAG **строго меньше** границы HB
(`nag_bound_lt_hb`), и существует полоса шагов, устойчивая для HB и **неустойчивая** для NAG
(`gap_exists`). Значит пара `(η*, m*)`, оптимальная для HB, **непереносима** в NAG без пересчёта:
она может лежать в этой полосе. При `m = 0` границы совпадают (`bounds_agree_at_zero`) — расхождение
создаётся именно моментом.

Численно (`docs/PRIORITY-FIXES.md` P2-177): при `m = 0.9` граница HB `3.80`, граница NAG `1.36` —
полоса шириной `2.44`; в полосе, например при `ηλ = 2.0`, радиус HB `0.949` (устойчив), радиус NAG
`2.293` (неустойчив). Перенос `(η*, m*)`, оптимальных для малой моды (`λ = 0.02`, `η = 3.874`,
`m = 0.521`), на спектр от `0.02` до `1.0` даёт худший радиус NAG `4.69` при радиусе HB `2.11`.
-/

namespace Hagi.Theory.InertialStability

/-- Верхняя граница шага heavy-ball `2(1+m)`. -/
def hbBound (m : ℝ) : ℝ := 2 * (1 + m)

/-- Верхняя граница шага Nesterov `2(1+m)/(1+2m)`. -/
noncomputable def nagBound (m : ℝ) : ℝ := 2 * (1 + m) / (1 + 2 * m)

/-- **При положительном моменте граница NAG строго уже.** -/
theorem nag_bound_lt_hb {m : ℝ} (hm : 0 < m) : nagBound m < hbBound m := by
  unfold nagBound hbBound
  have hpos : 0 < 1 + 2 * m := by linarith
  have hpos2 : 0 < 1 + m := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- **Существует шаг, устойчивый для heavy-ball и неустойчивый для NAG**: полоса между границами
    непуста. -/
theorem gap_exists {m : ℝ} (hm : 0 < m) : ∃ s : ℝ, s < hbBound m ∧ nagBound m < s := by
  refine ⟨(nagBound m + hbBound m) / 2, ?_, ?_⟩
  · linarith [nag_bound_lt_hb hm]
  · linarith [nag_bound_lt_hb hm]

/-- **При нулевом моменте границы совпадают**: расхождение создаётся именно моментом. -/
theorem bounds_agree_at_zero : nagBound 0 = hbBound 0 := by
  unfold nagBound hbBound
  norm_num

end Hagi.Theory.InertialStability
