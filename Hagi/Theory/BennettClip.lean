import Mathlib.Tactic
import Hagi.Theory.BennettOneSided

/-!
# BennettClip — клиппинг шага Беннетта к корню

`eta_star_stationary` даёт стационарную точку `η* = log(1 + A M / V) / M`, минимум
мажоранты `g(η) = −Aη + (V/M²)(e^{ηM} − 1 − ηM)`. Но `g(η*)` может быть `≥ 0`
(например, при `V` малом относительно `A²/M²` минимум мажоранты лежит выше нуля),
поэтому **нельзя** принимать `η*` как сертификат убывания. `exists_root` даёт положительный корень `η_root` с `g(η_root) = 0`;
`majorant_neg_between_roots` даёт `g(t) < 0` для `0 < t < η_root`.

Правило: `η_clip := (1 − δ) · η_root` (`0 < δ < 1`) — тогда `g(η) < 0` для всех
`η ≤ η_clip`, т.е. шаг с `η ≤ η_clip` строго убывает по мажоранте. `η_sched`
используется только если `η_sched ≤ η_clip`; иначе — клиппируется.
-/

namespace Hagi.Theory.BennettClip

open Hagi.Theory.BennettOneSided

/-- Клиппированный шаг: `(1 − δ) · η_root`. -/
noncomputable def clip (δ η_root : ℝ) : ℝ := (1 - δ) * η_root

/-- **Клип безопасен**: `0 < δ < 1`, `0 < η_root` ⇒ `0 < clip δ η_root < η_root`. -/
theorem clip_pos_lt_root (δ η_root : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hroot : 0 < η_root) :
    0 < clip δ η_root ∧ clip δ η_root < η_root := by
  unfold clip
  constructor <;> nlinarith

/-- **Любой шаг `η ≤ clip δ η_root` строго убывает по мажоранте Беннетта** —
при `0 < δ < 1` и положительном корне `η_root`. -/
theorem step_le_clip_descends (A M V δ η_root η : ℝ)
    (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hroot : 0 < η_root)
    (hzero : -A * η_root + (V / M ^ 2) * (Real.exp (η_root * M) - 1 - η_root * M) = 0)
    (hη0 : 0 < η) (hη : η ≤ clip δ η_root) :
    -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) < 0 := by
  have hclip := clip_pos_lt_root δ η_root hδ0 hδ1 hroot
  exact majorant_neg_between_roots A M V η_root η hA hM hV hroot hzero hη0
    (lt_of_le_of_lt hη hclip.2)

/-- **Расписание сверх корня клиппируется**: если `η_sched > clip δ η_root`,
используется `clip`; иначе — `η_sched`. Итог всегда `≤ clip`, значит убывает. -/
noncomputable def clippedStep (δ η_root η_sched : ℝ) : ℝ :=
  min η_sched (clip δ η_root)

theorem clippedStep_le_clip (δ η_root η_sched : ℝ) :
    clippedStep δ η_root η_sched ≤ clip δ η_root := min_le_right _ _

/-- Итоговый шаг положителен, если `η_sched > 0`. -/
theorem clippedStep_pos (δ η_root η_sched : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hroot : 0 < η_root) (hs : 0 < η_sched) :
    0 < clippedStep δ η_root η_sched := by
  unfold clippedStep
  exact lt_min hs (clip_pos_lt_root δ η_root hδ0 hδ1 hroot).1

/-- **Теорема о клиппированном шаге**: `g(clippedStep) < 0`. -/
theorem clippedStep_descends (A M V δ η_root η_sched : ℝ)
    (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hroot : 0 < η_root)
    (hzero : -A * η_root + (V / M ^ 2) * (Real.exp (η_root * M) - 1 - η_root * M) = 0)
    (hs : 0 < η_sched) :
    -A * clippedStep δ η_root η_sched
      + (V / M ^ 2) * (Real.exp (clippedStep δ η_root η_sched * M) - 1
        - clippedStep δ η_root η_sched * M) < 0 :=
  step_le_clip_descends A M V δ η_root _ hA hM hV hδ0 hδ1 hroot hzero
    (clippedStep_pos δ η_root η_sched hδ0 hδ1 hroot hs)
    (clippedStep_le_clip δ η_root η_sched)

end Hagi.Theory.BennettClip
