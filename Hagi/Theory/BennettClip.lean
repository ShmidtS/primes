import Mathlib.Tactic
import Hagi.Theory.BennettOneSided

/-!
# BennettClip — клиппинг шага Беннетта к корню

**ИСПРАВЛЕНО (А.1)**: `g(η*) < 0` всегда (`majorant_at_eta_star_neg`), `0 < η* < η_root`.
Правильный клип — к `η*` (секция «Клип к η*» ниже). Старое правило (клип к корню)
сохранено как корректное, но строго худшее (`clipRoot_worse_than_etaStar`).
Историческая формулировка (с ошибкой знака): `g(η*)` может быть `≥ 0` выше нуля),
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


/-! ### Клип к `η*` (исправление А.1): `(1−δ)·η*`, а не `(1−δ)·η_root`

Выше показано: `g(η*) < 0` всегда (`majorant_at_eta_star_neg`), `0 < η* < η_root`
(`eta_star_lt_root`), `η* = argmin g` (`eta_star_minimizes_majorant`). Клип к корню
`(1−δ)·η_root` при `δ < 1 − η*/η_root` даёт шаг `> η*` — гарантия `g` **строго хуже**
минимума (`clipRoot_worse_than_etaStar`). Правильное правило: `η := min(η_sched, η*)`
(`clippedStepStar`) — для любого `0 < η ≤ η*` `g(η) ≤ g(η*) < 0` (`step_le_etaStar_descends`),
и `g(η) ≥ g(η*)` (лучше не бывает). -/

/-- Клип к `η*`: `(1 − δ) · η*`. -/
noncomputable def clipStar (δ ηs : ℝ) : ℝ := (1 - δ) * ηs

/-- **Любой шаг `0 < η ≤ η*` строго убывает по мажоранте** (т.к. `η* < η_root`). -/
theorem step_le_etaStar_descends (A M V ηs η : ℝ)
    (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (hstar : ηs * M = Real.log (1 + A * M / V))
    (hη0 : 0 < η) (hη : η ≤ ηs) :
    -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) < 0 := by
  obtain ⟨ηr, hroot, hzero⟩ := exists_root A M V hA hM hV
  exact majorant_neg_between_roots A M V ηr η hA hM hV hroot hzero hη0
    (lt_of_le_of_lt hη (eta_star_lt_root A M V hA hM hV ηs ηr hstar hroot hzero))

/-- **Гарантия шага `η ≤ η*` не хуже `g(η*)`**: `g(η) ≥ g(η*)`. -/
theorem step_le_etaStar_ge_min (A M V ηs η : ℝ)
    (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (hstar : ηs * M = Real.log (1 + A * M / V)) :
    -A * ηs + (V / M ^ 2) * (Real.exp (ηs * M) - 1 - ηs * M) ≤
      -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) :=
  eta_star_minimizes_majorant A M V hA hM hV ηs η hstar

/-- Расписание клиппируется к `η*`. -/
noncomputable def clippedStepStar (ηs η_sched : ℝ) : ℝ := min η_sched ηs

theorem clippedStepStar_le (ηs η_sched : ℝ) : clippedStepStar ηs η_sched ≤ ηs := min_le_right _ _

theorem clippedStepStar_pos (ηs η_sched : ℝ) (hstar : 0 < ηs) (hs : 0 < η_sched) :
    0 < clippedStepStar ηs η_sched :=
  lt_min hs hstar

/-- **Теорема о клиппированном к `η*` шаге**: `g(clippedStepStar) < 0`. -/
theorem clippedStepStar_descends (A M V ηs η_sched : ℝ)
    (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (hstar : ηs * M = Real.log (1 + A * M / V)) (hs : 0 < η_sched) :
    -A * clippedStepStar ηs η_sched
      + (V / M ^ 2) * (Real.exp (clippedStepStar ηs η_sched * M) - 1
        - clippedStepStar ηs η_sched * M) < 0 :=
  step_le_etaStar_descends A M V ηs _ hA hM hV hstar
    (clippedStepStar_pos ηs η_sched (eta_star_pos A M V hA hM hV ηs hstar) hs)
    (clippedStepStar_le ηs η_sched)

/-- **Клип к корню строго хуже**: для любого `t > η*` (в т.ч. `t = (1−δ)·η_root`, если
`(1−δ)·η_root > η*`) `g(t) > g(η*)` — потеря гарантированного падения относительно
оптимума (по аудиту 1.7–4.2×). -/
theorem clipRoot_worse_than_etaStar (A M V ηs t : ℝ)
    (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (hstar : ηs * M = Real.log (1 + A * M / V))
    (hgt : ηs < t) :
    -A * ηs + (V / M ^ 2) * (Real.exp (ηs * M) - 1 - ηs * M) <
      -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M) := by
  have hle := eta_star_minimizes_majorant A M V hA hM hV ηs t hstar
  -- строгость: g строго убывает на (0, η*] и строго возрастает после η* (deriv_strict_mono)
  have hg'η := majorant_deriv_at_eta_star A M V hA hM hV ηs hstar
  have hmono := deriv_strict_mono A M V hM hV
  have hg (s : ℝ) : HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (s * M) - 1)) s := majorant_deriv A M V s hM hV
  have hg' (s : ℝ) : HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (s * M) - 1)) s := majorant_deriv A M V s hM hV
  have hcont : Continuous (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) :=
    continuous_iff_continuousAt.mpr fun s => (hg' s).continuousAt
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope
    (f := fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
    (f' := fun s => -A + (V / M) * (Real.exp (s * M) - 1)) (a := ηs) (b := t) hgt hcont.continuousOn
    (fun s _ => hg s)
  have hgt' : (fun s => -A + (V / M) * (Real.exp (s * M) - 1)) ηs <
      (fun s => -A + (V / M) * (Real.exp (s * M) - 1)) ξ := hmono hξ.1
  rw [hg'η] at hgt'
  have hs2 := congrArg (fun x : ℝ => x * (t - ηs)) hs
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hgt))] at hs2
  have hs3 : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * (t - ηs) =
      (-A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) -
        (-A * ηs + (V / M ^ 2) * (Real.exp (ηs * M) - 1 - ηs * M)) := by
    simpa only [sub_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, sub_self] using hs2
  have hpos : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * (t - ηs) > 0 :=
    mul_pos (by simpa using hgt') (sub_pos.mpr hgt)
  rw [hs3] at hpos
  linarith

/-- **Единый адаптивный шаг (P1.3)**: `η* = log(1 + A·M_+/v_n)/M_+` — одна формула из
    эмпирических величин: выигрыш `A`, эмпирическая дисперсия `v_n`, верхняя граница
    положительной части `M_+` (в `BennettClip` это `ηs` с `M := M_+`, `V := v_n`). -/
noncomputable def etaEmp (A vn mp : ℝ) : ℝ := Real.log (1 + A * mp / vn) / mp

/-- `etaEmp` удовлетворяет характеризующему уравнению `η*·M = log(1 + A·M/V)`. -/
theorem etaEmp_star (A vn mp : ℝ) (hmp : mp ≠ 0) :
    etaEmp A vn mp * mp = Real.log (1 + A * mp / vn) := by
  unfold etaEmp
  field_simp

/-- **Положительность** эмпирического шага при `A, v_n, M_+ > 0`. -/
theorem etaEmp_pos (A vn mp : ℝ) (hA : 0 < A) (hmp : 0 < mp) (hvn : 0 < vn) :
    0 < etaEmp A vn mp := by
  have hstar : etaEmp A vn mp * mp = Real.log (1 + A * mp / vn) :=
    etaEmp_star A vn mp (ne_of_gt hmp)
  have hpos : 0 < Real.log (1 + A * mp / vn) := by
    apply Real.log_pos
    have h1 : 0 < A * mp / vn := by positivity
    linarith
  exact eta_star_pos A mp vn hA hmp hvn (etaEmp A vn mp) hstar

/-- **Шаг `η ≤ η*` (эмпирический) строго убывает по мажоранте Беннетта.** -/
theorem etaEmp_descends (A vn mp η : ℝ) (hA : 0 < A) (hmp : 0 < mp) (hvn : 0 < vn)
    (hη0 : 0 < η) (hη : η ≤ etaEmp A vn mp) :
    -A * η + (vn / mp ^ 2) * (Real.exp (η * mp) - 1 - η * mp) < 0 :=
  step_le_etaStar_descends A mp vn (etaEmp A vn mp) η hA hmp hvn
    (etaEmp_star A vn mp (ne_of_gt hmp)) hη0 hη

/-- **Гарантия `η ≤ η*` не хуже оптимальной**: `g(η) ≥ g(etaEmp)`. -/
theorem etaEmp_ge_min (A vn mp η : ℝ) (hA : 0 < A) (hmp : 0 < mp) (hvn : 0 < vn) :
    -A * etaEmp A vn mp
        + (vn / mp ^ 2) * (Real.exp (etaEmp A vn mp * mp) - 1 - etaEmp A vn mp * mp)
      ≤ -A * η + (vn / mp ^ 2) * (Real.exp (η * mp) - 1 - η * mp) :=
  eta_star_minimizes_majorant A mp vn hA hmp hvn (etaEmp A vn mp) η
    (etaEmp_star A vn mp (ne_of_gt hmp))

/-- **Клип расписания к эмпирическому `η*`**: `min η_sched (etaEmp A vn mp)`. -/
noncomputable def etaEmpStep (A vn mp η_sched : ℝ) : ℝ := min η_sched (etaEmp A vn mp)

theorem etaEmpStep_descends (A vn mp η_sched : ℝ)
    (hA : 0 < A) (hmp : 0 < mp) (hvn : 0 < vn) (hs : 0 < η_sched) :
    -A * etaEmpStep A vn mp η_sched
        + (vn / mp ^ 2) * (Real.exp (etaEmpStep A vn mp η_sched * mp) - 1
          - etaEmpStep A vn mp η_sched * mp) < 0 :=
  etaEmp_descends A vn mp (etaEmpStep A vn mp η_sched) hA hmp hvn
    (lt_min hs (etaEmp_pos A vn mp hA hmp hvn)) (min_le_right _ _)


end Hagi.Theory.BennettClip
