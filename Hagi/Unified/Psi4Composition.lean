/-
Copyright (c) 2026 by HAGI authors. All rights reserved.
Authored by HAGI authors, 2026.
-/
import Mathlib.Tactic
import Hagi.State.CeLedgerRel

/-!
# Ψ₄: единый 4-осевой потенциал Ляпунова–Парето (композиция IdealModel4 + Capstone)

`Ψ(s) = E(s) + λ_m‖m(s)‖² + λ_B·B(s) + λ_F·F(s)` — четыре оси `Axes4`:
CE-энергия `E`, норма буфера момента (DualTrust), coded-size `B` (QAT/MDL/BitsBack),
стоимость шага `F` (GPM/widen/fibers). Три события шага — оптимизатор (DualTrust),
квантование/обрезка (бюджет coded-size), рост (GPM-free-ratio) — каждое уменьшает `Ψ`
на сертифицированную величину; телескоп даёт `Ψ_T ≤ Ψ_0 − Σ_t Δ_t`.
Связь с `UnifiedCapstone`: если все шесть полос `proven` и `ce_ledger_rel` заполнен,
то каждая посылка события взята из своей полосы — композиция корректна.
-/

namespace Hagi.Unified.Psi4Composition

variable {S : Type*}

/-- 4-осевой потенциал. -/
noncomputable def psi4 (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (s : S) : ℝ :=
  E s + lamM * (mNorm s) ^ 2 + lamB * B s + lamF * F s

/- **Предупреждение (P0, `PsiBridge`).** Ось момента `mNorm` в форме `‖m‖²`
(DualTrust) не является целью спуска: рост буфера оплачивается энергией
(`PsiBridge.opt_event_growth_costs_energy`); ось момента должна быть невязкой
`‖m − g‖²` (STORM, `PsiStorm`, `storm_step_gen`). Ниже — исходная DualTrust-
формулировка, сохранённая для потребителей. -/
/-- **Шаг оптимизатора** (DualTrust, `dual_trust_beta_bound`): энергия убывает на `ΔE`,
буфер растёт не более чем на `ΔE/(2λ_m)`, coded-size и стоимость шага не растут.
**Исправлено:** прежний знак `− dE/2` в `hm` делал предикат противоречивым при `mNorm s = 0`,
`dE > 0` (требовал `0 ≤ −dE/2`); верная граница DualTrust — рост буфера **не более** `+dE/2`. -/
structure OptEvent (E mNorm B F : S → ℝ) (lamM dE : ℝ) (s s' : S) : Prop where
  hdE : 0 ≤ dE
  hE : E s' + dE ≤ E s
  hm : lamM * (mNorm s') ^ 2 ≤ lamM * (mNorm s) ^ 2 + dE / 2
  hB : B s' ≤ B s
  hF : F s' ≤ F s

/-- **Квантование/обрезка** (QAT cool-down + MDLPruneRank): coded-size убывает на `δB`,
энергия растёт не более чем на `λ_B·δB/2`, буфер и стоимость шага неизменны. -/
structure QuantEvent (E mNorm B F : S → ℝ) (lamB dB : ℝ) (s s' : S) : Prop where
  hdB : 0 ≤ dB
  hB : B s' + dB ≤ B s
  hE : E s' ≤ E s + lamB * dB / 2
  hm : mNorm s' = mNorm s
  hF : F s' = F s

/-- **Рост** (Net2Widen + CortexFiber + GPM ≤ r*): функция сохраняется, все оси неизменны. -/
structure GrowEvent (E mNorm B F : S → ℝ) (s s' : S) : Prop where
  hE : E s' = E s
  hm : mNorm s' = mNorm s
  hB : B s' = B s
  hF : F s' = F s

/-- **Шаг оптимизатора уменьшает Ψ минимум на ΔE/2.** -/
theorem opt_event_psi_drop (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF)
    (dE : ℝ) (s s' : S) (hev : OptEvent E mNorm B F lamM dE s s') :
    psi4 E mNorm B F lamM lamB lamF s' + dE / 2 ≤ psi4 E mNorm B F lamM lamB lamF s := by
  rcases hev with ⟨hdE, hE, hm, hB0, hF0⟩
  unfold psi4
  have hB := mul_le_mul_of_nonneg_left hB0 hlamB
  have hF := mul_le_mul_of_nonneg_left hF0 hlamF
  have hs : (0:ℝ) ≤ dE / 2 := by linarith
  linarith

/-- **Квантование уменьшает Ψ минимум на λ_B·δB/2** (при `λ_B ≥ 0`). -/
theorem quant_event_psi_drop (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (_hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB)
    (dB : ℝ) (s s' : S) (hev : QuantEvent E mNorm B F lamB dB s s') :
    psi4 E mNorm B F lamM lamB lamF s' + lamB * dB / 2 ≤ psi4 E mNorm B F lamM lamB lamF s := by
  rcases hev with ⟨hdB, hB0, hE, hm, hF⟩
  unfold psi4
  have hB : lamB * B s' ≤ lamB * B s - lamB * dB := by
    have := mul_le_mul_of_nonneg_left hB0 hlamB
    nlinarith
  rw [hm, hF]
  nlinarith

/-- **Рост не меняет Ψ.** -/
theorem grow_event_psi_hold (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (s s' : S)
    (hev : GrowEvent E mNorm B F s s') : psi4 E mNorm B F lamM lamB lamF s' = psi4 E mNorm B F lamM lamB lamF s := by
  rcases hev with ⟨hE, hm, hB, hF⟩
  unfold psi4
  rw [hE, hm, hF, hB]

/-- Итерация оператора шага: `iter step t` — состояние после `t` шагов от `s₀`. -/
def iter (step : S → S × ℝ) (s0 : S) : ℕ → S
  | 0 => s0
  | (t + 1) => (step (iter step s0 t)).1

/-- **Рост ёмкости (widen/fibers) с бюджетом.** Функция сохраняется на старых данных,
но coded-size растёт на `δB` (новые веса), а энергия может упасть на `gain` (новая ёмкость
на новых данных) либо вырасти. Потолок MAX_BLOCKS/WIDEN_MAX не нужен: приём по
`gain − margin ≥ λ_B·δB` (admissionMargin) гарантирует неубывание Ψ. -/
structure WidenEvent (E mNorm B F : S → ℝ) (lamB δB gain : ℝ) (s s' : S) : Prop where
  hdB : 0 ≤ δB
  hgain : 0 ≤ gain
  hE : E s' + gain ≤ E s
  hm : mNorm s' = mNorm s
  hB : B s' = B s + δB
  hF : F s' = F s

/-- **Рост ёмкости уменьшает Ψ минимум на `gain − λ_B·δB`.** Если гейт принял рост
(`gain − margin ≥ λ_B·δB`, т.е. `margin ≥ 0` и `λ_B·δB + margin ≤ gain`), то
`Ψ' + margin ≤ Ψ`: потолок блоков/ширины не нужен — каждый принятый рост не хуже
предыдущего состояния на `margin`. Снятие WIDEN_MAX_DIM/GROW_BLOCKS (HAGI_v2 940410d)
корректно ровно при этом гейте. -/
theorem widen_event_psi_drop (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (δB gain : ℝ)
    (_hlamB : 0 ≤ lamB) (s s' : S) (hev : WidenEvent E mNorm B F lamB δB gain s s') :
    psi4 E mNorm B F lamM lamB lamF s' + (gain - lamB * δB) ≤ psi4 E mNorm B F lamM lamB lamF s := by
  rcases hev with ⟨hdB, hgain, hE, hm, hB, hF⟩
  unfold psi4
  rw [hm, hF, hB]
  have hmul : lamB * (B s + δB) = lamB * B s + lamB * δB := by ring
  rw [hmul]
  linarith

/-- **Телескоп.** Если оператор шага каждый раз уменьшает `Ψ` минимум на `drop ≥ 0`
(шаг — одно из трёх событий: `opt_event_psi_drop`, `quant_event_psi_drop`,
`grow_event_psi_hold`), то после `T` шагов `Ψ_T + Σ_t drop_t ≤ Ψ_0`. -/
theorem psi4_telescope (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (step : S → S × ℝ)
    (s0 : S)
    (hstep : ∀ s, psi4 E mNorm B F lamM lamB lamF (step s).1 + (step s).2
      ≤ psi4 E mNorm B F lamM lamB lamF s)
    (hdrop : ∀ s, 0 ≤ (step s).2) (T : ℕ) :
    psi4 E mNorm B F lamM lamB lamF (iter step s0 T) + ∑ t ∈ Finset.range T, (step (iter step s0 t)).2
      ≤ psi4 E mNorm B F lamM lamB lamF s0 := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    have h1 := hstep (iter step s0 T)
    have h2 : iter step s0 (T + 1) = (step (iter step s0 T)).1 := rfl
    rw [h2, Finset.sum_range_succ]
    have := hdrop (iter step s0 T)
    linarith

/-- **После `T` шагов, каждый из которых — Optim/Quant/Widen-событие с неотрицательным
выигрышем (`drop ≥ 0`), `Ψ_T ≤ Ψ_0`** — без потолка на число ростов: потолок требуется
только для budget (конечность ресурсов), не для корректности. -/
theorem psi4_nonincreasing_of_events (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (step : S → S × ℝ) (s0 : S)
    (hstep : ∀ s, psi4 E mNorm B F lamM lamB lamF (step s).1 + (step s).2
      ≤ psi4 E mNorm B F lamM lamB lamF s)
    (hdrop : ∀ s, 0 ≤ (step s).2) (T : ℕ) :
    psi4 E mNorm B F lamM lamB lamF (iter step s0 T) ≤ psi4 E mNorm B F lamM lamB lamF s0 := by
  have h := psi4_telescope E mNorm B F lamM lamB lamF step s0 hstep hdrop T
  have hsum : 0 ≤ ∑ t ∈ Finset.range T, (step (iter step s0 t)).2 :=
    Finset.sum_nonneg fun t _ => hdrop _
  linarith


/-- **Рост ёмкости ограничен `(1+α)·C` (h_emp_C_cap выводится из WidenEvent).** Если рост
принят с бюджетом `δB ≤ α·B s` (гейт admissionMargin ≤ α·B), то coded-size после шага
`B s' ≤ (1 + α)·B s` — посылка `h_emp_C_cap` в StageCalculus/Nonvacuity становится
следствием гейта, а не отдельным измерением. -/
theorem widen_event_c_cap (E mNorm B F : S → ℝ) (lamB δB gain α : ℝ) (_hα : 0 ≤ α)
    (s s' : S) (hev : WidenEvent E mNorm B F lamB δB gain s s')
    (hgate : δB ≤ α * B s) : B s' ≤ (1 + α) * B s := by
  rcases hev with ⟨_, _, _, _, hB, _⟩
  rw [hB]
  nlinarith

/-- **h_emp_grow = посылка WidenEvent (дедупликация).** `growEnergy ≤ energy − gainGrow`
в `GrowthState.potential_grow` — это в точности `WidenEvent.hE : E s' + gain ≤ E s`
с `gain = gainGrow S`. Посылка не измеряется отдельно: она поставляется событием роста
(Psi4) и `widen_event_psi_drop` даёт `Ψ' + (gain − λ_B·δB) ≤ Ψ`. -/
theorem widen_event_gives_h_emp_grow (E mNorm B F : S → ℝ) (lamB δB gain : ℝ)
    (s s' : S) (hev : WidenEvent E mNorm B F lamB δB gain s s') :
    E s' ≤ E s - gain := by
  rcases hev with ⟨_, _, hE, _, _, _⟩
  linarith

/-- **Range coder overhead для b-битного кодера.** При квантовании с шагом
`ε = 2^{-(b-2)}` и `q_i ≥ 1/K`: избыток ≤ `2^{-(b-2)}·K` nat/символ. Для `b = 64`,
`K = 256` (c_trit_rc64, триты): `2⁻⁶²·256 = 2⁻⁵⁴ < 10⁻¹⁶` nat/символ — на `10¹²`
символов менее `10⁻⁴` бита: overhead 64-битного кодера **неизмерим**. -/
theorem range_coder_overhead_b (b : ℕ) (K : ℕ) (hK256 : K ≤ 256)
    (ε : ℝ) (hε : ε = (2 : ℝ) ^ (-(b : ℤ) + 2)) :
    ε * K ≤ (2 : ℝ) ^ (-(b : ℤ) + 10) := by
  have hK' : (K : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num; exact hK256
  rw [hε]
  calc ((2 : ℝ) ^ (-(b : ℤ) + 2)) * K ≤ ((2 : ℝ) ^ (-(b : ℤ) + 2)) * (2 : ℝ) ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_left hK' (zpow_pos (by norm_num) _).le
    _ = (2 : ℝ) ^ (-(b : ℤ) + 10) := by
        have hi : -(b : ℤ) + 2 + (8 : ℤ) = -(b : ℤ) + 10 := by ring
        have h8 : ((2 : ℝ) ^ (8 : ℕ)) = ((2 : ℝ) ^ ((8 : ℤ))) := (zpow_natCast _ _).symm
        rw [h8, ← zpow_add₀ (by norm_num), hi]

section QuantCoder

/-- **b-битный range coder — это QuantEvent с ничтожным dB.** Если перекодировка
вероятностей `p → q` (|p − q| ≤ ε_b = 2^{−(b−2)}, K ≤ 256 алфавит) поднимает CE не более
чем на `ov := ε_b·K ≤ 2^{−b+10}` nat (`range_coder_overhead_bound`) и экономит биты
`B s' + 2·ov ≤ B s`, то `QuantEvent … lamB=1 (dB := 2·ov) s s'`. Для b = 64:
`dB ≤ 2^{−53}` — квантование кодера почти бесплатно в Ψ₄ (через `quant_event_psi_drop`). -/
theorem quant_event_of_coder_overhead (E mNorm B F : S → ℝ) (lamB ov : ℝ)
    (hlamB : 1 ≤ lamB) (hov : 0 ≤ ov) (s s' : S)
    (hE : E s' ≤ E s + lamB * ov) (hm : mNorm s' = mNorm s) (hF : F s' = F s)
    (hB : B s' + lamB * (2 * ov) ≤ B s) :
    QuantEvent E mNorm B F lamB (2 * ov) s s' := by
  refine ⟨by positivity, ?_, ?_, hm, hF⟩
  · calc B s' + 2 * ov = B s' + 1 * (2 * ov) := by ring
      _ ≤ B s' + lamB * (2 * ov) := by gcongr
      _ ≤ B s := hB
  have h2 : lamB * (2 * ov) / 2 = lamB * ov := by ring
  rw [h2]
  exact hE

/-- **Concrete: b-битный coder даёт QuantEvent с dB = 2^{−b+9}** (lamB = 1, ε_b·K ≤ 2^{−b+10}). -/
theorem quant_event_coder_b64 (E mNorm B F : S → ℝ) (s s' : S)
    (hE : E s' ≤ E s + (2 : ℝ) ^ (-(54 : ℤ))) (hm : mNorm s' = mNorm s) (hF : F s' = F s)
    (hB : B s' + (2 : ℝ) ^ (-(53 : ℤ)) ≤ B s) :
    QuantEvent E mNorm B F 1 ((2 : ℝ) ^ (-(53 : ℤ))) s s' := by
  have hov : (0:ℝ) ≤ (2 : ℝ) ^ (-(54 : ℤ)) := zpow_nonneg (by norm_num) _
  have h := quant_event_of_coder_overhead E mNorm B F 1 ((2 : ℝ) ^ (-(54 : ℤ))) (by norm_num) hov s s'
    (by simpa using hE) hm hF (by convert hB using 1 ; ring)
  convert h using 1 ; ring

end QuantCoder

section WidenGate

/-- **Net2Widen с нулевым gain растит Ψ₄ не более чем на `lamB·δB`.** `gdn2_forget_pad_invariant`
даёт widen памяти с точным сохранением функции (gain = 0); тогда
`psi4 s' ≤ psi4 s + lamB·δB` — рост Ψ₄ ограничен стоимостью новых параметров.
Если при этом `E s' = E s` (чистый Net2Widen без обучения), рост равен `lamB·δB > 0`
точно: widen недопустим как одиночное Ψ₄-событие, только в составе `widen → opt`. -/
theorem widen_zero_gain_psi_le (E mNorm B F : S → ℝ) (lamM lamB lamF δB : ℝ)
    (hlamB : 0 ≤ lamB) (s s' : S) (hev : WidenEvent E mNorm B F lamB δB 0 s s') :
    psi4 E mNorm B F lamM lamB lamF s' - lamB * δB
      ≤ psi4 E mNorm B F lamM lamB lamF s := by
  simpa using widen_event_psi_drop E mNorm B F lamM lamB lamF δB 0 hlamB s s' hev

/-- **Составное событие widen → opt допустимо**: Net2Widen (gain = 0, биты +δB), затем
`OptEvent` с `2·lamB·δB ≤ dE` даёт `psi4 s'' + (dE/2 − lamB·δB) ≤ psi4 s`.
Формальное обоснование budget gate 13n: widen окупается ровно тогда, когда
последующий оптимизационный выигрыш `dE/2` покрывает стоимость новых параметров. -/
theorem widen_opt_compose (E mNorm B F : S → ℝ) (lamM lamB lamF δB dE : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (s s' s'' : S)
    (hw : WidenEvent E mNorm B F lamB δB 0 s s') (ho : OptEvent E mNorm B F lamM dE s' s'') :
    psi4 E mNorm B F lamM lamB lamF s'' + (dE / 2 - lamB * δB)
      ≤ psi4 E mNorm B F lamM lamB lamF s := by
  have h1 := widen_event_psi_drop E mNorm B F lamM lamB lamF δB 0 hlamB s s' hw
  have h2 := opt_event_psi_drop E mNorm B F lamM lamB lamF hlamB hlamF dE s' s'' ho
  linarith

/-- **Budget gate (13n): при `dE ≥ 2·lamB·δB` составное событие widen → opt не убывает Ψ₄.** -/
theorem widen_opt_nonincreasing (E mNorm B F : S → ℝ) (lamM lamB lamF δB dE : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hdE : 2 * lamB * δB ≤ dE) (s s' s'' : S)
    (hw : WidenEvent E mNorm B F lamB δB 0 s s') (ho : OptEvent E mNorm B F lamM dE s' s'') :
    psi4 E mNorm B F lamM lamB lamF s'' ≤ psi4 E mNorm B F lamM lamB lamF s := by
  have h := widen_opt_compose E mNorm B F lamM lamB lamF δB dE hlamB hlamF s s' s'' hw ho
  linarith

end WidenGate

section MixedTelescope

/-- **Смешанное Ψ₄-событие** `s → s'`: Opt, Quant, Grow или составное Widen+Opt
(через промежуточное состояние — Net2Widen 14l с budget gate 14p). -/
inductive MixedEvent (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (s s' : S) : Type _
  | opt (dE : ℝ) (h : OptEvent E mNorm B F lamM dE s s')
  | quant (dB : ℝ) (h : QuantEvent E mNorm B F lamB dB s s')
  | grow (h : GrowEvent E mNorm B F s s')
  | widenOpt (s₁ : S) (δB dE : ℝ) (hw : WidenEvent E mNorm B F lamB δB 0 s s₁)
      (ho : OptEvent E mNorm B F lamM dE s₁ s')

/-- drop смешанного события: Opt `dE/2`, Quant `lamB·dB/2`, Grow `0`, Widen+Opt `dE/2 − lamB·δB`. -/
noncomputable def mixedDrop (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) {s s' : S}
    (ev : MixedEvent E mNorm B F lamM lamB lamF s s') : ℝ :=
  match ev with
  | .opt dE _ => dE / 2
  | .quant dB _ => lamB * dB / 2
  | .grow _ => 0
  | .widenOpt _ δB dE _ _ => dE / 2 - lamB * δB

/-- **Каждое смешанное событие — Ψ₄-неубывающий шаг со своим drop** (обобщение
`opt/quant/grow_event_psi_drop` и `widen_opt_compose` на один индуктивный тип). -/
theorem mixed_event_drop (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) {s s' : S} (ev : MixedEvent E mNorm B F lamM lamB lamF s s') :
    psi4 E mNorm B F lamM lamB lamF s' + mixedDrop E mNorm B F lamM lamB lamF ev
      ≤ psi4 E mNorm B F lamM lamB lamF s := by
  rcases ev with ⟨dE, h⟩ | ⟨dB, h⟩ | ⟨h⟩ | ⟨s₁, δB, dE, hw, ho⟩
  · exact opt_event_psi_drop E mNorm B F lamM lamB lamF hlamB hlamF dE s s' h
  · exact quant_event_psi_drop E mNorm B F lamM lamB lamF hlamM hlamB dB s s' h
  · simpa [mixedDrop] using (grow_event_psi_hold E mNorm B F lamM lamB lamF s s' h).le
  · exact widen_opt_compose E mNorm B F lamM lamB lamF δB dE hlamB hlamF s s₁ s' hw ho

/-- Шаг смешанного расписания: `(s', drop)`. -/
noncomputable def mixedStep (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (sched : ∀ s : S, (s' : S) × MixedEvent E mNorm B F lamM lamB lamF s s') : S → S × ℝ :=
  fun s => ((sched s).1, mixedDrop E mNorm B F lamM lamB lamF (sched s).2)

/-- **Смешанный телескоп**: расписание с drop ≥ 0 на каждом шаге (для widenOpt —
budget gate 13n/14p) даёт `psi4 (iter T) + Σ drop ≤ psi4 s0` — Ψ₄ не убывает на
произвольной смеси Opt/Quant/Grow/Widen+Opt событий. -/
theorem mixed_psi4_telescope (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF)
    (sched : ∀ s : S, (s' : S) × MixedEvent E mNorm B F lamM lamB lamF s s')
    (hdrop : ∀ s, 0 ≤ mixedDrop E mNorm B F lamM lamB lamF (sched s).2) (T : ℕ) (s0 : S) :
    psi4 E mNorm B F lamM lamB lamF (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 T)
      + ∑ t ∈ Finset.range T, (mixedStep E mNorm B F lamM lamB lamF sched
          (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 t)).2
      ≤ psi4 E mNorm B F lamM lamB lamF s0 :=
  psi4_telescope E mNorm B F lamM lamB lamF (mixedStep E mNorm B F lamM lamB lamF sched) s0
    (fun s => mixed_event_drop E mNorm B F lamM lamB lamF hlamM hlamB hlamF (sched s).2) hdrop T

/-- **Следствие: Ψ₄ не убывает на смешанной траектории.** -/
theorem mixed_psi4_nonincreasing (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF)
    (sched : ∀ s : S, (s' : S) × MixedEvent E mNorm B F lamM lamB lamF s s')
    (hdrop : ∀ s, 0 ≤ mixedDrop E mNorm B F lamM lamB lamF (sched s).2) (T : ℕ) (s0 : S) :
    psi4 E mNorm B F lamM lamB lamF (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 T)
      ≤ psi4 E mNorm B F lamM lamB lamF s0 := by
  have h := mixed_psi4_telescope E mNorm B F lamM lamB lamF hlamM hlamB hlamF sched hdrop T s0
  have hn : 0 ≤ ∑ t ∈ Finset.range T, (mixedStep E mNorm B F lamM lamB lamF sched
      (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 t)).2 :=
    Finset.sum_nonneg fun t _ => hdrop _
  linarith

/-- **Телескоп без требования drop ≥ 0**: `ψ₄(iter T) + Σ drop ≤ ψ₄(s0)` верно при любых
drop (отдельные шаги могут быть отрицательными — например widen без opt). -/
theorem psi4_telescope' (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (step : S → S × ℝ) (s0 : S)
    (hstep : ∀ s, psi4 E mNorm B F lamM lamB lamF (step s).1 + (step s).2
      ≤ psi4 E mNorm B F lamM lamB lamF s) (T : ℕ) :
    psi4 E mNorm B F lamM lamB lamF (iter step s0 T) + ∑ t ∈ Finset.range T, (step (iter step s0 t)).2
      ≤ psi4 E mNorm B F lamM lamB lamF s0 := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    have h1 := hstep (iter step s0 T)
    have h2 : iter step s0 (T + 1) = (step (iter step s0 T)).1 := rfl
    rw [h2, Finset.sum_range_succ]
    linarith

/-- `iter s0 (t₀ + T) = iter (iter s0 t₀) T`. -/
theorem iter_add (step : S → S × ℝ) (s0 : S) (t₀ T : ℕ) :
    iter step s0 (t₀ + T) = iter step (iter step s0 t₀) T := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
      have hadd : t₀ + (T + 1) = (t₀ + T) + 1 := by omega
      rw [hadd]
      show (step (iter step s0 (t₀ + T))).1 = (step (iter step (iter step s0 t₀) T)).1
      rw [ih]

/-- **Оконный ассерт StepProtocol (14q, runtime-форма).** Отдельные drop могут быть
отрицательными (widen без opt в том же шаге: drop = −λ_B·δB), но если за окно W
`Σ_{t<W} drop(iter t₀ + t) ≥ 0` — то `ψ₄(iter (t₀ + W)) ≤ ψ₄(iter t₀)`. Локальная проверка
без полной траектории: журнал шагов классифицируется по MixedEvent, drop суммируется за окно. -/
theorem window_drop_nonneg (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF)
    (sched : ∀ s : S, (s' : S) × MixedEvent E mNorm B F lamM lamB lamF s s')
    (t₀ W : ℕ) (s0 : S)
    (hwin : 0 ≤ ∑ t ∈ Finset.range W, (mixedStep E mNorm B F lamM lamB lamF sched
        (iter (mixedStep E mNorm B F lamM lamB lamF sched)
          (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 t₀) t)).2) :
    psi4 E mNorm B F lamM lamB lamF
        (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 (t₀ + W))
      ≤ psi4 E mNorm B F lamM lamB lamF
        (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 t₀) := by
  have hstep : ∀ s, psi4 E mNorm B F lamM lamB lamF (mixedStep E mNorm B F lamM lamB lamF sched s).1
      + (mixedStep E mNorm B F lamM lamB lamF sched s).2
      ≤ psi4 E mNorm B F lamM lamB lamF s :=
    fun s => mixed_event_drop E mNorm B F lamM lamB lamF hlamM hlamB hlamF (sched s).2
  have h := psi4_telescope' E mNorm B F lamM lamB lamF (mixedStep E mNorm B F lamM lamB lamF sched)
    (iter (mixedStep E mNorm B F lamM lamB lamF sched) s0 t₀) hstep W
  rw [← iter_add] at h
  linarith

/-- **Экскурсия Ψ₄ внутри окна.** Если каждый шаг даёт drop ≥ −D (D = λ_B·δB_max —
худший одиночный шаг, widen без opt), то `ψ₄(iter t) ≤ ψ₄(s0) + t·D` (индукция). За окно W
максимальный подъём Ψ₄ ≤ W·D; после окна при `Σ drop ≥ 0` (15j) Ψ₄ возвращается ≤ ψ₄(iter t₀).
Компромисс W: малое W — частые откаты, большое — экскурсия ≤ W·D. -/
theorem psi_excursion_bound (E mNorm B F : S → ℝ) (lamM lamB lamF D : ℝ) (step : S → S × ℝ)
    (s0 : S) (hstep : ∀ s, psi4 E mNorm B F lamM lamB lamF (step s).1 + (step s).2
      ≤ psi4 E mNorm B F lamM lamB lamF s) (hD : ∀ s, -D ≤ (step s).2) (T : ℕ) :
    psi4 E mNorm B F lamM lamB lamF (iter step s0 T) ≤ psi4 E mNorm B F lamM lamB lamF s0 + T * D := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    have h1 := hstep (iter step s0 T)
    have h2 : iter step s0 (T + 1) = (step (iter step s0 T)).1 := rfl
    have h3 := hD (iter step s0 T)
    rw [h2]
    have : ((T + 1 : ℕ) : ℝ) = T + 1 := by norm_num
    push_cast
    nlinarith

/-- **Оконная экскурсия + возврат**: в пределах окна [t₀, t₀+W) Ψ₄ ≤ ψ₄(iter t₀) + W·D,
и при `Σ drop ≥ 0` за окно — `ψ₄(iter (t₀+W)) ≤ ψ₄(iter t₀)`. -/
theorem window_excursion (E mNorm B F : S → ℝ) (lamM lamB lamF D : ℝ) (step : S → S × ℝ)
    (s0 : S) (hstep : ∀ s, psi4 E mNorm B F lamM lamB lamF (step s).1 + (step s).2
      ≤ psi4 E mNorm B F lamM lamB lamF s) (hD : ∀ s, -D ≤ (step s).2) (W k : ℕ) (hk : k ≤ W)
    (hD0 : 0 ≤ D) :
    psi4 E mNorm B F lamM lamB lamF (iter step s0 k) ≤ psi4 E mNorm B F lamM lamB lamF s0 + W * D := by
  have h := psi_excursion_bound E mNorm B F lamM lamB lamF D step s0 hstep hD k
  have : (k : ℝ) ≤ (W : ℝ) := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right this hD0]

end MixedTelescope

section MergeCycle

/-- **Merger-цикл (14w): клон (WidenEvent, gain 0, биты +δB) → k шагов OptEvent →
слияние (QuantEvent, биты −dB_m, CE не растёт по `merge_error_le_of_both`).
Суммарно: `ψ₄(final) + Σ dE_t/2 + λ_B·dB_m/2 ≤ ψ₄(0) + λ_B·δB`. Если слияние возвращает
не меньше бит, чем стоил клон (`dB_m ≥ δB`), цикл Ψ₄-неубывающий при любых dE_t ≥ 0 —
рост модели через merger-цикл бесплатен по Ψ₄. -/
theorem merge_cycle_psi (E mNorm B F : S → ℝ) (lamM lamB lamF δB dBm dE : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (s0 s1 s2 s3 : S)
    (hw : WidenEvent E mNorm B F lamB δB 0 s0 s1)
    (ho : OptEvent E mNorm B F lamM dE s1 s2)
    (hq : QuantEvent E mNorm B F lamB dBm s2 s3) :
    psi4 E mNorm B F lamM lamB lamF s3 + (dE / 2 + lamB * dBm / 2)
      ≤ psi4 E mNorm B F lamM lamB lamF s0 + lamB * δB := by
  have h1 := widen_event_psi_drop E mNorm B F lamM lamB lamF δB 0 hlamB s0 s1 hw
  have h2 := opt_event_psi_drop E mNorm B F lamM lamB lamF hlamB hlamF dE s1 s2 ho
  have h3 := quant_event_psi_drop E mNorm B F lamM lamB lamF hlamM hlamB dBm s2 s3 hq
  linarith

/-- **Следствие: merger-цикл с `E' ≤ E` (14w) и `dB_m ≥ δB` не убывает Ψ₄.** В отличие от
общего QuantEvent (drop `λ_B·dB/2`), merger гарантирует `E s3 ≤ E s2` (`merge_error_le_of_both`),
поэтому drop слияния — полный `λ_B·dB_m`, и цикл окупается при `dB_m ≥ δB`. -/
theorem merge_cycle_nonincreasing (E mNorm B F : S → ℝ) (lamM lamB lamF δB dBm dE : ℝ)
    (_hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hdE : 0 ≤ dE) (hret : δB ≤ dBm)
    (s0 s1 s2 s3 : S)
    (hw : WidenEvent E mNorm B F lamB δB 0 s0 s1)
    (ho : OptEvent E mNorm B F lamM dE s1 s2)
    (hq : QuantEvent E mNorm B F lamB dBm s2 s3) (hEs : E s3 ≤ E s2) :
    psi4 E mNorm B F lamM lamB lamF s3 ≤ psi4 E mNorm B F lamM lamB lamF s0 := by
  have h1 := widen_event_psi_drop E mNorm B F lamM lamB lamF δB 0 hlamB s0 s1 hw
  have h2 := opt_event_psi_drop E mNorm B F lamM lamB lamF hlamB hlamF dE s1 s2 ho
  rcases hq with ⟨hdB, hB, _, hm, hF⟩
  have h3 : psi4 E mNorm B F lamM lamB lamF s3 + lamB * dBm ≤ psi4 E mNorm B F lamM lamB lamF s2 := by
    unfold psi4
    rw [hm, hF]
    have hB' : lamB * B s3 + lamB * dBm ≤ lamB * B s2 := by
      have := mul_le_mul_of_nonneg_left hB hlamB
      nlinarith [this]
    nlinarith [mul_le_mul_of_nonneg_left hEs hlamB]
  have hret' : lamB * δB ≤ lamB * dBm := mul_le_mul_of_nonneg_left hret hlamB
  have h1' : (0:ℝ) ≤ dE / 2 := by positivity
  linarith

/-- **Провал merger-цикла: rollback через Net2Shrink сохраняет выигрыш обучения.**
Клон (WidenEvent, +δB, gain 0) → k шагов OptEvent → слияние невозможно (14y/15h:
расхождение превысило бюджет) → Net2Shrink обеих веток к одной (14s: точно, биты −δB,
`E s3 ≤ E s2`). Итог: `ψ₄(s3) ≤ ψ₄(s0)` — Ψ₄ не убывает: биты клона возвращены, а выигрыш
обучения `dE/2` на оставшейся ветке сохранён. Merger-цикл **безрисков по Ψ₄**:
успех — экономия бит + выигрыш, провал — только выигрыш. -/
theorem merge_fail_rollback (E mNorm B F : S → ℝ) (lamM lamB lamF δB dE : ℝ)
    (_hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF)
    (s0 s1 s2 s3 : S)
    (hw : WidenEvent E mNorm B F lamB δB 0 s0 s1)
    (ho : OptEvent E mNorm B F lamM dE s1 s2)
    (hq : QuantEvent E mNorm B F lamB δB s2 s3) (hEs : E s3 ≤ E s2) :
    psi4 E mNorm B F lamM lamB lamF s3 ≤ psi4 E mNorm B F lamM lamB lamF s0 := by
  have h1 := widen_event_psi_drop E mNorm B F lamM lamB lamF δB 0 hlamB s0 s1 hw
  have h2 := opt_event_psi_drop E mNorm B F lamM lamB lamF hlamB hlamF dE s1 s2 ho
  rcases ho with ⟨hdE0, _, _, _, _⟩
  rcases hq with ⟨hdB, hB, _, hm, hF⟩
  have h3 : psi4 E mNorm B F lamM lamB lamF s3 + lamB * δB ≤ psi4 E mNorm B F lamM lamB lamF s2 := by
    unfold psi4
    rw [hm, hF]
    have hB' : lamB * B s3 + lamB * δB ≤ lamB * B s2 :=
      by nlinarith [mul_le_mul_of_nonneg_left hB hlamB]
    nlinarith [mul_le_mul_of_nonneg_left hEs hlamB]
  have h1' : (0:ℝ) ≤ dE / 2 := by positivity
  linarith

end MergeCycle

/-- **Сходимость merged-ветки (отчёт №1 §IV.Б, «clone–merge convergence»).** После merger
(`merge_fail_rollback`, 15i: шаг безрисков по Ψ₄) и при оконном условии `Σ drop ≥ 0` (15j)
для любого `T`: `E_T ≤ E_0 + λ_M‖m_0‖² + λ_B B_0 + λ_F F_0` — CE merged-ветки ограничен
начальной энергией и бюджетом; лишнее уходит в `Σ drop ≥ 0`. Это не сходимость к нулю
(для неё нужен положительный суммарный drop), но и не расходимость: merger не может
«взорвать» ветку. -/
theorem merge_branch_ce_bound {S : Type*} (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF)
    (_hE : ∀ s, 0 ≤ E s) (hB : ∀ s, 0 ≤ B s) (hF : ∀ s, 0 ≤ F s)
    (step : S → S × ℝ) (s0 : S)
    (hstep : ∀ s, psi4 E mNorm B F lamM lamB lamF (step s).1 + (step s).2
      ≤ psi4 E mNorm B F lamM lamB lamF s) (T : ℕ) :
    E (iter step s0 T) + ∑ t ∈ Finset.range T, (step (iter step s0 t)).2
      ≤ E s0 + lamM * (mNorm s0) ^ 2 + lamB * B s0 + lamF * F s0 := by
  have h := psi4_telescope' E mNorm B F lamM lamB lamF step s0 hstep T
  unfold psi4 at h
  have hnn : 0 ≤ lamM * (mNorm (iter step s0 T)) ^ 2 + lamB * B (iter step s0 T)
      + lamF * F (iter step s0 T) := by
    have h1 : 0 ≤ lamM * (mNorm (iter step s0 T)) ^ 2 :=
      mul_nonneg hlamM (sq_nonneg (mNorm (iter step s0 T)))
    have h2 : 0 ≤ lamB * B (iter step s0 T) := mul_nonneg hlamB (hB _)
    have h3 : 0 ≤ lamF * F (iter step s0 T) := mul_nonneg hlamF (hF _)
    linarith
  linarith

/-- **`OptEvent` непротиворечив:** после исправления знака событие реализуется (нулевые буферы,
нулевые bytes/flops, спуск `dE`). До исправления при `lamM > 0`, `mNorm s = 0` предикат был
вакуозен. -/
theorem optEvent_realizable (dE : ℝ) (hdE : 0 ≤ dE) :
    OptEvent (fun b => if b then 0 else dE) (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 dE false true :=
  ⟨hdE, by simp, by simp; linarith, by simp, by simp⟩

/-- **Widen с реальным приростом FLOPs:** расширение ширины/блоков увеличивает `F` на `dF`;
приём только при гейте окупаемости `gain ≥ λ_B·δB + λ_F·dF` (обе ресурсные оси `IdealModel4`). -/
structure WidenFlopsEvent (E mNorm B F : S → ℝ) (δB dF gain : ℝ) (s s' : S) : Prop where
  hdB : 0 ≤ δB
  hdF : 0 ≤ dF
  hgain : 0 ≤ gain
  hE : E s' + gain ≤ E s
  hm : mNorm s' = mNorm s
  hB : B s' = B s + δB
  hF : F s' = F s + dF

theorem widen_flops_psi_drop (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (δB dF gain : ℝ) (s s' : S)
    (hev : WidenFlopsEvent E mNorm B F δB dF gain s s') :
    psi4 E mNorm B F lamM lamB lamF s' + (gain - lamB * δB - lamF * dF)
      ≤ psi4 E mNorm B F lamM lamB lamF s := by
  rcases hev with ⟨hdB, hdF, hgain, hE, hm, hB, hF⟩
  unfold psi4
  rw [hm, hB, hF]
  have hB' := mul_le_mul_of_nonneg_left hdB hlamB
  have hF' := mul_le_mul_of_nonneg_left hdF hlamF
  linarith

/-- **Гейт приёма widen по двум осям:** если `lamB·δB + lamF·dF ≤ gain`, Ψ₄ не возрастает. -/
theorem widen_flops_admissible (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (δB dF gain : ℝ) (s s' : S)
    (hev : WidenFlopsEvent E mNorm B F δB dF gain s s')
    (hgate : lamB * δB + lamF * dF ≤ gain) :
    psi4 E mNorm B F lamM lamB lamF s' ≤ psi4 E mNorm B F lamM lamB lamF s := by
  have h := widen_flops_psi_drop E mNorm B F lamM lamB lamF hlamB hlamF δB dF gain s s' hev
  linarith

/-- **Общий телескоп по итерациям шага:** для любой функции состояния `φ`
сумма приращений по `iter` равна разности концов. Частные случаи — `psi5_telescope`,
`psiS_telescope`. -/
theorem iter_telescope (φ : S → ℝ) (step : S → S × ℝ) (s0 : S) (T : ℕ) :
    ∑ t ∈ Finset.range T, (φ (iter step s0 (t + 1)) - φ (iter step s0 t))
      = φ (iter step s0 T) - φ s0 := by
  induction T with
  | zero =>
    have h0 : iter step s0 0 = s0 := rfl
    rw [h0]
    ring
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : iter step s0 (T + 1) = iter step s0 (Nat.succ T) := rfl
    rw [h1]
    ring

/-! ### Оплата widen по новому домену против суммарной энергии -/
/-- widen_paid в коде меряет `dE_new` (только новый домен); энергия потенциала —
`E_old + E_new`. Если забывание `dE_old` по модулю больше превышения порога новым доменом,
тест «оплачен» проходит, а истинное снижение энергии ниже порога. -/
theorem widen_paid_false_of_forgetting (dE_new dE_old thr : ℝ)
    (hnew : thr ≤ dE_new) (hgap : dE_old < thr - dE_new) :
    dE_new + dE_old < thr := by
  linarith

/-- С учётом гейта забывания кода: принятым оказывается приём только с
`−τ·E_old ≤ dE_old` (`old_ce_post ≤ 1.25·old_ce_pre`, `τ = 0.25`). Тогда истинное снижение
не ниже `dE_new − τ·E_old`; тест «оплачен» (`dE_new ≥ thr`) остаётся ложным, только если
`τ·E_old` больше запаса над порогом: `dE_new − thr < τ·E_old`. -/
theorem widen_paid_true_bound (dE_new dE_old E_old tau : ℝ)
    (htau : 0 ≤ tau) (hgate : -tau * E_old ≤ dE_old) :
    dE_new - tau * E_old ≤ dE_new + dE_old := by
  linarith

/-- Достаточное условие честной оплаты при принятом приёме: новый выигрыш превышает порог
на величину забывания, допущенного гейтом. -/
theorem widen_paid_sufficient (dE_new dE_old thr E_old tau : ℝ)
    (htau : 0 ≤ tau) (hgate : -tau * E_old ≤ dE_old)
    (hmargin : thr + tau * E_old ≤ dE_new) :
    thr ≤ dE_new + dE_old := by
  linarith
end Hagi.Unified.Psi4Composition
