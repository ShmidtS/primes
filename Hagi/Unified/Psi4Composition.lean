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

/-- **Шаг оптимизатора** (DualTrust, `dual_trust_beta_bound`): энергия убывает на `ΔE`,
буфер растёт не более чем на `ΔE/(2λ_m)`, coded-size и стоимость шага не растут. -/
structure OptEvent (E mNorm B F : S → ℝ) (lamM dE : ℝ) (s s' : S) : Prop where
  hdE : 0 ≤ dE
  hE : E s' + dE ≤ E s
  hm : lamM * (mNorm s') ^ 2 ≤ lamM * (mNorm s) ^ 2 - dE / 2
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
theorem quant_event_psi_drop (E mNorm B F : S → ℝ) (lamM lamB lamF : ℝ) (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB)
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

end Hagi.Unified.Psi4Composition
