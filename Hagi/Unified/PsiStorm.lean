import Hagi.Unified.Psi4Composition
import Hagi.State.StormTrajectory

/-!
# Ψ_S: потенциал Ляпунова–Парето с осью разрыва момента (STORM-композиция)

**Ослабленная форма (дефект формулировки, обнаружен в `LogitCEAccept`).** Норма момента
здесь записана как `diffSq m' m' = 0` вместо `‖m'‖²`; теоремы верны, но посылка `hM` — линейная
мажоранта. Исправленная версия шага — `Hagi.State.StormStep.storm_step_gen_norm`. Сохранено по Freeze.

`Psi4Composition.psi4` берёт ось момента `λ_m·‖m‖²`, а `OptEvent.hm` разрешает буферу
расти на `ΔE/2` — половина энергетического спуска уходит в буфер, и в коде это
требует гашения буферов (DualTrust), которое по `StormStep.momentum_gap_contract`
замедляет сжатие разрыва. Здесь ось момента — **разрыв** `gap(s) = ∑(m(s) − g(s))²`
из `StormPhi`: шаг оптимизатора с нерастущим разрывом отдаёт спуск целиком.
`storm_step_event` показывает, что шаг `StormStep.storm_step` — экземпляр такого
события. Телескоп и anytime-граница повторяют `Hagi.Unified.Psi4Composition.psi4`/`Psi5` с заменой оси.
-/

namespace Hagi.Unified.PsiStorm

variable {S : Type*}

open Hagi.State

open Hagi.State.StormPhi
open Hagi.State.StormStep

/-- 5-осевой потенциал с осью разрыва: `psiS` = `E + λ·gap + λ_B·B + λ_F·F + λ_R·R`. -/
noncomputable def psiS (E gap B F R : S → ℝ) (lam lamB lamF lamR : ℝ) (s : S) : ℝ :=
  E s + lam * gap s + lamB * B s + lamF * F s + lamR * R s

/-- **Шаг оптимизатора без гашения буфера:** сумма `E + λ·gap` убывает на `ΔE`
(это в точности заключение `storm_step`), разрыв момента не растёт, coded-size,
стоимость шага и риск не растут. -/
structure StormOptEvent (E gap B F R : S → ℝ) (lam dE : ℝ) (s s' : S) : Prop where
  hdE : 0 ≤ dE
  hE : E s' + lam * gap s' + dE ≤ E s + lam * gap s
  hgap : gap s' ≤ gap s
  hB : B s' ≤ B s
  hF : F s' ≤ F s
  hR : R s' ≤ R s

/-- **Шаг уменьшает `psiS` минимум на `ΔE` целиком** (ср. `ΔE/2` в `Hagi.Unified.Psi4Composition.psi4`). -/
theorem storm_opt_event_drop (E gap B F R : S → ℝ) (lam lamB lamF lamR : ℝ)
    (hlam : 0 ≤ lam) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR)
    (dE : ℝ) (s s' : S) (hev : StormOptEvent E gap B F R lam dE s s') :
    psiS E gap B F R lam lamB lamF lamR s' + dE ≤ psiS E gap B F R lam lamB lamF lamR s := by
  rcases hev with ⟨hdE, hE, hgap, hB, hF, hR⟩
  unfold psiS
  have h1 := mul_le_mul_of_nonneg_left hgap hlam
  have h2 := mul_le_mul_of_nonneg_left hB hlamB
  have h3 := mul_le_mul_of_nonneg_left hF hlamF
  have h4 := mul_le_mul_of_nonneg_left hR hlamR
  have hE' : E s' + lam * gap s' + dE + lamB * B s' + lamF * F s' + lamR * R s'
      ≤ E s + lam * gap s + lamB * B s + lamF * F s + lamR * R s := by linarith
  linarith

/-- **Квантование/обрезка:** coded-size убывает на `δB`, энергия растёт не более
чем на `λ_B·δB/2`, прочие оси неизменны. -/
structure StormQuantEvent (E gap B F R : S → ℝ) (lamB dB : ℝ) (s s' : S) : Prop where
  hdB : 0 ≤ dB
  hB : B s' + dB ≤ B s
  hE : E s' ≤ E s + lamB * dB / 2
  hgap : gap s' = gap s
  hF : F s' = F s
  hR : R s' = R s

/-- **Квантование уменьшает `psiS` минимум на `λ_B·δB/2`.** -/
theorem storm_quant_event_drop (E gap B F R : S → ℝ) (lam lamB lamF lamR : ℝ)
    (hlamB : 0 ≤ lamB) (dB : ℝ) (s s' : S) (hev : StormQuantEvent E gap B F R lamB dB s s') :
    psiS E gap B F R lam lamB lamF lamR s' + lamB * dB / 2
      ≤ psiS E gap B F R lam lamB lamF lamR s := by
  rcases hev with ⟨hdB, hB, hE, hgap, hF, hR⟩
  unfold psiS
  have hB' : lamB * B s' ≤ lamB * B s - lamB * dB := by
    have := mul_le_mul_of_nonneg_left hB hlamB
    nlinarith
  rw [hgap, hF, hR]
  linarith

/-- **Рост ёмкости:** функция и все оси неизменны. -/
structure StormGrowEvent (E gap B F R : S → ℝ) (s s' : S) : Prop where
  hE : E s' = E s
  hgap : gap s' = gap s
  hB : B s' = B s
  hF : F s' = F s
  hR : R s' = R s

/-- **Anytime-риск:** только ось `R` меняется (не более чем на `α ≥ 0`). -/
structure StormAnytimeEvent (E gap B F R : S → ℝ) (alpha : ℝ) (s s' : S) : Prop where
  halpha : 0 ≤ alpha
  hR : R s' ≤ R s + alpha
  hE : E s' = E s
  hgap : gap s' = gap s
  hB : B s' = B s
  hF : F s' = F s

theorem storm_anytime_event_bounded (E gap B F R : S → ℝ) (lam lamB lamF lamR : ℝ)
    (hlamR : 0 ≤ lamR) (alpha : ℝ) (s s' : S) (hev : StormAnytimeEvent E gap B F R alpha s s') :
    psiS E gap B F R lam lamB lamF lamR s'
      ≤ psiS E gap B F R lam lamB lamF lamR s + lamR * alpha := by
  rcases hev with ⟨halpha, hR, hE, hgap, hB, hF⟩
  have h2 := mul_le_mul_of_nonneg_left hR hlamR
  unfold psiS
  rw [hE, hgap, hB, hF]
  linarith

/-- **Телескоп:** сумма приращений `psiS` по итерациям шага равна разности концов. -/
theorem psiS_telescope (E gap B F R : S → ℝ) (lam lamB lamF lamR : ℝ)
    (step : S → S × ℝ) (s0 : S) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (psiS E gap B F R lam lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 (t + 1))
          - psiS E gap B F R lam lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 t))
      = psiS E gap B F R lam lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 T)
        - psiS E gap B F R lam lamB lamF lamR s0 := by
  induction T with
  | zero =>
    have h0 : Hagi.Unified.Psi4Composition.iter step s0 0 = s0 := rfl
    rw [h0]
    ring
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : Hagi.Unified.Psi4Composition.iter step s0 (T + 1)
        = Hagi.Unified.Psi4Composition.iter step s0 (Nat.succ T) := rfl
    rw [h1]
    ring

/-- **Неубывание `psiS` на окне:** если каждый шаг — `StormOptEvent`, сумма приращений
`≤ −∑ ΔE_t`, то есть `Ψ_S,T + ∑_t ΔE_t ≤ Ψ_S,0`. -/
theorem psiS_window_nonincreasing (E gap B F R : S → ℝ) (lam lamB lamF lamR : ℝ)
    (hlam : 0 ≤ lam) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR)
    (step : S → S × ℝ) (s0 : S) (dE : ℕ → ℝ)
    (hev : ∀ t, StormOptEvent E gap B F R lam (dE t)
      (Hagi.Unified.Psi4Composition.iter step s0 t)
      (Hagi.Unified.Psi4Composition.iter step s0 (t + 1))) (T : ℕ) :
    psiS E gap B F R lam lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 T)
      + ∑ t ∈ Finset.range T, dE t
      ≤ psiS E gap B F R lam lamB lamF lamR s0 := by
  have hstep : ∀ t, psiS E gap B F R lam lamB lamF lamR
      (Hagi.Unified.Psi4Composition.iter step s0 (t + 1)) + dE t
      ≤ psiS E gap B F R lam lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 t) :=
    fun t => storm_opt_event_drop E gap B F R lam lamB lamF lamR hlam hlamB hlamF hlamR (dE t) _ _ (hev t)
  have htelescope := psiS_telescope E gap B F R lam lamB lamF lamR step s0 T
  have hsum : ∀ U, ∑ t ∈ Finset.range U,
      (psiS E gap B F R lam lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 (t + 1))
        - psiS E gap B F R lam lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 t))
        + ∑ t ∈ Finset.range U, dE t ≤ 0 := by
    intro U
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos (fun t ht => by
      have := hstep t
      linarith)
  have h2 := hsum T
  linarith

/-! ## Мост к каноническому состоянию: шаг STORM — экземпляр `StormOptEvent` -/

/-- **Шаг STORM — экземпляр `StormOptEvent`.** При гипотезах `storm_step` и осях,
совпадающих на `s`, `s'` с энергией и разрывом (`gap` — по градиентам шага), событие
выполняется с `dE = γ·σ ≥ 0`; сжатие разрыва следует из `momentum_gap_contract`. -/
theorem storm_step_event {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ) (β κ γ L lam : ℝ)
    (E gap B F R : CanonicalTrainState n a e q r c k → ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ) (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * diffSq s'.core.opt.m s'.core.opt.m)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : energy s'.core ≤ energy s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * diffSq s'.core.opt.m s'.core.opt.m)
    (hdE : 0 ≤ γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * diffSq s'.core.opt.m s'.core.opt.m))
    (hE : ∀ x, E x = energy x.core)
    (hgs : gap s = diffSq s.core.opt.m g) (hgs' : gap s' = diffSq s'.core.opt.m g')
    (hB : B s' ≤ B s) (hF : F s' ≤ F s) (hR : R s' ≤ R s) :
    StormOptEvent E gap B F R lam (γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * diffSq s'.core.opt.m s'.core.opt.m)) s s' := by
  have hstep := storm_step s s' g g' β κ γ L lam hβ0 hβ1 hL hγ hκ0 hlam hm' hshift hκ hρ1 hM
  have hgap := momentum_gap_contract s.core.opt.m g g' β κ hβ1 hκ0 hκ
  rw [← hm'] at hgap
  have hρ : 0 ≤ (1 - β) * (1 + κ) := by positivity
  have hpow := pow_le_one₀ (n := 2) hρ hρ1
  have hg0 := diffSq_nonneg s.core.opt.m g
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by nlinarith
  refine ⟨hdE, ?_, ?_, hB, hF, hR⟩
  · rw [hE s, hE s', hgs, hgs']
    exact hstep
  · rw [hgs, hgs']
    exact hgap'

end Hagi.Unified.PsiStorm
