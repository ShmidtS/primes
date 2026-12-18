import Hagi.Unified.Psi4Composition
import Hagi.State.StormTrajectory
import Hagi.Model.CEJacobianMajorizer
import Hagi.External.MemT.GDN2Spectral

/-!
# Ψ_S: потенциал Ляпунова–Парето с осью разрыва момента (STORM-композиция)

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
open Hagi.State.DotP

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
        - psiS E gap B F R lam lamB lamF lamR s0 := Hagi.Unified.Psi4Composition.iter_telescope (psiS E gap B F R lam lamB lamF lamR) step s0 T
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

/-- **Шаг STORM — экземпляр `StormOptEvent`** (версия с `hE : E = energy`, т.е. целевая
функция — норма весов; по `EnergySemantics.dualTrustRel_forces_zero_drop` такой сертификат
описывает только `ΔE = 0`. Для реальной CE используйте `storm_step_event_gen` без `hE`). При гипотезах `storm_step` и осях,
совпадающих на `s`, `s'` с энергией и разрывом (`gap` — по градиентам шага), событие
выполняется с `dE = γ·σ ≥ 0`; сжатие разрыва следует из `momentum_gap_contract`. -/
theorem storm_step_event {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ) (β κ γ L lam : ℝ)
    (E gap B F R : CanonicalTrainState n a e q r c k → ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ) (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : energy s'.core ≤ energy s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hdE : 0 ≤ γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m))
    (hE : ∀ x, E x = energy x.core)
    (hgs : gap s = diffSq s.core.opt.m g) (hgs' : gap s' = diffSq s'.core.opt.m g')
    (hB : B s' ≤ B s) (hF : F s' ≤ F s) (hR : R s' ≤ R s) :
    StormOptEvent E gap B F R lam (γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)) s s' := by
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

/-- **Recursive-STORM — экземпляр `StormOptEvent`** (версия с `hE : E = energy`: целевая
функция — норма весов, сертификат описывает только `ΔE = 0`; для реальной CE —
`storm_step_recursive_event_gen` ниже). -/
theorem storm_step_recursive_event {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ) (β γ L lam : ℝ)
    (E gap B F R : CanonicalTrainState n a e q r c k → ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = g' + (1 - β) • (s.core.opt.m - g))
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hM : energy s'.core ≤ energy s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hdE : 0 ≤ γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m))
    (hE : ∀ x, E x = energy x.core)
    (hgs : gap s = diffSq s.core.opt.m g) (hgs' : gap s' = diffSq s'.core.opt.m g')
    (hB : B s' ≤ B s) (hF : F s' ≤ F s) (hR : R s' ≤ R s) :
    StormOptEvent E gap B F R lam (γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)) s s' := by
  have hstep := storm_step_recursive s s' g g' β γ L lam hβ0 hβ1 hL hγ hlam hm' hshift hM
  have hgap := momentum_gap_recursive s.core.opt.m g g' β
  rw [← hm'] at hgap
  have hsq : (0 : ℝ) ≤ (1 - β) ^ 2 := sq_nonneg _
  have hg0 := diffSq_nonneg s.core.opt.m g
  have h1 : (1 - β) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hβ0 (show 0 ≤ 2 - β by linarith)]
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by nlinarith
  refine ⟨hdE, ?_, ?_, hB, hF, hR⟩
  · rw [hE s, hE s', hgs, hgs']
    exact hstep
  · rw [hgs, hgs']
    exact hgap'

/-- **Отношение CE-гейта с бухгалтерией через STORM (аудит, P1).** Переход `(s, s')`
сертифицирован как шаг оптимизатора без гашения буфера: это в точности `StormOptEvent`
с осями `(E, gap, B, F, R)`. В отличие от `UnifiedCapstone.dualTrustRel` (допускает только
`ΔE = 0`, т.к. меняет лишь буфер), это отношение сертифицирует реальное убывание
`E + λ·gap` на `dE` целиком — см. `storm_opt_event_drop`. -/
def stormLedgerRel {S : Type*} (E gap B F R : S → ℝ) (lam dE : ℝ) (s s' : S) : Prop :=
  StormOptEvent E gap B F R lam dE s s'

/-- **Слот капстоуна, заполненный `stormLedgerRel`, даёт спуск потенциала `psiS` на `dE`.**
Сравните с `UnifiedCapstone.ce_ledger_rel_dual_trust`: там `ΔE/2` и лишь при `ΔE = 0`
по `EnergySemantics.dualTrustRel_forces_zero_drop`; здесь — полное `dE` без ограничений
на шаг, при `dE ≥ 0` из самого события. -/
theorem storm_ledger_rel_drop {S : Type*} (E gap B F R : S → ℝ) (lam lamB lamF lamR dE : ℝ)
    (hlam : 0 ≤ lam) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR)
    (s s' : S) (h : stormLedgerRel E gap B F R lam dE s s') :
    psiS E gap B F R lam lamB lamF lamR s' + dE ≤ psiS E gap B F R lam lamB lamF lamR s :=
  storm_opt_event_drop E gap B F R lam lamB lamF lamR hlam hlamB hlamF hlamR dE s s' h


/-- **Шаг STORM для произвольной целевой `E` (например, измеренной CE) — без привязки к
`energy`-норме весов.** То же, что `storm_step_event`, но посылка гладкого спуска `hM`
формулирована для самой `E`, а не для `energy`; посылка `hE : E = energy` удалена. Это закрывает
разрыв, отмеченный в `EnergySemantics.dualTrustRel_forces_zero_drop`: сертификат описывает
реальный шаг обучения, меняющий CE, а не только `ΔE = 0`. -/
theorem storm_step_event_gen {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ) (β κ γ L lam : ℝ)
    (E : TrainState n a r c k → ℝ) (gap B F R : CanonicalTrainState n a e q r c k → ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ)
    (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : E s'.core ≤ E s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hdE : 0 ≤ γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m))
    (hgs : gap s = diffSq s.core.opt.m g) (hgs' : gap s' = diffSq s'.core.opt.m g')
    (hB : B s' ≤ B s) (hF : F s' ≤ F s) (hR : R s' ≤ R s) :
    StormOptEvent (fun x => E x.core) gap B F R lam (γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)) s s' := by
  have hgap := momentum_gap_contract s.core.opt.m g g' β κ hβ1 hκ0 hκ
  rw [← hm'] at hgap
  have hg0 := diffSq_nonneg s.core.opt.m g
  have h1 : (1 - β) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hβ0 (show 0 ≤ 2 - β by linarith)]
  have hprod : 0 ≤ (1 - β) * (1 + κ) := by nlinarith
  have hsq : ((1 - β) * (1 + κ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - (1 - β) * (1 + κ)), mul_nonneg hprod hprod]
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by nlinarith
  refine ⟨hdE, ?_, ?_, hB, hF, hR⟩
  · rw [hgs, hgs']
    exact storm_step_gen E s s' g g' β κ γ L lam hβ0 hβ1 hL hγ hκ0 hlam hm' hshift hκ hρ1 hM
  · rw [hgs, hgs']
    exact hgap'


/-- **Recursive-STORM как `StormOptEvent` для произвольной целевой `E`** (без привязки к
`energy`-норме весов): то же, что `storm_step_recursive_event`, но `hM` — для самой `E`,
посылка `hE : E = energy` удалена. -/
theorem storm_step_recursive_event_gen {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ) (β γ L lam : ℝ)
    (E : TrainState n a r c k → ℝ) (gap B F R : CanonicalTrainState n a e q r c k → ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = g' + (1 - β) • (s.core.opt.m - g))
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hM : E s'.core ≤ E s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hdE : 0 ≤ γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m))
    (hgs : gap s = diffSq s.core.opt.m g) (hgs' : gap s' = diffSq s'.core.opt.m g')
    (hB : B s' ≤ B s) (hF : F s' ≤ F s) (hR : R s' ≤ R s) :
    StormOptEvent (fun x => E x.core) gap B F R lam (γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)) s s' := by
  have hgap := momentum_gap_recursive s.core.opt.m g g' β
  rw [← hm'] at hgap
  have hp : (1 - β) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - β), sub_nonneg.2 hβ1]
  have hs : 0 ≤ diffSq s.core.opt.m g := diffSq_nonneg _ _
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by
    rw [hgap]; nlinarith [mul_nonneg hs (sq_nonneg (1 - β))]
  refine ⟨hdE, ?_, ?_, hB, hF, hR⟩
  · rw [hgs, hgs']
    exact storm_step_recursive_gen E s s' g g' β γ L lam hβ0 hβ1 hL hγ hlam hm' hshift hM
  · rw [hgs, hgs']
    exact hgap'

end Hagi.Unified.PsiStorm

/-! ### Мост: сертифицированный шаг Bennett по лучу — это `StormOptEvent` по настоящей CE -/

namespace Hagi.Unified.PsiStorm

section CeBridge

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {V : Type} [Fintype V] [Nonempty V] {B : ℕ}

/-- **Шаг с измеренной невязкой на луче — `StormOptEvent` по CE.** Посылки — в точности
посылки `Hagi.Model.CEJacobianMajorizer.batch_line_majorize_remainder_endpoint`
(мажоранта CE на луче: `CE(θ+ηd) ≤ CE(θ) − ηA + η²K`, `K = B·R²/8 + 2Bρ‖d‖²`).
Если `η·K ≤ A`, то `dE := η·A − η²·K ≥ 0` и `CE(θ+ηd) + dE ≤ CE(θ)`: событие
`StormOptEvent` с `E := CE`, прочие оси постоянны (они не участвуют в шаге). Это
конструктивное заполнение слота ce_ledger_rel капстоуна по реальной целевой функции CE,
а не по норме весов (`TrainState.energy`). -/
theorem ce_ray_majorant_is_storm_event
    (f : Θ → Fin B → V → ℝ) (J : Θ →L[ℝ] (Fin B → V → ℝ)) (θ d : Θ) (y : Fin B → V)
    (R ρ A η : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(∑ b, fderiv ℝ (fun w => Hagi.ceOneHot (y b) (f w b)) θ d))
    (hR : ∀ b u v, (J d b) u - (J d b) v ≤ R)
    (hrem : ∀ b v, |f (θ + η • d) b v - f θ b v - η • J d b v| ≤ ρ * (η * ‖d‖) ^ 2)
    (hη : 0 ≤ η) (hA0 : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hK : η * ((B : ℝ) * R ^ 2 / 8 + 2 * (B : ℝ) * ρ * ‖d‖ ^ 2) ≤ A) :
    let K : ℝ := (B : ℝ) * R ^ 2 / 8 + 2 * (B : ℝ) * ρ * ‖d‖ ^ 2
    let CE : Θ → ℝ := fun w => ∑ b, Hagi.ceOneHot (y b) (f w b)
    StormOptEvent CE (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 (η * A - η ^ 2 * K) θ (θ + η • d) := by
  classical
  intro K CE
  have hmajor := Hagi.Model.CEJacobianMajorizer.batch_line_majorize_remainder_endpoint f J θ d y R ρ A η hf hA hR hrem hη
  have hB : (0 : ℝ) ≤ B := by exact_mod_cast Nat.zero_le B
  have hK0 : 0 ≤ K := by
    simp only [K]
    have habs : (0 : ℝ) ≤ R ^ 2 + 16 * ρ * ‖d‖ ^ 2 := by nlinarith [sq_nonneg R, mul_nonneg hρ (sq_nonneg ‖d‖)]
    rw [show ((B : ℝ) * R ^ 2 / 8 + 2 * (B : ℝ) * ρ * ‖d‖ ^ 2) = (B : ℝ) / 8 * (R ^ 2 + 16 * ρ * ‖d‖ ^ 2) by ring]
    exact mul_nonneg (div_nonneg hB (by norm_num)) habs
  have hdE : 0 ≤ η * A - η ^ 2 * K := by
    have hs : η ^ 2 * K = η * (η * K) := by ring
    rw [hs]
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left hK hη)
  refine ⟨hdE, ?_, le_refl _, le_refl _, le_refl _, le_refl _⟩
  simp only [CE]
  have := hmajor
  simp only [K] at *
  nlinarith



/-- **Сборка: окно + липшицев выход = ограниченная чувствительность выхода.** Если
состояние по окну длины `m` накапливает возмущение `∑‖e i‖` (`GDN2Spectral.window_error_accum`,
не expansive шаг GDN-2 — `gdn2StepE_nonexpansive`), а выход `g` липшицев с константой `L`,
то выход меняется не более чем на `L·∑‖e i‖` — линейно по длине окна. В
`ce_ray_majorant_is_storm_event` это входит в невязку `ρ` на луче: `ρ ∝ L·m`, и
размер шага Bennett `η ∝ 1/m` покрывает рекуррентный стейт. -/
theorem window_output_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F : X → X) (hF : ∀ x y, ‖F x - F y‖ ≤ ‖x - y‖) (e : ℕ → X) (S T : ℕ → X)
    (hS0 : S 0 = T 0) (hS : ∀ i, S (i + 1) = F (S i) + e i) (hT : ∀ i, T (i + 1) = F (T i))
    (g : X → Y) (L : ℝ) (hL : 0 ≤ L) (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (m : ℕ) :
    ‖g (S m) - g (T m)‖ ≤ L * ∑ i ∈ Finset.range m, ‖e i‖ :=
  (hg _ _).trans (mul_le_mul_of_nonneg_left
    (Hagi.External.MemT.window_error_accum F hF e S T hS0 hS hT m) hL)

end CeBridge

end Hagi.Unified.PsiStorm
