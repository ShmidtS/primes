/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Hagi.System.GrowthState
import Hagi.Optimization.Momentum
import Hagi.Optimization.DREAM
import Hagi.Model.StageSemantics

/-!
# StageSemanticsCycle — привязка цикла и сертификаты бюджета/риска (P2-403)

Вторая половина `Hagi/Model/StageSemantics.lean` (было 1684 строки):
`prepare`, `advance_decompose`, `advance_cycle_certificate`,
`trajectory_cycle_ledgers`, границы бюджета и риска, `admit_gated_net_gain`.
-/

namespace Hagi.Model

open Hagi.System InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Привязка измерений цикла: копирует свежие поля `u`
(направление, градиент, параметры этапа, зазор, эффекты) в
состояние, не меняя накопленные величины. -/
def prepare (S : GrowthState X) (u : StageInput X) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params
  experts := S.experts
  energy := S.energy
  protectedRisk := S.protectedRisk
  budget := S.budget
  gap := u.gap
  dataField := S.dataField
  capability := S.capability
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := u.stepDir
  grad := u.grad
  sp := u.sp
  effects := u.eff

/-- ЕДИНАЯ СЕМАНТИКА: `advance` — это в точности
последовательность четырёх операторов одного цикла
(grow → merge → joint → compress) после привязки измерений. -/
theorem advance_decompose (S : GrowthState X) (u : StageInput X) :
    advance S u = compress (joint (merge (grow (prepare S u)))) := by
  rfl

/-- СЕРТИФИКАТ ОДНОГО ЦИКЛА: advance
точно исполняет все три леджеря — бюджетный (полная
4-стадийная сумма трат), рисковый (накопление защищённого
риска), качества (прирост измеренной способности) — и это
следует из ОПРЕДЕЛЕНИЙ операторов (rfl), а не отдельных
предположений согласованности. -/
theorem advance_cycle_certificate (S : GrowthState X) (u : StageInput X) :
    (advance S u).budget
        = S.budget - (verify (advance S u)).budgetSpend
      ∧ (advance S u).protectedRisk
        = S.protectedRisk + u.eff.growRisk + u.eff.mergeRisk
            + u.eff.jointRisk + u.eff.compressRisk
      ∧ (advance S u).capability = S.capability + u.eff.growGain := by
  refine ⟨?_, ?_, ?_⟩
  · -- бюджетный леджерь: advance = 4-операторная композиция
    rw [advance_decompose]
    have hprep : (prepare S u).budget = S.budget := rfl
    have hchain := budget_account (prepare S u)
    have heff : (verify (prepare S u)).budgetSpend
        = (verify (advance S u)).budgetSpend := rfl
    rw [heff, hprep] at hchain
    exact hchain
  · rfl
  · rfl

/-- ТЕЛЕСКОПИРОВАНИЕ траектории через сертификат
одного цикла — бюджетный и качественный леджеря всей
траектории выводятся из per-cycle сертификатов (единая
телескопная теорема, а не повторение суммирования). -/
theorem trajectory_cycle_ledgers (tr : Trajectory X) :
    ∀ k ≤ tr.T,
      (tr.state k).budget
        = (tr.state 0).budget
          - ∑ t ∈ Finset.range k, (verify (tr.state (t+1))).budgetSpend
      ∧ (tr.state k).capability
        = (tr.state 0).capability
          + ∑ t ∈ Finset.range k, (tr.input t).eff.growGain := by
  intro k hk
  induction k with
  | zero => simp
  | succ n ih =>
      have hn : n ≤ tr.T := le_trans (Nat.le_succ n) hk
      obtain ⟨hbud, hcap⟩ := ih hn
      have hstep := tr.h_step n (Nat.lt_of_succ_le hk)
      rw [hstep]
      obtain ⟨hbc, _, hcapc⟩ :=
        advance_cycle_certificate (tr.state n) (tr.input n)
      -- сертификат цикла использует verify(advance) = verify(state n+1)
      have hv : (verify (advance (tr.state n) (tr.input n))).budgetSpend
          = (verify (tr.state (n+1))).budgetSpend := by
        rw [hstep]
      rw [Finset.sum_range_succ]
      refine ⟨?_, ?_⟩
      · rw [hbc, hv, hbud]; ring
      · rw [Finset.sum_range_succ, hcapc, hcap]; ring

/-- РОСТ ОПЛАЧЕН: если каждый цикл оплачивает
свой прирост качества (c·gain ≤ бюджетная трата цикла) и
бюджет неотрицателен, то суммарный прирост качества на
всей траектории ограничен стартовым бюджетом / c —
саморазвитие не бесплатно: сертификат качества опирается
на ресурсный сертификат. -/
theorem growth_pays_budget (tr : Trajectory X) (c : ℝ) (hc : 0 < c)
    (k : ℕ) (hk : k ≤ tr.T)
    (hpaid : ∀ t < tr.T,
      c * (tr.input t).eff.growGain
        ≤ (verify (tr.state (t+1))).budgetSpend)
    (hbudk : 0 ≤ (tr.state k).budget) :
    (tr.state k).capability
      ≤ (tr.state 0).capability + (tr.state 0).budget / c := by
  obtain ⟨hbud, hcap⟩ := trajectory_cycle_ledgers tr k hk
  -- Σ gain ≤ Σ spend / c ≤ budget0 / c (бюджет на шаге k ≥ 0 ⟹ Σ spend ≤ budget0)
  have hsum : ∑ t ∈ Finset.range k, (tr.input t).eff.growGain
      ≤ (∑ t ∈ Finset.range k,
          (verify (tr.state (t+1))).budgetSpend) / c := by
    refine (le_div_iff₀' hc).mpr ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht =>
      hpaid t (lt_of_lt_of_le (by simpa using ht : t < k) hk)
  have hspend : ∑ t ∈ Finset.range k,
      (verify (tr.state (t+1))).budgetSpend
      ≤ (tr.state 0).budget := by
    linarith [hbud, hbudk]
  have hfin : ∑ t ∈ Finset.range k, (tr.input t).eff.growGain
      ≤ (tr.state 0).budget / c :=
    le_trans hsum ((div_le_div_iff_of_pos_right hc).mpr hspend)
  rw [hcap]
  linarith

/-- ИНТЕГРАЛЬНЫЙ СЕРТИФИКАТ ТРАЕКТОРИИ: единая
теорема — точные леджеря (бюджет/качество) И (при оплате
приростов и неотрицательном бюджете) ресурсная граница
роста: сертификат цикла → телескоп → оплаченный рост,
в одном утверждении с явно сохранёнными предпосылками. -/
theorem integral_trajectory_certificate (tr : Trajectory X)
    (c : ℝ) (hc : 0 < c)
    (hpaid : ∀ t < tr.T,
      c * (tr.input t).eff.growGain
        ≤ (verify (tr.state (t+1))).budgetSpend) :
    ∀ k ≤ tr.T,
      (tr.state k).budget
        = (tr.state 0).budget
          - ∑ t ∈ Finset.range k, (verify (tr.state (t+1))).budgetSpend
      ∧ (tr.state k).capability
        = (tr.state 0).capability
          + ∑ t ∈ Finset.range k, (tr.input t).eff.growGain
      ∧ (0 ≤ (tr.state k).budget →
          (tr.state k).capability
            ≤ (tr.state 0).capability + (tr.state 0).budget / c) := by
  intro k hk
  obtain ⟨hbud, hcap⟩ := trajectory_cycle_ledgers tr k hk
  refine ⟨hbud, hcap, ?_⟩
  intro hbudk
  exact growth_pays_budget tr c hc k hk hpaid hbudk

/-- КРИТЕРИЙ ОСТАНОВКИ: если целевое качество дороже
всего бюджета (Qtarget > cap0 + budget0/c) и каждый цикл
оплачивает свой прирост, то НИ НА КАКОМ горизонте с
неотрицательным бюджетом цель недостижима — обучение
следует остановить/пересмотреть бюджет: это прямая
контрапозиция оплаченного роста. -/
theorem budget_stops_growth (tr : Trajectory X) (c : ℝ) (hc : 0 < c)
    (hpaid : ∀ t < tr.T,
      c * (tr.input t).eff.growGain
        ≤ (verify (tr.state (t+1))).budgetSpend)
    (Qtarget : ℝ)
    (hunreach : (tr.state 0).capability + (tr.state 0).budget / c
      < Qtarget) :
    ∀ k ≤ tr.T, 0 ≤ (tr.state k).budget →
      (tr.state k).capability < Qtarget := by
  intro k hk hbudk
  have h := growth_pays_budget tr c hc k hk hpaid hbudk
  linarith

/-- Структурный рост тоже оплачен (число экспертов — структурный
масштаб, не счётчик саморазвития): если добавление
эксперта стоит ≥ g и бюджет траектории неотрицателен, то
число экспертов на горизонте ограничено бюджетом — структурная
экспансия без ресурса невозможна. -/
theorem experts_pays_budget (tr : Trajectory X) (g : ℝ) (hg : 0 < g)
    (hpaid : ∀ t < tr.T,
      g ≤ (verify (tr.state (t+1))).budgetSpend)
    (k : ℕ) (hk : k ≤ tr.T)
    (hbudk : 0 ≤ (tr.state k).budget) :
    ((tr.state k).experts : ℝ)
      ≤ (tr.state 0).experts + (tr.state 0).budget / g := by
  -- телескоп бюджета: Σ spend ≤ budget0
  obtain ⟨hbud, _⟩ := trajectory_cycle_ledgers tr k hk
  have hspend : ∑ t ∈ Finset.range k,
      (verify (tr.state (t+1))).budgetSpend
      ≤ (tr.state 0).budget := by
    linarith [hbud, hbudk]
  -- эксперты: +1 за цикл (advance)
  have hexp : ∀ t < tr.T,
      ((tr.state (t+1)).experts : ℝ)
        = ((tr.state t).experts : ℝ) + 1 := by
    intro t ht
    rw [tr.h_step t ht]
    simp [advance]
  -- индукция: experts(k) = experts(0) + k, k ≤ budget0/g
  have hcount : ∀ j ≤ k,
      ((tr.state j).experts : ℝ)
        = ((tr.state 0).experts : ℝ) + (j : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ n ih =>
        have hn : n ≤ k := le_trans (Nat.le_succ n) hj
        have hnk : n < k := lt_of_lt_of_le (Nat.lt_succ_self n) hj
        rw [hexp n (lt_of_lt_of_le hnk hk)]
        rw [ih hn]
        push_cast
        ring
  rw [hcount k (le_refl k)]
  -- k ≤ budget0/g: из Σ g ≤ Σ spend ≤ budget0
  have hkg : (k : ℝ) * g ≤ (tr.state 0).budget := by
    calc (k : ℝ) * g
        = ∑ _t ∈ Finset.range k, g := by
          simp [Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range k,
          (verify (tr.state (t+1))).budgetSpend :=
          Finset.sum_le_sum fun t ht =>
            hpaid t (lt_of_lt_of_le (by simpa using ht) hk)
      _ ≤ (tr.state 0).budget := hspend
  have hle : (k : ℝ) ≤ (tr.state 0).budget / g :=
    (le_div_iff₀ hg).mpr hkg
  linarith

/-- РИСК-КЭП ОСТАНАВЛИВАЕТ (третья ось контроллера):
если каждый цикл несёт защищённый риск ≥ ρ и траектория
удерживает риск-кэп Rmax, то горизонт ограничен
(Rmax − risk0)/ρ — накопление риска, как и бюджета,
фундаментально ограничивает развитие. -/
theorem risk_cap_bounds_horizon (tr : Trajectory X) (ρ Rmax : ℝ)
    (hρ : 0 < ρ)
    (hrisk : ∀ t < tr.T,
      ρ ≤ (tr.input t).eff.growRisk + (tr.input t).eff.mergeRisk
        + (tr.input t).eff.jointRisk
        + (tr.input t).eff.compressRisk)
    (k : ℕ) (hk : k ≤ tr.T)
    (hcap : (tr.state k).protectedRisk ≤ Rmax) :
    (k : ℝ) ≤ (Rmax - (tr.state 0).protectedRisk) / ρ := by
  -- рисковый телескоп: risk(k) = risk0 + Σ per-cycle рисков
  have htele : ∀ j ≤ k, (tr.state j).protectedRisk
      = (tr.state 0).protectedRisk
        + (∑ t ∈ Finset.range j, ((tr.input t).eff.growRisk + (tr.input t).eff.mergeRisk + (tr.input t).eff.jointRisk + (tr.input t).eff.compressRisk)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ n ih =>
        have hn : n ≤ k := le_trans (Nat.le_succ n) hj
        have hnk : n < k := lt_of_lt_of_le (Nat.lt_succ_self n) hj
        rw [tr.h_step n (lt_of_lt_of_le hnk hk)]
        obtain ⟨_, hrc, _⟩ :=
          advance_cycle_certificate (tr.state n) (tr.input n)
        rw [hrc, ih hn, Finset.sum_range_succ]
        ring
  -- Σ per-cycle рисков ≥ k·ρ
  have hsum : (k : ℝ) * ρ ≤ (∑ t ∈ Finset.range k, ((tr.input t).eff.growRisk + (tr.input t).eff.mergeRisk + (tr.input t).eff.jointRisk + (tr.input t).eff.compressRisk)) := by
    calc (k : ℝ) * ρ
        = ∑ _t ∈ Finset.range k, ρ := by
          simp [Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range k,
          ((tr.input t).eff.growRisk + (tr.input t).eff.mergeRisk
            + (tr.input t).eff.jointRisk
            + (tr.input t).eff.compressRisk) :=
          Finset.sum_le_sum fun t ht =>
            hrisk t (lt_of_lt_of_le (by simpa using ht) hk)
  -- сведение
  rw [htele k (le_refl k)] at hcap
  have hkey : (k : ℝ) * ρ ≤ Rmax - (tr.state 0).protectedRisk := by
    linarith
  exact (le_div_iff₀ hρ).mpr hkey

/-- ЕДИНЫЙ ИНВАРИАНТ КОНТРОЛЛЕРА (композиция): при
оплате структуры (g ≥ стоимость эксперта за цикл) и
минимальном риске (ρ) с бюджетом ≥ 0 и риск-кэпом Rmax
горизонт траектории ограничен МИНИМУМОМ структурного и
рискового потолков (бюджетная ось ограничивает качество —
budget_stops_growth): контроллер останавливается по первой
исчерпанной оси счётчиков. -/
theorem controller_horizon_bound (tr : Trajectory X)
    (g ρ Rmax : ℝ) (hg : 0 < g) (hρ : 0 < ρ)
    (hpaidS : ∀ t < tr.T,
      g ≤ (verify (tr.state (t+1))).budgetSpend)
    (hrisk : ∀ t < tr.T,
      ρ ≤ (tr.input t).eff.growRisk + (tr.input t).eff.mergeRisk
        + (tr.input t).eff.jointRisk
        + (tr.input t).eff.compressRisk)
    (k : ℕ) (hk : k ≤ tr.T)
    (hbudk : 0 ≤ (tr.state k).budget)
    (hcap : (tr.state k).protectedRisk ≤ Rmax) :
    (k : ℝ) ≤ min ((tr.state 0).budget / g)
      ((Rmax - (tr.state 0).protectedRisk) / ρ) := by
  -- структурная ось: e0 + k ≤ e0 + budget0/g
  have hS := experts_pays_budget tr g hg hpaidS k hk hbudk
  have hcount : ∀ j ≤ k, ((tr.state j).experts : ℝ)
      = ((tr.state 0).experts : ℝ) + (j : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ n ih =>
        have hn : n ≤ k := le_trans (Nat.le_succ n) hj
        have hnk : n < k := lt_of_lt_of_le (Nat.lt_succ_self n) hj
        rw [tr.h_step n (lt_of_lt_of_le hnk hk)]
        simp only [advance, Nat.cast_add, Nat.cast_one]
        rw [ih hn]
        ring
  rw [hcount k (le_refl k)] at hS
  have hSk : (k : ℝ) ≤ (tr.state 0).budget / g := by
    have h1 : ((tr.state 0).experts : ℝ) + (k : ℝ)
        ≤ ((tr.state 0).experts : ℝ) + (tr.state 0).budget / g := hS
    linarith
  -- рисковая ось
  have hR := risk_cap_bounds_horizon tr ρ Rmax hρ hrisk k hk hcap
  exact le_min hSk hR

/-- ПОЛОЖИТЕЛЬНЫЙ ЧИСТЫЙ ПРИРОСТ (зеркально
MemoryCycle.gainOk): если каждый цикл сертифицирован —
прирост покрывает взвешенную стоимость, взвешенный риск и
запас ε (gainOk-контракт), то суммарное развитие траектории
не меньше суммы оплат: capability(k) ≥ cap0 + λM·Σspend +
λR·Σrisk + k·ε — саморазвитие с сертификатом чистой пользы. -/
theorem admit_gated_net_gain (tr : Trajectory X)
    (lamM lamR ε : ℝ) (hε : 0 ≤ ε)
    (hcert : ∀ t < tr.T,
      lamM * (verify (tr.state (t+1))).budgetSpend
        + lamR * ((tr.input t).eff.growRisk
          + (tr.input t).eff.mergeRisk
          + (tr.input t).eff.jointRisk
          + (tr.input t).eff.compressRisk)
        + ε
      ≤ (tr.input t).eff.growGain)
    (k : ℕ) (hk : k ≤ tr.T) :
    (tr.state 0).capability + lamM
        * ∑ t ∈ Finset.range k, (verify (tr.state (t+1))).budgetSpend
      + lamR * ∑ t ∈ Finset.range k,
          ((tr.input t).eff.growRisk + (tr.input t).eff.mergeRisk
            + (tr.input t).eff.jointRisk
            + (tr.input t).eff.compressRisk)
      + (k : ℝ) * ε
    ≤ (tr.state k).capability := by
  obtain ⟨_, hcap⟩ := trajectory_cycle_ledgers tr k hk
  rw [hcap]
  -- Σgain ≥ Σ(λM spend + λR risk + ε) — почленно
  have h1 : ∑ t ∈ Finset.range k, (tr.input t).eff.growGain
      ≥ ∑ t ∈ Finset.range k,
          (lamM * (verify (tr.state (t+1))).budgetSpend
            + lamR * ((tr.input t).eff.growRisk
              + (tr.input t).eff.mergeRisk
              + (tr.input t).eff.jointRisk
              + (tr.input t).eff.compressRisk)
            + ε) :=
    Finset.sum_le_sum fun t ht =>
      hcert t (lt_of_lt_of_le (by simpa using ht) hk)
  -- разложение суммы на три компоненты
  have h2 : ∑ t ∈ Finset.range k,
      (lamM * (verify (tr.state (t+1))).budgetSpend
        + lamR * ((tr.input t).eff.growRisk
          + (tr.input t).eff.mergeRisk
          + (tr.input t).eff.jointRisk
          + (tr.input t).eff.compressRisk)
        + ε)
      = lamM * ∑ t ∈ Finset.range k, (verify (tr.state (t+1))).budgetSpend
        + lamR * ∑ t ∈ Finset.range k,
            ((tr.input t).eff.growRisk + (tr.input t).eff.mergeRisk
              + (tr.input t).eff.jointRisk
              + (tr.input t).eff.compressRisk)
        + (k : ℝ) * ε := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum,
      show (k : ℝ) * ε = ∑ _t ∈ Finset.range k, ε from by
        simp [Finset.card_range, nsmul_eq_mul]]
  linarith

/-- МОСТ УСКОРЕНИЕ × МОДЕЛЬ: если потенциал состояний
Φ(S_t) = energy + protectedRisk подчиняется инерционному
закону (шаг q, импульс β), то он затухает со скоростью
ρ(q,β): ускоренный алгоритм обучения напрямую управляет
потенциалом модели — сертификат роста и теория ускорения
соединены. -/
theorem trajectory_potential_momentum (tr : Trajectory X)
    (q β : ℝ) (hq : 0 < q) (hβ : 0 ≤ β) (hqb : q + β < 1)
    (hstep : ∀ k : ℕ, 1 ≤ k →
      potential (tr.state (k + 1))
        ≤ q * potential (tr.state k)
          + β * potential (tr.state (k - 1)))
    (k : ℕ) :
    potential (tr.state k)
      ≤ max (potential (tr.state 0))
          (potential (tr.state 1) / Hagi.Optimization.momentumRate q β)
        * (Hagi.Optimization.momentumRate q β) ^ k :=
  Hagi.Optimization.momentum_bound (fun t => potential (tr.state t)) q β hq hβ hqb
    hstep k

/-- УСКОРЕННЫЙ ВХОД ПОТЕНЦИАЛА В КОРИДОР: если потенциал
состояний подчиняется неточному инерционному закону
(q, β, δ), то для любого ε > 0 существует горизонт T, с
которого потенциал навсегда ≤ δ/(1−q−β) + ε: ускоренный
обучающий цикл выводит модель в коридор целевого качества
за конечное (логарифмическое по скорости ρ) время. -/
theorem trajectory_accelerated_entry (tr : Trajectory X)
    (q β δ : ℝ) (hq : 0 < q) (hβ : 0 ≤ β)
    (hqb : q + β < 1) (hδ : 0 ≤ δ)
    (hstep : ∀ k : ℕ, 1 ≤ k →
      potential (tr.state (k + 1))
        ≤ q * potential (tr.state k)
          + β * potential (tr.state (k - 1)) + δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ s : ℕ, T ≤ s →
      potential (tr.state s)
        ≤ δ / (1 - q - β) + ε :=
  Hagi.Optimization.momentum_achievability
    (fun t => potential (tr.state t)) q β δ hq hβ hqb hδ
    hstep ε hε

/-- МОСТ НЕСТЕРОВ × МОДЕЛЬ: если потенциал состояний
Φ(S_t) = energy + protectedRisk подчиняется СКОРРЕКТИРОВАННОМУ
инерционному закону (look-ahead с поправкой β), то он
затухает с эффективным фактором (q+β)/(1+β): ускорение с
коррекцией напрямую управляет потенциалом модели. -/
theorem trajectory_potential_nesterov (tr : Trajectory X)
    (q β : ℝ) (hq : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (hstep : ∀ k : ℕ,
      potential (tr.state (k + 1))
        + β * (potential (tr.state (k + 1))
          - potential (tr.state k))
        ≤ q * potential (tr.state k))
    (k : ℕ) :
    potential (tr.state k)
      ≤ ((q + β) / (1 + β)) ^ k * potential (tr.state 0) :=
  Hagi.Optimization.nesterov_corrected
    (fun t => potential (tr.state t)) q β hq hq1 hβ hstep k

/-- МНОГОШАГОВЫЙ ПРОДУКТИВНЫЙ WITNESS: на
канонической семантике Trajectory существует траектория
длины 3, каждый шаг которой строго продуктивен:
growGain > 0, энергия падает не менее чем на 3,
способность строго растёт. Состояния получены только
последовательными advance; эффекты — входы шагов. -/
theorem wTraj_productive :
    ∃ tr : Hagi.Model.Trajectory ℝ,
      tr.T = 3
        ∧ ∀ t < 3,
            0 < (tr.input t).eff.growGain
              ∧ (tr.state (t + 1)).energy + 3 ≤ (tr.state t).energy
              ∧ (tr.state t).capability < (tr.state (t + 1)).capability := by
  refine ⟨wTraj, rfl, ?_⟩
  intro t ht
  interval_cases t
  · norm_num [wTraj, wS0, wU0, wU1, wU2, advance]
  · norm_num [wTraj, wS0, wU0, wU1, wU2, advance]
  · norm_num [wTraj, wS0, wU0, wU1, wU2, advance]

/-- ИНВАРИАНТЫ ПРОДУКТИВНОЙ ТРАЕКТОРИИ: та же
wTraj-траектория удовлетворяет сертификатам бюджета и риска
на всём горизонте: бюджет неотрицателен (100 − 2t), риск
неотрицателен и не убывает (все риски шагов нулевые —
тождественный ноль), бюджет тратится ровно на 2 за шаг. -/
theorem wTraj_budget_risk_invariants :
    (∀ t ≤ 3, (wTraj.state t).budget = 100 - 2 * t ∧ 0 ≤ (wTraj.state t).budget)
      ∧ ∀ t ≤ 3, (wTraj.state t).protectedRisk = 0 := by
  constructor
  · intro t ht
    interval_cases t
    all_goals norm_num [wTraj, wS0, wU0, wU1, wU2, advance]
  · intro t ht
    interval_cases t
    all_goals norm_num [wTraj, wS0, wU0, wU1, wU2, advance]

/-- ВЗЛЁТ СВИДЕТЕЛЯ: продуктивная траектория wTraj реализует
экспоненциальный рост способности с темпом (1+α), α=1:
каждый шаг удовлетворяет гейту alpha·C_t ≤ growGain (gain
равен текущей capability: 1,2,4), поэтому
C_0·(1+1)^t ≤ C_t на всём горизонте — связка канонической
семантики с cone/takeoff-механикой. -/
theorem wTraj_geometric_growth :
    ∀ t ≤ 3, (1:ℝ) * (wTraj.state t).capability
      ≤ (wTraj.state (t + 1)).capability
        ∧ (wTraj.state 0).capability * 2 ^ t
          ≤ (wTraj.state t).capability := by
  intro t ht
  interval_cases t
  · norm_num [wTraj, wS0, wU0, wU1, wU2, advance]
  · norm_num [wTraj, wS0, wU0, wU1, wU2, advance]
  · norm_num [wTraj, wS0, wU0, wU1, wU2, advance]
  · norm_num [wTraj, wS0, wU0, wU1, wU2, advance]

/-- МОСТ (advance → verify-сертификат): decrease шага
advance (в терминах свежего StageInput u) СТРОГО ПОЛОЖИТЕЛЕН
при операционных условиях: gap ≥ 0, η ≥ 0 и компрессия
оплачена (κ·s < 2·growGain, что влечёт growGain > 0). Связывает
каноническую advance-семантику с certify-слоем verify. -/
theorem advance_verify_decrease_pos {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : Hagi.System.GrowthState X) (u : Hagi.Model.StageInput X)
    (hgap : 0 ≤ u.gap)
    (heta : 0 ≤ u.sp.eta)
    (hks : u.sp.kappa * u.sp.s < 2 * u.eff.growGain) :
    0 < (Hagi.System.verify (Hagi.Model.advance S u)).decrease := by
  rw [Hagi.System.verify_decrease]
  have hnn : (0:ℝ) ≤ u.sp.eta * ‖u.stepDir‖ ^ 2 / 2 := by
    have : (0:ℝ) ≤ u.sp.eta * ‖u.stepDir‖ ^ 2 :=
      mul_nonneg heta (sq_nonneg _)
    positivity
  unfold Hagi.Model.advance
  nlinarith [hgap, hnn, hks]

/-- МОСТ (закон роста advance-семантики): для траектории
настоящих advance-циклов с измеряемым потенциалом D
(k·capability ≤ D на каждом шаге) и конусной отдачей
(γ·D t ≤ измеренный growGain шага t) capability растёт
ЭКСПОНЕНЦИАЛЬНО: C T ≥ (1+γk)^T·C 0 — пересчитываемый из
состояния gain согласован с конусным законом роста;
фиксированный (независимый от состояния) gain дал бы лишь
линейный рост — конфликт семантик разрешён в пользу
пересчёта. -/
theorem advance_trajectory_geometric_growth {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (tr : Trajectory X) (D : ℕ → ℝ) (γ k : ℝ)
    (hγ : 0 ≤ γ) (hγk : 0 ≤ 1 + γ * k)
    (hcone : ∀ t < tr.T, k * (tr.state t).capability ≤ D t)
    (hgain : ∀ t < tr.T, γ * D t ≤ (tr.input t).eff.growGain) :
    (1 + γ * k) ^ tr.T * (tr.state 0).capability
      ≤ (tr.state tr.T).capability := by
  have hmain : ∀ n : ℕ, n ≤ tr.T →
      (1 + γ * k) ^ n * (tr.state 0).capability
        ≤ (tr.state n).capability := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : (1 + γ * k) ^ 0 = 1 := pow_zero _
      rw [h0, one_mul]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hstep := tr.h_step n (by omega)
      have hg := hgain n (by omega)
      have hc := hcone n (by omega)
      have hγkC : γ * k * (tr.state n).capability
          ≤ (tr.input n).eff.growGain :=
        calc γ * k * (tr.state n).capability
            = γ * (k * (tr.state n).capability) := by ring
        _ ≤ γ * D n := mul_le_mul_of_nonneg_left hc hγ
        _ ≤ (tr.input n).eff.growGain := hg
      have hkey : (1 + γ * k) * ((tr.state n).capability)
          ≤ (tr.state n).capability + (tr.input n).eff.growGain := by
        nlinarith [hγkC]
      have heq : (tr.state (n + 1)).capability
          = (tr.state n).capability + (tr.input n).eff.growGain := by
        rw [hstep]; simp [advance]
      rw [pow_succ, heq]
      nlinarith [ih', hkey]
  exact hmain tr.T (le_refl _)

/-- БЮДЖЕТНЫЙ ПОТОЛОК РОСТА —
честный бюджет (каждый шаг тратит ≥ c, бюджет неотрицателен)
ограничивает горизонт T·c ≤ B; с C-cap (C(t+1) ≤ (1+α)C t)
потолок capability: C T ≤ (1+α)^{B/c}·C 0 — рост нельзя
«купить» больше, чем позволяет бюджет (термодинамический/
ресурсный предел экспоненты). -/
theorem budget_capability_ceiling {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (tr : Trajectory X) (α c : ℝ)
    (hα : 1 ≤ 1 + α) (hc : 0 < c)
    (hcost : ∀ t < tr.T, c ≤ (tr.input t).eff.growCost
      + (tr.input t).eff.mergeCost
      + (tr.input t).eff.jointCost
      + (tr.input t).eff.compressCost)
    (hbudget : ∀ t ≤ tr.T, 0 ≤ (tr.state t).budget)
    (hC0 : 0 ≤ (tr.state 0).capability)
    (hcap : ∀ t < tr.T, (tr.state (t + 1)).capability
      ≤ (1 + α) * (tr.state t).capability) :
    (tr.state tr.T).capability
      ≤ (1 + α) ^ ((tr.state 0).budget / c) * (tr.state 0).capability := by
  have hB : (tr.T : ℝ) * c ≤ (tr.state 0).budget := by
    have htele : ∀ n : ℕ, n ≤ tr.T →
        (tr.state n).budget
          ≤ (tr.state 0).budget - (n : ℝ) * c := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hstep := tr.h_step n (by omega)
        have hc' := hcost n (by omega)
        have ih' := ih (by omega)
        have hbud : (tr.state (n + 1)).budget
            ≤ (tr.state n).budget - c := by
          rw [hstep]
          simp only [advance]
          linarith
        have hcast : (((n : ℝ) + 1)) * c = (n : ℝ) * c + c := by ring
        have hcast2 : ((n + 1 : ℕ) : ℝ) * c = (n : ℝ) * c + c := by
          push_cast
          ring
        nlinarith [hbud, ih']
    have h0 := htele tr.T (le_refl _)
    have hnn := hbudget tr.T (le_refl _)
    linarith
  have hcapT : (tr.state tr.T).capability
      ≤ (1 + α) ^ tr.T * (tr.state 0).capability := by
    have hmain : ∀ n : ℕ, n ≤ tr.T →
        (tr.state n).capability
          ≤ (1 + α) ^ n * (tr.state 0).capability := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hcap' := hcap n (by omega)
        have ih' := ih (by omega)
        calc (tr.state (n + 1)).capability
            ≤ (1 + α) * (tr.state n).capability := hcap'
        _ ≤ (1 + α) * ((1 + α) ^ n * (tr.state 0).capability) :=
              mul_le_mul_of_nonneg_left ih' (by linarith)
        _ = (1 + α) ^ (n + 1) * (tr.state 0).capability := by
              rw [pow_succ]; ring
    exact hmain tr.T (le_refl _)
  have hTle : (tr.T : ℝ) ≤ (tr.state 0).budget / c :=
    (le_div_iff₀ hc).mpr hB
  have hpow : (1 + α) ^ (tr.T : ℕ)
      ≤ (1 + α) ^ ((tr.state 0).budget / c) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hα hTle
  calc (tr.state tr.T).capability
      ≤ (1 + α) ^ tr.T * (tr.state 0).capability := hcapT
  _ ≤ (1 + α) ^ ((tr.state 0).budget / c) * (tr.state 0).capability :=
        mul_le_mul_of_nonneg_right hpow hC0

/-- КОРИДОР РОСТА (композиция): конусная отдача даёт нижнюю
границу C T ≥ (1+γk)^T·C 0, бюджет + cap — верхнюю
C T ≤ (1+α)^{B/c}·C 0; вместе — согласованность горизонта:
экспоненциальный взлёт не может превысить ресурсный потолок,
(1+γk)^T ≤ (1+α)^{B/c} (при C 0 > 0). -/
theorem growth_corridor {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (tr : Trajectory X) (D : ℕ → ℝ) (γ k α c : ℝ)
    (hγ : 0 ≤ γ) (hγk : 0 ≤ 1 + γ * k) (hα : 1 ≤ 1 + α)
    (hc : 0 < c) (hC0 : 0 < (tr.state 0).capability)
    (hcone : ∀ t < tr.T, k * (tr.state t).capability ≤ D t)
    (hgain : ∀ t < tr.T, γ * D t ≤ (tr.input t).eff.growGain)
    (hcost : ∀ t < tr.T, c ≤ (tr.input t).eff.growCost
      + (tr.input t).eff.mergeCost
      + (tr.input t).eff.jointCost
      + (tr.input t).eff.compressCost)
    (hbudget : ∀ t ≤ tr.T, 0 ≤ (tr.state t).budget)
    (hcap : ∀ t < tr.T, (tr.state (t + 1)).capability
      ≤ (1 + α) * (tr.state t).capability) :
    (1 + γ * k) ^ (tr.T : ℝ) ≤ (1 + α) ^ ((tr.state 0).budget / c) := by
  have hlow := advance_trajectory_geometric_growth tr D γ k hγ hγk hcone hgain
  have hhigh := budget_capability_ceiling tr α c hα hc hcost
    hbudget (le_of_lt hC0) hcap
  have hlow' : (1 + γ * k) ^ (tr.T : ℝ)
      * (tr.state 0).capability
      ≤ (tr.state tr.T).capability := by
    rw [Real.rpow_natCast]
    exact hlow
  have hchain : (1 + γ * k) ^ (tr.T : ℝ)
      * (tr.state 0).capability
      ≤ (1 + α) ^ ((tr.state 0).budget / c)
        * (tr.state 0).capability := by
    exact le_trans hlow' hhigh
  exact le_of_mul_le_mul_right hchain hC0

/-- ЦЕЛЬ ТРЕБУЕТ БЮДЖЕТА (количественный коридор): чтобы
достичь capability C* на горизонте T (C* ≤ C T), бюджет
обязан удовлетворять C* ≤ (1+α)^{B/c}·C 0 —
минимальный бюджет B ≥ c·log(C*/C 0)/log(1+α) в лог-форме;
рост нельзя достичь дешевле ресурсного потолка. -/
theorem target_needs_budget {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (tr : Trajectory X) (α c Cstar : ℝ)
    (hα : 1 ≤ 1 + α) (hc : 0 < c)
    (hcost : ∀ t < tr.T, c ≤ (tr.input t).eff.growCost
      + (tr.input t).eff.mergeCost
      + (tr.input t).eff.jointCost
      + (tr.input t).eff.compressCost)
    (hbudget : ∀ t ≤ tr.T, 0 ≤ (tr.state t).budget)
    (hC0 : 0 ≤ (tr.state 0).capability)
    (hcap : ∀ t < tr.T, (tr.state (t + 1)).capability
      ≤ (1 + α) * (tr.state t).capability)
    (htarget : Cstar ≤ (tr.state tr.T).capability) :
    Cstar ≤ (1 + α) ^ ((tr.state 0).budget / c)
      * (tr.state 0).capability :=
  htarget.trans (budget_capability_ceiling tr α c hα hc hcost
    hbudget hC0 hcap)

/-- ЛОГ-ФОРМА МИНИМАЛЬНОГО БЮДЖЕТА: достичь C* > C 0 > 0
на горизонте с cap α > 0 можно лишь при
B ≥ c · log(C*/C 0) / log(1+α) — явная формула минимального
бюджета цели (экспоненциальная цена роста). -/
theorem minimal_budget_log {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (tr : Trajectory X) (α c Cstar : ℝ)
    (hα : 0 < α) (hc : 0 < c)
    (hC0 : 0 < (tr.state 0).capability)
    (hCstar : (tr.state 0).capability < Cstar)
    (hcost : ∀ t < tr.T, c ≤ (tr.input t).eff.growCost
      + (tr.input t).eff.mergeCost
      + (tr.input t).eff.jointCost
      + (tr.input t).eff.compressCost)
    (hbudget : ∀ t ≤ tr.T, 0 ≤ (tr.state t).budget)
    (hcap : ∀ t < tr.T, (tr.state (t + 1)).capability
      ≤ (1 + α) * (tr.state t).capability)
    (htarget : Cstar ≤ (tr.state tr.T).capability) :
    c * (Real.log (Cstar / (tr.state 0).capability)
      / Real.log (1 + α))
      ≤ (tr.state 0).budget := by
  have hbnd := target_needs_budget tr α c Cstar
    (by linarith) hc hcost hbudget (le_of_lt hC0) hcap htarget
  have h1lt : (1:ℝ) < 1 + α := by linarith
  have hlog1pos : 0 < Real.log (1 + α) := Real.log_pos h1lt
  have hrpowpos : (0:ℝ) < 1 + α := by linarith
  have hdivpos : 0 < Cstar / (tr.state 0).capability :=
    div_pos (lt_of_le_of_lt (le_of_lt hC0) hCstar) hC0
  have hdivle : Cstar / (tr.state 0).capability
      ≤ (1 + α) ^ ((tr.state 0).budget / c) := by
    rw [div_le_iff₀ hC0]
    nlinarith [hbnd]
  have hlogle : Real.log (Cstar / (tr.state 0).capability)
      ≤ ((tr.state 0).budget / c) * Real.log (1 + α) := by
    have hstep := Real.log_le_log hdivpos hdivle
    rwa [Real.log_rpow hrpowpos] at hstep
  have hmul : Real.log (Cstar / (tr.state 0).capability) * c
      ≤ (tr.state 0).budget * Real.log (1 + α) := by
    have hEq : c * (((tr.state 0).budget / c) * Real.log (1 + α))
        = (tr.state 0).budget * Real.log (1 + α) := by
      field_simp
    nlinarith [hlogle, hEq]
  rw [mul_comm c _, div_mul_eq_mul_div, div_le_iff₀ hlog1pos]
  exact hmul

/-- ДОСТАТОЧНЫЙ ГОРИЗОНТ (симметрия минимальному бюджету):
при гарантированной конусной отдаче γk горизонт T с
(C*/C 0) ≤ (1+γk)^T ДОСТАТОЧЕН для достижения цели:
C* ≤ C T — достаточное время экспоненциального взлёта
(в лог-форме T ≥ log(C*/C 0)/log(1+γk)). -/
theorem sufficient_horizon {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (tr : Trajectory X) (D : ℕ → ℝ) (γ k Cstar : ℝ)
    (hγ : 0 ≤ γ) (hγk : 0 ≤ 1 + γ * k)
    (hcone : ∀ t < tr.T, k * (tr.state t).capability ≤ D t)
    (hgain : ∀ t < tr.T, γ * D t ≤ (tr.input t).eff.growGain)
    (hT : Cstar ≤ (1 + γ * k) ^ (tr.T : ℝ)
      * (tr.state 0).capability) :
    Cstar ≤ (tr.state tr.T).capability := by
  have hlow := advance_trajectory_geometric_growth tr D γ k hγ hγk
    hcone hgain
  have hT' : Cstar ≤ (1 + γ * k) ^ (tr.T : ℕ)
      * (tr.state 0).capability := by
    rw [Real.rpow_natCast] at hT
    exact hT
  exact le_trans hT' hlow

/-- ПЛАН ДОСТИЖИМОСТИ ЦЕЛИ (итоговый алгоритм, планирование):
при конусной отдаче γk, честном бюджете (≥ c за шаг) и
достаточном горизонте ((C*/C 0) ≤ (1+γk)^T) цель C*
ДОСТИГАЕТСЯ в рамках бюджета: C* ≤ C T ∧ T·c ≤ B —
интегральная композиция всех законов (takeoff × horizon ×
budget), инженерный критерий осуществимости плана. -/
theorem plan_reachability {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (tr : Trajectory X) (D : ℕ → ℝ) (γ k c Cstar : ℝ)
    (hγ : 0 ≤ γ) (hγk : 0 ≤ 1 + γ * k)
    (hcone : ∀ t < tr.T, k * (tr.state t).capability ≤ D t)
    (hgain : ∀ t < tr.T, γ * D t ≤ (tr.input t).eff.growGain)
    (hcost : ∀ t < tr.T, c ≤ (tr.input t).eff.growCost
      + (tr.input t).eff.mergeCost
      + (tr.input t).eff.jointCost
      + (tr.input t).eff.compressCost)
    (hbudget : ∀ t ≤ tr.T, 0 ≤ (tr.state t).budget)
    (hT : Cstar ≤ (1 + γ * k) ^ (tr.T : ℝ)
      * (tr.state 0).capability) :
    Cstar ≤ (tr.state tr.T).capability
      ∧ (tr.T : ℝ) * c ≤ (tr.state 0).budget := by
  refine ⟨sufficient_horizon tr D γ k Cstar hγ hγk hcone
    hgain hT, ?_⟩
  -- бюджетный телескоп (как в budget_capability_ceiling)
  have htele : ∀ n : ℕ, n ≤ tr.T →
      (tr.state n).budget
        ≤ (tr.state 0).budget - (n : ℝ) * c := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hstep := tr.h_step n (by omega)
      have hc' := hcost n (by omega)
      have ih' := ih (by omega)
      have hbud : (tr.state (n + 1)).budget
          ≤ (tr.state n).budget - c := by
        rw [hstep]
        simp only [advance]
        linarith
      have hcast : (((n : ℝ) + 1)) * c = (n : ℝ) * c + c := by ring
      have hcast2 : ((n + 1 : ℕ) : ℝ) * c = (n : ℝ) * c + c := by
        push_cast
        ring
      nlinarith [hbud, ih']
  have h0 := htele tr.T (le_refl _)
  have hnn := hbudget tr.T (le_refl _)
  linarith


/-- ЗНАКОВЫЙ МОСТ PolyStep → HAGI: конвенция HAGI — спуск θ⁺ = θ − η•stepDir;
конвенция PolyStep — приближение θ⁺ = θ + ℓ•D. При
stepDir := −(ℓ/η)•D (η > 0) обновление advance В ТОЧНОСТИ
реализует PolyStep-шаг — знаки и теоремы о спуске
согласованы без переопределения стадий. -/
theorem sign_bridge_polyStep {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : Hagi.System.GrowthState X)
    (u : Hagi.Model.StageInput X)
    (D : X) (ell : ℝ) (heta : 0 < u.sp.eta)
    (hdir : u.stepDir = -((ell / u.sp.eta) • D)) :
    (Hagi.Model.advance S u).params
      = S.params + ell • D := by
  have hcancel : u.sp.eta * (ell / u.sp.eta) = ell := by
    rw [mul_comm, div_mul_cancel₀ ell (ne_of_gt heta)]
  show (Hagi.Model.advance S u).params = S.params + ell • D
  simp only [Hagi.Model.advance]
  rw [hdir, smul_neg, smul_smul, hcancel, sub_neg_eq_add]

/-- ЗНАКОВЫЙ МОСТ DREAM → advance (источник №15, уровень 1):
при stepDir := (α/η)·g_{k−τ} − (β/η)·(x_k − x_{k−1}) (η > 0)
обновление advance params⁺ = params − η·stepDir В ТОЧНОСТИ
реализует DREAM-шаг x⁺ = x − α·g_{k−τ} + β·(x − x⁻):
задержанный градиент и независимая инерция согласованы с
конвенцией спуска HAGI. -/
theorem dream_bridge {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : GrowthState X) (u : StageInput X)
    (ds : Hagi.Optimization.DREAM.DREAMState X) (k : ℕ)
    (hx : S.params = ds.x) (heta : 0 < u.sp.eta)
    (hdir : u.stepDir = (1 / u.sp.eta) •
        (ds.alpha • (Hagi.Optimization.DREAM.delayedGrad ds k)
          - ds.beta • (ds.x - ds.xPrev))) :
    (advance S u).params = Hagi.Optimization.DREAM.dreamStep ds k := by
  have hone : u.sp.eta * (1 / u.sp.eta) = 1 := by
    field_simp
  show (advance S u).params = Hagi.Optimization.DREAM.dreamStep ds k
  simp only [advance, Hagi.Optimization.DREAM.dreamStep]
  rw [hdir, hx, smul_smul, hone, one_smul]
  abel

end Hagi.Model
