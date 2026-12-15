/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: HAGI_v2 formalization team
-/
import Hagi.Contracts.AuditLedger
import Hagi.Cert.StepGen

/-!
# Оценка контроля забывания в непрерывном обучении

Что ограничивает вред СТАРЫМ задачам при приходе новых задач и
приспособлении системы (сторона ВЫИГРЫША здесь не утверждается). Два
независимых канала:

* **Канал построения (детерминированный, бесплатный)**: траектория
  сертифицированных приспособлений — это последовательность `Hagi.Cert.CertStepGen`, а
  ЗАКОН ПОЛЯ НИЖНИХ ГРАНИЦ ядра (поле `floorsKept`) хранит каждую
  нижнюю границу обязательства в каждом пост-состоянии — по построению, БЕЗ
  вероятностного бюджета. `floorsKept_trajectory` переносит этот закон
  поля на целые траектории: границы переносятся, а не телескопируются
  (закон ядра — пошаговое поле, поэтому этот канал ничего не
  стоит).
* **Канал аудита (статистический, бюджетированный)**: события вреда `Bad t`
  (ложно сообщающее о вреде ИЗМЕРЕНИЕ нижней границы на повторной задаче)
  покрываются потраченным α задачи t в реестре. По последовательности
  из m принятых приспособлений, каждое из которых тратит свой кусок δₖ,
  цепочечный реестр `auditSpendChain` имеет суммарный расход
  ∑ spent₀ + ∑ₖ δₖ (арифметика δ-РАЗБИЕНИЯ), поэтому
  `continual_forgetting_bound` gives
  P(∃ t, Bad t) ≤ ∑ spent₀ + ∑ₖ δₖ ≤ δtotal
  (`gate_pipeline_false_commit`, применённая при δ := суммарном
  потраченном). Приспособление к новой задаче — такое же аудируемое
  предложение, как и любое другое.

Не доказано: любая оценка стороны ВЫИГРЫША; утверждение об адаптивном
противнике (события `Bad` фиксированы); как измеряется нижняя граница
(нижние границы — метрики, значения которых суть посылки; `audit_alpha_spends_radius` —
  это мост радиуса, цитируется, а не доказывается заново).
-/

set_option relaxedAutoImplicit false

namespace Hagi.Learning.ContinualForgetting

open Finset Hagi.Probability

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-! ## Цепочечная трата α по последовательности приспособлений -/

/-- Реестр после m принятых приспособлений: приспособление k тратит свой
кусок α k на задаче `tsk k`. Spent — поточечная сумма
кусков; гипотезы корректности говорят, что куски неотрицательны и
их сумма лежит внутри оставшегося бюджета. Потоки, нижние границы и
число отклонённых не тронуты. -/
def auditSpendChain (L : Hagi.Contracts.AuditLedger.AuditLedger σ ι)
    (tsk : ℕ → ι) (α : ℕ → ℝ) (m : ℕ)
    (hα : ∀ k ∈ Finset.range m, 0 ≤ α k)
    (hle : ∑ k ∈ Finset.range m, α k ≤ L.δtotal - ∑ u, L.spent u) :
    Hagi.Contracts.AuditLedger.AuditLedger σ ι where
  δtotal := L.δtotal
  streams := L.streams
  floors := L.floors
  spent := fun u => L.spent u + ∑ k ∈ Finset.range m,
    (if u = tsk k then α k else 0)
  rejected := L.rejected
  finalTest := L.finalTest
  finalLo := L.finalLo
  finalHi := L.finalHi
  streamsDisjoint := L.streamsDisjoint
  spentNonneg := by
    intro u
    have h1 : 0 ≤ ∑ k ∈ Finset.range m, (if u = tsk k then α k else 0) := by
      apply Finset.sum_nonneg
      intro k hk'
      by_cases h : u = tsk k <;> simp [h]
      · exact hα k hk'
    linarith [L.spentNonneg u]
  spentTotal := by
    have hswap : ∑ u ∈ Finset.univ, ∑ k ∈ Finset.range m,
        (if u = tsk k then α k else 0) = ∑ k ∈ Finset.range m, α k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Finset.sum_ite_eq' Finset.univ (tsk k) (fun _ => α k)]
    rw [Finset.sum_add_distrib, hswap]
    linarith [L.spentTotal]
  finalIsolated := L.finalIsolated

/-- Арифметика δ-разбиения (телескоп бюджета забывания): суммарный расход
цепочечного реестра равен начальному расходу плюс куски —
∑_u ∑_k [u = tsk k]·α k = ∑_k α k, потому что каждый индекс задачи
последовательности есть задача реестра. -/
theorem auditSpendChain_delta_split
    (L : Hagi.Contracts.AuditLedger.AuditLedger σ ι) (tsk : ℕ → ι)
    (α : ℕ → ℝ) (m : ℕ)
    (hα : ∀ k ∈ Finset.range m, 0 ≤ α k)
    (hle : ∑ k ∈ Finset.range m, α k ≤ L.δtotal - ∑ u, L.spent u) :
    ∑ u, (auditSpendChain L tsk α m hα hle).spent u
      = (∑ u, L.spent u) + ∑ k ∈ Finset.range m, α k := by
  have hswap : ∑ u ∈ Finset.univ, ∑ k ∈ Finset.range m,
      (if u = tsk k then α k else 0) = ∑ k ∈ Finset.range m, α k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_ite_eq' Finset.univ (tsk k) (fun _ => α k)]
  change ∑ u ∈ Finset.univ, (L.spent u + ∑ k ∈ Finset.range m,
      (if u = tsk k then α k else 0))
    = (∑ u, L.spent u) + ∑ k ∈ Finset.range m, α k
  rw [Finset.sum_add_distrib, hswap]

/-! ## Канал 2: оценка аудита (контроль забывания) -/

/-- Контроль непрерывного забывания: по m принятым приспособлениям
вероятность того, что нижняя граница КАКОЙ-ТО старой задачи ложно ущемлена,
не превосходит потраченный бюджет ∑ spent₀ + ∑ₖ δₖ ≤ δtotal
(`gate_pipeline_false_commit` при δ := потраченный итог, плюс
алгебра дополнения). Посылка `htail` (P(Bad t) ≤ spent t) —
посылка хвоста e-процесса; радиус, обосновывающий трату, —
`audit_alpha_spends_radius`, здесь заново не доказывается. -/
theorem continual_forgetting_bound {V : Type} [Fintype V] [Nonempty V]
    {n : ℕ} (L : Hagi.Contracts.AuditLedger.AuditLedger σ ι)
    (tsk : ℕ → ι) (δ : ℕ → ℝ) (m : ℕ)
    (hδ : ∀ k ∈ Finset.range m, 0 ≤ δ k)
    (hle : ∑ k ∈ Finset.range m, δ k ≤ L.δtotal - ∑ u, L.spent u)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (Bad : ι → (Fin n → V) → Prop) [∀ t, DecidablePred (Bad t)]
    [DecidablePred (fun ω => ∃ t ∈ (Finset.univ : Finset ι), Bad t ω)]
    (htail : ∀ t, prodPq p (Bad t)
      ≤ (auditSpendChain L tsk δ m hδ hle).spent t) :
    prodPq p (fun ω => ∃ t ∈ (Finset.univ : Finset ι), Bad t ω)
      ≤ (∑ u, L.spent u) + ∑ k ∈ Finset.range m, δ k
      ∧ (∑ u, L.spent u) + ∑ k ∈ Finset.range m, δ k ≤ L.δtotal := by
  classical
  set Lc := auditSpendChain L tsk δ m hδ hle with hLc
  have hsplit := auditSpendChain_delta_split L tsk δ m hδ hle
  have hmaster := Hagi.Contracts.GatePipeline.gate_pipeline_false_commit
    p hp Bad Lc.spent htail (le_refl _)
  have hcompl := prodPq_compl p hp
    (fun ω => ∀ t ∈ (Finset.univ : Finset ι), ¬ Bad t ω)
  have heq : prodPq p (fun ω => ∃ t ∈ (Finset.univ : Finset ι), Bad t ω)
      = 1 - prodPq p (fun ω => ∀ t ∈ (Finset.univ : Finset ι), ¬ Bad t ω) := by
    rw [prodPq_iff p (fun ω => ∃ t ∈ (Finset.univ : Finset ι), Bad t ω)
      (fun ω => ¬ ∀ t ∈ (Finset.univ : Finset ι), ¬ Bad t ω)
      (fun ω => by
        constructor
        · rintro ⟨t, hm, hb⟩ hcall
          exact hcall t hm hb
        · intro h
          exact Classical.byContradiction
            (fun hcall => h (fun t hm hb => hcall ⟨t, hm, hb⟩)))]
    rw [hcompl]
  rw [heq]
  constructor
  · linarith [hsplit]
  · linarith [L.spentTotal, hsplit]

/-! ## Канал 1: канал построения (закон поля нижних границ ядра) -/

/-- Закон поля нижних границ CertStepGen переносит все нижние границы
обязательств вдоль траектории сертифицированных приспособлений: поле
`floorsKept` последнего сертификата — это гарантия в конечном
состоянии (закон ядра — пошаговое поле, поэтому бюджет не
тратится). -/
theorem floorsKept_trajectory {S TaskId : Type}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId) (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S) (h₀ : Hagi.Cert.FloorsKept M obl (t 0))
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1))) :
    Hagi.Cert.FloorsKept M obl (t n) := by
  match n with
  | 0 => exact h₀
  | m + 1 => exact (steps m).floorsKept

/-! ## Контракт: гарантия по двум каналам -/

/-- Контракт непрерывного обучения: после n сертифицированных переходов
состояния (канал 1) и m аудируемых приспособлений к задачам, каждое
из которых тратит δₖ (канал 2), конечное состояние хранит каждую нижнюю
границу обязательства по построению (бюджет не потрачен), а вероятность
ложно ущемлённого измерения нижней границы старой задачи ограничена
потраченным бюджетом ∑ spent₀ + ∑ₖ δₖ ≤ δtotal. Построение хранит
нижние границы-посылки; аудит платит за шум измерения.
-/
theorem floor_floor_telescope {S TaskId : Type}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId) (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S) (h₀ : Hagi.Cert.FloorsKept M obl (t 0))
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    {V : Type} [Fintype V] [Nonempty V] {n' : ℕ}
    (L : Hagi.Contracts.AuditLedger.AuditLedger σ ι)
    (tsk : ℕ → ι) (δ : ℕ → ℝ) (m : ℕ)
    (hδ : ∀ k ∈ Finset.range m, 0 ≤ δ k)
    (hle : ∑ k ∈ Finset.range m, δ k ≤ L.δtotal - ∑ u, L.spent u)
    (p : Fin n' → V → ℝ) (hp : IsProbSys p)
    (Bad : ι → (Fin n' → V) → Prop) [∀ t', DecidablePred (Bad t')]
    [DecidablePred (fun ω => ∃ t' ∈ (Finset.univ : Finset ι), Bad t' ω)]
    (htail : ∀ t', prodPq p (Bad t')
      ≤ (auditSpendChain L tsk δ m hδ hle).spent t') :
    Hagi.Cert.FloorsKept M obl (t n)
      ∧ prodPq p (fun ω => ∃ t' ∈ (Finset.univ : Finset ι), Bad t' ω)
        ≤ (∑ u, L.spent u) + ∑ k ∈ Finset.range m, δ k
      ∧ (∑ u, L.spent u) + ∑ k ∈ Finset.range m, δ k ≤ L.δtotal := by
  obtain ⟨hb1, hb2⟩ :=
    continual_forgetting_bound L tsk δ m hδ hle p hp Bad htail
  exact ⟨floorsKept_trajectory M obl deltaLevel n t h₀ steps, hb1, hb2⟩

/-! ## Якоря: 2 задачи, 2 приспособления, арифметика δ-разбиения -/

namespace Anchor

open Hagi.Contracts.AuditLedger

/-- Якорный реестр: один пустой поток, две задачи, δtotal = 1/2, без
начального расхода (интервал финального теста [1, 2) не пересекается с
пустым потоком [0, 0)). -/
noncomputable def anchorLedger : AuditLedger (Fin 1) (Fin 2) where
  δtotal := 1 / 2
  streams := fun _ => ⟨0, 0, 0, by norm_num, by norm_num⟩
  floors := fun _ => 0
  spent := fun _ => 0
  rejected := 0
  finalTest := false
  finalLo := 1
  finalHi := 2
  streamsDisjoint := by
    intro u v huv
    exact absurd (Subsingleton.elim u v) huv
  spentNonneg := by intro _; norm_num
  spentTotal := by norm_num
  finalIsolated := by
    intro _ _
    left
    norm_num

/-- Якорная последовательность задач: приспособление 0 аудирует задачу 0,
приспособление 1 аудирует задачу 1. -/
noncomputable def atask : ℕ → Fin 2 := fun k => if k = 0 then 0 else 1

/-- Якорные δ-куски: 1/8 для приспособления 0, 1/16 для приспособления 1. -/
noncomputable def adelta : ℕ → ℝ := fun k => if k = 0 then 1 / 8 else 1 / 16

/-- Цепочечный якорный реестр (оба приспособления приняты). -/
noncomputable def achain : AuditLedger (Fin 1) (Fin 2) :=
  auditSpendChain anchorLedger atask adelta 2
    (by intro k _; by_cases h : k = 0 <;> simp [adelta, h])
    (by simp [adelta, anchorLedger, Finset.sum_range_succ]; norm_num)

/-- Якорное δ-разбиение: расход задачи 0 равен в точности её куску 1/8,
задачи 1 — в точности 1/16 — суммы с индикаторами по задачам раздельны. -/
theorem forgetting_anchor_split :
    achain.spent 0 = 1 / 8 ∧ achain.spent 1 = 1 / 16 := by
  constructor
  · simp only [achain, auditSpendChain, anchorLedger, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, atask, adelta]
    norm_num
  · simp only [achain, auditSpendChain, anchorLedger, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, atask, adelta]
    norm_num

/-- Якорный итог: цепочечный бюджет телескопируется до 1/8 + 1/16 =
3/16 ≤ δtotal = 1/2, а остаток задачи 0 остаётся
неотрицательным, через `auditSpendChain_delta_split`. -/
theorem forgetting_anchor_total :
    ∑ u, achain.spent u = 3 / 16
      ∧ 3 / 16 ≤ anchorLedger.δtotal
      ∧ 0 ≤ remainingOf achain 0 := by
  have h := auditSpendChain_delta_split anchorLedger atask adelta 2
    (by intro k _; by_cases h' : k = 0 <;> simp [h', adelta])
    (by simp [adelta, anchorLedger, Finset.sum_range_succ]; norm_num)
  have hs := forgetting_anchor_split
  constructor
  · simp only [achain, auditSpendChain, anchorLedger, adelta,
      Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_zero,
      atask, zero_add, add_zero] at h ⊢
    norm_num at h ⊢
  · constructor
    · simp only [anchorLedger]
      norm_num
    · unfold remainingOf
      rw [hs.1]
      simp only [achain, auditSpendChain, anchorLedger]
      norm_num

end Anchor

-- Гейты забывания unified.py: FORGET_TOL = 0 (любой прирост CE старого домена
-- блокирует приём) и WORST_TOL = 0.25 (ремонт до наихудшего).
/-- Забывание домена `i`: прирост CE старого домена после приёма (пост − пре). -/
def forget (pre post : Fin n → ℝ) (i : Fin n) : ℝ := post i - pre i
/-- Гейт забывания с допуском `tol`: на всех старых доменах прирост ≤ tol. -/
def forgetGate (pre post : Fin n → ℝ) (tol : ℝ) : Prop := ∀ i, forget pre post i ≤ tol
/-- `FORGET_TOL = 0` строг: гейт ⇔ ни один домен не подорожал. -/
theorem forgetGate_zero_iff (pre post : Fin n → ℝ) :
    forgetGate pre post 0 ↔ ∀ i, post i ≤ pre i := by
  unfold forgetGate forget
  constructor
  · intro h i; linarith [h i]
  · intro h i; linarith [h i]
/-- `FORGET_TOL = 0` влечёт любой неотрицательный допуск (в частности `WORST_TOL`). -/
theorem forgetGate_zero_imp (pre post : Fin n → ℝ) (tol : ℝ) (htol : 0 ≤ tol) :
    forgetGate pre post 0 → forgetGate pre post tol := by
  intro h i
  exact (h i).trans (by linarith)
/-- Допуск на наихудшем домене ограничивает среднее забывание тем же `tol`. -/
theorem forgetGate_imp_mean_le (pre post : Fin n → ℝ) (tol : ℝ) (hn : 0 < n)
    (h : forgetGate pre post tol) :
    (∑ i, forget pre post i) / n ≤ tol := by
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  calc ∑ i, forget pre post i ≤ ∑ _i : Fin n, tol := Finset.sum_le_sum fun i _ => h i
    _ = tol * n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, Fintype.card_fin]

/-- **Допуск с затуханием по накопленному вреду:** при уже накопленном вреде `S`
шаговый допуск равен `τ₀·(1 − S/B)` — убывает до нуля при приближении к бюджету `B`. -/
noncomputable def forgetTolDecay (τ₀ B S : ℝ) : ℝ := τ₀ * (1 - S / B)
/-- **Бюджет суммарного забывания.** Если вред каждого принятого приёма неотрицателен
и не превосходит затухающего допуска, а стартовый допуск `τ₀` не больше бюджета `B`,
то накопленный вред `S k` никогда не превышает `B` — при любом числе приёмов.
(Постоянный допуск, как в `forgetGate`, такой гарантии не даёт: `m·τ₀` растёт.) -/
theorem spent_le_budget {S h : ℕ → ℝ} {τ₀ B : ℝ} (hS0 : S 0 = 0)
    (hstep : ∀ k, S (k + 1) = S k + h k)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ forgetTolDecay τ₀ B (S k))
    (hB : 0 < B) (hτB : τ₀ ≤ B) : ∀ k, 0 ≤ S k ∧ S k ≤ B := by
  intro k
  induction k with
  | zero => rw [hS0]; exact ⟨le_refl 0, hB.le⟩
  | succ k ih =>
    obtain ⟨h0, hBk⟩ := ih
    obtain ⟨h0k, hle⟩ := hh k
    have hcoef : 0 ≤ 1 - τ₀ / B := by
      rw [sub_nonneg, div_le_one hB]; exact hτB
    have hmul : S k * (1 - τ₀ / B) ≤ B * (1 - τ₀ / B) :=
      mul_le_mul_of_nonneg_right hBk hcoef
    have hdec : forgetTolDecay τ₀ B (S k) = τ₀ - τ₀ * S k / B := by
      unfold forgetTolDecay; ring
    rw [hdec] at hle
    have hnext : S (k + 1) ≤ B := by
      rw [hstep]
      have hsplit : τ₀ * S k / B = S k * (τ₀ / B) := by field_simp
      rw [hsplit] at hle
      have hid : S k + (τ₀ - S k * (τ₀ / B)) = S k * (1 - τ₀ / B) + τ₀ := by ring
      have hidB : B * (1 - τ₀ / B) + τ₀ = B := by field_simp; ring
      calc S k + h k ≤ S k + (τ₀ - S k * (τ₀ / B)) := by linarith
        _ = S k * (1 - τ₀ / B) + τ₀ := hid
        _ ≤ B * (1 - τ₀ / B) + τ₀ := by linarith
        _ = B := hidB
    exact ⟨by rw [hstep]; linarith, hnext⟩
/-- **Постоянный допуск не ограничивает сумму:** при вреде ровно `τ₀` на приём
накопленный вред равен `m·τ₀` и растёт неограниченно. -/
theorem constant_tol_unbounded {S h : ℕ → ℝ} {τ₀ : ℝ}
    (hS0 : S 0 = 0) (hstep : ∀ k, S (k + 1) = S k + h k) (hh : ∀ k, h k = τ₀) (m : ℕ) :
    S m = m * τ₀ := by
  induction m with
  | zero => simp [hS0]
  | succ m ih => rw [hstep, hh, ih]; push_cast; ring

/-- **Бюджет с шумовым радиусом.** Если гейт принимает приём `k`, когда измеренный вред
не превосходит затухающего допуска **плюс радиус шума** `r k ≥ 0` (правило кода:
`harm − radius − τ·(1 − S/B) ≤ 0`), то накопленный вред не превышает бюджет
плюс сумму израсходованных радиусов: `S k ≤ B + Σ_{j<k} r j`. Без вычитания радиуса
гарантия была бы `S k ≤ B` (`spent_le_budget`). -/
theorem spent_le_budget_with_radius {S h r : ℕ → ℝ} {τ B : ℝ} (hS0 : S 0 = 0)
    (hstep : ∀ k, S (k + 1) = S k + h k)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ forgetTolDecay τ B (S k) + r k) (hr : ∀ k, 0 ≤ r k)
    (hB : 0 < B) (hτ : 0 ≤ τ) (hτB : τ ≤ B) : ∀ k, 0 ≤ S k ∧ S k ≤ B + ∑ j ∈ Finset.range k, r j := by
  intro k
  induction k with
  | zero => rw [hS0]; exact ⟨le_refl 0, by simp; exact hB.le⟩
  | succ k ih =>
    obtain ⟨h0, hBk⟩ := ih
    obtain ⟨h0k, hle⟩ := hh k
    have hcoef : 0 ≤ 1 - τ / B := by rw [sub_nonneg, div_le_one hB]; exact hτB
    have hdec : forgetTolDecay τ B (S k) = τ - τ * S k / B := by unfold forgetTolDecay; ring
    rw [hdec] at hle
    have hsplit : τ * S k / B = S k * (τ / B) := by field_simp
    rw [hsplit] at hle
    have hid : S k + (τ - S k * (τ / B) + r k) = S k * (1 - τ / B) + τ + r k := by ring
    have e1 : B * (1 - τ / B) = B - τ := by
      have hBne : B ≠ 0 := ne_of_gt hB
      field_simp
    have hid3 : (B + ∑ j ∈ Finset.range k, r j) * (1 - τ / B) + τ + r k
        = B + (∑ j ∈ Finset.range k, r j) * (1 - τ / B) + r k := by
      rw [add_mul]
      linear_combination e1
    have hmul : S k * (1 - τ / B) ≤ (B + ∑ j ∈ Finset.range k, r j) * (1 - τ / B) :=
      mul_le_mul_of_nonneg_right hBk hcoef
    have hsum : ∑ j ∈ Finset.range (k + 1), r j = ∑ j ∈ Finset.range k, r j + r k := by
      rw [Finset.sum_range_succ]
    have hR : 0 ≤ ∑ j ∈ Finset.range k, r j := Finset.sum_nonneg (fun j _ => hr j)
    have hnext : S (k + 1) ≤ B + ∑ j ∈ Finset.range (k + 1), r j := by
      rw [hsum]; rw [← add_assoc]
      calc S (k + 1) = S k + h k := hstep k
        _ ≤ S k + (τ - S k * (τ / B) + r k) := by linarith
        _ = S k * (1 - τ / B) + τ + r k := hid
        _ ≤ (B + ∑ j ∈ Finset.range k, r j) * (1 - τ / B) + τ + r k := by linarith
        _ = B + (∑ j ∈ Finset.range k, r j) * (1 - τ / B) + r k := hid3
        _ ≤ B + ∑ j ∈ Finset.range k, r j + r k := by
            have h1 : 1 - τ / B ≤ 1 := by
              have : 0 ≤ τ / B := div_nonneg hτ hB.le
              linarith
            have hle1 : (∑ j ∈ Finset.range k, r j) * (1 - τ / B) ≤ ∑ j ∈ Finset.range k, r j :=
              (mul_le_mul_of_nonneg_left h1 hR).trans_eq (mul_one _)
            convert add_le_add_right (add_le_add (le_refl B) hle1) (r k) using 1 <;> ring
    exact ⟨by rw [hstep]; linarith, hnext⟩

/-- **Критерий обмена «новые против старых» (по доказанным границам).** Пусть смесь
данных имеет долю новых `w_n ≥ 0` и долю старых `w_o ≥ 0` (`w_n + w_o = 1`), средняя CE
на новых изменилась на `−g` (выигрыш `g`), на старых — на `+h` (вред `h`). Тогда CE смеси
изменилась на `w_o·h − w_n·g`. Если доказаны нижняя граница выигрыша `g ≥ g_lo` и верхняя
граница вреда `h ≤ h_hi` и `w_n·g_lo > w_o·h_hi`, то смесь улучшилась не меньше чем на
`w_n·g_lo − w_o·h_hi > 0`. Жёсткое вето якоря (`h ≤ tol`) — частный случай при
`w_o·h_hi ≥ w_n·g_lo`; правило заменяет его взвешенным критерием с теми же радиусами. -/
theorem accept_tradeoff_sound (w_n w_o g h g_lo h_hi : ℝ)
    (hwn : 0 ≤ w_n) (hwo : 0 ≤ w_o) (hg : g_lo ≤ g) (hh : h ≤ h_hi) (hpos : 0 < w_n * g_lo - w_o * h_hi) :
    0 < w_n * g - w_o * h := by
  have h1 : w_n * g_lo ≤ w_n * g := mul_le_mul_of_nonneg_left hg hwn
  have h2 : w_o * h ≤ w_o * h_hi := mul_le_mul_of_nonneg_left hh hwo
  linarith

/-- **Смешанный шаг ограничивает вред старым:** если шаг сертифицирован на смеси целей
`(1−w)·L_new + w·L_old` с убыванием не меньше `D` (по батчу смеси), то вред старым
`O₁ − O₀` не превышает `((1−w)/w)·(выигрыш новых) − D/w`. При `w = 1/2` вред не больше
выигрыша; при `w = 4/5` — не больше четверти выигрыша. Среднее по батчу: худший
старый домен этим не ограничен — его контролирует якорный гейт. -/
theorem mixed_step_bounds_harm (w n₀ n₁ o₀ o₁ D : ℝ) (hw0 : 0 < w) (_hw1 : w ≤ 1)
    (hstep : D ≤ (1 - w) * (n₀ - n₁) + w * (o₀ - o₁)) :
    o₁ - o₀ ≤ ((1 - w) / w) * (n₀ - n₁) - D / w := by
  have hw : w ≠ 0 := ne_of_gt hw0
  have h : w * (o₁ - o₀) ≤ (1 - w) * (n₀ - n₁) - D := by linarith
  have e1 : ((1 - w) / w) * (n₀ - n₁) * w = (1 - w) * (n₀ - n₁) := by field_simp
  have e2 : (D / w) * w = D := by field_simp
  have e : ((1 - w) / w) * (n₀ - n₁) - D / w = (((1 - w) * (n₀ - n₁)) - D) / w := by
    field_simp
    <;> ring
  rw [e, le_div_iff₀ hw0]
  nlinarith


/-- **Перенос с батча на якорную сетку.** Средний сдвиг CE по батчу старых окон
домена равен `m_b` и не выше `h_b` (сертификат по батчу); сдвиг CE на любом окне
`u` якорной сетки того же домена отличается от `m_b` не более чем на `ρ`
(равномерность блока по входу). Тогда средний сдвиг по всей сетке не выше
`h_b + ρ`. Без посылки о `ρ` перенос не следует. -/
theorem batch_to_grid_transfer {U : Type*} [Fintype U] [Nonempty U]
    (s : U → ℝ) (m_b h_b ρ : ℝ)
    (hb : m_b ≤ h_b) (hρ : ∀ u, |s u - m_b| ≤ ρ) :
    (∑ u, s u) / Fintype.card U ≤ h_b + ρ := by
  have hcard : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos_iff.2 inferInstance
  have key : (∑ u, s u) / Fintype.card U ≤ m_b + ρ := by
    have h1 : ∀ u ∈ (univ : Finset U), s u ≤ (fun _ : U => m_b + ρ) u := fun u _ => by
      have := (abs_le.1 (hρ u)).2; linarith
    have h2 : (∑ u ∈ (univ : Finset U), s u)
        ≤ ∑ u ∈ (univ : Finset U), (fun _ : U => m_b + ρ) u := Finset.sum_le_sum h1
    have h3 : (∑ u ∈ (univ : Finset U), (fun _ : U => m_b + ρ) u)
        = (Fintype.card U : ℝ) * (m_b + ρ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : (∑ u, s u) / (Fintype.card U : ℝ) ≤ m_b + ρ :=
      (div_le_iff₀ hcard).2 (by nlinarith [h2, h3])
    exact h4
  linarith

/-- **Смесь в прогреве + равномерность ⇒ вред по якорной сетке ограничен. -/
theorem mixed_step_grid_harm (U : Type*) [Fintype U] [Nonempty U]
    (w n₀ n₁ o₀ o₁ D : ℝ) (s : U → ℝ) (m_b ρ : ℝ)
    (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hstep : D ≤ (1 - w) * (n₀ - n₁) + w * (o₀ - o₁))
    (hb : o₁ - o₀ = m_b) (hρ : ∀ u, |s u - m_b| ≤ ρ) :
    (∑ u, s u) / Fintype.card U
      ≤ ((1 - w) / w) * (n₀ - n₁) - D / w + ρ := by
  have h := mixed_step_bounds_harm w n₀ n₁ o₀ o₁ D hw0 hw1 hstep
  have hb' : o₁ - o₀ ≤ ((1 - w) / w) * (n₀ - n₁) - D / w := h
  have hb2 : m_b ≤ ((1 - w) / w) * (n₀ - n₁) - D / w := hb ▸ hb'
  have hgrid := batch_to_grid_transfer s m_b _ ρ hb2 hρ
  exact hgrid

end Hagi.Learning.ContinualForgetting
