/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Cert.StepGen
import Hagi.Model.CEGlobalConvergence
import Hagi.Model.CEMarginPL
import Hagi.Probability.Concentration
import Hagi.Runtime.TernaryExact
import Hagi.State.CanonicalTrainState
import Hagi.Theory.CEChain
import Hagi.Theory.Compression
import Hagi.Unified.StochasticCELearning

/-!
# Центральный стохастический безопасный шаг с радиусом Фридмана

ЦЕНТРАЛЬНАЯ теорема единой цепи доказательств: ОДИН
сертифицированный механизм решения для каждого обновления.  Для предложения
(направление от ЛЮБОГО поставщика, оценка сонаправленности, оценка
кривизны) и модели шума, обусловленной состоянием, контроллер ЛИБО

* ПРИНИМАЕТ: `0 < Â − r ∧ 0 < Ĉ + u`, выполняет консервативный шаг
   `η = (Â − r) / (2 (Ĉ + u))` и — с вероятностью `1 − exp(−r²/(4σ))`
   над розыгрышем минибатча — реализованный loss
  подчиняется `L(θ + ηd) ≤ L(θ) − (Â − r)²/(4(Ĉ+u))`, ЛИБО
* ОТКАЗЫВАЕТСЯ: условие приёма не выполнено, и контроллер ПОЛНОСТЬЮ
   удерживает состояние (путь `Hold` — теорема: ничего не меняется,
   `hold_refusal_safe`).

Радиус `r` ВЫВЕДЕН из существующего аппарата Фридмана: одновыборочный
хвост в дисперсионной форме `noise_tail_le`
(`P[g ≥ r] ≤ exp(−r²/(4σ))` в режиме `c·r ≤ 2σ`) — это
экземпляр с одним измерением `Hagi.Probability.freedman_variance_radius`,
применённый к оценщику сонаправленности
`Â(θ, ω) = A(θ) + noise(θ, ω)` на одном минибатче.

## Композиция

* `StochasticProposal` — запись предложения: детерминированный носитель
   `U : UniversalSafeStep Θ` (loss, направление обновления с параметризацией η,
   истинная сонаправленность `A`, истинная кривизна `C`, квадратичный мажоризатор
   law), ядро минибатча, обусловленное состоянием, `noiseLaw θ`, шум
   `noise θ ω` с честной идентификацией
   `Â(θ,ω) = A(θ) + noise(θ,ω)`, оценка кривизны `Ĉ` со связывающим
   параметром неопределённости `u` и посылки о шуме В КАЖДОМ состоянии.
* `certified_descent_of_noise_le` — SafeStep: при хорошей выборке
   (`noise ≤ r`) и приёме консервативная квадратичная минимизация
  даёт сертифицированное падение прямо из закона мажоризатора.
* `stochastic_safe_step_certified` — ЦЕНТРАЛЬНАЯ теорема whp: вероятность
   того, что контроллер принимает И сертифицированный спуск
  не выполняется, не превосходит `exp(−r²/(4σ))`.
* `stochastic_safe_step_certificate` — упаковка `CertStochasticStep`
   при равномерном полу сонаправленности.
* `acceptStepCert` — адаптер `CertStepGen`: принятый шаг — это
  сертифицированный шаг общего ядра (вставляется в сертифицированный
  цикл `trajectory_telescope_gen`).

## Честный ledger: оценённое, выведенное и связывающее

- ОЦЕНЕНО (наблюдаемо): `Â` (одно измерение сонаправленности на минибатче,
   `= A + noise`), `Ĉ` (оценка кривизны) с явной
  неопределённостью `u`.
- ВЫВЕДЕНО: радиус `r` (из модели шума `c`, `σ` — замкнутая форма
  Фридмана), размер шага `η`, сертифицированное падение.
- СВЯЗЫВАЮЩИЕ (в форме посылок, здесь не оцениваются): закон квадратичного
  мажоризатора `majorizes`, верхняя оценка кривизны
  `curvature_bound : C ≤ Ĉ + u`, полы в адаптере, равномерный пол
  сонаправленности упакованного сертификата.

## Честная область действия (ограничения в форме посылок)

- Фридман НЕ покрывает выбор направления: `d` может
   зависеть от данных (любое предложение в стиле `DirectionProvider`), но
   фиксируется ДО измерения — он живёт в детерминированном
  носителе `U`, а посылки о шуме обусловлены состоянием
  (`noiseLaw` — функция от `θ`, согласующаяся с обусловливанием
  `∀ a ∈ (markovLaw …).support`).  Утверждение о хвосте касается шума
  ПРИ ДАННЫХ состоянии и направлении, а не выбора `d`.
- Режим дисперсионной формы `c·r ≤ 2σ` — посылка;
  вне его применим радиус `exp(−r²/(4(σ + c·r)))`, и он здесь
  НЕ переутверждается.
- Сцепление T шагов цитируется, а не перепроверяется: `stochasticLoop`
  (цикл whp) и `trajectoryTelescope` (телескоп падений общего ядра).
general kernel).
- `universal_accept_form` доказывает падение на шаге с ИСТИННЫМ
  значением `A/(2C)`; настоящий модуль доказывает его для шага с консервативной
  оценкой `(Â−r)/(2(Ĉ+u))` — другой объект, тот, который
  фактический контроллер может исполнить.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.StochasticSafeStep

open Hagi.Probability Hagi.Theory.CEChain

/-! ## Stage 1 — the single-draw Freedman tail (the radius of Â) -/

variable {Ω : Type} [Fintype Ω]

/-- Одновыборочный хвост Фридмана (радиус оценки
сонаправленности): для ограниченного центрированного шума `g` с дисперсией не более
`σ` в дисперсионном режиме `c·r ≤ 2σ` односторонний хвост подчиняется
`P[r ≤ g] ≤ exp(−r²/(4σ))`.  Это экземпляр с одним измерением
`freedman_variance_radius`: `V := const σ`,
`λ := r/(2σ)` с `λ·c ≤ 1` из посылки режима. -/

theorem noise_tail_le (law : PMF Ω) (g : Ω → ℝ) (c σ r : ℝ)
    (hσ : 0 < σ) (hr : 0 < r) (hrc : c * r ≤ 2 * σ)
    (hbounded : ∀ ω ∈ law.support, |g ω| ≤ c)
    (hmean : pmfMean law g = 0)
    (hvar : pmfMean law (fun ω => g ω ^ 2) ≤ σ) :
    pmfMean law (fun ω => if r ≤ g ω then 1 else 0)
      ≤ Real.exp (-r ^ 2 / (4 * σ)) := by
  exact Hagi.Probability.concOneDrawRadius law g c σ r hσ hr hrc hbounded hmean hvar

/-! ## Stage 2 — the stochastic proposal record -/

variable {Θ : Type}

/-- Стохастическая запись предложения: всё, что сертифицированный
механизм решения видит до обязательства.  `carrier` — это
детерминированный `UniversalSafeStep` — направление `d` уже
встроено в `carrier.step`, возможно зависящее от данных, но ФИКСИРОВАННОЕ
ДО измерения; `noiseLaw θ` — ядро минибатча,
обусловленное состоянием; `noise θ ω` идентифицирует оценённую
сонаправленность `alignEst θ ω = carrier.alignment θ + noise θ ω`;
`curvEst`/`curvUnc` несут оценку кривизны с её явным
связывающим параметром неопределённости; `noiseBound`/`noiseVar`/`radius` — модель шума,
из которой считывается радиус Фридмана. -/

structure StochasticProposal (Θ : Type) (Ω : Type) [Fintype Ω] where
  /-- Детерминированный носитель: loss, обновление с параметризацией η,
   истинная сонаправленность, истинная кривизна, квадратичный мажоризатор. -/
  carrier : UniversalSafeStep Θ
  /-- The minibatch sampling kernel, conditioned on the state. -/
  noiseLaw : Θ → PMF Ω
  /-- The alignment noise: `alignEst θ ω − carrier.alignment θ`. -/
  noise : Θ → Ω → ℝ
  /-- The measured alignment estimate (one minibatch draw). -/
  alignEst : Θ → Ω → ℝ
  /-- The identification: the estimate is the truth plus noise. -/
  alignEst_ident : ∀ θ ω, alignEst θ ω = carrier.alignment θ + noise θ ω
  /-- The estimated curvature. -/
  curvEst : ℝ
  /-- The curvature uncertainty binder `u` (premise-form). -/
  curvUnc : ℝ
  /-- The noise bound `c`. -/
  noiseBound : ℝ
  /-- The conditional variance bound `σ`. -/
  noiseVar : ℝ
  /-- The confidence radius `r` (Freedman closed form, derived). -/
  radius : ℝ
  /-- The noise is bounded by `c` at every state. -/
  noise_bounded : ∀ θ, ∀ ω ∈ (noiseLaw θ).support, |noise θ ω| ≤ noiseBound
  /-- The noise is centered at every state. -/
  noise_mean : ∀ θ, pmfMean (noiseLaw θ) (noise θ) = 0
  /-- The conditional variance is at most `σ` at every state. -/
  noise_var : ∀ θ, pmfMean (noiseLaw θ) (fun ω => noise θ ω ^ 2) ≤ noiseVar
  /-- The curvature upper binder: `C ≤ Ĉ + u` (premise-form). -/
  curvature_bound : ∀ θ, carrier.curvature θ ≤ curvEst + curvUnc

namespace StochasticProposal

/-- Условие приёма центрального механизма: положительная
консервативная сонаправленность `0 < Â − r` И положительная верхняя оценка
кривизны `0 < Ĉ + u`. -/
def acceptCondition (P : StochasticProposal Θ Ω) (θ : Θ) (ω : Ω) : Prop :=
  0 < P.alignEst θ ω - P.radius ∧ 0 < P.curvEst + P.curvUnc

/-- Консервативный сертифицированный размер шага `η = (Â − r)/(2 (Ĉ + u))`:
единственный размер шага, который фактический контроллер (видящий оценки, а не
истину) может исполнить. -/
noncomputable def certifiedStepSize (P : StochasticProposal Θ Ω)
    (θ : Θ) (ω : Ω) : ℝ :=
  (P.alignEst θ ω - P.radius) / (2 * (P.curvEst + P.curvUnc))

/-- Сертифицированное падение `(Â − r)²/(4 (Ĉ + u))`: гарантированное
уменьшение консервативного шага при хорошей выборке. -/
noncomputable def certifiedDrop (P : StochasticProposal Θ Ω)
    (θ : Θ) (ω : Ω) : ℝ :=
  (P.alignEst θ ω - P.radius) ^ 2 / (4 * (P.curvEst + P.curvUnc))

/-- Decidability of the accept condition (the controller's branch). -/
noncomputable instance (P : StochasticProposal Θ Ω) (θ : Θ) (ω : Ω) :
    Decidable (P.acceptCondition θ ω) :=
  decidable_of_iff (0 < P.alignEst θ ω - P.radius ∧ 0 < P.curvEst + P.curvUnc)
    Iff.rfl

end StochasticProposal

/-! ## Stage 3 — the deterministic core (SafeStep arrow) -/

/-- Детерминированное ядро центральной теоремы: при хорошей выборке
(`noise ≤ r`) и условии приёма консервативный шаг
удовлетворяет сертифицированному падению.  Одна квадратичная минимизация из
закона мажоризатора `majorizes` — родственный результат в форме оценки
к `universal_descent`, в размере шага контроллера. -/
theorem certified_descent_of_noise_le (P : StochasticProposal Θ Ω)
    (θ : Θ) (ω : Ω)
    (hnoise : P.noise θ ω ≤ P.radius)
    (hacc : P.acceptCondition θ ω) :
    P.carrier.loss (P.carrier.step θ (P.certifiedStepSize θ ω))
      ≤ P.carrier.loss θ - P.certifiedDrop θ ω := by
  have hAl : 0 < P.alignEst θ ω - P.radius := hacc.1
  have hCu : 0 < P.curvEst + P.curvUnc := hacc.2
  set x : ℝ := P.alignEst θ ω - P.radius with hx
  set y : ℝ := P.curvEst + P.curvUnc with hy
  have hη : 0 ≤ x / (2 * y) := by positivity
  have h := P.carrier.majorizes θ (x / (2 * y)) hη
  have hA : x ≤ P.carrier.alignment θ := by
    have hident := P.alignEst_ident θ ω
    linarith
  have hC := P.curvature_bound θ
  have key : x / (2 * y) * x - (x / (2 * y)) ^ 2 * y = x ^ 2 / (4 * y) := by
    field_simp
    ring
  unfold StochasticProposal.certifiedStepSize StochasticProposal.certifiedDrop
  nlinarith

/-! ## Stage 4 — the CENTRAL theorem -/

/-- ЦЕНТРАЛЬНАЯ ТЕОРЕМА: при посылках о шуме
`StochasticProposal` и в дисперсионном режиме
`c·r ≤ 2σ` вероятность того, что контроллер ПРИНИМАЕТ обновление
И сертифицированный спуск не выполняется, не превосходит `exp(−r²/(4σ))`.  С
вероятностью `≥ 1 − exp(−r²/(4σ))` механизм корректен: каждое
принятое обновление доставляет своё сертифицированное падение; отказ — безопасный
путь `Hold` (`hold_refusal_safe`).  Доказательство: плохое событие влечёт
`r < noise` (контрапозиция `certified_descent_of_noise_le`),
затем одновыборочный хвост Фридмана `noise_tail_le`. -/
theorem stochastic_safe_step_certified (P : StochasticProposal Θ Ω)
    (θ : Θ) (hσ : 0 < P.noiseVar) (hr : 0 < P.radius)
    (hrc : P.noiseBound * P.radius ≤ 2 * P.noiseVar) :
    pmfMean (P.noiseLaw θ) (fun ω =>
      if P.acceptCondition θ ω ∧
        P.carrier.loss θ - P.certifiedDrop θ ω
          < P.carrier.loss (P.carrier.step θ (P.certifiedStepSize θ ω))
        then 1 else 0)
      ≤ Real.exp (-P.radius ^ 2 / (4 * P.noiseVar)) := by
  have ht := noise_tail_le (P.noiseLaw θ) (P.noise θ) P.noiseBound
    P.noiseVar P.radius hσ hr hrc (P.noise_bounded θ) (P.noise_mean θ)
    (P.noise_var θ)
  refine le_trans ?_ ht
  apply pmfMean_mono
  intro ω _
  by_cases hbad : P.acceptCondition θ ω ∧
      P.carrier.loss θ - P.certifiedDrop θ ω
        < P.carrier.loss (P.carrier.step θ (P.certifiedStepSize θ ω))
  · have hnr : P.radius ≤ P.noise θ ω := by
      by_contra hcon
      push Not at hcon
      exact absurd (certified_descent_of_noise_le P θ ω hcon.le hbad.1)
        (not_le.mpr hbad.2)
    simp [hbad, hnr]
  · have h0 : (if P.acceptCondition θ ω ∧
        P.carrier.loss θ - P.certifiedDrop θ ω
          < P.carrier.loss (P.carrier.step θ (P.certifiedStepSize θ ω))
        then (1 : ℝ) else 0) = 0 := by simp [hbad]
    rw [h0]
    split_ifs <;> norm_num

/-- Путь отказа — теорема: когда условие приёма не выполнено,
контроллер ПОЛНОСТЬЮ удерживает состояние (семантика `Hold` —
`hold_rollback_total`), так что loss сохраняется в точности.  Отказ
всегда безопасен; центральная теорема сертифицирует приём. -/
theorem hold_refusal_safe (P : StochasticProposal Θ Ω) (θ : Θ) (ω : Ω)
    (_h : ¬ P.acceptCondition θ ω) :
    P.carrier.loss (Hagi.State.applyStep θ Hagi.State.Outcome.hold)
      = P.carrier.loss θ := by
  rw [Hagi.State.hold_rollback_total]

/-! ## Stage 5 — the CertStochasticStep packaging -/

/-- Упакованный сертификат: если дополнительно
оценённая консервативная сонаправленность равномерно не меньше `a₀` по
пространству шума и каждая выборка принимается, принятый шаг — это
`CertStochasticStep` с постоянным падением
`a₀²/(4(Ĉ+u))` и неудачей `exp(−r²/(4σ))` — форма, которая вставляется
в вероятностных потребителей. -/
noncomputable def stochastic_safe_step_certificate
    (P : StochasticProposal Θ Ω) (θ : Θ) (a₀ : ℝ)
    (hσ : 0 < P.noiseVar) (hr : 0 < P.radius)
    (hrc : P.noiseBound * P.radius ≤ 2 * P.noiseVar)
    (hCu : 0 < P.curvEst + P.curvUnc) (h₀ : 0 < a₀)
    (hfloor : ∀ ω, a₀ ≤ P.alignEst θ ω - P.radius)
    (hacc : ∀ ω, P.acceptCondition θ ω) :
    CertStochasticStep (P.noiseLaw θ)
      (fun ω => P.carrier.loss θ
        - P.carrier.loss (P.carrier.step θ (P.certifiedStepSize θ ω))) where
  drop := a₀ ^ 2 / (4 * (P.curvEst + P.curvUnc))
  drop_pos := div_pos (pow_pos h₀ 2) (mul_pos (by norm_num) hCu)
  failure := Real.exp (-P.radius ^ 2 / (4 * P.noiseVar))
  descent_whp := by
    have hsw : ∀ ω : Ω, (if P.noise θ ω ≤ P.radius then (1 : ℝ) else 0)
        + (if P.radius ≤ P.noise θ ω then (1 : ℝ) else 0) ≥ 1 := by
      intro ω
      by_cases h : P.noise θ ω ≤ P.radius
      · by_cases h2 : P.radius ≤ P.noise θ ω
        · simp [h, h2]
        · simp [h, h2]
      · have h2 : P.radius ≤ P.noise θ ω := (not_le.mp h).le
        simp [h, h2]
    have hsum : (1 : ℝ) ≤ pmfMean (P.noiseLaw θ)
        (fun ω => (if P.noise θ ω ≤ P.radius then (1 : ℝ) else 0)
          + (if P.radius ≤ P.noise θ ω then (1 : ℝ) else 0)) := by
      calc (1 : ℝ) = pmfMean (P.noiseLaw θ) 1 := (pmfMean_const _ 1).symm
        _ ≤ _ := pmfMean_mono _ (fun ω _ => hsw ω)
    rw [pmfMean_add] at hsum
    have ht := noise_tail_le (P.noiseLaw θ) (P.noise θ) P.noiseBound
      P.noiseVar P.radius hσ hr hrc (P.noise_bounded θ) (P.noise_mean θ)
      (P.noise_var θ)
    have hge : pmfMean (P.noiseLaw θ)
        (fun ω => if P.noise θ ω ≤ P.radius then (1 : ℝ) else 0)
        ≥ 1 - Real.exp (-P.radius ^ 2 / (4 * P.noiseVar)) := by linarith
    refine le_trans hge ?_
    apply pmfMean_mono
    intro ω _
    by_cases h : P.noise θ ω ≤ P.radius
    · have hd := certified_descent_of_noise_le P θ ω h (hacc ω)
      have hx : a₀ ≤ P.alignEst θ ω - P.radius := hfloor ω
      have hmono : a₀ ^ 2 / (4 * (P.curvEst + P.curvUnc))
          ≤ P.certifiedDrop θ ω := by
        have hx2 : 0 < P.alignEst θ ω - P.radius := by
          have := hfloor ω
          linarith
        unfold StochasticProposal.certifiedDrop
        have hsq : a₀ ^ 2 ≤ (P.alignEst θ ω - P.radius) ^ 2 := by nlinarith
        have hy4 : (0 : ℝ) < 4 * (P.curvEst + P.curvUnc) := by
          have := hCu
          nlinarith
        rw [div_le_div_iff₀ hy4 hy4]
        nlinarith
      have hgood : a₀ ^ 2 / (4 * (P.curvEst + P.curvUnc))
          ≤ P.carrier.loss θ
            - P.carrier.loss (P.carrier.step θ (P.certifiedStepSize θ ω)) := by
        linarith
      simp [h, hgood]
    · have h0 : (if P.noise θ ω ≤ P.radius then (1 : ℝ) else 0) = 0 := by
        simp [h]
      rw [h0]
      split_ifs <;> norm_num

/-! ## Stage 6 — the CertStepGen adapter (Certificate arrow) -/

variable {TaskId : Type*}

/-- Системные метрики адаптера: целевая функция — это loss носителя;
риск и бюджет — зависящие от состояния нулевые каналы
(`loss s * 0`, шаблон `StepProvider.quadMetrics`), а тег задачи
постоянен — адаптер сертифицирует шаг ОПТИМИЗАЦИИ, а не
ledger ресурсов: эти каналы тратятся в ноль и сохраняются целыми. -/
noncomputable def proposalMetrics (U : UniversalSafeStep Θ)
    (t : TaskId) : Hagi.Cert.SystemMetrics Θ TaskId where
  objective := U.loss
  risk := fun s => U.loss s * 0
  budget := fun s => U.loss s * 0
  task := fun _ => t

/-- Адаптер CertStepGen: ПРИНЯТЫЙ шаг при хорошей
выборке — сертифицированный шаг общего ядра на нулевом уровне дельты —
положительное сертифицированное падение, реальный спуск
(из `certified_descent_of_noise_le`), каналы ресурсов
тратятся в ноль и сохраняются целыми, полы — как явный связывающий параметр
в форме посылки.  Составленные траектории телескопируются через
`trajectoryTelescope` (закон ядра, цитируется, не перепроверяется). -/
noncomputable def acceptStepCert (P : StochasticProposal Θ Ω)
    (t : TaskId) (obl : Hagi.Cert.StepObligations TaskId)
    (θ : Θ) (ω : Ω)
    (hnoise : P.noise θ ω ≤ P.radius)
    (hacc : P.acceptCondition θ ω)
    (hfloor : ∀ t', obl.floor t' ≤ P.carrier.loss
      (P.carrier.step θ (P.certifiedStepSize θ ω))) :
    Hagi.Cert.CertStepGen (proposalMetrics P.carrier t) obl
      (fun _ => 0) θ (P.carrier.step θ (P.certifiedStepSize θ ω)) where
  drop := P.certifiedDrop θ ω
  drop_pos := by
    unfold StochasticProposal.certifiedDrop
    exact div_pos (pow_pos hacc.1 2) (mul_pos (by norm_num) hacc.2)
  descent := by
    simpa [proposalMetrics] using
      certified_descent_of_noise_le P θ ω hnoise hacc
  budgetSpend := 0
  budget_next := by simp only [proposalMetrics]; ring
  budget_nonneg := by
    simp only [proposalMetrics]
    exact le_of_eq (mul_zero _).symm
  riskSpend := 0
  riskRem := 0
  risk_next := by simp only [proposalMetrics]; ring
  risk_split := by simp only [proposalMetrics]; ring
  risk_nonneg := by norm_num
  delta := 0
  delta_next := by simp
  delta_nonneg := by simp
  floorsKept := fun t' => hfloor t'

/-! ## Stage 7 — the T-step chaining pointers (cited, not reproved) -/

/-- Указатель цепочки на телескоп падений общего ядра (`Hagi.Cert.trajectory_telescope_gen`): траектория
шагов `acceptStepCert` телескопируется — конечная цель равна
начальной цели минус сумма сертифицированных падений. -/
alias trajectoryTelescope := Hagi.Cert.trajectory_telescope_gen

/-- Указатель цепочки на сквозную теорему стохастического обучения:
спуск whp реального регуляризованного CE head по циклу SGD
с радиусом Фридмана — стохастический head на T шагов, в который
композиция одношагового механизма этого модуля и складывается. -/
alias stochasticLoop :=
  Hagi.Unified.StochasticCELearning.stochastic_ce_loop_whp_pl

end Hagi.Theory.StochasticSafeStep

/-! ## CompressedSafeStep — safe step with in-step EF compression (ns Hagi.Theory.CompressedSafeStep preserved) -/

/-!
# Учитывающий сжатие безопасный шаг с бюджетом ошибки

Штраф за сжатие живёт ВНУТРИ безопасного шага
— оптимизация и квантование перестают быть независимыми системами.
Контроллер знает, сколько запаса спуска СЪЕДАЕТСЯ сжатием,
и отказывается, когда ничего не выживает.

Постановка: сохраняемая траектория СЖАТА.  Оба конца
каждого шага — квантованные состояния, поэтому сертифицированный спуск измеряется
на сжатой траектории — единственной, что существует в памяти.
Каждый конец оплачивает одно липшицево транспортирование ошибки квантования
`ε_q`, что даёт точный аддитивный штраф

   `L(compress(step θ η)) ≤ L(compress θ) − η·A + η²·C + 2·L_lip·ε_q`

(оба транспортирования использованы по одному разу, перекрёстные члены не отброшены).  Штраф
НЕ ЗАВИСИТ от η, так что оптимальный размер шага остаётся `A / (2C)`, а
сертифицированное падение становится `A²/(4C) − 2·L_lip·ε_q`: правило приёма
требует его положительности — учитывающий сжатие ОТКАЗ
(`compressedRefusal`: когда `A²/(4C) ≤ 2·L_lip·ε_q`, НИКАКОЙ размер шага не имеет
положительного сертифицированного запаса; удержание состояния — единственное корректное
действие — путь `Hold`).

Дробная форма `A_eff = A − 2·L_lip·ε_q/η` рассматривалась и
ОТВЕРГНУТА как нечестная: штраф не масштабируется с `η`; деление
на `η` создаёт искусственную особенность при малых шагах и сдвигает
аргмин без математической причины.  Форма с постоянным смещением
точна.

## Сравнение EF

Простое сжатие оплачивает `2·L_lip·ε_q` за шаг — линейно по
горизонту.  С обратной связью по ошибке отклонение итерат — это ТОЧНОЕ
тождество концов `xC n − xF n = η•(e n − e 0)`
(`Hagi.Unified.ErrorFeedback.ef_iterate_shadow`), так что липшицево
транспортирование оплачивается ОДИН раз, на концах: штраф равен
`L_lip·2·η·√B` при барьере остатка `nrm2 (e t) ≤ B`
(`Hagi.Unified.ThrComp.thrComp_barrier` конкретизирует
`B = card·τ²` абсолютно) — ПОСТОЯННЫЙ по горизонту.  Точка пересечения
`ef_crossover_ternary_thr`: штраф EF побеждает штраф простого сжатия,
как только `2·η·τ ≤ (s/2)·n` (множители `√card` точно сокращаются).

## Честный ledger: оценённое, выведенное и связывающее

- СВЯЗЫВАЮЩИЕ (в форме посылок, для каждой модели): константа Липшица `L_lip`
   (`transport`, шаблон `gridQ_energy_bound`).  Единственный ДОКАЗАННЫЙ
   закон Липшица для целевой функции CE — на уровне логитов
   (`Model.CEQuantized.ceOneHot_le_of_abs_sub_le`: CE с one-hot липшицева
   относительно равномерного смещения логитов); на уровне параметров
   `L_lip` требует константы Липшица логит-отображения head и остаётся
   посылкой для каждой модели.  Расстояние — абстрактная симметричная
   евклидова структура (`dist`); евклидова конкретизация `dist2` ниже
   делает `ε_q = √card·s/2` ТЕОРЕМОЙ для `qTern`
   (`ternaryCompress_l2_le`).
- ВЫВЕДЕНО: штраф `2·L_lip·ε_q`, скорректированное сертифицированное падение,
   неизменённый размер шага `A/(2C)`, пересечение EF.
- Интеграция (задокументирована, не перепроверена): стохастический
   центральный шаг компонуется той же алгеброй — его условие приёма
   `0 < Â−r ∧ 0 < Ĉ+u` с сертифицированным падением
   `(Â−r)²/(4(Ĉ+u))` сворачивает тот же постоянный штраф в сравнение
   падений; теорема отказа там (`hold_refusal_safe`) покрывает
   путь отказа дословно.

## Честная область действия

- Сам оператор сжатия абстрактен (`compress` со связывающим
   параметром ошибки `compress_err`); `ternaryCompress` — конкретная
   троичная конкретизация, только в диапазоне (`ternInRange` на
   координату — хвост насыщения `satTail` вне её).
- Теоремы EF берут тождество тени как посылку (цитируется,
   не перепроверяется — шаблон цитирования StochasticSafeStep), с
   доказанным `thrComp_barrier` как документированной конкретизацией
   барьера остатка.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.CompressedSafeStep

open Hagi.Theory.CEChain Hagi.Theory.StochasticSafeStep Hagi.Runtime
open Hagi.Unified.DescentCore

/-! ## Stage 1 — the compressed-parameter carrier -/

/-- Данные сжатия безопасного шага: детерминированный носитель
`UniversalSafeStep` плюс оператор сжатия с его бюджетом
ошибки.  Константа Липшица `lip` — связывающий параметр ПРЕДПОСЫЛКИ
для каждой модели (шаблон `gridQ_energy_bound`); ошибка квантования
`eps_q` ограничивает смещение каждого сжатого состояния от его
точного состояния. -/
structure CompressedParams (Θ : Type) where
  /-- The deterministic safe-step carrier (loss, update, A, C, majorizer). -/
  carrier : UniversalSafeStep Θ
  /-- A symmetric pseudo-distance on parameter states. -/
  dist : Θ → Θ → ℝ
  /-- The distance is symmetric. -/
  dist_symm : ∀ a b : Θ, dist a b = dist b a
  /-- The distance is nonnegative. -/
  dist_nonneg : ∀ a b : Θ, 0 ≤ dist a b
  /-- The per-model Lipschitz constant of the loss in `dist`. -/
  lip : ℝ
  /-- The Lipschitz constant is nonnegative. -/
  lip_nonneg : 0 ≤ lip
  /-- The per-step quantization error budget. -/
  eps_q : ℝ
  /-- The error budget is nonnegative. -/
  eps_nonneg : 0 ≤ eps_q
  /-- The compression operator. -/
  compress : Θ → Θ
  /-- Lipschitz transport: the loss moves by at most `lip * dist`. -/
  transport : ∀ a b : Θ,
    carrier.loss a ≤ carrier.loss b + lip * dist a b
  /-- The compressed state is within `eps_q` of the exact state. -/
  compress_err : ∀ θ : Θ, dist θ (compress θ) ≤ eps_q

namespace CompressedParams

/-- Липшицево транспортирование на одном конце: сжатие состояния стоит не
более `lip * eps_q` loss — цена ОДНОГО квантованного конца. -/
theorem lipschitz_transport (P : CompressedParams Θ) (θ : Θ) :
    P.carrier.loss (P.compress θ) ≤ P.carrier.loss θ + P.lip * P.eps_q := by
  have hbd : P.dist (P.compress θ) θ ≤ P.eps_q := by
    rw [P.dist_symm (P.compress θ) θ]; exact P.compress_err θ
  have hb : P.lip * P.dist (P.compress θ) θ ≤ P.lip * P.eps_q :=
    mul_le_mul_of_nonneg_left hbd P.lip_nonneg
  have h := P.transport (P.compress θ) θ
  linarith [h, hb]

/-- ГЛАВНАЯ ТЕОРЕМА: безопасный шаг С учтённым
штрафом за сжатие.  При выполнении шага в точном состоянии,
но чтении ОБОИХ концов из сжатого хранилища loss подчиняется
универсальному закону мажоризатора с точным аддитивным штрафом
`2·L_lip·ε_q` — одно транспортирование на конец, без перекрёстных членов.  Система
знает, сколько запаса спуска съедает сжатие. -/
theorem compressed_safe_step (P : CompressedParams Θ) (θ : Θ)
    (η : ℝ) (hη : 0 ≤ η) :
    P.carrier.loss (P.compress (P.carrier.step θ η))
      ≤ P.carrier.loss (P.compress θ) - η * P.carrier.alignment θ
        + η ^ 2 * P.carrier.curvature θ + 2 * P.lip * P.eps_q := by
  have hbdS : P.dist (P.compress (P.carrier.step θ η))
      (P.carrier.step θ η) ≤ P.eps_q := by
    rw [P.dist_symm (P.compress (P.carrier.step θ η)) (P.carrier.step θ η)]
    exact P.compress_err (P.carrier.step θ η)
  have hnear0 : P.lip * P.dist θ (P.compress θ) ≤ P.lip * P.eps_q :=
    mul_le_mul_of_nonneg_left (P.compress_err θ) P.lip_nonneg
  have hnear : P.lip * P.dist (P.compress θ) θ ≤ P.lip * P.eps_q := by
    rw [P.dist_symm (P.compress θ) θ]
    exact hnear0
  have hfar : P.lip * P.dist (P.compress (P.carrier.step θ η))
      (P.carrier.step θ η) ≤ P.lip * P.eps_q :=
    mul_le_mul_of_nonneg_left hbdS P.lip_nonneg
  have h1 := P.transport θ (P.compress θ)
  have h2 := P.carrier.majorizes θ η hη
  have h3 := P.transport (P.compress (P.carrier.step θ η))
    (P.carrier.step θ η)
  linarith [h1, h2, h3, hnear0, hnear, hfar]

/-- Учитывающее сжатие сертифицированное падение: универсальное падение
`A²/(4C)` минус точный штраф `2·L_lip·ε_q`.  Оптимальный размер
шага НЕ ИЗМЕНЁН (`universalStepSize`, `A/(2C)`), так как штраф
не зависит от `η`. -/
noncomputable def compressedCertifiedDrop (P : CompressedParams Θ)
    (θ : Θ) : ℝ :=
  (P.carrier.alignment θ) ^ 2 / (4 * P.carrier.curvature θ)
    - 2 * P.lip * P.eps_q

/-- Путь приёма: когда учитывающее сжатие сертифицированное падение
положительно (штраф НЕ съел запас спуска), оптимальный
шаг сертифицирует именно это падение на сжатой траектории. -/
theorem compressed_descent (P : CompressedParams Θ) (θ : Θ)
    (hC : 0 < P.carrier.curvature θ)
    (hdrop : 0 < compressedCertifiedDrop P θ) :
    P.carrier.loss (P.compress
        (P.carrier.step θ (universalStepSize P.carrier θ)))
      ≤ P.carrier.loss (P.compress θ) - compressedCertifiedDrop P θ := by
  have hη : 0 ≤ universalStepSize P.carrier θ :=
    div_nonneg (P.carrier.alignment_nonneg θ) (by positivity)
  have h := compressed_safe_step P θ (universalStepSize P.carrier θ) hη
  have hkey : universalStepSize P.carrier θ * P.carrier.alignment θ
      - (universalStepSize P.carrier θ) ^ 2 * P.carrier.curvature θ
      = (P.carrier.alignment θ) ^ 2 / (4 * P.carrier.curvature θ) := by
    simp only [universalStepSize]
    field_simp
    ring
  unfold compressedCertifiedDrop at hdrop ⊢
  linarith

/-- Направление ОТКАЗА (учитывающее сжатие): когда штраф съедает
весь запас спуска (`A²/(4C) ≤ 2·L_lip·ε_q`), НИКАКОЙ размер шага не имеет
положительного сертифицированного запаса — гарантированный спуск никогда не превосходит
штраф, поэтому контроллер полностью удерживает состояние (безопасный путь
`Hold` `hold_refusal_safe`).
Троичное сжатие включается только там, где оно доказуемо не
разрушает бюджет спуска. -/
theorem compressedRefusal (P : CompressedParams Θ) (θ : Θ)
    (hC : 0 < P.carrier.curvature θ)
    (heat : (P.carrier.alignment θ) ^ 2 / (4 * P.carrier.curvature θ)
      ≤ 2 * P.lip * P.eps_q) (η : ℝ) (hη : 0 ≤ η) :
    η * P.carrier.alignment θ - η ^ 2 * P.carrier.curvature θ
      ≤ 2 * P.lip * P.eps_q := by
  have hkey : (P.carrier.alignment θ) ^ 2 / (4 * P.carrier.curvature θ)
      - (η * P.carrier.alignment θ
          - η ^ 2 * P.carrier.curvature θ)
      = P.carrier.curvature θ
          * (η - P.carrier.alignment θ / (2 * P.carrier.curvature θ)) ^ 2 := by
    field_simp
    ring
  have hsq : (0:ℝ) ≤ P.carrier.curvature θ
      * (η - P.carrier.alignment θ / (2 * P.carrier.curvature θ)) ^ 2 :=
    mul_nonneg hC.le (sq_nonneg _)
  linarith

end CompressedParams

/-! ## Stage 2 — the ternary instantiation of `ε_q` -/

variable {k : Type} [Fintype k]

/-- Конкретный оператор троичного сжатия: покоординатное
округление `qTern s` к ближайшему узлу сетки (квантователь
`Runtime.TernaryExact`). -/
noncomputable def ternaryCompress (s : ℝ) (θ : k → ℝ) : k → ℝ :=
  fun i => qTern s (θ i)

/-- Евклидово псевдорасстояние на векторах параметров (конкретизация
`CompressedParams.dist` для покоординатных квантователей):
корень из суммы квадратов смещения координат. -/
noncomputable def dist2 (x y : k → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i - y i) ^ 2)

/-- Бюджет троичной ошибки — это ТЕОРЕМА: сжатие каждой
координаты в диапазоне с `qTern` смещает вектор не более чем
на `√card · s/2` в `dist2` — половина троичного шага на координату,
в квадрате и просуммированная.  Это конкретный связывающий параметр `ε_q`
для троичной конкретизации. -/
theorem ternaryCompress_l2_le (s : ℝ) (hs : 0 < s) (θ : k → ℝ)
    (hin : ∀ i, ternInRange s (θ i)) :
    dist2 (ternaryCompress s θ) θ
      ≤ Real.sqrt ((Fintype.card k : ℝ)) * (s / 2) := by
  have hle : ∀ i : k, (qTern s (θ i) - θ i) ^ 2 ≤ (s / 2) ^ 2 :=
    fun i => by
      have h := qTern_error_in s (θ i) hs (hin i)
      have h2 := abs_le.mp h
      nlinarith [h2.1, h2.2, sq_nonneg (s / 2)]
  have hsq : ∑ i, (qTern s (θ i) - θ i) ^ 2
      ≤ (Fintype.card k : ℝ) * (s / 2) ^ 2 := by
    calc ∑ i, (qTern s (θ i) - θ i) ^ 2
        ≤ ∑ i, (s / 2) ^ 2 := Finset.sum_le_sum fun i _ => hle i
      _ = (Fintype.card k : ℝ) * (s / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsplit : Real.sqrt ((Fintype.card k : ℝ) * (s / 2) ^ 2)
      = Real.sqrt ((Fintype.card k : ℝ)) * (s / 2) := by
    rw [Real.sqrt_mul (by positivity),
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  unfold dist2 ternaryCompress
  exact le_trans (Real.sqrt_le_sqrt hsq) (le_of_eq hsplit)

/-! ## Stage 3 — the trajectory bounds: plain vs EF -/

/-- Телескоп полной (несжатой) траектории: каждый шаг подчиняется
мажоризатору, поэтому после `n` шагов loss ниже стартового минус
сумма запасов по шагам `η·A − η²·C`. -/
theorem full_step_telescope (U : UniversalSafeStep Θ)
    (θF : ℕ → Θ) (η : ℝ) (hη : 0 ≤ η)
    (hstep : ∀ t : ℕ, θF (t + 1) = U.step (θF t) η) (n : ℕ) :
    U.loss (θF n) ≤ U.loss (θF 0)
      - ∑ t ∈ Finset.range n,
          (η * U.alignment (θF t) - η ^ 2 * U.curvature (θF t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstepn : U.loss (θF (n + 1)) = U.loss (U.step (θF n) η) := by
      rw [hstep n]
    have hm := U.majorizes (θF n) η hη
    rw [hstepn, Finset.sum_range_succ]
    linarith

/-- Оценка простой сжатой траектории: когда точная
траектория `θF` следует шагам мажоризатора и КАЖДАЯ сохранённая
итерата сжата (`hstore`), штраф оплачивается на КАЖДОМ шаге —
`2·L_lip·ε_q` за шаг, ЛИНЕЙНО по горизонту. -/
theorem plain_compressed_trajectory (P : CompressedParams Θ)
    (θF : ℕ → Θ) (η : ℝ) (hη : 0 ≤ η)
    (hstepF : ∀ t : ℕ, θF (t + 1) = P.carrier.step (θF t) η)
    (θq : ℕ → Θ) (hstore : ∀ t : ℕ, θq t = P.compress (θF t))
    (n : ℕ) :
    P.carrier.loss (θq n) ≤ P.carrier.loss (θq 0)
      - ∑ t ∈ Finset.range n,
          (η * P.carrier.alignment (θF t)
            - η ^ 2 * P.carrier.curvature (θF t))
      + 2 * P.lip * P.eps_q * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstoren : P.carrier.loss (θq (n + 1))
        = P.carrier.loss (P.compress (P.carrier.step (θF n) η)) := by
      rw [hstore (n + 1), hstepF n]
    have hstoren0 : P.carrier.loss (θq n)
        = P.carrier.loss (P.compress (θF n)) := by
      rw [hstore n]
    have hm := CompressedParams.compressed_safe_step P (θF n) η hη
    rw [hstoren, Finset.sum_range_succ]
    rw [hstoren0] at ih
    have hcast : ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) := by norm_num
    rw [hcast]
    linarith

/-- Тень конца EF в `dist2`: если сжатая итерата
отклоняется от полной по тождеству
`xC n − xF n = η•(e n − e 0)` и остаток несёт барьер
`nrm2 (e t) ≤ B` (конкретизируемый ДОКАЗАННЫМ
`Hagi.Unified.ThrComp.thrComp_barrier`), смещение параметров
не превосходит `2·η·√B` — ПОСТОЯННО по горизонту `n`. -/
theorem ef_shadow_dist2 (η : ℝ) (hη : 0 ≤ η)
    (e : ℕ → k → ℝ) (B : ℝ) (hB : ∀ t : ℕ, nrm2 (e t) ≤ B)
    (xC xF : ℕ → k → ℝ)
    (hshadow : ∀ n : ℕ, xC n - xF n = η • (e n - e 0)) (n : ℕ) :
    dist2 (xC n) (xF n) ≤ 2 * η * Real.sqrt B := by
  have hnrm : ∑ i, ((η : ℝ) • (e n - e 0)) i ^ 2
      = η ^ 2 * nrm2 (e n - e 0) :=
    Hagi.Unified.ThrComp.nrm2_smul (k := k) η (e n - e 0)
  have hcoord : ∀ i : k, (e n i - e 0 i) ^ 2
      ≤ 2 * (e n i) ^ 2 + 2 * (e 0 i) ^ 2 := by
    intro i
    nlinarith [sq_nonneg (e n i + e 0 i)]
  have hn0 : (0:ℝ) ≤ nrm2 (e n - e 0) := by
    unfold nrm2
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum : nrm2 (e n - e 0) ≤ 4 * B := by
    have h1 : nrm2 (e n - e 0)
        ≤ ∑ i, (2 * (e n i) ^ 2 + 2 * (e 0 i) ^ 2) :=
      Finset.sum_le_sum fun i _ => hcoord i
    have h2 : ∑ i, (2 * (e n i) ^ 2 + 2 * (e 0 i) ^ 2)
        = 2 * nrm2 (e n) + 2 * nrm2 (e 0) := by
      unfold nrm2
      rw [Finset.sum_add_distrib]
      simp [Finset.mul_sum]
    have h3 : 2 * nrm2 (e n) + 2 * nrm2 (e 0) ≤ 4 * B := by
      nlinarith [hB n, hB 0]
    linarith [h1, h2, h3]
  have hnn : (0:ℝ) ≤ 4 * B := by nlinarith [hB n, hn0]
  have hfour : Real.sqrt (4 * B) = 2 * Real.sqrt B := by
    have h := Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4) B
    rw [h]; norm_num
  have hfinal : Real.sqrt (η ^ 2 * nrm2 (e n - e 0))
      ≤ Real.sqrt (η ^ 2 * (4 * B)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsplit : Real.sqrt (η ^ 2 * (4 * B))
      = η * (2 * Real.sqrt B) := by
    rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hη, hfour]
  unfold dist2
  rw [show ∑ i, (xC n i - xF n i) ^ 2
      = ∑ i, ((η : ℝ) • (e n - e 0)) i ^ 2 from
    Finset.sum_congr rfl fun i _ => by
      rw [show xC n i - xF n i = (xC n - xF n) i from rfl, hshadow n]]
  calc Real.sqrt (∑ i, ((η : ℝ) • (e n - e 0)) i ^ 2)
      = Real.sqrt (η ^ 2 * nrm2 (e n - e 0)) := by rw [hnrm]
    _ ≤ Real.sqrt (η ^ 2 * (4 * B)) := hfinal
    _ = 2 * η * Real.sqrt B := by rw [hsplit]; ring

/-- Оценка сжатого шага EF: с обратной связью по ошибке липшицево
транспортирование оплачивается только на КОНЦАХ — полный штраф равен
`L_lip·2·η·√B`, ПОСТОЯННЫЙ по горизонту (точное тождество
тени, цитируемое как посылка `hshadow`; `hdist` конкретизирует
абстрактное расстояние через `dist2`). -/
theorem ef_compressed_step_bound
    (P : CompressedParams (k → ℝ))
    (hdist : ∀ x y : k → ℝ, P.dist x y ≤ dist2 x y)
    (η : ℝ) (hη : 0 ≤ η)
    (θF : ℕ → k → ℝ)
    (hstepF : ∀ t : ℕ, θF (t + 1) = P.carrier.step (θF t) η)
    (xC : ℕ → k → ℝ) (e : ℕ → k → ℝ)
    (hshadow : ∀ n : ℕ, xC n - θF n = η • (e n - e 0))
    (B : ℝ) (hB : ∀ t : ℕ, nrm2 (e t) ≤ B) (n : ℕ) :
    P.carrier.loss (xC n) ≤ P.carrier.loss (θF 0)
      - ∑ t ∈ Finset.range n,
          (η * P.carrier.alignment (θF t)
            - η ^ 2 * P.carrier.curvature (θF t))
      + P.lip * (2 * η * Real.sqrt B) := by
  have htele := full_step_telescope P.carrier θF η hη hstepF n
  have hd : P.dist (xC n) (θF n) ≤ 2 * η * Real.sqrt B :=
    le_trans (hdist (xC n) (θF n))
      (ef_shadow_dist2 η hη e B hB xC θF hshadow n)
  have htr := P.transport (xC n) (θF n)
  have hpen : P.lip * P.dist (xC n) (θF n)
      ≤ P.lip * (2 * η * Real.sqrt B) :=
    mul_le_mul_of_nonneg_left hd P.lip_nonneg
  linarith

/-- Количественное сравнение штрафов EF и простого (абстрактная форма):
когда смещение тени концов `2·η·√B` помещается в `n`
бюджетов ошибки на шаг `ε_q·n`, штраф EF ниже штрафа простого
сжатия — абстрактное пересечение. -/
theorem ef_penalty_le_plain (P : CompressedParams Θ)
    (η B : ℝ) (n : ℕ)
    (hcrossover : 2 * η * Real.sqrt B ≤ P.eps_q * (n : ℝ)) :
    P.lip * (2 * η * Real.sqrt B)
      ≤ 2 * P.lip * P.eps_q * (n : ℝ) := by
  have h3 : P.lip * (2 * η * Real.sqrt B)
      ≤ P.lip * (P.eps_q * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hcrossover P.lip_nonneg
  have h5 : P.lip * (P.eps_q * (n : ℝ)) + P.lip * (P.eps_q * (n : ℝ))
      = 2 * P.lip * P.eps_q * (n : ℝ) := by ring
  have hge : (0:ℝ) ≤ P.lip * (P.eps_q * (n : ℝ)) :=
    mul_nonneg P.lip_nonneg
      (mul_nonneg P.eps_nonneg (Nat.cast_nonneg n))
  linarith [h3, h5, hge]

/-- КОНКРЕТИЗИРОВАННОЕ пересечение (EF побеждает простое, обе константы —
теоремы): при абсолютном барьере остатка порогового компрессора
`B = card·τ²` (`Hagi.Unified.ThrComp.thrComp_barrier`) и троичном
бюджете `ε_q = √card·s/2`
(`ternaryCompress_l2_le`) множители `√card` сокращаются, и штраф
EF побеждает штраф простого троичного ровно когда
`2·η·τ ≤ (s/2)·n` — половина шага троичной сетки на шаг против
барьера остатка на шаг. -/
theorem ef_crossover_ternary_thr (P : CompressedParams (k → ℝ))
    (hcard : (Fintype.card k : ℝ) ≠ 0) (η τ s : ℝ)
    (hτ : 0 < τ) (hs : 0 < s) (n : ℕ)
    (hcrossover : 2 * η * τ ≤ (s / 2) * (n : ℝ)) :
    P.lip * (2 * η * Real.sqrt ((Fintype.card k : ℝ) * τ ^ 2))
      ≤ P.lip * (Real.sqrt ((Fintype.card k : ℝ)) * (s / 2))
          * (n : ℝ) := by
  have hcardpos : (0:ℝ) < Fintype.card k := by positivity
  have hsq : Real.sqrt ((Fintype.card k : ℝ) * τ ^ 2)
      = Real.sqrt ((Fintype.card k : ℝ)) * τ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hτ.le]
  rw [hsq]
  have hl : (0:ℝ) ≤ P.lip * Real.sqrt ((Fintype.card k : ℝ)) :=
    mul_nonneg P.lip_nonneg (Real.sqrt_nonneg _)
  calc P.lip * (2 * η * (Real.sqrt ((Fintype.card k : ℝ)) * τ))
      = P.lip * Real.sqrt ((Fintype.card k : ℝ)) * (2 * η * τ) := by
        ring
    _ ≤ P.lip * Real.sqrt ((Fintype.card k : ℝ))
        * ((s / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hcrossover hl
    _ = P.lip * (Real.sqrt ((Fintype.card k : ℝ)) * (s / 2))
        * (n : ℝ) := by
        ring

end Hagi.Theory.CompressedSafeStep


/-! ## Confinement — PL confinement geometry (ns Hagi.Theory.Confinement preserved) -/

/-!
# Ограниченность для динамики безопасного шага

Безопасный шаг, который (слабо) уменьшает loss, удерживает всю
траекторию внутри начального подуровня; если этот подуровень
ограничен (коэртивность), траектория ОГРАНИЧЕНА шаром — и
на шаре неравенство PL с запасом (`Hagi.Model.CEMarginPL.margin_pl_ball`,
μ = `muBall a B = a²·e^{−a·B}/8`) применимо в каждой итерате, превращая
PL на шаре в режим PL, глобальный на подуровне, с геометрической
скоростью `(1 − μ/L)^T`.

## Две половины, собранные здесь

* МОНОТОННОСТЬ (`sublevel_confinement`, `universal_safeStep_confinement`,
   `plStep_nonincreasing`): любая динамика с `f (s θ) ≤ f θ` остаётся в
   `{x | f x ≤ f θ₀}` — факт одной индукции.  Для цепочки CE
  монотонное отображение — универсальный безопасный шаг (`Theory.CEChain.safeStepMap`,
  спуск `A²/4C ≥ 0` из `universal_descent`); для градиентных шагов это
  лемма спуска только из гладкости.
* КОЭРТИВНОСТЬ (`ceReg_sublevel_bounded`, `ceReg_safe_step_confinement`):
  ограниченность подуровня.  Для ридж-целевой функции `ceReg`
  (λ > 0) она ВЫВЕДЕНА из `ceReg_coerce` с явным
  радиусом `√(2·ceReg θ₀/λ)`; для общей целевой функции это посылка.

## Теорема о скорости

`safe_step_margin_pl_rate` — это `Hagi.Model.CEMarginPL.margin_pl_convergence`
с разряженной посылкой ограниченности h_conf: итераты гладкого
градиентного шага остаются в θ₀-подуровне (монотонность), подуровень
лежит в шаре `‖x‖ ≤ B` (посылка коэртивности `h_bounded`),
поэтому PL на шаре применим в каждой итерате, и геометрическая скорость
следует.

## Ограничения (что действительно остаётся посылкой)

- Подуровни нерегуляризованного CE НЕОГРАНИЧЕНЫ (сдвиг логитов): для
   строго убывающей `scalarCE a` подуровень `θ₀` — это луч
   `[θ₀, ∞)`, а приращения plStep `(2/a)·ρ` положительны, поэтому
   траектория уходит в +∞, когда loss → 0.  Ограниченность шаром там
  ЛОЖНА, а не просто недоказана; нерегуляризованная скорость с запасом
  сохраняет свою посылку о шаре (`ce_global_convergence_margin` остаётся SSOT).
   Скалярная конкретизация `h_bounded` для `scalarCE` была бы
  неудовлетворяемой (пустой) — намеренно не сформулирована.
- Константа PL привязана к шару (`muBall a B`, убывает по `a·B`);
   условие запаса — зависящая от данных посылка, а не выводится.
- Строго убывающие безопасные шаги требуют `A > 0` (мажоризатор);
  ограниченность использует лишь слабое неравенство (подуровни — множества `≤`).
-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.Confinement

/-! ## Monotone dynamics stay in the start sublevel -/

/-- Индукция ограниченности: если каждый шаг слабо уменьшает
loss, то каждая итерата остаётся в множестве подуровня начальной
точки.  Весь механизм — это; всё остальное —
получение монотонности и ограничение подуровня. -/
theorem sublevel_confinement {Θ : Type} (s : Θ → Θ) (f : Θ → ℝ)
    (hmono : ∀ θ, f (s θ) ≤ f θ) (θ₀ : Θ) (t : ℕ) :
    f (s^[t] θ₀) ≤ f θ₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hmono _) ih

/-- При множестве подуровня `{x | f x ≤ f θ₀}`, содержащемся в шаре
(посылка коэртивности, центр поглощён в `f`/сдвиг нормы),
монотонная траектория ОГРАНИЧЕНА этим шаром. -/
theorem ball_confinement_of_sublevel {E : Type} [NormedAddCommGroup E]
    (s : E → E) (f : E → ℝ) (hmono : ∀ θ, f (s θ) ≤ f θ)
    (θ₀ : E) (R' : ℝ) (t : ℕ)
    (h_bounded : ∀ x : E, f x ≤ f θ₀ → ‖x‖ ≤ R') :
    ‖s^[t] θ₀‖ ≤ R' :=
  h_bounded _ (sublevel_confinement s f hmono θ₀ t)

/-! ## The CE-chain universal safe step is monotone -/

/-- Отображение безопасного шага для `UniversalSafeStep`: каждая точка переходит в
своё обновление безопасного шага `U.step θ (universalStepSize U θ)`. -/
noncomputable def safeStepMap {Θ : Type} (U : Theory.CEChain.UniversalSafeStep Θ) :
    Θ → Θ :=
  fun θ => U.step θ (Theory.CEChain.universalStepSize U θ)

/-- Монотонность универсального безопасного шага в одной точке (неравенство
`universal_descent` с `universalDrop ≥ 0`). -/
private theorem universal_safeStep_mono {Θ : Type}
    (U : Theory.CEChain.UniversalSafeStep Θ)
    (hC : ∀ θ : Θ, 0 < U.curvature θ) (θ : Θ) :
    U.loss (safeStepMap U θ) ≤ U.loss θ := by
  have hd := Theory.CEChain.universal_descent U θ (hC θ)
  have hdnn : (0:ℝ) ≤ Theory.CEChain.universalDrop U θ := by
    rw [Theory.CEChain.universalDrop]
    exact div_nonneg (sq_nonneg _)
      (le_of_lt (mul_pos (by norm_num : (0:ℝ) < 4) (hC θ)))
  unfold safeStepMap
  linarith

/-- При положительной кривизне универсальный безопасный шаг слабо уменьшает
loss (`universal_descent` с `universalDrop ≥ 0`), поэтому цепочка
CE (экземпляры с одной выборкой / батчем / гейтом из
`Theory.CEChain.UniversalSafeStep`) — монотонная динамика, и её
траектории остаются в начальном подуровне. -/
theorem universal_safeStep_confinement {Θ : Type}
    (U : Theory.CEChain.UniversalSafeStep Θ)
    (hC : ∀ θ : Θ, 0 < U.curvature θ) (θ₀ : Θ) (t : ℕ) :
    U.loss ((safeStepMap U)^[t] θ₀) ≤ U.loss θ₀ :=
  sublevel_confinement (safeStepMap U) U.loss
    (universal_safeStep_mono U hC) θ₀ t

/-- Версия с шаром: траектория безопасных шагов цепочки CE ограничена, как только
начальный подуровень ограничен (посылка коэртивности).  Для
ридж-CE эта посылка ВЫВЕДЕНА (`ceReg_safe_step_confinement`). -/
theorem universal_safeStep_ball_confinement {Θ : Type} [NormedAddCommGroup Θ]
    (U : Theory.CEChain.UniversalSafeStep Θ)
    (hC : ∀ θ : Θ, 0 < U.curvature θ) (θ₀ : Θ) (R' : ℝ) (t : ℕ)
    (h_bounded : ∀ x : Θ, U.loss x ≤ U.loss θ₀ → ‖x‖ ≤ R') :
    ‖(safeStepMap U)^[t] θ₀‖ ≤ R' :=
  ball_confinement_of_sublevel (safeStepMap U) U.loss
    (universal_safeStep_mono U hC) θ₀ R' t h_bounded

/-! ## The gradient step is monotone (smoothness alone) -/

open scoped InnerProductSpace in
/-- Лемма спуска, PL не нужен: для `L`-гладкой целевой функции (во
форме скалярного произведения) градиентный шаг `plStep` слабо уменьшает
loss.  Это ключ монотонности, разряжающий посылку ограниченности
в `margin_pl_convergence` ниже; ядро доказательства — половина
гладкости из `Hagi.Model.CEMarginPL.pl_descent_step_at`. -/
theorem plStep_nonincreasing {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L : ℝ) (θ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    f (Model.CEGlobalConvergence.plStep grad L θ) ≤ f θ := by
  rw [Model.CEGlobalConvergence.plStep]
  have hstep := h_smooth θ (θ - (1 / L) • grad θ)
  have hin : ⟪grad θ, θ - (1 / L) • grad θ - θ⟫_ℝ
      = -(1 / L) * ‖grad θ‖ ^ 2 := by
    rw [show θ - (1 / L) • grad θ - θ = -(1 / L) • grad θ by module,
      inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hin] at hstep
  have hcoef : L / 2 * ((1 / L) ^ 2 * ‖grad θ‖ ^ 2)
      = ‖grad θ‖ ^ 2 / (2 * L) := by field_simp
  have hnorm : ‖θ - (1 / L) • grad θ - θ‖ ^ 2
      = (1 / L) ^ 2 * ‖grad θ‖ ^ 2 := by
    rw [show θ - (1 / L) • grad θ - θ = -(1 / L) • grad θ by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    ring
  rw [hnorm, hcoef] at hstep
  have hXY : f θ + -(1 / L) * ‖grad θ‖ ^ 2 + ‖grad θ‖ ^ 2 / (2 * L)
      = f θ - ‖grad θ‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  rw [hXY] at hstep
  have hpos : (0:ℝ) ≤ ‖grad θ‖ ^ 2 / (2 * L) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-! ## The rate theorem: confinement discharges the ball premise -/

open scoped InnerProductSpace in
/-- ТЕОРЕМА О СКОРОСТИ.  `margin_pl_convergence` с посылкой
ограниченности h_conf, ЗАМЕНЁННОЙ на вывод: градиентный
шаг монотонен только из гладкости (`plStep_nonincreasing`), монотонная
траектория остаётся в θ₀-подуровне (`sublevel_confinement`),
а посылка коэртивности `h_bounded` (множество подуровня `θ₀` лежит
в шаре `‖x‖ ≤ B`, на котором выполняется PL) ограничивает каждую итерату шаром —
поэтому PL на шаре применим вдоль всей траектории,
и невязка loss сжимается геометрически со скоростью `1 − μ/L`.

Ограничения: `h_bounded` ВЫВЕДЕНА для коэртивных целевых функций (ридж-CE,
`ceReg_safe_step_confinement` ниже, радиус `√(2·ceReg θ₀/λ)`) и является
зависящей от данных посылкой для нерегуляризованного CE, чьи множества
подуровня неограничены (сдвиг логитов — см. докстринг модуля). -/
theorem safe_step_margin_pl_rate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L μ fstar B : ℝ) (hL : 0 < L) (hμL : μ ≤ L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_floor : ∀ x : E, fstar ≤ f x)
    (h_pl_ball : ∀ x : E, ‖x‖ ≤ B → 2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2)
    (θ₀ : E) (T : ℕ)
    (h_bounded : ∀ x : E, f x ≤ f θ₀ → ‖x‖ ≤ B) :
    f ((Model.CEGlobalConvergence.plStep grad L)^[T] θ₀) - fstar
      ≤ (1 - μ / L) ^ T * (f θ₀ - fstar) := by
  have hmono : ∀ θ, f (Model.CEGlobalConvergence.plStep grad L θ) ≤ f θ :=
    fun θ => plStep_nonincreasing f grad L θ hL h_smooth
  exact Model.CEMarginPL.margin_pl_convergence f grad L μ fstar B hL hμL
    h_smooth h_floor h_pl_ball θ₀ T
    (fun t _ => ball_confinement_of_sublevel _ f hmono θ₀ B t h_bounded)

/-! ## The ridge case: coercivity derived -/

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}

/-- Теорема об ограниченности подуровня для ридж-целевой функции, выведенная
из коэртивности (`ceReg_coerce`): `ceReg ≥ (λ/2)‖θ‖²`, поэтому любая
точка ниже `c` имеет `‖θ‖ ≤ √(2·c/λ)`.  Отдельное извлечение
оценки, которую `ceReg_attains` использует внутри, здесь потребляемое для
ограниченности, а не для достижимости. -/
theorem ceReg_sublevel_bounded (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (hlam : 0 < lam) (θ : EuclideanSpace ℝ (Fin d)) {c : ℝ}
    (hle : Model.CEGlobalConvergence.ceReg X t lam θ ≤ c) :
    ‖θ‖ ≤ Real.sqrt (2 * c / lam) := by
  have h := Model.CEGlobalConvergence.ceReg_coerce X t lam hlam.le θ
  have hnn : (0:ℝ) ≤ lam / 2 * ‖θ‖ ^ 2 :=
    mul_nonneg (div_nonneg hlam.le (by norm_num)) (by positivity)
  have hc : (0:ℝ) ≤ c := by linarith [h.trans hle, hnn]
  refine (Real.le_sqrt (norm_nonneg θ)
    (div_nonneg (by linarith) hlam.le)).2 ?_
  rw [le_div_iff₀ hlam, mul_comm]
  have h5 := h.trans hle
  have heq : lam * ‖θ‖ ^ 2 = 2 * (lam / 2 * ‖θ‖ ^ 2) := by ring
  linarith

/-- ВЫВЕДЕННАЯ ОГРАНИЧЕННОСТЬ для случая риджа: любая динамика безопасных шагов на
ридж-CE (λ > 0) — в частности каждый экземпляр `UniversalSafeStep`
из `Theory.CEChain` с loss `ceReg` — ограничена шаром
радиуса `√(2·ceReg θ₀/λ)` без посылки ограниченности.
Это свидетель непустоты для класса посылок `h_bounded` в
`safe_step_margin_pl_rate`. -/
theorem ceReg_safe_step_confinement (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (hlam : 0 < lam) (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hmono : ∀ θ, Model.CEGlobalConvergence.ceReg X t lam (s θ)
      ≤ Model.CEGlobalConvergence.ceReg X t lam θ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) :
    ‖s^[τ] θ₀‖ ≤
      Real.sqrt (2 * Model.CEGlobalConvergence.ceReg X t lam θ₀ / lam) :=
  ball_confinement_of_sublevel s (Model.CEGlobalConvergence.ceReg X t lam)
    hmono θ₀ _ τ
    (fun x hx => ceReg_sublevel_bounded X t lam hlam x hx)

end Hagi.Theory.Confinement

