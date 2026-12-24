/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.System.ModeState
import Hagi.Research.LinearCone
import Hagi.Research.GrowthBridge
import Hagi.Step.SafeQPStep
import Hagi.Math.Foundations.Telescope
import Hagi.Unified.CertifiedLoop

/-!
Карантин (происхождение): архивный исследовательский код вне сборки по умолчанию; не живой код.

# R111: MasterHAGI — УСЛОВНЫЙ капстоун: единый сертифицированный
# инвариант, собранный из существующих частей

Требование аудита §15-VII: ОДНА композиционная теорема, собирающая
сертифицированные части в единый условный инвариант
`CertifiedHAGIInvariant`. Этот модуль НЕ добавляет новой математики:
каждая приведённая ниже посылка — точная (именованная) гипотеза
цитируемой существующей теоремы, а доказательства — композиции этих
теорем плюс честная телескопическая/мостовая алгебра.

## Цепочка аудита, посылка за посылкой (ИСТОЧНИК → посылка)

* **Безопасность** — `Hagi/Step/SafeQPStep` (R105) `safeqp_eta_max`:
  окно леммы о спуске для отдельных областей
  `η ≤ min(1, ⨅_i 2m_i/(L_i‖d*‖²))` держит КАЖДУЮ защищённую
  область в её бюджете (ΔL_i ≤ ε_i); агрегировано в оценку
  расхода риска модулем `Hagi/Generalization/ModeState` (R109)
  `safeqp_risk_bound_compose` (сумма по областям = приращение риска,
  связь h_sumdL).
* **Прогресс** — `Hagi/System/GrowthState` (R91)
  `growth_cycle_potential` / `certificate_sound` (чьё
  представление в вещественных переменных — `Hagi/Research/Legacy/TopLevel.lean`
  `top_level_cycle_bound`, R88): закон потенциала макро-цикла
  Φ(compress∘joint∘merge∘grow S) ≤ Φ(S) − decrease + riskSpend.
* **Обновление / рост** — `Hagi/Growth/FrontierScaling` (R107)
  `sustained_geometric_growth_from_production`: инвариант конуса
  D_t ≥ (α/γ)C_t ВЫВЕДЕН из динамики продукции
  D_{t+1} ≥ ρD_t + βC_t − ξ_t, дающей гейт, откуда
  C_T ≥ C₀(1+α)^T БЕЗ свободного h_emp_frontier_scaling.
* **Обобщение** — `Hagi/Generalization/ModeState` (R109)
  `generalization_safe_step`: Φ_HAGI убывает на сертифицированную
  величину подгонки минус λ·(расход риска) минус ν·ε_Q (допуск
  пробы ε_Q — чистая телеметрия, h_emp_G).
* **Бюджет** — `Hagi/System/GrowthState` (R91)
  `budget_account`: составной бюджет РОВНО равен начальному
  бюджету минус объявленный budgetSpend; телескопически по T
  циклам.
* **Вероятность** — `Hagi/Probability/ConditionalSuccess`
  (R95) `exp_growth_prob_form` / `Hagi/Dynamics/WallClockTakeoff`
  (R110) `wallclock_rate_from_cone`: при постоянной цене цикла по
  времени τ и оценке снизу числа успехов
  Σs_t ≥ p₀T − Δ (форма гипотезы концентрации R95) оценка
  способности принимает явную экспоненциальную форму
  C_T ≥ C₀·exp(k_eff·W − ln(1+α)·Δ), k_eff = p₀ln(1+α)/τ.

## Инвентарь h_emp (что остаётся измеренным и почему)

Капстоун не скрывает НИЧЕГО сверх того, что уже объявляют
источники: h_emp_grow (спуск в невыпуклом обучении — теоремы
обучения нет), h_emp_merge (выполняется адаптером Concat, R88,
но остаётся измеренным законом стадии), h_emp_smooth (энергия
Липшица), h_emp_dist/h_emp_lip (троичное искажение /
кривизна), h_emp_G (телеметрия проб), динамика R107
(h_dyn/hβ — измерима по телеметрии Diversity/GapLaw), гипотезы
независимости/оценки снизу p из R95 и посылка чистого эффекта
цикла h_net (сертифицированное убывание стадии покрывает взвешенный
на λ риск и взвешенный на ν зазор пробы). Это НЕ выводится из реального
рантайма: модуль — УСЛОВНЫЙ сертификат ЦИКЛА при измеренных посылках.

## Двухуровневая композиция (пункт задачи 5)

`MasterHAGICore` (один цикл: прогресс + бюджет + обобщение, связка
R91+R109, где `CorePremises` именует точные гипотезы
источников) + `MasterHAGI` (горизонт: добавляет безопасность R105,
обновление R107, телескопию) + `MasterHAGI_wallclock` /
`MasterHAGI_probability` (формы концентрации R110/R95).

АУДИТ 2026-10-04 (дисциплина h_emp_): посылки роста здесь
(h_step, h_gain_prod, h_dyn, h_C_cap, hβ) и конъюнкты
моделирования CorePremises (законы стадий, окна Липшица)
ЭМПИРИЧЕСКИ — без префикса h_emp_ они остались ради исторической
совместимости с теоремами-источниками. Форма с усечением по
горизонту и именами h_emp_ — это
`Hagi/Research/Legacy/MasterHAGITrunc.lean` (`MasterHAGI_trunc`,
`masterhagi_growth_witness`); канонический путь —
`Hagi.Unified.CertifiedLoop.certified_loop`.
-/

open Real Finset InnerProductSpace MeasureTheory ProbabilityTheory

namespace Hagi.Unified
open Hagi.Foundations

section MasterHAGI

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ## Единый инвариант (целевая форма аудита) -/

/-- **Условный инвариант-капстоун** на горизонте T — пять
конъюнктов на вещественных последовательностях-носителях цикла:

* `risk_bound` — безопасность: приращение защищённого риска
  (кумулятивного забывания) за T циклов не превосходит суммы
  бюджетов SafeQP по циклам и областям ε (R105, агрегировано).
* `phi_bound` — прогресс+обобщение: Φ_HAGI (потенциал R91,
  расширенный штрафом проб из R109) не растёт на горизонте.
  horizon.
* `capability_growth` — рост: канал способности растёт с
  сертифицированной геометрической скоростью (выведенный взлёт R107).
* `budget_respected` — бюджет: счёт ТОЧЕН
  (`budget T = budget 0 − Σ spend`) и остаётся неотрицательным.
* `gen_floor` — пол обобщения: скаляризованная проба
  Qgen остаётся выше явного пола
  Q_target − (Φ_HAGI(0) − E_min)/ν.

Носители-последовательности: `risk` (protectedRisk), `phi` (Φ_HAGI),
`cap` (канал способности), `budget`/`spend` (счёт вычислений),
`genq` (Qgen), `epsReg` (суммы бюджетов SafeQP по циклам), `alpha`
(сертифицированная скорость роста), `Qfloor` (явный пол
пробы). -/
structure CertifiedHAGIInvariant (T : ℕ)
    (risk phi cap budget spend genq epsReg : ℕ → ℝ)
    (alpha Qfloor : ℝ) : Prop where
  /-- Безопасность: кумулятивное забывание ограничено бюджетами SafeQP
  по областям, телескопически по горизонту. -/
  risk_bound : risk T - risk 0 ≤ ∑ t ∈ Finset.range T, epsReg t
  /-- Прогресс + обобщение: Φ_HAGI не возрастает. -/
  phi_bound : phi T ≤ phi 0
  /-- Рост: выведенный устойчивый взлёт (R107). -/
  capability_growth : cap 0 * (1 + alpha) ^ T ≤ cap T
  /-- Бюджет: точный счёт и неотрицательность. -/
  budget_respected :
    budget T = budget 0 - ∑ t ∈ Finset.range T, spend t ∧ 0 ≤ budget T
  /-- Пол обобщения: Qgen остаётся выше Qfloor. -/
  gen_floor : Qfloor ≤ genq T

/-! ## Набор посылок одного цикла (именованы для трассируемости) -/

/-- **Посылки одного цикла для капстоуна** — каждый конъюнкт
есть ТОЧНАЯ гипотеза цитируемой теоремы-источника,
подставленная в состояние до цикла `S` и состояние после цикла
`S'`:

* конъюнкты 1–13: `growth_cycle_potential` / `certificate_sound`
  (R91, `Hagi/System/GrowthState`): знак зазора, измеренные
  законы стадий (h_emp_grow, h_emp_merge, h_emp_smooth,
  h_emp_dist, h_emp_lip), окно SafeQP (hL, heta, heta0,
  hdescent) и константы сжатия (hkappa, hs, hdn);
* конъюнкт 14 (h_cycle): связь ПОЛНОГО перехода (аудит v8,
  §2.3) — `S'` ЕСТЬ составной цикл
  `compress(joint(merge(grow S)))` как РАВЕНСТВО записи ЦЕЛИКОМ
  (все поля: params, energy, capability, experts, telemetry),
  плюс `S'.gen = S.gen`. Это определительная связка, а не новое
  допущение: поля композиции по построению суть измеренные выходы
  стадий (R91). Это закрывает старую дыру «верный учёт,
  произвольные capability/params», где связь по трём носителям
  оставляла `params` несвязанным (`params := params - eta • stepDir`
  шага joint не отражалось в траекториях свидетеля);

* конъюнкт 15: допуск пробы `generalization_safe_step` из R109
  (h_emp_G, ИЗМЕРЕННАЯ телеметрия ε_Q). -/
def CorePremises (S S' : GenState X) (epsQ : ℝ) (w : Fin 5 → ℝ) : Prop :=
  0 ≤ S.toGrowthState.gap
  ∧ S.toGrowthState.effects.growEnergy
      ≤ S.toGrowthState.energy - S.toGrowthState.effects.growGain
  ∧ S.toGrowthState.effects.mergeEnergy
      ≤ S.toGrowthState.effects.growEnergy - S.toGrowthState.gap
  ∧ 0 < S.toGrowthState.sp.L
  ∧ S.toGrowthState.sp.eta ≤ 1 / S.toGrowthState.sp.L
  ∧ 0 ≤ S.toGrowthState.sp.eta
  ∧ ‖S.toGrowthState.stepDir‖ ^ 2
      ≤ ⟪S.toGrowthState.grad, S.toGrowthState.stepDir⟫_ℝ
  ∧ S.toGrowthState.effects.jointEnergy
      ≤ S.toGrowthState.effects.mergeEnergy
        - S.toGrowthState.sp.eta * ⟪S.toGrowthState.grad, S.toGrowthState.stepDir⟫_ℝ
        + S.toGrowthState.sp.L * S.toGrowthState.sp.eta ^ 2
          * ‖S.toGrowthState.stepDir‖ ^ 2 / 2
  ∧ 0 ≤ S.toGrowthState.sp.kappa
  ∧ 0 ≤ S.toGrowthState.sp.s
  ∧ 0 ≤ S.toGrowthState.effects.quantErr
  ∧ S.toGrowthState.effects.quantErr ≤ 1 / 2
  ∧ S.toGrowthState.effects.compressEnergy - S.toGrowthState.effects.jointEnergy
      ≤ S.toGrowthState.sp.kappa * S.toGrowthState.sp.s * S.toGrowthState.effects.quantErr
  ∧ S'.toGrowthState = compress (joint (merge (grow S.toGrowthState)))
  ∧ (∀ i, Qvec S'.gen i ≤ Qvec S.gen i + epsQ)
  ∧ (Qgen S.gen w - epsQ ≤ Qgen S'.gen w)

/-! ## Уровень 1: композиция одного цикла (R91 + R109) -/

/-- **MasterHAGICore** — ОДИН цикл роста, сертифицированный условно:
при законах стадий R91 и допуске обобщения R109
(`CorePremises`) Φ_HAGI цикла убывает на убывание выданного
сертификата с точностью до честных членов ошибки
(λ·riskSpend + ν·ε_Q), а счёт вычислений РОВНО подчинён закону
budget_account (R91). Композиция:
`certificate_sound` (R91) даёт гипотезу подгонки для
`generalization_safe_step` (R109) (реальное убывание энергии
доминирует убывание сертификата — НЕ пересказывается) и её
гипотезу риска (приращение protectedRisk цикла ЕСТЬ объявленный riskSpend);
`budget_account` (R91) даёт бюджетный конъюнкт. -/

@[deprecated Hagi.Unified.CertifiedLoop.certified_loop]
theorem MasterHAGICore (S S' : GenState X) (lam nu Qtarget epsQ : ℝ)
    (w : Fin 5 → ℝ)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (h_epsQ : 0 ≤ epsQ)
    (hp : CorePremises S S' epsQ w) :
    hagiPotential S' lam nu Qtarget w
      ≤ hagiPotential S lam nu Qtarget w - (verify S.toGrowthState).decrease
        + lam * (verify S.toGrowthState).riskSpend + nu * epsQ
    ∧ S'.toGrowthState.budget
      = S.toGrowthState.budget - (verify S.toGrowthState).budgetSpend := by
  obtain ⟨hgap, h_emp_grow, h_emp_merge, hL, heta, heta0, hdescent,
    h_emp_smooth, hkappa, hs, hdn, h_emp_dist, h_emp_lip, heq, hgenq,
    h_emp_G⟩ := hp
  have hcE : S'.toGrowthState.energy
      = (compress (joint (merge (grow S.toGrowthState)))).energy := by
    rw [heq]
  have hcR : S'.toGrowthState.protectedRisk
      = (compress (joint (merge (grow S.toGrowthState)))).protectedRisk := by
    rw [heq]
  have hcB : S'.toGrowthState.budget
      = (compress (joint (merge (grow S.toGrowthState)))).budget := by
    rw [heq]
  -- R91: реальное убывание потенциала доминирует над сертификатом
  have hcs := certificate_sound S.toGrowthState hgap h_emp_grow h_emp_merge
    hL heta heta0 hdescent h_emp_smooth hkappa hs hdn h_emp_dist h_emp_lip
  have hp1 : potential (compress (joint (merge (grow S.toGrowthState))))
      = (compress (joint (merge (grow S.toGrowthState)))).energy
        + (compress (joint (merge (grow S.toGrowthState)))).protectedRisk := rfl
  have hp2 : potential S.toGrowthState
      = S.toGrowthState.energy + S.toGrowthState.protectedRisk := rfl
  have hrsc : (compress (joint (merge (grow S.toGrowthState)))).protectedRisk
      = S.toGrowthState.protectedRisk
        + (verify S.toGrowthState).riskSpend := by
    simp [verify, grow, merge, joint, compress]
    ring
  rw [hp1, hp2, hrsc] at hcs
  -- сертифицированное убывание энергии (выход R91 питает h_emp_fit из R109)
  have hcompE : (compress (joint (merge (grow S.toGrowthState)))).energy
      ≤ S.toGrowthState.energy - (verify S.toGrowthState).decrease := by
    linarith
  -- доказанный факт (из certificate_sound), не предпосылка —
  -- честное имя (h_emp_* резервируется для premise binders).
  have hfit_derived : S'.toGrowthState.energy
      ≤ S.toGrowthState.energy - (verify S.toGrowthState).decrease := by
    rw [hcE]; exact hcompE
  -- прирост риска и ЕСТЬ объявленный riskSpend (учёт R91)
  have h_risk : S'.toGrowthState.protectedRisk - S.toGrowthState.protectedRisk
      ≤ (verify S.toGrowthState).riskSpend := by
    rw [hcR, hrsc]
    ring_nf
    linarith
  refine ⟨generalization_safe_step S S' lam nu Qtarget w hlam hnu
    (verify S.toGrowthState).decrease epsQ (verify S.toGrowthState).riskSpend
    h_epsQ hfit_derived h_risk h_emp_G, ?_⟩
  rw [hcB]
  exact budget_account S.toGrowthState

/-! ## R116: связывание h_cycle на ПОЛНОМ состоянии -/

/-- **Уточнение цикла на полном состоянии** (R116, аудит §6):
конъюнкт h_cycle из `CorePremises` связывает только energy,
protectedRisk и budget — ему удовлетворяло `S'` с верным учётом,
но произвольными `capability`/`params`/`experts`. Честное уточнение —
РАВЕНСТВО ПОЛНОЙ записи: `S'` ЕСТЬ состояние составного цикла
(ВСЕ поля), вектор проб перенесён без изменений. Сторона рантайма
(реальное исполнение тензоров/оптимизатора, влекущее это равенство)
не формализована; равенство здесь — посылка. -/
def FullCycleRefinement (S S' : GenState X) (epsG : ℝ) : Prop :=
  S'.toGrowthState = compress (joint (merge (grow S.toGrowthState)))
  ∧ ∀ i, |Qvec S'.gen i - Qvec S.gen i| ≤ epsG

/-- Равенство полных состояний влечёт три равенства полей
старого конъюнкта h_cycle (energy/protectedRisk/budget) —
уточнение строго сильнее и закрывает дыру
«верный учёт, произвольная способность». -/
theorem full_cycle_field_eq {S S' : GenState X} {epsG : ℝ}
    (hfull : FullCycleRefinement S S' epsG) :
    S'.toGrowthState.energy
      = (compress (joint (merge (grow S.toGrowthState)))).energy
    ∧ S'.toGrowthState.protectedRisk
      = (compress (joint (merge (grow S.toGrowthState)))).protectedRisk
    ∧ S'.toGrowthState.budget
      = (compress (joint (merge (grow S.toGrowthState)))).budget := by
  obtain ⟨heq, _⟩ := hfull
  exact ⟨by rw [heq], by rw [heq], by rw [heq]⟩


/-! ## Telescoping helpers — делегация Foundations

Приватных копий нет; `telescope_le` / `telescope_sum_le` /
`telescope_sub_sum` разрешаются в `Hagi.Foundations` через
`open Hagi.Foundations` выше. -/

/-! ## Извлечение пола обобщения (вещественная алгебра) -/

/-- **От оценки Φ_HAGI к явному полу пробы**: при активном весе
штрафа ν > 0, оценке энергии снизу E_min и неотрицательном
защищённом риске оценка Φ_HAGI сверху Phibar вынуждает
скаляризованную пробу быть выше
Q_target − (Phibar − E_min)/ν — штраф max(0,·) может поглотить
не более (Phibar − E_min)/ν зазора. Отсюда берётся поле `gen_floor`
инварианта. -/
theorem hagi_gen_floor (S : GenState X) (lam nu Qtarget Phibar Emin : ℝ)
    (w : Fin 5 → ℝ)
    (hlam : 0 ≤ lam) (hnu : 0 < nu)
    (hEmin : Emin ≤ S.toGrowthState.energy)
    (hRnn : 0 ≤ S.toGrowthState.protectedRisk)
    (hphi : hagiPotential S lam nu Qtarget w ≤ Phibar) :
    Qtarget - (Phibar - Emin) / nu ≤ Qgen S.gen w := by
  have hm : Qtarget - Qgen S.gen w ≤ max 0 (Qtarget - Qgen S.gen w) :=
    le_max_right _ _
  have hpen : nu * max 0 (Qtarget - Qgen S.gen w)
      ≤ Phibar - S.toGrowthState.energy
        - lam * S.toGrowthState.protectedRisk := by
    have := hphi
    unfold hagiPotential Hagi.Foundations.hagiPotential at this
    linarith
  have hnu3 : nu * (Qtarget - Qgen S.gen w) ≤ Phibar - Emin := by
    calc nu * (Qtarget - Qgen S.gen w)
        ≤ nu * max 0 (Qtarget - Qgen S.gen w) :=
          mul_le_mul_of_nonneg_left hm hnu.le
      _ ≤ Phibar - Emin := by
          have : lam * S.toGrowthState.protectedRisk ≥ 0 :=
            mul_nonneg hlam hRnn
          linarith
  have hdiv : Qtarget - Qgen S.gen w ≤ (Phibar - Emin) / nu := by
    rw [le_div_iff₀ hnu, mul_comm]
    exact hnu3
  linarith

/-! ## Уровень 2: композиция горизонта (капстоун) -/

/-- **MasterHAGI** — условный капстоун: на горизонте T при
(i) `CorePremises` для каждого цикла (законы стадий R91 + допуск
пробы R109 + связь цикла), (ii) посылках безопасности SafeQP
по циклам (R105: выведенное окно и оценка спуска по областям,
агрегированные через `safeqp_risk_bound_compose` из R109
разложением риска по областям h_sumdL), (iii) посылке ЧИСТОГО
эффекта цикла h_net (сертифицированное убывание стадии покрывает
взвешенный на λ расход риска и взвешенный на ν зазор пробы),
(iv) платёжеспособности бюджета `h_budget0` и (v) посылках
динамики продукции R107 (каналы способности C, G, D, ξ —
честно: способность ВНЕ Φ в R91, поэтому семантика обновления
живёт на собственных последовательностях) выполнен ПОЛНЫЙ
пятикомпонентный инвариант `CertifiedHAGIInvariant` в точке T.

Условно на измеренных посылках (см. инвентарь h_emp в модульном
комментарии); их вывод из реального рантайма
не утверждается. -/

@[deprecated Hagi.Unified.CertifiedLoop.certified_loop]
theorem MasterHAGI {K : Type*} [Fintype K] [Nonempty K]
    (S : ℕ → GenState X) (lam nu Qtarget Emin : ℝ) (w : Fin 5 → ℝ)
    (hlam : 0 ≤ lam) (hnu : 0 < nu)
    (epsQ : ℕ → ℝ) (h_epsQ : ∀ t, 0 ≤ epsQ t)
    (T : ℕ)
    (g : ℕ → K → X) (dL eps L : ℕ → K → ℝ) (etaq : ℕ → ℝ)
    (hLq : ∀ t i, 0 < L t i) (hepsq : ∀ t i, 0 ≤ eps t i)
    (hetaq : ∀ t, 0 ≤ etaq t)
    (hd : ∀ t < T, (S t).toGrowthState.stepDir ≠ 0)
    (h_lipline : ∀ t < T, ∀ i, dL t i ≤ -etaq t
        * ⟪g t i, (S t).toGrowthState.stepDir⟫_ℝ
        + L t i * etaq t * etaq t * ‖(S t).toGrowthState.stepDir‖ ^ 2 / 2)
    (h_eta : ∀ t < T, etaq t
        ≤ safeqpEtaMax (g t) (eps t) (L t) (S t).toGrowthState.stepDir)
    (h_sumdL : ∀ t < T, (S (t + 1)).toGrowthState.protectedRisk
        = (S t).toGrowthState.protectedRisk + ∑ i, dL t i)
    (h_core : ∀ t < T, CorePremises (S t) (S (t + 1)) (epsQ t) w)
    (h_net : ∀ t < T, lam * (verify (S t).toGrowthState).riskSpend
        + nu * epsQ t ≤ (verify (S t).toGrowthState).decrease)
    (h_budget0 : ∑ t ∈ Finset.range T,
        (verify (S t).toGrowthState).budgetSpend
      ≤ (S 0).toGrowthState.budget)
    (h_risk_nn : ∀ t, 0 ≤ (S t).toGrowthState.protectedRisk)
    (h_Emin : Emin ≤ (S T).toGrowthState.energy)
    (C G D xi : ℕ → ℝ) (alpha gamma rho beta : ℝ)
    (hα : 0 < alpha) (hγ : 0 < gamma) (hρ : 0 ≤ rho)
    (hC0 : 0 < C 0) (h_cone0 : alpha / gamma * C 0 ≤ D 0)
    (h_step : ∀ t, C (t + 1) = C t + G t)
    (h_gain_prod : ∀ t, gamma * D t ≤ G t)
    (h_dyn : ∀ t, rho * D t + beta * C t - xi t ≤ D (t + 1))
    (h_C_cap : ∀ t, C (t + 1) ≤ (1 + alpha) * C t)
    (hβ : ∀ t, alpha / gamma * ((1 + alpha) - rho) + xi t / C t ≤ beta) :
    CertifiedHAGIInvariant T
      (fun t => (S t).toGrowthState.protectedRisk)
      (fun t => hagiPotential (S t) lam nu Qtarget w)
      C
      (fun t => (S t).toGrowthState.budget)
      (fun t => (verify (S t).toGrowthState).budgetSpend)
      (fun t => Qgen (S t).gen w)
      (fun t => ∑ i, eps t i)
      alpha
      (Qtarget - (hagiPotential (S 0) lam nu Qtarget w - Emin) / nu) := by
  -- ### Прогресс+gen+бюджет: композиция Core на цикл
  have hcore : ∀ t < T,
      hagiPotential (S (t + 1)) lam nu Qtarget w
        ≤ hagiPotential (S t) lam nu Qtarget w
          - (verify (S t).toGrowthState).decrease
          + lam * (verify (S t).toGrowthState).riskSpend + nu * epsQ t
      ∧ (S (t + 1)).toGrowthState.budget
        = (S t).toGrowthState.budget
          - (verify (S t).toGrowthState).budgetSpend :=
    fun t ht => MasterHAGICore (S t) (S (t + 1)) lam nu Qtarget (epsQ t) w
      hlam hnu.le (h_epsQ t) (h_core t ht)
  -- ### Телескоп Φ_HAGI (посылка сети поглощает стоимости)
  have hphi_step : ∀ t < T,
      hagiPotential (S (t + 1)) lam nu Qtarget w
        ≤ hagiPotential (S t) lam nu Qtarget w := by
    intro t ht
    have h := (hcore t ht).1
    exact le_trans h (by linarith [h_net t ht])
  have hphi_T : hagiPotential (S T) lam nu Qtarget w
      ≤ hagiPotential (S 0) lam nu Qtarget w :=
    telescope_le (f := fun t => hagiPotential (S t) lam nu Qtarget w) hphi_step
  -- ### Безопасность: бюджеты R105 по доменам, агрегированные (композиция R109)
  have hdLb : ∀ t < T, ∀ i, dL t i ≤ eps t i := by
    intro t ht i
    exact safeqp_eta_max (g t) (eps t) (L t) (S t).toGrowthState.stepDir
      (dL t) (etaq t) (hLq t) (hepsq t) (hetaq t) (hd t ht)
      (fun i => h_lipline t ht i) (h_eta t ht) i
  have hrisk_step : ∀ t < T,
      (S (t + 1)).toGrowthState.protectedRisk
        - (S t).toGrowthState.protectedRisk ≤ ∑ i, eps t i := by
    intro t ht
    exact safeqp_risk_bound_compose (S t) (S (t + 1)) (dL t) (eps t)
      (h_sumdL t ht) (hdLb t ht)
  -- ### Бюджет: точный учёт, свёрнутый телескопом
  have hbud_step : ∀ t < T, (S (t + 1)).toGrowthState.budget
      = (S t).toGrowthState.budget
        - (verify (S t).toGrowthState).budgetSpend :=
    fun t ht => (hcore t ht).2
  have hbud_T : (S T).toGrowthState.budget
      = (S 0).toGrowthState.budget
        - ∑ t ∈ Finset.range T, (verify (S t).toGrowthState).budgetSpend :=
    telescope_sub_sum
      (f := fun t => (S t).toGrowthState.budget)
      (c := fun t => (verify (S t).toGrowthState).budgetSpend) hbud_step
  -- ### Рост: выведенный взлёт R107
  have hcap := sustained_geometric_growth_from_production C G D xi alpha gamma rho beta
    hα hγ hρ hC0 h_cone0 h_step h_gain_prod h_dyn h_C_cap hβ T
  -- ### Нижняя граница gen: извлекаем из оценки Φ_HAGI
  have hfloor := hagi_gen_floor (S T) lam nu Qtarget
    (hagiPotential (S 0) lam nu Qtarget w) Emin w hlam hnu h_Emin
    (h_risk_nn T) hphi_T
  -- ### собираем инвариант
  refine ⟨?_, hphi_T, hcap, ⟨hbud_T, ?_⟩, hfloor⟩
  · exact telescope_sum_le
      (f := fun t => (S t).toGrowthState.protectedRisk)
      (c := fun t => ∑ i, eps t i) hrisk_step
  · linarith [h_budget0]

/-! ## Следствие для времени (композиция R110) -/

/-- **Мост гейт→множитель**: при семантике обновления
C_{t+1} = C_t + G_t с индикаторной последовательностью успехов
(s_t ≤ 1) и гейтом конуса α·C_t ≤ G_t на успехах закон
множителя по циклам C_{t+1} ≥ C_t·(1+α)^{s_t} из R110
`wallclock_rate_from_cone` выполнен — множитель равен (1+α) на
успехах (гейт) и нейтрален на неудачах. -/
theorem gate_success_multiplier (C G : ℕ → ℝ) (alpha : ℝ) (t : ℕ)
    (s : ℕ → ℕ)
    (hstep : C (t + 1) = C t + G t) (hG0 : 0 ≤ G t) (hs1 : s t ≤ 1)
    (hgate : s t = 1 → alpha * C t ≤ G t) :
    C t * (1 + alpha) ^ (s t) ≤ C (t + 1) := by
  have hs01 : s t = 0 ∨ s t = 1 := by omega
  rcases hs01 with h0 | h1
  · rw [h0, pow_zero, mul_one]
    linarith
  · rw [h1, pow_one]
    have hd : C t * (1 + alpha) = C t + alpha * C t := by ring
    have hg := hgate h1
    linarith [hd]

/-- **MasterHAGI_wallclock** — явная экспоненциальная форма оценки
способности: при семантике обновления R107 и гейте конуса
(даваемом `frontier_cone_invariant` при посылках конуса — здесь
взятом в выходной форме, ровно как формулирует R110 в
`wallclock_rate_from_cone`), с индикаторной последовательностью
успехов, оценкой снизу числа успехов из R95 (форма гипотезы:
Σs_t ≥ p₀T − Δ; гарантия w.p. ≥ 1−δ — это R95
`success_count_lower_p0`, здесь не перепроверяется) и ПОСТОЯННОЙ
ценой цикла по времени τ способность в момент W = T·τ равна:

  C_T ≥ C₀·exp(k_eff·W − ln(1+α)·Δ), k_eff = p₀·ln(1+α)/τ.

Композиция: `gate_success_multiplier` (этот модуль) питает
`wallclock_rate_from_cone` (R110). -/
theorem MasterHAGI_wallclock (C G D : ℕ → ℝ) (gamma' alpha tau p0 Delta : ℝ)
    (s : ℕ → ℕ)
    (hα : 0 < alpha) (_hγ : 0 < gamma')  -- hγ: равномерная сигнатура конусного вентиля; положительность
      -- вентиля уже внутри h_gate (линтер отмечает hγ как неиспользуемый)
    (hC0 : 0 < C 0) (hCpos : ∀ t, 0 < C t)
    (h_step : ∀ t, C (t + 1) = C t + G t)
    (h_gain_prod : ∀ t, gamma' * D t ≤ G t)
    (h_gate : ∀ t, alpha * C t ≤ gamma' * D t)
    (htau : 0 < tau) (hs1 : ∀ t, s t ≤ 1)
    (T : ℕ)
    (hcount : p0 * (T : ℝ) - Delta
      ≤ ∑ t ∈ Finset.range T, (s t : ℝ)) :
    C T ≥ C 0 * Real.exp
      ((p0 * Real.log (1 + alpha) / tau) * ((T : ℝ) * tau)
        - Real.log (1 + alpha) * Delta) := by
  -- G_t ≥ 0: вентиль и положительность C_t, α обеспечивают это
  have hG0 : ∀ t, 0 ≤ G t := by
    intro t
    have h1 : 0 < alpha * C t := mul_pos hα (hCpos t)
    have h2 := le_trans (h_gate t) (h_gain_prod t)
    linarith
  have hmul : ∀ t, C t * (1 + alpha) ^ (s t) ≤ C (t + 1) :=
    fun t => gate_success_multiplier C G alpha t s (h_step t) (hG0 t)
      (hs1 t) (fun _ => le_trans (h_gate t) (h_gain_prod t))
  exact wallclock_rate_from_cone C s alpha tau p0 Delta hα htau hC0 hmul T hcount

/-! ## Вероятностная форма (композиция R95) -/

/-- **Мост множитель→логарифм**: положительность и закон
множителя на каждый успех дают мост в логарифмической форме для R95
`log_growth`/`exp_growth_prob_form` со скоростью a := ln(1+α) и
НУЛЕВЫМ трением. -/
theorem log_bridge_from_multiplier (C : ℕ → ℝ) (s : ℕ → ℕ) (alpha : ℝ)
    (hα : 0 < alpha) (t : ℕ) (hCpos : 0 < C t)
    (hmul : C t * (1 + alpha) ^ (s t) ≤ C (t + 1)) :
    Real.log (1 + alpha) * (s t : ℝ)
      ≤ Real.log (C (t + 1)) - Real.log (C t) := by
  have hone : (1 : ℝ) ≤ 1 + alpha := by linarith
  have h1 : 0 < (1 + alpha) ^ (s t) := by positivity
  have h1a : (1 : ℝ) ≤ (1 + alpha) ^ (s t) := by
    induction s t with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        nlinarith [ih, hone]
  have h2 : 0 < C t * (1 + alpha) ^ (s t) := mul_pos hCpos h1
  have h3 : Real.log (C t * (1 + alpha) ^ (s t))
      = Real.log (C t) + (s t : ℝ) * Real.log (1 + alpha) := by
    rw [Real.log_mul hCpos.ne' h1.ne', Real.log_pow]
  have h4a : Real.log (C t)
      ≤ Real.log (C t * (1 + alpha) ^ (s t)) :=
    Real.log_le_log hCpos (by nlinarith [h1a])
  have h4b : Real.log (C t * (1 + alpha) ^ (s t))
      ≤ Real.log (C (t + 1)) :=
    Real.log_le_log h2 hmul
  linarith

/-- **MasterHAGI_probability** — форма композиции R95:
на вероятностном пространстве с независимыми индикаторами успеха
`Sc` со значениями в [0,1] (средние ≥ p₀ — гипотезы h_emp_ из R95) и
законом множителя для каждого ω
C_t·exp(ln(1+α)·Sc_t) ≤ C_{t+1} (непрерывная форма гейта:
единица успеха покупает множитель (1+α)) с вероятностью ≥ 1 − δ
выполнено

  C_T ≥ C₀·exp(ln(1+α)·(p₀·T − Δ(T,δ))),

где Δ(T,δ) = √(2T·log(1/δ)) — явная цена концентрации Хёфдинга.
Это `exp_growth_prob_form` (R95) с a := ln(1+α) и нулевым трением,
питаемая логарифмическим мостом ниже
(положительность + алгебра `Real.log_mul`/`Real.exp_log`). -/
theorem MasterHAGI_probability {Om : Type*} [MeasurableSpace Om]
    {mu : MeasureTheory.Measure Om} [MeasureTheory.IsProbabilityMeasure mu]
    (C Sc : ℕ → Om → ℝ) (alpha p0 delta : ℝ)
    (hα : 0 < alpha)
    (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hCpos : ∀ t om, 0 < C t om)
    (hmul : ∀ t om, C t om * Real.exp (Real.log (1 + alpha) * Sc t om)
      ≤ C (t + 1) om)
    (h_emp_meas : ∀ t, Measurable (Sc t))
    (h_emp_01 : ∀ t om, Sc t om ∈ Set.Icc 0 1)
    (h_emp_indep : ProbabilityTheory.iIndepFun Sc mu)
    (h_emp_p : ∀ t, p0 ≤ mu[Sc t])
    (T : ℕ) :
    mu.real {om | C T om ≥ C 0 om * Real.exp
      (Real.log (1 + alpha) * (p0 * (T : ℝ) - concDelta T delta))} ≥ 1 - delta := by
  have ha : 0 ≤ Real.log (1 + alpha) := Real.log_nonneg (by linarith)
  -- мост в логарифмической форме из мультипликативного закона (по точке выборки)
  have hbridge : ∀ t om, Real.log (C (t + 1) om) - Real.log (C t om)
      ≥ Real.log (1 + alpha) * Sc t om := by
    intro t om
    have hex : Real.exp (Real.log (1 + alpha) * Sc t om) > 0 := Real.exp_pos _
    have hprod : 0 < C t om * Real.exp (Real.log (1 + alpha) * Sc t om) :=
      mul_pos (hCpos t om) hex
    have hlog : Real.log (C t om * Real.exp (Real.log (1 + alpha) * Sc t om))
        = Real.log (C t om) + Real.log (1 + alpha) * Sc t om := by
      rw [Real.log_mul (hCpos t om).ne' hex.ne', Real.log_exp]
    linarith [Real.log_le_log hprod (hmul t om)]
  have hbridge0 : ∀ (t : ℕ) (om : Om), Real.log (C (t + 1) om) - Real.log (C t om)
      ≥ Real.log (1 + alpha) * Sc t om - (0:ℝ) := by
    intro t om
    have := hbridge t om
    linarith
  have hmain := exp_growth_prob_form (S := Sc) (T := T) (delta := delta)
    (p0 := p0) (a := Real.log (1 + alpha)) (eps := fun _ => 0)
    hdelta hdelta1 ha hCpos hbridge0 h_emp_meas h_emp_01 h_emp_indep h_emp_p
  refine le_trans hmain ?_
  apply measureReal_mono _ (measure_ne_top mu _)
  intro om hom
  simp only [Set.mem_ofPred_eq] at hom ⊢
  rw [show ∑ t ∈ Finset.range T, ((0:ℝ)) = 0 from by simp] at hom
  simp only [sub_zero] at hom
  exact hom

end MasterHAGI

/-- **`CertifiedHAGIInvariant` населён** (R337, аудит v3,
фаза 6): постоянные каналы (risk = 0, phi = 1, cap = 1,
budget = 1, spend = 0, genq = 1, epsReg = 0, alpha = 0,
Qfloor = 0) удовлетворяют каждому конъюнкту на любом горизонте `T`. -/
theorem certifiedHAGI_nonvacuous (T : ℕ) :
    CertifiedHAGIInvariant T
      (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 0 where
  risk_bound := by norm_num
  phi_bound := le_refl 1
  capability_growth := by simp
  budget_respected := by
    constructor
    · simp
    · norm_num
  gen_floor := by norm_num

/-- **`CertifiedHAGIInvariant` населён НЕВЫРОЖДЕННО**
(R359): каждый канал живой — способность растёт по закону
`c₀(1+α)^t` (α > 0), Φ убывает линейно `φ₀ − t·δ` (δ > 0),
кумулятивный риск точно накапливается `t·e` в рамках
регуляторных бюджетов по областям `e`, бюджет платит строго
положительные расходы `s > 0` за шаг, оставаясь неотрицательным
на горизонте (`B = T·s + 1`), а телеметрия обобщения держится
выше своего пола. Старый постоянный свидетель (R337)
фиксирует минимальную выполнимость; этот показывает, что
контракт совместим с подлинным ростом, спуском и
расходованием одновременно. -/
theorem certifiedHAGI_nonvacuous_strict (T : ℕ)
    (alpha c0 delta e s : ℝ)
    (_halpha : 0 < alpha) (_hc0 : 0 < c0) (hdelta : 0 < delta)
    (_he : 0 ≤ e) (hs : 0 < s) :
    CertifiedHAGIInvariant T
      (fun t => t * e)
      (fun t => (T + 1) * delta - t * delta)
      (fun t => c0 * (1 + alpha) ^ t)
      (fun t => T * s + 1 - t * s)
      (fun _ => s)
      (fun _ => 1)
      (fun _ => e)
      alpha 0 where
  risk_bound := by
    have hsum : ∑ t ∈ Finset.range T, e = (T:ℝ) * e := by simp
    show (T:ℝ) * e - (0:ℕ) * e ≤ ∑ t ∈ Finset.range T, e
    rw [hsum]
    push_cast
    linarith
  phi_bound := by
    show ((T:ℕ) + 1 : ℝ) * delta - ((T:ℕ) : ℝ) * delta
      ≤ ((T:ℕ) + 1 : ℝ) * delta - ((0:ℕ) : ℝ) * delta
    have hT : (0:ℝ) ≤ (T:ℝ) := by positivity
    have hTd : (0:ℝ) ≤ (T:ℝ) * delta :=
      mul_nonneg hT hdelta.le
    push_cast
    linarith
  capability_growth := by
    rw [pow_zero, mul_one]
  budget_respected := by
    constructor
    · have hsum : ∑ t ∈ Finset.range T, s = (T:ℝ) * s := by simp
      rw [hsum]
      push_cast
      ring
    · show (0:ℝ) ≤ T * s + 1 - (T:ℕ) * s
      push_cast
      have hTs : (0:ℝ) ≤ (T:ℝ) * s := by positivity
      linarith
  gen_floor := by norm_num

end Hagi.Unified

namespace Hagi
export Hagi.Unified (CertifiedHAGIInvariant CorePremises MasterHAGICore FullCycleRefinement hagi_gen_floor MasterHAGI)
end Hagi
