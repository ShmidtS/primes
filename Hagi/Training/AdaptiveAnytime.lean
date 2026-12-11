/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Contracts.VilleMonitor
import Hagi.Unified.CountableStitching
import Hagi.Training.MacroStatCert

/-!
# Адаптивная anytime-валидация через сшитый Вилль

Маршрут адаптивного макро-цикла: цикл
ОЦЕНИВАЕТ КОНТРОЛЬНЫЕ ТОЧКИ АДАПТИВНО (какую точку оценивать,
фиксировать или откатывать — выбирается по ПРОШЛЫМ результатам
валидации), и классические оценки фиксированной выборки на такие
повторно используемые данные не переносятся. Модуль снимает
ограничение через сшитые мастер-теоремы Вилля `stitching_eprocess_anytime`
`stitching_countable_ville` — на уровне `MacroStatCert`: anytime-валидный
контроль фиксации над ЛЮБОЙ адаптивно выбранной последовательностью
не более `K` оценок, с точной сшитой константой `K·α`.

Моделирование (честное, без новой вероятности — только композиция):

* каждый раунд `k` несёт свой e-процесс `E k : ℕ → Ω → ℝ` на
  ОДНОМ фильтрованном вероятностном пространстве `(Ω, 𝒢, μ)`;
* посылка на раунд — это в точности связка —
  `Supermartingale (E k) 𝒢 μ`, неотрицательность, единичный начальный бюджет:
  обновление e-значения имеет условное среднее ≤ текущего значения при
  условии на ВСЁ прошедшее `𝒢 t`. Это предположение «новая выборка
  разыгрывается условно на прошлом» в своей слабейшей рабочей форме;
* АДАПТИВНОСТЬ БЕСПЛАТНА, честно: событие ложной фиксации при любом —
  даже адверсариальном, неизмеримом — расписании выбора ≤ K
  раундов есть ПОДМНОЖЕСТВО события-надмножества
  `{∃ k < K, ∃ t ≤ n, α⁻¹ ≤ E k t}`, ограниченного счётным мастером
  с равномерными весами `w k = 1/K`; оценка никогда не справляется о
  правиле выбора. Никакой предсказуемости и техники моментов
  остановки не нужно (и ничего не протаскивается: `μ.real` монотонно
  на произвольных множествах).

Основные утверждения:

* `adaptive_anytime_valid` — ГЛАВНАЯ: при посылке сшитого мастера
  на раунд и посылке вложения (ложная фиксация в раунде `k`
  вкладывается в пересечение e-процессом раунда `k` порога
  `α⁻¹` к горизонту) вероятность ложной фиксации при ЛЮБОЙ
  адаптивно выбранной последовательности ≤ K оценок не превосходит `K·α`
  (константа сшивки с равномерными весами: пересечение `α⁻¹` в
  некотором раунде доводит мастера до `(1/K)·α⁻¹ = (K·α)⁻¹`, что
  ограничивает пересечение мастером на уровне `δ := K·α`; при `K·α ≥ 1`
  оценка — унаследованная честная тривиальная ветвь).
* `adaptive_anytime_budget_split` — взгляд Бонферрони через ТОГО ЖЕ
  мастера: пороги `(α/K)⁻¹` на раунд дают в сумме ≤ `α`.
* `adaptive_commit_bridge` — мост к `MacroStatCert`: конечное
  семейство макро-сертификатов, каждое со своим набором посылок,
  даёт `μ.real {∃ k, commit k ∧ ¬goodGain k} ≤
  ∑ k, α k` (per-round `commit_sound` + конечное объединение).
 Утверждение цитируется дословно, не изменяется.
* `adaptive_commit_bridge_uniform` — следствие равных уровней
  `∑ k, α = K•α`.

Честная область действия:

1. **Валидность на раунд по условию (форма посылки)**: связка
   `Supermartingale (E k) 𝒢 μ` выполняется, когда каждая оценка
   расходует СВЕЖИЙ условный розыгрыш при прошлом. Она СТРОГО СЛАБЕЕ
   взаимной независимости раундов (зависимые приращения с условным
   средним ≤ 1 всё ещё годятся) и СТРОГО СИЛЬНЕЕ полного
   повторного использования — см. ограничение 2.
2. **Режим полного повторного использования без свежих розыгрышей НЕ
   покрыт (отрицательный результат)**: если те же данные ПОЛНОСТЬЮ
   используются повторно без свежего условного розыгрыша, e-процесс
   вырождается в детерминированную функцию уже наблюдённых значений,
   и НИКАКУЮ связку супермартингала вывести нельзя — набросок
   контрпримера: процесс-константа `E ≡ 2` при `α = 1/2` пересекает
   порог в t = 0 с вероятностью 1, а посылка единичного бюджета `μ[E 0] ≤ 1`
   нарушена (`μ[E 0] = 2 > 1`); теоремы ниже там пусты. Это в точности
   планка приёма: обычного Freedman на повторно используемых данных
   мало, и честный подъём требует валидности по условию на раунд
   (свежий розыгрыш) — для полного повторного использования не заявляется.
3. **Честность константы**: `K·α` — сшитая равномерная константа, а не
   утверждение об оптимальности; уточнения смесями вне области
   действия (без новой концентрации, соглашение репозитория).
-/

set_option relaxedAutoImplicit false

open Finset MeasureTheory ProbabilityTheory

namespace Hagi.Training

/-! ## Трасса адаптивных оценок -/

/-- Трасса адаптивных оценок: запись макро-цикла о ≤
`numRounds` оценках. Раунд `k` ведёт e-процесс `E k` до общего
`horizon` и заканчивается флагом фиксации раунда
`committed k ω` — принятым ПОСЛЕ просмотра прошлых результатов,
потому зависящим от ω; теоремам валидности никогда не нужна
измеримость правила выбора (событие-надмножество покрывает любое
расписание). Уровень `α` — бюджет Вилля на раунд. -/
structure AdaptiveEvalTrace (Ω : Type*) [MeasurableSpace Ω] where
  /-- Уровень значимости на раунд α (δ Вилля). -/
  α : ℝ
  /-- Уровень положителен. -/
  α_pos : 0 < α
  /-- Число раундов оценки K. -/
  numRounds : ℕ
  /-- e-процесс раунда k на общем фильтрованном пространстве. -/
  E : ℕ → ℕ → Ω → ℝ
  /-- Общий горизонт окна оценки каждого раунда. -/
  horizon : ℕ
  /-- Раунд k закончился фиксацией (зависит от ω: решено адаптивно
  по прошлым результатам). -/
  committed : ℕ → Ω → Bool

/-! ## Равномерное сшитое расписание -/

/-- Равномерное расписание раундов: вес `1/K` на раундах `k < K`, 0
за ними — счётная сшивка с полной массой ровно 1 (связка
при `∑' w ≤ 1`). -/
noncomputable def adaptiveRoundWeights (K : ℕ) (k : ℕ) : ℝ :=
  if k < K then (K : ℝ)⁻¹ else 0

/-- Равномерное расписание неотрицательно. -/
theorem adaptiveRoundWeights_nonneg (K : ℕ) (k : ℕ) :
    0 ≤ adaptiveRoundWeights K k := by
  unfold adaptiveRoundWeights
  split <;> positivity

/-- Равномерное расписание суммируемо (конечный носитель внутри
`range K`). -/
theorem adaptiveRoundWeights_summable (K : ℕ) :
    Summable (adaptiveRoundWeights K) := by
  refine summable_of_ne_finset_zero (s := Finset.range K) (fun k hk => ?_)
  unfold adaptiveRoundWeights
  have hnk : ¬ k < K := by simpa using hk
  simp [hnk]

/-- Равномерное расписание имеет полную массу ровно 1 (K ≥ 1). -/
theorem adaptiveRoundWeights_tsum (K : ℕ) (hK : 0 < K) :
    ∑' k, adaptiveRoundWeights K k = 1 := by
  have hzero : ∀ b ∉ Finset.range K, adaptiveRoundWeights K b = 0 := by
    intro k hk
    unfold adaptiveRoundWeights
    have hnk : ¬ k < K := by simpa using hk
    simp [hnk]
  have hmem : ∀ k ∈ Finset.range K,
      adaptiveRoundWeights K k = (K : ℝ)⁻¹ := by
    intro k hk
    have hk' : k < K := Finset.mem_range.1 hk
    unfold adaptiveRoundWeights
    split
    · rfl
    · next h => exact absurd hk' h
  rw [tsum_eq_sum hzero, Finset.sum_congr rfl hmem, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Пересечение одного раунда на уровне `α⁻¹` доводит равномерного мастера
до `(K·α)⁻¹` (поточечно; одноэлементный член счётной
смеси). -/
private theorem master_cross_of_round_cross {Ω : Type*}
    [MeasurableSpace Ω] {K : ℕ} {α : ℝ}
    (E : ℕ → ℕ → Ω → ℝ) (hEnn : ∀ k t ω, 0 ≤ E k t ω)
    (hsum : ∀ t ω,
      Summable fun k => adaptiveRoundWeights K k * E k t ω)
    (t k : ℕ) (hk : k < K) (ω : Ω) (hcross : α⁻¹ ≤ E k t ω) :
    (K * α)⁻¹ ≤ Hagi.Unified.stitchedMasterCountable
      (adaptiveRoundWeights K) E t ω := by
  have h1 : adaptiveRoundWeights K k = (K : ℝ)⁻¹ := by
    unfold adaptiveRoundWeights
    split
    · rfl
    · next h => exact absurd hk h
  have hterm : (K : ℝ)⁻¹ * α⁻¹
      ≤ adaptiveRoundWeights K k * E k t ω := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left hcross (by positivity)
  have hle : adaptiveRoundWeights K k * E k t ω
      ≤ ∑' j, adaptiveRoundWeights K j * E j t ω := by
    have hsin := (hsum t ω).sum_le_tsum ({k} : Finset ℕ)
      (fun j _ => mul_nonneg (adaptiveRoundWeights_nonneg K j)
        (hEnn j t ω))
    rwa [Finset.sum_singleton] at hsin
  calc (K * α)⁻¹ = (K : ℝ)⁻¹ * α⁻¹ := by
          rw [mul_inv_rev, mul_comm]
    _ ≤ ∑' j, adaptiveRoundWeights K j * E j t ω :=
        le_trans hterm hle

/-! ## Основная теорема: адаптивная anytime-валидность -/

/-- **Адаптивная anytime-валидность (ГЛАВНАЯ)**: для трассы
адаптивных оценок с `K ≥ 1` раундами на уровне `α` при посылке
сшитого мастера на раунд (e-процесс каждого раунда —
неотрицательный `𝒢`-супермартингал с единичным начальным бюджетом —
 связка; валидность на раунд ПО УСЛОВИЮ относительно общей
фильтрации, т. е. свежий условный розыгрыш на раунд — полное
повторное использование без свежих розыгрышей НЕ покрыто, см.
ограничения модуля) и посылке вложения (ЛОЖНАЯ фиксация в раунде `k`
вкладывается в пересечение e-процессом раунда `k` порога `α⁻¹`
в пределах горизонта) вероятность ложной фиксации при ЛЮБОЙ
адаптивно выбранной последовательности ≤ K оценок не превосходит `K·α` —
точная константа сшивки с равномерными весами (`δ := K·α` в
`Hagi.Unified.stitching_countable_ville`). Адаптивность бесплатна:
событие-надмножество покрывает любое расписание выбора, измеримое
или нет. При `K·α ≥ 1` оценка — унаследованная честная тривиальная ветвь. -/
theorem adaptive_anytime_valid {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    (tr : AdaptiveEvalTrace Ω) (hK : 0 < tr.numRounds)
    (hE : ∀ k, Supermartingale (tr.E k) 𝒢 μ)
    (hEnn : ∀ k t ω, 0 ≤ tr.E k t ω)
    (hE0 : ∀ k, μ[tr.E k 0] ≤ 1)
    (hsum : ∀ t ω,
      Summable fun k => adaptiveRoundWeights tr.numRounds k * tr.E k t ω)
    {falseGain : ℕ → Ω → Prop}
    (hembed : ∀ ω, ∀ k < tr.numRounds,
      (tr.committed k ω = true ∧ falseGain k ω) →
        ∃ t ∈ Finset.range (tr.horizon + 1), tr.α⁻¹ ≤ tr.E k t ω) :
    μ.real {ω | ∃ k < tr.numRounds,
      tr.committed k ω = true ∧ falseGain k ω} ≤ tr.numRounds * tr.α := by
  set K := tr.numRounds with hKdef
  have hsub : {ω | ∃ k < K, tr.committed k ω = true ∧ falseGain k ω} ⊆
      {ω | ∃ t ∈ Finset.range (tr.horizon + 1),
        (K * tr.α)⁻¹ ≤ Hagi.Unified.stitchedMasterCountable
          (adaptiveRoundWeights K) tr.E t ω} := by
    rintro ω ⟨k, hk, hcom, hbad⟩
    obtain ⟨t, ht, hle⟩ := hembed ω k hk ⟨hcom, hbad⟩
    exact ⟨t, ht, master_cross_of_round_cross tr.E hEnn
      hsum t k hk ω hle⟩
  refine le_trans (measureReal_mono hsub (by finiteness)) ?_
  exact Hagi.Unified.stitching_countable_ville
    (adaptiveRoundWeights K) tr.E (adaptiveRoundWeights_nonneg K)
    (adaptiveRoundWeights_summable K)
    (le_of_eq (adaptiveRoundWeights_tsum K hK)) hE hEnn hE0 hsum
    (mul_pos (Nat.cast_pos.2 hK) tr.α_pos) tr.horizon

/-- **Следствие о разделении бюджета (Бонферрони через того же
мастера)**: с порогами `(α/K)⁻¹` на раунд — каждый раунд тратит
лишь долю `α/K` бюджета — полная вероятность ложной фиксации при
любой адаптивной последовательности ≤ K оценок не превосходит
`α`: пересечение раунда `(α/K)⁻¹` доводит равномерного мастера до
`(1/K)·(α/K)⁻¹ = α⁻¹` ТОЧНО, что ограничивает пересечение мастером
на уровне `δ := α`. -/
theorem adaptive_anytime_budget_split {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    (tr : AdaptiveEvalTrace Ω) (hK : 0 < tr.numRounds)
    (hE : ∀ k, Supermartingale (tr.E k) 𝒢 μ)
    (hEnn : ∀ k t ω, 0 ≤ tr.E k t ω)
    (hE0 : ∀ k, μ[tr.E k 0] ≤ 1)
    (hsum : ∀ t ω,
      Summable fun k => adaptiveRoundWeights tr.numRounds k * tr.E k t ω)
    {falseGain : ℕ → Ω → Prop}
    (hembed : ∀ ω, ∀ k < tr.numRounds,
      (tr.committed k ω = true ∧ falseGain k ω) →
        ∃ t ∈ Finset.range (tr.horizon + 1),
          (tr.α / tr.numRounds)⁻¹ ≤ tr.E k t ω) :
    μ.real {ω | ∃ k < tr.numRounds,
      tr.committed k ω = true ∧ falseGain k ω} ≤ tr.α := by
  set K := tr.numRounds with hKdef
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hKeq : (K : ℝ)⁻¹ * (tr.α / K)⁻¹ = tr.α⁻¹ := by
    field_simp
  have hsub : {ω | ∃ k < K, tr.committed k ω = true ∧ falseGain k ω} ⊆
      {ω | ∃ t ∈ Finset.range (tr.horizon + 1),
        tr.α⁻¹ ≤ Hagi.Unified.stitchedMasterCountable
          (adaptiveRoundWeights K) tr.E t ω} := by
    rintro ω ⟨k, hk, hcom, hbad⟩
    obtain ⟨t, ht, hle⟩ := hembed ω k hk ⟨hcom, hbad⟩
    refine ⟨t, ht, ?_⟩
    have h1 : adaptiveRoundWeights K k = (K : ℝ)⁻¹ := by
      unfold adaptiveRoundWeights
      split
      · rfl
      · next h => exact absurd hk h
    have hterm : (K : ℝ)⁻¹ * (tr.α / K)⁻¹
        ≤ adaptiveRoundWeights K k * tr.E k t ω := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hle2 : adaptiveRoundWeights K k * tr.E k t ω
        ≤ ∑' j, adaptiveRoundWeights K j * tr.E j t ω := by
      have hsin := (hsum t ω).sum_le_tsum ({k} : Finset ℕ)
        (fun j _ => mul_nonneg (adaptiveRoundWeights_nonneg K j)
          (hEnn j t ω))
      rwa [Finset.sum_singleton] at hsin
    rw [← hKeq]
    exact le_trans hterm hle2
  refine le_trans (measureReal_mono hsub (by finiteness)) ?_
  exact Hagi.Unified.stitching_countable_ville
    (adaptiveRoundWeights K) tr.E (adaptiveRoundWeights_nonneg K)
    (adaptiveRoundWeights_summable K)
    (le_of_eq (adaptiveRoundWeights_tsum K hK)) hE hEnn hE0 hsum
    tr.α_pos tr.horizon

/-! ## Мост к MacroStatCert -/

/-- **Мост адаптивной фиксации (→)**: конечное семейство
сертификатов макро-циклов `certs : Fin K → MacroStatCert S objective`,
каждое со своим набором посылок — его траектория монитора
`L k` — неотрицательный супермартингал с единичным начальным бюджетом,
вложение (ложная фиксация в k вкладывается в пересечение `L k`
порога k-го монитора) и защита (сработавший монитор никогда не
фиксирует) — имеет полную вероятность ложной фиксации не более суммы
уровней `∑ k, (certs k).mon.α`. На раунд это
`Hagi.Training.commit_sound` (цитируется дословно); конечное
объединение — `measureReal_iUnion_fintype_le`. Оценка покрывает ЛЮБОЕ
адаптивное расписание по K циклам (событие объединения не
справляется о расписании). -/
theorem adaptive_commit_bridge {S : Type*} {objective : S → ℝ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    (K : ℕ) (certs : Fin K → MacroStatCert S objective)
    {goodGain : Fin K → Ω → Prop}
    (L : Fin K → ℕ → Ω → ℝ)
    (hL : ∀ k, Supermartingale (L k) 𝒢 μ) (hLnn : ∀ k, 0 ≤ L k)
    (hL0 : ∀ k, μ[L k 0] ≤ 1) (n : ℕ)
    (hembed : ∀ k ω, ¬ goodGain k ω →
      ∃ t ∈ Finset.range (n + 1), (certs k).mon.α⁻¹ ≤ L k t ω)
    (hguard : ∀ k ω, (certs k).decision = MacroDecision.commit →
      ¬ ∃ t ∈ Finset.range (n + 1), (certs k).mon.α⁻¹ ≤ L k t ω) :
    μ.real {ω | ∃ k : Fin K,
      (certs k).decision = MacroDecision.commit ∧ ¬ goodGain k ω}
      ≤ ∑ k : Fin K, (certs k).mon.α := by
  have hper : ∀ k : Fin K, μ.real {ω |
      (certs k).decision = MacroDecision.commit ∧ ¬ goodGain k ω}
      ≤ (certs k).mon.α := fun k =>
    commit_sound (certs k) (hL k) (hLnn k) (hL0 k) n
      (goodGain := goodGain k) (hembed k) (hguard k)
  have hset : {ω | ∃ k : Fin K,
      (certs k).decision = MacroDecision.commit ∧ ¬ goodGain k ω}
      = ⋃ k : Fin K, {ω | (certs k).decision
        = MacroDecision.commit ∧ ¬ goodGain k ω} := by
    ext ω; simp
  rw [hset]
  exact le_trans (measureReal_iUnion_fintype_le
    (fun k : Fin K => {ω | (certs k).decision
      = MacroDecision.commit ∧ ¬ goodGain k ω}))
    (Finset.sum_le_sum (fun k _ => hper k))

/-- Следствие равных уровней: K сертификатов с одним и тем же
уровнем монитора `α` имеют полную вероятность ложной фиксации ≤ `K * α` —
та же сшитая константа, что у `adaptive_anytime_valid`, тем же
путём. -/
theorem adaptive_commit_bridge_uniform {S : Type*}
    {objective : S → ℝ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : Filtration ℕ m0}
    (K : ℕ) (certs : Fin K → MacroStatCert S objective) (α : ℝ)
    (hlevel : ∀ k : Fin K, (certs k).mon.α = α)
    {goodGain : Fin K → Ω → Prop}
    (L : Fin K → ℕ → Ω → ℝ)
    (hL : ∀ k, Supermartingale (L k) 𝒢 μ) (hLnn : ∀ k, 0 ≤ L k)
    (hL0 : ∀ k, μ[L k 0] ≤ 1) (n : ℕ)
    (hembed : ∀ k ω, ¬ goodGain k ω →
      ∃ t ∈ Finset.range (n + 1), (certs k).mon.α⁻¹ ≤ L k t ω)
    (hguard : ∀ k ω, (certs k).decision = MacroDecision.commit →
      ¬ ∃ t ∈ Finset.range (n + 1), (certs k).mon.α⁻¹ ≤ L k t ω) :
    μ.real {ω | ∃ k : Fin K,
      (certs k).decision = MacroDecision.commit ∧ ¬ goodGain k ω}
      ≤ (K : ℝ) * α := by
  have hsum : ∑ k : Fin K, (certs k).mon.α = (K : ℝ) * α := by
    rw [Finset.sum_congr rfl (fun k _ => hlevel k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (adaptive_commit_bridge K certs (goodGain := goodGain) L hL
    hLnn hL0 n hembed hguard).trans (le_of_eq hsum)

/-! ## Числовые якоря -/

/-- Якорь (тихая трасса): трасса без ложных выигрышей имеет пустое
событие ложной фиксации — мера ровно 0, тривиальная сторона
честной ветви. -/
theorem adaptive_anytime_anchor_quiet {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (tr : AdaptiveEvalTrace Ω) {falseGain : ℕ → Ω → Prop}
    (hfalse : ∀ k ω, ¬ falseGain k ω) :
    μ.real {ω | ∃ k < tr.numRounds,
      tr.committed k ω = true ∧ falseGain k ω} = 0 := by
  have hempty : {ω | ∃ k < tr.numRounds,
      tr.committed k ω = true ∧ falseGain k ω} = ∅ := by
    ext ω
    constructor
    · rintro ⟨k, -, -, hbad⟩
      exact hfalse k ω hbad
    · exact False.elim
  rw [hempty]
  simp

/-- Якорь (константа): сшитая константа при K = 2 раундах уровня
α = 1/8 равна ровно `2 · (1/8) = 1/4` — нетривиальный (ниже 1)
пример оценки `adaptive_anytime_valid`. -/
theorem adaptive_anytime_anchor_constant :
    (2 : ℝ) * (1 / 8) = 1 / 4 := by norm_num

end Hagi.Training
