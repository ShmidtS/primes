/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Research.Legacy.MasterHAGI
import Hagi.Unified.HonestTransition
import Hagi.Runtime.TernaryExact
import Hagi.Core.Concat
import Hagi.Research.Legacy.StateTakeoff
/-!
Quarantine (provenance): архивный исследовательский код вне сборки по умолчанию; не живой код.

# R263 (аудит §7.1): мост h_emp_merge из слоя Core

Центральный пробел аудита: ни одна посылка `h_emp_*` капстоуна
никогда не выводилась из математики слоя Core. Этот модуль
выводит закон стадии MERGE для модели конкатенации двух экспертов:

Для двух детей `z₁, z₂` (токен `t`) теорема ансамбля Core
(`ensemble_ce_le_mean`, неравенство Йенсена для `lse`) даёт

  CE(t, mid) ≤ (CE(t, z₁) + CE(t, z₂)) / 2,

где `mid = (z₁+z₂)/2` — модель после плоского слияния. Мы
определяем измеренный зазор Йенсена

  `jensenGap z₁ z₂ := (lse z₁ + lse z₂)/2 − lse mid`

(разногласие на уровне нормировщика, усредняемое детьми)
и доказываем мост как РАВЕНСТВО:

  `merge_energy_bridge`: CE(t, mid) = mean CE − jensenGap,
  `jensenGap_nonneg`:     0 ≤ jensenGap.

Подстановка полей журнала стадий
`growEnergy := mean CE`, `mergeEnergy := CE(t, mid)`,
`gap := jensenGap z₁ z₂` поэтому точно удовлетворяет h_emp_merge
(`h_emp_merge_of_bridge`), причём `gap` независимо
обоснован теорией `lse` слоя Core.
-/

open Real Finset Hagi

namespace Hagi.Examples

variable {k : Type} [Fintype k] [Nonempty k]

/-- Измеренный зазор Йенсена слияния двух детей:
разногласие на уровне нормировщика `lse-mean − lse-mid`, которое
плоская конкатенация усредняет (теория `lse` ядра Core). -/
noncomputable def jensenGap (z₁ z₂ : k → ℝ) : ℝ :=
  (Hagi.lse z₁ + Hagi.lse z₂) / 2 - Hagi.lse ((z₁ + z₂) / 2)

/-- Зазор неотрицателен — неравенство Йенсена для `lse` (Core). -/
theorem jensenGap_nonneg (z₁ z₂ : k → ℝ) : 0 ≤ jensenGap z₁ z₂ := by
  have h := Hagi.lse_midpoint_le z₁ z₂
  unfold jensenGap
  linarith

/-- **Мост энергии слияния**: для каждого токена `t` перекрёстная
энтропия слитой модели РОВНО равна среднему детей минус зазор
Йенсена. Отсюда следуют и закон стадии `mergeEnergy ≤ growEnergy − gap`
(здесь — равенство), и знак `gap ≥ 0`. -/
theorem merge_energy_bridge (t : k) (z₁ z₂ : k → ℝ) :
    Hagi.ceOneHot t ((z₁ + z₂) / 2)
      = (Hagi.ceOneHot t z₁ + Hagi.ceOneHot t z₂) / 2 - jensenGap z₁ z₂ := by
  have hmid : ((z₁ + z₂) / 2) t = (z₁ t + z₂ t) / 2 := by simp
  unfold Hagi.ceOneHot jensenGap
  rw [hmid]
  field_simp
  ring

/-- **h_emp_merge, выведенный из теории ансамбля Core**: при
полях журнала стадий, считанных с модели конкатенации двух
экспертов (`growEnergy` = среднее CE детей, `mergeEnergy` =
CE слитой модели, `gap` = измеренный зазор Йенсена), посылка
слияния капстоуна выполнена — выведена, а не постулирована. -/
theorem h_emp_merge_of_bridge (t : k) (z₁ z₂ : k → ℝ) :
    Hagi.ceOneHot t ((z₁ + z₂) / 2)
      ≤ (Hagi.ceOneHot t z₁ + Hagi.ceOneHot t z₂) / 2
        - jensenGap z₁ z₂
      ∧ 0 ≤ jensenGap z₁ z₂ :=
  ⟨le_of_eq (merge_energy_bridge t z₁ z₂), jensenGap_nonneg z₁ z₂⟩

/-!
## Свидетель строгой положительности (R356)

Зазор Йенсена не просто неотрицателен — он СТРОГО
положителен при реальных разногласиях. Свидетель на двух логитах:
дети `z₁ = (0, 0)` и `z₂ = (a, −a)` (a ≠ 0) имеют

  jensenGap = ½·log(cosh a) − log(cosh (a/2)) > 0,

так как `cosh²(a/2) = (1 + cosh a)/2 < cosh a` при `a ≠ 0`
(тождество половинного угла + `1 < cosh a`). Это убивает вырожденность
«gap = 0, пустой свидетель»: слияние двух по-настоящему
несогласных экспертов СТРОГО лучше их среднего.
-/

/-- Тождество половинного угла через `cosh(2x) = 2cosh²x − 1`. -/
private theorem cosh_half_sq (x : ℝ) :
    Real.cosh x ^ 2 = (Real.cosh (2 * x) + 1) / 2 := by
  have h1 := Real.cosh_two_mul x
  have h2 := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith

/-- Свидетель строгого зазора Йенсена: для семейства из двух логитов
`z₁ = (0,0)`, `z₂ = (a,−a)` при `a ≠ 0` зазор слияния строго
положителен — слияние двух по-настоящему несогласных
экспертов СТРОГО лучше их среднего. -/
theorem jensenGap_pos_witness (a : ℝ) (ha : a ≠ 0) :
    0 < jensenGap
      (fun _ : Fin 2 => (0:ℝ))
      (fun i : Fin 2 => if i = 0 then a else -a) := by
  set z1 : Fin 2 → ℝ := fun _ => 0 with hz1
  set z2 : Fin 2 → ℝ := fun i => if i = 0 then a else -a with hz2
  have hz20 : z2 0 = a := by norm_num [hz2]
  have hz21 : z2 1 = -a := by norm_num [hz2]
  have hea : Real.exp a + Real.exp (-a) = 2 * Real.cosh a := by
    simp only [Real.cosh_eq]
    ring
  have heh : Real.exp (a / 2) + Real.exp (-(a / 2))
      = 2 * Real.cosh (a / 2) := by
    simp only [Real.cosh_eq]
    ring
  have hse1 : ∑ v : Fin 2, Real.exp (z1 v) = 2 := by
    simp only [Fin.sum_univ_two, hz1]
    norm_num
  have hse2 : ∑ v : Fin 2, Real.exp (z2 v) = 2 * Real.cosh a := by
    rw [Fin.sum_univ_two]
    simp only [hz20, hz21]
    exact hea
  have hsem : ∑ v : Fin 2, Real.exp (((z1 + z2) / 2) v)
      = 2 * Real.cosh (a / 2) := by
    rw [Fin.sum_univ_two]
    have e0 : ((z1 + z2) / 2 : Fin 2 → ℝ) 0 = a / 2 := by
      simp [Pi.add_apply, Pi.div_apply, hz1, hz20]
    have e1 : ((z1 + z2) / 2 : Fin 2 → ℝ) 1 = -(a / 2) := by
      simp [Pi.add_apply, Pi.div_apply, hz1, hz21]
      ring
    simp only [e0, e1]
    exact heh
  have hl1 : Hagi.lse z1 = Real.log 2 := by
    simp only [Hagi.lse, hse1]
  have hl2 : Hagi.lse z2 = Real.log (2 * Real.cosh a) := by
    simp only [Hagi.lse, hse2]
  have hlm : Hagi.lse ((z1 + z2) / 2)
      = Real.log (2 * Real.cosh (a / 2)) := by
    simp only [Hagi.lse, hsem]
  have hnc : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  have hnc2 : Real.cosh (a / 2) ≠ 0 :=
    ne_of_gt (Real.cosh_pos (a / 2))
  have hl2a : Real.log (2 * Real.cosh a)
      = Real.log 2 + Real.log (Real.cosh a) :=
    Real.log_mul two_ne_zero hnc
  have hlma : Real.log (2 * Real.cosh (a / 2))
      = Real.log 2 + Real.log (Real.cosh (a / 2)) :=
    Real.log_mul two_ne_zero hnc2
  have hc1 : 1 < Real.cosh a := (Real.one_lt_cosh (x := a)).mpr ha
  have hsq : Real.cosh (a / 2) ^ 2 = (Real.cosh a + 1) / 2 := by
    have h := cosh_half_sq (a / 2)
    rw [show 2 * (a / 2) = a from by ring] at h
    exact h
  have hlt : Real.cosh (a / 2) ^ 2 < Real.cosh a := by
    rw [hsq]
    linarith
  have hloglt : Real.log (Real.cosh (a / 2) ^ 2)
      < Real.log (Real.cosh a) :=
    Real.log_lt_log (by positivity) hlt
  have hlogpow : Real.log (Real.cosh (a / 2) ^ 2)
      = 2 * Real.log (Real.cosh (a / 2)) := by
    rw [Real.log_pow]
    norm_num
  rw [hlogpow] at hloglt
  unfold jensenGap
  rw [hl1, hl2, hlm, hl2a, hlma]
  linarith


/-- МОСТ (CorePremises, компонент 3): граница энергии
слияния ВЫВОДИТСЯ из реальной операции усреднения логитов
двух экспертов: при mergeEnergy = CE(t, (z₁+z₂)/2),
growEnergy = среднему CE, gap = jensenGap (строго выпуклый
зазор log-sum-exp ≥ 0) выполнено mergeEnergy ≤ growEnergy − gap. -/
theorem core_premises_merge_operational {k : Type} [Fintype k]
    [Nonempty k] (t : k) (z₁ z₂ : k → ℝ) (growEnergy : ℝ)
    (hgrow : (Hagi.ceOneHot t z₁ + Hagi.ceOneHot t z₂) / 2
      ≤ growEnergy) :
    Hagi.ceOneHot t ((z₁ + z₂) / 2)
      ≤ growEnergy - jensenGap z₁ z₂ := by
  have hb := merge_energy_bridge t z₁ z₂
  have hg := jensenGap_nonneg z₁ z₂
  linarith

/-- Минимальный CertStep merge для двух экспертов: реальные
энергии как состояния `ℝ`, objective=`id`, drop=Jensen gap.
Неотрицательности недостаточно для CertStep: нужен строгий gap. -/
noncomputable def mergeOperationalCertStep {k : Type} [Fintype k]
    [Nonempty k] (t : k) (z₁ z₂ : k → ℝ)
    (hgap : 0 < jensenGap z₁ z₂) :
    Hagi.Unified.HonestTransition.CertStep id
      ((Hagi.ceOneHot t z₁ + Hagi.ceOneHot t z₂) / 2)
      (Hagi.ceOneHot t ((z₁ + z₂) / 2)) where
  drop := jensenGap z₁ z₂
  drop_pos := hgap
  descent := by
    show Hagi.ceOneHot t ((z₁ + z₂) / 2)
      ≤ (Hagi.ceOneHot t z₁ + Hagi.ceOneHot t z₂) / 2 - jensenGap z₁ z₂
    rw [merge_energy_bridge]
  budgetSpend := 0
  riskSpend := 0
  delta := 0

/-- Невырожденный merge CertStep: z₁=0, z₂=(a,−a), a≠0.
Строгий gap получен из `jensenGap_pos_witness`, не декларирован. -/
noncomputable def mergeStrictCertStep (t : Fin 2) (a : ℝ) (ha : a ≠ 0) :
    let z₁ : Fin 2 → ℝ := fun _ => 0
    let z₂ : Fin 2 → ℝ := fun i => if i = 0 then a else -a
    Hagi.Unified.HonestTransition.CertStep id
      ((Hagi.ceOneHot t z₁ + Hagi.ceOneHot t z₂) / 2)
      (Hagi.ceOneHot t ((z₁ + z₂) / 2)) := by
  dsimp only
  exact mergeOperationalCertStep t _ _
    (jensenGap_pos_witness a ha)

/-!
## мост слияния для ПРОИЗВОЛЬНЫХ слияний выпуклой комбинацией

Мост R263 выше разряжает `h_emp_merge` лишь для плоской
конкатенации двух экспертов `(z₁+z₂)/2`. Взвешенная оценка Йенсена
`Hagi.Core.lse_weighted_le` (InfoCore) закрывает класс ВСЕХ конечных
операторов слияния выпуклой комбинацией: при строго положительных
весах `w` с `∑ a, w a = 1` смесь `z_w = ∑ a, w a • z a` (α-смешение
двух экспертов, равномерное среднее N экспертов и прореженные смеси)
удовлетворяет закону слияния со взвешенным зазором Йенсена. Операторы
ВНЕ класса выпуклых комбинаций (адамаровы / блочно-диагональные
параметрические слияния) остаются внешними — посылка остаётся честно
ЧАСТИЧНОЙ, но теперь покрывает весь выпуклый класс.

-/

section WeightedMerge

variable {k : Type} [Fintype k] [Nonempty k] {N : ℕ}

/-- Взвешенный зазор Йенсена слияния N детей:
разногласие на уровне нормировщика `∑ w·lse − lse(mixture)`, которое
дети усредняют (взвешенная теория `lse` ядра Core). -/
noncomputable def jensenGapW (w : Fin N → ℝ) (z : Fin N → k → ℝ) : ℝ :=
  ∑ a, w a * Hagi.lse (z a) - Hagi.lse (∑ a, w a • z a)

/-- Взвешенный зазор неотрицателен — взвешенный Йенсен для `lse`
(`Hagi.Core.lse_weighted_le`). -/
theorem jensenGapW_nonneg (w : Fin N → ℝ) (z : Fin N → k → ℝ)
    (hw : ∀ a, 0 < w a) (hw' : ∑ a, w a = 1) :
    0 ≤ jensenGapW w z := by
  have h := Hagi.Core.lse_weighted_le w z hw hw'
  unfold jensenGapW
  linarith

/-- **Взвешенный мост энергии слияния**: для каждого токена
`t` перекрёстная энтропия модели, слитой выпуклой комбинацией, РОВНО
равна взвешенному среднему детей минус взвешенный зазор Йенсена.
Отсюда следуют и закон стадии `mergeEnergy ≤ growEnergy − gap`
(здесь равенство), и знак `gap ≥ 0`. Обобщает `merge_energy_bridge`
(случай равных двух экспертов). -/
theorem merge_energy_bridgeW (t : k) (w : Fin N → ℝ) (z : Fin N → k → ℝ)
    (hw' : ∑ a, w a = 1) :
    Hagi.ceOneHot t (∑ a, w a • z a)
      = ∑ a, w a * Hagi.ceOneHot t (z a) - jensenGapW w z := by
  have htv : (∑ a, w a • z a) t = ∑ a, w a * z a t := by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => rfl
  unfold Hagi.ceOneHot jensenGapW
  rw [htv]
  have hsplit : ∑ a, w a * (Hagi.lse (z a) - z a t)
      = ∑ a, w a * Hagi.lse (z a) - ∑ a, w a * z a t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit]
  ring

/-- **h_emp_merge для всего класса выпуклых комбинаций**: при
поля журнала стадий, считанных с произвольной конечной выпуклой
смеси (`growEnergy` = взвешенное среднее CE детей, `mergeEnergy` =
CE слитой модели, `gap` = взвешенный зазор Йенсена), посылка слияния
капстоуна выполнена — выведена, а не
постулирована. `h_emp_merge_of_bridge` —
случай равных двух экспертов. -/
theorem h_emp_merge_of_bridgeW (t : k) (w : Fin N → ℝ)
    (z : Fin N → k → ℝ) (hw : ∀ a, 0 < w a) (hw' : ∑ a, w a = 1) :
    Hagi.ceOneHot t (∑ a, w a • z a)
      ≤ ∑ a, w a * Hagi.ceOneHot t (z a) - jensenGapW w z
      ∧ 0 ≤ jensenGapW w z :=
  ⟨le_of_eq (merge_energy_bridgeW t w z hw'),
    jensenGapW_nonneg w z hw hw'⟩

end WeightedMerge

end Hagi.Examples

namespace Hagi

end Hagi

set_option linter.style.header false

/-!
# R263 (аудит §2.1): свидетель невырожденности для `CorePremises`

Центральная претензия аудита: выполнимость набора посылок капстоуна
`CorePremises` нигде не показана — нет ни `example`, ни
`#guard`, ничто не привязывает 16 конъюнктов к реальному циклу.

Этот модуль предъявляет ОДИН конкретный цикл, где каждый закон стадии
`h_emp_*` выполнен с равенством (вырожденный, но согласованный
экземпляр журнала), и — содержательная часть — конъюнкт ошибки
квантования `quantErr ≤ 1/2` (h_emp_dist) ВЫВЕДЕН из троичной теории
на уровне элементов
(`Runtime.TernaryExact.qTern_error_in`, которая, в свою очередь, делегирует
`Energy.Ternary.roundTern_error_scaled` ← `roundTern_error`),
а не постулирован:

  quantErr := |w₀ − qTern 1 w₀| с w₀ = 1/4 (реальный вес вне сетки;
  троичный квантователь округляет его до 0), а оценка полушага —
  теорема троичного округления.

Остальные законы стадий выбраны равенствами (экземпляр журнала);
h_emp_merge разряжен для класса конкатенации мостом выше.

-/

open Real Finset InnerProductSpace Hagi Hagi.Foundations

namespace Hagi.Examples

/-- Искажение веса свидетеля, обоснованное троичностью:
сжатый вес равен `qTern 1 (1/4) = roundTern (1/4) = 0`,
а оценка полушага — `qTern_error_in` (делегирует
`roundTern_error_scaled` ← `roundTern_error`). -/
theorem witness_quantErr_bounded :
    |(1/4 : ℝ) - qTern 1 (1/4)| ≤ 1 / 2 := by
  have hin : ternInRange 1 (1/4) := by
    unfold ternInRange
    norm_num
  exact qTern_error_in 1 (1/4) one_pos hin

section Witness

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Цикл-свидетель: одно исходное состояние `S₀` в начале координат с
нулевыми зазорами/приращениями/затратами/рисками и энергиями, закреплёнными
на общем `E`; телеметрия проб — нулевой вектор, а сжатый
вес равен `1/4`, его троичное искажение несёт
`witness_quantErr_bounded`. -/
noncomputable def S₀ (E : ℝ) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Hagi.GenState X where
  weightDim := 1
  weights := fun _ => 1/4
  params := 0
  experts := 0
  energy := E
  protectedRisk := 0
  budget := 0
  gap := 0
  dataField := 0
  capability := 0
  verifier := 0
  runtimeError := 0
  stepDir := 0
  grad := 0
  sp := { eta := 0, L := 1, kappa := 0, s := 1 }
  effects := {
    growGain := 0
    growCost := 0
    growRisk := 0
    growEnergy := E
    mergeEnergy := E
    mergeRisk := 0
    mergeCost := 0
    jointEnergy := E
    jointRisk := 0
    jointCost := 0
    quantErr := |1/4 - qTern 1 (1/4)|
    compressEnergy := E
    compressRisk := 0
    compressCost := 0
  }
  gen := ⟨0, 0, 0, 0, 0⟩

/-- Состояние после цикла: композиция
`compress (joint (merge (grow S₀)))` на трёх носителях, которые читают
закон счёта и закон потенциала; остальная (несвязанная)
телеметрия сохраняет значения исходного состояния. -/
noncomputable def S₁ (E : ℝ) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Hagi.GenState X where
  weightDim := 1
  weights := fun _ => 1/4
  params := 0
  experts := 1
  energy := E
  protectedRisk := 0
  budget := 0
  gap := 0
  dataField := 0
  capability := 0
  verifier := 0
  runtimeError := 0
  stepDir := 0
  grad := 0
  sp := { eta := 0, L := 1, kappa := 0, s := 1 }
  effects := {
    growGain := 0
    growCost := 0
    growRisk := 0
    growEnergy := E
    mergeEnergy := E
    mergeRisk := 0
    mergeCost := 0
    jointEnergy := E
    jointRisk := 0
    jointCost := 0
    quantErr := |1/4 - qTern 1 (1/4)|
    compressEnergy := E
    compressRisk := 0
    compressCost := 0
  }
  gen := ⟨0, 0, 0, 0, 0⟩

/-!
## Невырожденный свидетель (R357): положительные зазор и приращение

`corePremises_nonvacuous` закрепляет конъюнкты равенствами с нулевым
зазором/приращением — выполнимо, но вырожденно. Приведённый ниже
НЕвырожденный свидетель подаёт в конъюнкт слияния СТРОГИЙ зазор Йенсена
двух по-настоящему несогласных экспертов (`jensenGap_pos_witness`,
R356): `gap := g > 0`, `growGain := g`, энергии сцеплены
`E → E−g → E−2g`, так что цикл строго уменьшает журнал энергии,
а каждый закон `h_emp_*` выполнен. h_emp_merge здесь
ИНСТАНЦИИРОВАН теорией lse слоя Core (MergeBridge), а не выбран
произвольно.
-/

/-- Измеренный строгий зазор разногласия свидетеля. -/
noncomputable def witnessGap : ℝ :=
  jensenGap (fun _ : Fin 2 => (0:ℝ))
    (fun i : Fin 2 => if i = 0 then (1:ℝ) else -1)

theorem witnessGap_pos : 0 < witnessGap :=
  jensenGap_pos_witness 1 one_ne_zero

/-- Исходное состояние невырожденного свидетеля: `gap := g > 0`, `growGain := g`,
энергии сцеплены `E → E−g → E−2g` (grow, затем merge при
строгом зазоре); стадии joint и compress пропускают при
`eta = 0`, `kappa = 0`. -/
noncomputable def Spos (E : ℝ) : Hagi.GenState X where
  weightDim := 1
  weights := fun _ => 1/4
  params := 0
  experts := 0
  energy := E
  protectedRisk := 0
  budget := 0
  gap := witnessGap
  dataField := 0
  capability := 0
  verifier := 0
  runtimeError := 0
  stepDir := 0
  grad := 0
  sp := { eta := 0, L := 1, kappa := 0, s := 1 }
  effects := {
    growGain := witnessGap
    growCost := 0
    growRisk := 0
    growEnergy := E - witnessGap
    mergeEnergy := E - 2 * witnessGap
    mergeRisk := 0
    mergeCost := 0
    jointEnergy := E - 2 * witnessGap
    jointRisk := 0
    jointCost := 0
    quantErr := |1/4 - qTern 1 (1/4)|
    compressEnergy := E - 2 * witnessGap
    compressRisk := 0
    compressCost := 0
  }
  gen := ⟨0, 0, 0, 0, 0⟩

/-- Состояние после невырожденного свидетеля: поля журнала
составного преемника (energy = выход стадии compress `E − 2g`)
с продвинутым счётчиком экспертов. -/
noncomputable def Spos' (E : ℝ) : Hagi.GenState X :=
  { Spos E with
    experts := 1
    energy := E - 2 * witnessGap
    capability := witnessGap }

/-! ## Препятствие одного шага (аудит v8, полный контракт)

При ПОЛНОМ контракте перехода (аудит v8 §2.3) измеренная запись `effects`
состояния копируется каждой стадией дословно, поэтому шаг цикла
сохраняет измеренные эффекты стадий ИНВАРИАНТНЫМИ.
Последовательные продуктивные шаги тогда невозможны при честном
журнале (`kappa = 0`): законы стадий на СЛЕДУЮЩЕМ шаге требуют
`growEnergy ≤ compressEnergy − growGain` (закон grow читает
ВЫХОДНУЮ энергию цикла), тогда как композиция на ТЕКУЩЕМ шаге
вынуждает `compressEnergy ≤ mergeEnergy ≤ growEnergy − gap − c`
с `c = η⟪g,d⟫ − Lη²‖d‖²/2 ≥ 0` (зазор слияния + спуск SafeQP).
Свидетели горизонта поэтому останавливаются на ОДНОМ продуктивном шаге;
многошаговый свидетель капстоуна — холостой орбит
(`Assumptions.trunc_idle_witness`). Такова формальная форма
препятствия: журнал измеренных эффектов нужно переинтерпретировать
по стадиям, прежде чем смогут существовать многошаговые
продуктивные траектории. -/

set_option maxHeartbeats 800000 in
-- the 16-conjunct full-contract record proof chokes whnf at default heartbeats
/-- **Препятствие одного шага**: при полном контракте перехода два
последовательных шага `CorePremises` вынуждают строго
положительную суммарную потерю журнала `gap + c + growGain` при
неотрицательном бюджете цикла — невозможно, если зазор слияния строго
положителен, измеренное приращение grow неотрицательно, а журнал
сжатия честен (`kappa = 0`). -/
theorem corePremises_single_step_obstruction {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S S' S'' : Hagi.GenState X) (epsQ epsQ' : ℝ)
    (w : Fin 5 → ℝ)
    (h1 : CorePremises S S' epsQ w)
    (h2 : CorePremises S' S'' epsQ' w)
    (hgap : 0 < S.toGrowthState.gap)
    (hga : 0 ≤ S.toGrowthState.effects.growGain)
    (hkappa : S.toGrowthState.sp.kappa = 0) : False := by
  obtain ⟨_, hgrow1, hmerge, hL, heta, heta0, hdesc, hsmooth, _, _,
    _, _, hlip, heq, _, _⟩ := h1
  obtain ⟨_, hgrow2, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h2
  -- the full transition copies the measured effects verbatim
  have heff : S'.toGrowthState.effects = S.toGrowthState.effects := by
    rw [heq]; simp [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  have hEn : S'.toGrowthState.energy
      = S.toGrowthState.effects.compressEnergy := by
    rw [heq]; simp [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  rw [hEn, heff] at hgrow2
  -- the honest compression ledger: compress cannot gain (kappa = 0)
  have hlip0 : S.toGrowthState.effects.compressEnergy
      ≤ S.toGrowthState.effects.jointEnergy := by
    rw [hkappa] at hlip
    simpa using hlip
  -- c := η⟪g,d⟫ − Lη²‖d‖²/2 ≥ 0 from the SafeQP window (η ≤ 1/L)
  set eta := S.toGrowthState.sp.eta with hetaE
  set L := S.toGrowthState.sp.L with hLE
  set I := ⟪S.toGrowthState.grad, S.toGrowthState.stepDir⟫_ℝ with hIE
  set N := ‖S.toGrowthState.stepDir‖ ^ 2 with hNE
  have hLpos : 0 < L := hL
  have hetaL : eta * L ≤ 1 := by
    calc eta * L ≤ (1 / L) * L := mul_le_mul_of_nonneg_right heta hLpos.le
      _ = 1 := by field_simp
  have hN0 : 0 ≤ N := sq_nonneg _
  have hI0 : 0 ≤ I := by
    have hNI : N ≤ I := hdesc
    linarith
  have hA0 : 0 ≤ eta * N := by nlinarith [heta0, hN0]
  have hbound : L * eta ^ 2 * N ≤ eta * N := by nlinarith [hetaL, hA0]
  have k1 : eta * N ≤ eta * I := by nlinarith [heta0, hdesc, hI0, hN0]
  have hcpos : 0 ≤ eta * I - L * eta ^ 2 * N / 2 := by
    have h2b : (0 : ℝ) ≤ eta * N / 2 := by nlinarith [hA0]
    linarith
  -- the stranglehold: gap + c + growGain must fit a nonnegative budget
  linarith

/-!
## Регрессии аудита: дефекты двух циклов как теоремы (P1)

Два структурных факта, выявленных независимыми аудитами,
формализованы так, что дефект модели ДОКАЗАН, а не изложен словами:

1. два последовательных `CorePremises` вынуждают собственный сертификат
   прогресса прогона быть неположительным:
   `decrease <= kappa*s*(quantErr - 1/2) <= 0` — the fixed
   запись `effects` не может дважды сертифицировать положительный прогресс;
2. аддитивный рост способности состояния (каждый шаг полного цикла
   добавляет одно и то же измеренное `growGain`) вместе с фактором
   насыщения `(1+alpha)`, навязанным конусом, несовместен на ДВУХ шагах
   при `alpha > 0`, `C0 > 0`.
-/

/-- **Регрессия двух циклов (общая kappa)**: два последовательных шага
шага `CorePremises` при переходе с фиксированными эффектами
влекут `(verify S).decrease <= 0` — усиление
`corePremises_single_step_obstruction` со случая `kappa = 0`
до общего журнала сжатия: сертифицированное убывание
не превосходит `kappa*s*(quantErr - 1/2) <= 0`
(так как `quantErr <= 1/2`). Строго положительный сертификат
прогресса не переживает второй цикл. -/
theorem corePremises_two_step_decrease_nonpos {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S S' S'' : Hagi.GenState X) (epsQ epsQ' : ℝ)
    (w : Fin 5 → ℝ)
    (h1 : CorePremises S S' epsQ w)
    (h2 : CorePremises S' S'' epsQ' w) :
    (Hagi.System.verify S.toGrowthState).decrease <= 0 := by
  obtain ⟨_, hgrow1, hmerge, hL, heta, heta0, hdesc, hsmooth, hkap0, hs0,
    _, hq2, hlip, heq, _, _⟩ := h1
  obtain ⟨_, hgrow2, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h2
  have heff : S'.toGrowthState.effects = S.toGrowthState.effects := by
    rw [heq]; simp [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  have hEn : S'.toGrowthState.energy
      = S.toGrowthState.effects.compressEnergy := by
    rw [heq]; simp [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  rw [hEn, heff] at hgrow2
  rw [Hagi.System.verify_decrease]
  set eta := S.toGrowthState.sp.eta with hetaE
  set L := S.toGrowthState.sp.L with hLE
  set I := ⟪S.toGrowthState.grad, S.toGrowthState.stepDir⟫_ℝ with hIE
  set N := ‖S.toGrowthState.stepDir‖ ^ 2 with hNE
  set gain := S.toGrowthState.effects.growGain with hgE
  set gE := S.toGrowthState.effects.growEnergy with hgEn
  set mE := S.toGrowthState.effects.mergeEnergy with hmE
  set jE := S.toGrowthState.effects.jointEnergy with hjE
  set cE := S.toGrowthState.effects.compressEnergy with hcE
  set gapv := S.toGrowthState.gap with hgapE
  -- SafeQP window: eta*L <= 1
  have hetaL : eta * L <= 1 := by
    calc eta * L <= (1 / L) * L := mul_le_mul_of_nonneg_right heta hL.le
      _ = 1 := by field_simp
  have hGN0 : 0 <= eta * N := mul_nonneg heta0 (sq_nonneg _)
  -- cone-side: eta*N <= eta*I (from ||d||^2 <= <grad,d>)
  have h1a : eta * N <= eta * I := mul_le_mul_of_nonneg_left hdesc heta0
  -- saturation of the smoothness window: L*eta^2*N <= eta*N
  have h1b : L * eta ^ 2 * N <= eta * N := by
    nlinarith [hetaL, hGN0]
  -- honest quantization ledger bound: kappa*s*q <= kappa*s*(1/2)
  have hKQ : S.toGrowthState.sp.kappa * S.toGrowthState.sp.s
      * S.toGrowthState.effects.quantErr
      <= S.toGrowthState.sp.kappa * S.toGrowthState.sp.s * (1 / 2) :=
    mul_le_mul_of_nonneg_left hq2 (mul_nonneg hkap0 hs0)
  -- /2 vs *(1/2): ring-bridge atom
  have hdiv : S.toGrowthState.sp.kappa * S.toGrowthState.sp.s / 2
      = S.toGrowthState.sp.kappa * S.toGrowthState.sp.s * (1 / 2) := by
    ring
  -- the four stage inequalities + the second cycle's grow premise
  have hchain0 : gain + gapv + eta * I - L * eta ^ 2 * N / 2
      - S.toGrowthState.sp.kappa * S.toGrowthState.sp.s
        * S.toGrowthState.effects.quantErr <= 0 := by
    linarith [hgrow2, hmerge, hsmooth, hlip]
  rw [hdiv]
  linarith [hchain0, h1a, h1b, hKQ]

/-- **Регрессия роста на двух шагах**: переходы полного цикла растят
растят способность аддитивно на одно и то же измеренное `growGain`
каждый шаг (запись эффектов копируется дословно), тогда как конус,
продукция и подгонка потолка вынуждают мультипликативное насыщение
`C(t+1) = (1+alpha) * C(t)` (`cone_edge_geometric_growth`). На
горизонте `T = 2` это требует
`alpha * C0 = growGain = alpha * C1` при `C1 = (1+alpha) * C0` —
невозможно при `alpha > 0`, `C0 > 0`. Следовательно,
гипотезы типа `state_capability_takeoff` (с постоянным
измеренным приращением) НЕВЫПОЛНИМЫ на двух шагах: при этом
переходе с фиксированными эффектами посылка роста связанного
капстоуна пуста. -/
theorem full_cycle_two_step_growth_inconsistent {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S : ℕ → Hagi.GenState X) (alpha : ℝ)
    (hα : 0 < alpha)
    (hC0 : 0 < (S 0).toGrowthState.capability)
    (h01 : (S 1).toGrowthState
      = Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (S 0).toGrowthState))))
    (h12 : (S 2).toGrowthState
      = Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (S 1).toGrowthState))))
    -- cone + production + cap, collapsed to the forced bound
    -- alpha * C t <= growGain_t (cone_edge_geometric_growth, t < 2)
    (hgain : ∀ t < 2, alpha * (S t).toGrowthState.capability
      <= (S t).toGrowthState.effects.growGain)
    (hcap : ∀ t < 2, (S (t + 1)).toGrowthState.capability
      <= (1 + alpha) * (S t).toGrowthState.capability) :
    False := by
  -- additive capability step, same measured gain each cycle
  have hstep1 : (S 1).toGrowthState.capability
      = (S 0).toGrowthState.capability
        + (S 0).toGrowthState.effects.growGain := by
    rw [h01]; simp [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  have heff1 : (S 1).toGrowthState.effects
      = (S 0).toGrowthState.effects := by
    rw [h01]; simp [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  have hg1 : (S 1).toGrowthState.effects.growGain
      = (S 0).toGrowthState.effects.growGain := by rw [heff1]
  -- cycle 0: the gain is squeezed to exactly alpha * C0
  have hgain0 := hgain 0 (by omega)
  have hcap0 := hcap 0 (by omega)
  rw [hstep1] at hcap0
  have hr : (1 + alpha) * (S 0).toGrowthState.capability
      = (S 0).toGrowthState.capability
        + alpha * (S 0).toGrowthState.capability := by ring
  have hge0 : (S 0).toGrowthState.effects.growGain
      = alpha * (S 0).toGrowthState.capability := by
    linarith [hgain0, hcap0, hr]
  -- cycle 1: the SAME gain must now cover alpha * C1
  have hgain1 := hgain 1 (by omega)
  rw [hg1, hge0] at hgain1
  -- alpha * C1 <= alpha * C0 with alpha > 0 forces C1 <= C0
  have hcontra : (S 1).toGrowthState.capability
      <= (S 0).toGrowthState.capability := by
    exact le_of_mul_le_mul_left hgain1 hα
  -- but C1 = C0 + alpha*C0 > C0
  have hpos : 0 < alpha * (S 0).toGrowthState.capability :=
    mul_pos hα hC0
  rw [hstep1, hge0] at hcontra
  linarith

/-!
## Полный продуктивный свидетель MasterHAGI (R370, одношаговая форма)

На конкретном носителе `X = ℝ` с одной защищённой областью
(`K = Fin 1`): траектория ПОЛНОГО цикла — рекурсивный орбит
`Mw`, каждый шаг которой ЕСТЬ составной переход
`compress ∘ joint ∘ merge ∘ grow` — на которой выполнена каждая посылка
капстоуна с живыми величинами: ненулевой безопасный шаг, строго
убывающая за один шаг энергия, рост способности на измеренное
приращение grow, честно накопленный в бюджетах риск.

Честная область действия (аудит v8 §5.2 + `corePremises_single_step_obstruction`):
при полном контракте перехода запись измеренных эффектов инвариантна
вдоль цикла, поэтому строго продуктивный прогон не может длиться
больше ОДНОГО шага, пока журнал честен (`kappa = 0`). Многошаговый
свидетель капстоуна — холостой орбит (`Assumptions.trunc_idle_witness`);
продуктивные многошаговые траектории требуют переинтерпретации записи
эффектов по стадиям, где состояние-преемник каждой стадии несёт
измерения СЛЕДУЮЩЕЙ стадии.
stage's measurements.
-/

open Hagi.Step

/-- Измеренные одношаговые эффекты продуктивного свидетеля:
приращение grow `3/2`, зазор слияния `witnessGap`, спуск joint `1`,
расход риска `1/4`, честная ошибка троичного квантования
`|1/4 - qTern 1 (1/4)|` — все ИНВАРИАНТНЫ вдоль цикла (переходы
копируют запись эффектов дословно). -/
noncomputable def MwEffects (E : ℝ) : Hagi.System.StageEffects where
  growGain := 3/2
  growCost := 0
  growRisk := 0
  growEnergy := E - 3/2
  mergeEnergy := E - 3/2 - witnessGap
  mergeRisk := 0
  mergeCost := 0
  jointEnergy := E - 3/2 - witnessGap - 1
  jointRisk := 1/4
  jointCost := 0
  quantErr := |1/4 - qTern 1 (1/4)|
  compressEnergy := E - 3/2 - witnessGap - 1
  compressRisk := 0
  compressCost := 0

/-- Исходное состояние продуктивного свидетеля при `t = 0` (X = ℝ):
живая энергия `E`, нулевой риск, нулевая способность, одна единица бюджета,
строгий зазор Йенсена слияния, ненулевой безопасный шаг (`stepDir = 1`,
`η = 1/2` внутри окна SafeQP против градиента старой области),
измеренные эффекты выше. -/
noncomputable def Mw0 (E : ℝ) : Hagi.GenState ℝ where
  weightDim := 1
  weights := fun _ => 1/4
  params := (0 : ℝ)
  experts := 0
  energy := E
  protectedRisk := 0
  budget := 1
  gap := witnessGap
  dataField := 0
  capability := 0
  verifier := 0
  runtimeError := 0
  stepDir := 1
  grad := 1
  sp := { eta := 1/2, L := 1, kappa := 0, s := 1 }
  effects := MwEffects E
  gen := ⟨0, 0, 0, 0, 0⟩

/-- ОРБИТА свидетеля: `Mw E (t+1)` ОПРЕДЕЛЕНИЕМ равен составному циклу
`compress (joint (merge (grow (Mw E t))))` с перенесённой пробой —
полный контракт перехода выполняется по `rfl` на каждом шаге
(аудит v8 §2.3), арифметический мост не нужен. -/
noncomputable def Mw (E : ℝ) : ℕ → Hagi.GenState ℝ
  | 0 => Mw0 E
  | t + 1 =>
    { toGrowthState :=
        Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (Mw E t).toGrowthState)))
      gen := (Mw E t).gen }

/-- Леммы проекции для орбиты свидетеля: записи каждого шага
проецируются в замкнутые формы по `rfl` (орбит определением является
составным циклом, а записи стадий копируют измеренные эффекты
дословно; тяжёлый simp не нужен). -/
theorem Mw0_energy (E : ℝ) : (Mw E 0).toGrowthState.energy = E := rfl
theorem Mw0_gap (E : ℝ) : (Mw E 0).toGrowthState.gap = witnessGap := rfl
theorem Mw0_stepDir (E : ℝ) : (Mw E 0).toGrowthState.stepDir = 1 := rfl
theorem Mw0_grad (E : ℝ) : (Mw E 0).toGrowthState.grad = 1 := rfl
theorem Mw0_risk (E : ℝ) :
    (Mw E 0).toGrowthState.protectedRisk = 0 := rfl
theorem Mw0_budget (E : ℝ) : (Mw E 0).toGrowthState.budget = 1 := rfl
theorem Mw0_eta (E : ℝ) : (Mw E 0).toGrowthState.sp.eta = 1/2 := rfl
theorem Mw0_L (E : ℝ) : (Mw E 0).toGrowthState.sp.L = 1 := rfl
theorem Mw0_kappa (E : ℝ) : (Mw E 0).toGrowthState.sp.kappa = 0 := rfl
theorem Mw0_s (E : ℝ) : (Mw E 0).toGrowthState.sp.s = 1 := rfl
theorem Mw0_growGain (E : ℝ) :
    (Mw E 0).toGrowthState.effects.growGain = 3/2 := rfl
theorem Mw0_growEnergy (E : ℝ) :
    (Mw E 0).toGrowthState.effects.growEnergy = E - 3/2 := rfl
theorem Mw0_mergeEnergy (E : ℝ) :
    (Mw E 0).toGrowthState.effects.mergeEnergy = E - 3/2 - witnessGap := rfl
theorem Mw0_jointEnergy (E : ℝ) :
    (Mw E 0).toGrowthState.effects.jointEnergy = E - 3/2 - witnessGap - 1 := rfl
theorem Mw0_compressEnergy (E : ℝ) :
    (Mw E 0).toGrowthState.effects.compressEnergy = E - 3/2 - witnessGap - 1 := rfl
theorem Mw0_growCost (E : ℝ) :
    (Mw E 0).toGrowthState.effects.growCost = 0 := rfl
theorem Mw0_mergeCost (E : ℝ) :
    (Mw E 0).toGrowthState.effects.mergeCost = 0 := rfl

theorem Mw0_compressCost (E : ℝ) :
    (Mw E 0).toGrowthState.effects.compressCost = 0 := rfl

theorem Mw0_jointCost (E : ℝ) :
    (Mw E 0).toGrowthState.effects.jointCost = 0 := rfl
theorem Mw0_quantErr (E : ℝ) :
    (Mw E 0).toGrowthState.effects.quantErr = |1/4 - qTern 1 (1/4)| := rfl
theorem Mw0_growRisk (E : ℝ) :
    (Mw E 0).toGrowthState.effects.growRisk = 0 := rfl
theorem Mw0_mergeRisk (E : ℝ) :
    (Mw E 0).toGrowthState.effects.mergeRisk = 0 := rfl
theorem Mw0_jointRisk (E : ℝ) :
    (Mw E 0).toGrowthState.effects.jointRisk = 1/4 := rfl
theorem Mw0_compressRisk (E : ℝ) :
    (Mw E 0).toGrowthState.effects.compressRisk = 0 := rfl

/-- Измеренные эффекты ИНВАРИАНТНЫ вдоль орбиты (переходы стадий
копируют запись эффектов дословно). -/
theorem Mw_effects (E : ℝ) (t : ℕ) :
    (Mw E t).toGrowthState.effects = MwEffects E := by
  induction t with
  | zero => rfl
  | succ n ih => exact ih

theorem Mw0_effects (E : ℝ) :
    (Mw E 0).toGrowthState.effects = MwEffects E := rfl

theorem Mw0_cap (E : ℝ) :
    (Mw E 0).toGrowthState.capability = 0 := rfl

/-- Закон риска шага орбиты: один `1/4` jointRisk за цикл. -/
theorem Mw_risk_succ (E : ℝ) (t : ℕ) :
    (Mw E (t + 1)).toGrowthState.protectedRisk
      = (Mw E t).toGrowthState.protectedRisk + (1/4 : ℝ) := by
  show (Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (Mw E t).toGrowthState)))).protectedRisk = _
  simp only [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  rw [Mw_effects]
  simp only [MwEffects]
  ring

theorem Mw1_energy (E : ℝ) :
    (Mw E 1).toGrowthState.energy = E - 3/2 - witnessGap - 1 := by
  show (Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (Mw E 0).toGrowthState)))).energy = _
  simp only [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress, Mw0_effects, MwEffects]

theorem Mw1_cap (E : ℝ) :
    (Mw E 1).toGrowthState.capability
      = (Mw E 0).toGrowthState.capability + (3/2 : ℝ) := by
  show (Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (Mw E 0).toGrowthState)))).capability = _
  simp only [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress]
  rw [Mw0_effects, Mw0_cap]
  simp only [MwEffects]
  try norm_num

theorem Mw1_risk (E : ℝ) :
    (Mw E 1).toGrowthState.protectedRisk = 1/4 := by
  show (Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (Mw E 0).toGrowthState)))).protectedRisk = _
  simp only [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress, Mw0_effects]
  simp only [MwEffects]
  rw [Mw0_risk]
  norm_num

/-- Одношаговый орбит удовлетворяет ПОЛНЫМ `CorePremises`
(аудит v8: контракт перехода — это `rfl`, так как `Mw E 1` определением
является составным циклом). -/
theorem mw_core_premises (E : ℝ) :
    CorePremises (Mw E 0) (Mw E 1) 0 (fun _ => 0) := by
  have hfull : FullCycleRefinement (Mw E 0) (Mw E 1) 0 :=
    ⟨rfl, by intro i; simp [Mw, Hagi.Qvec]⟩
  unfold CorePremises
  rw [Mw0_gap, Mw0_energy, Mw0_growGain, Mw0_growEnergy, Mw0_mergeEnergy,
    Mw0_jointEnergy, Mw0_compressEnergy, Mw0_quantErr,
    Mw0_stepDir, Mw0_grad, Mw0_eta, Mw0_L, Mw0_kappa, Mw0_s]
  refine ⟨le_of_lt witnessGap_pos,
    le_of_eq (by ring),
    le_of_eq (by ring),
    by norm_num,
    by norm_num,
    by norm_num,
    by norm_num <;> simp,
    by norm_num <;> try linarith,
    by norm_num,
    by norm_num,
    abs_nonneg _,
    witness_quantErr_bounded,
    by norm_num,
    hfull.1,
    (by intro i; simp [Mw, Hagi.Qvec]),
    by simp [Qgen, Hagi.Qvec]⟩

/-- **Продуктивный свидетель MasterHAGI** (R370, один шаг):
на горизонте 1 КАЖДАЯ посылка капстоуна выполнена одновременно с
живыми величинами — ненулевой безопасный шаг (`stepDir = 1`,
`η = 1/2` внутри окна SafeQP), строго убывающая энергия, рост
способности на измеренное приращение `3/2`, честно накопленный риск
(`1/4`) — на траектории, чей шаг ОПРЕДЕЛЕНИЕМ является полный цикл
(`FullCycleRefinement` по `rfl`); заключение `CertifiedHAGIInvariant`
следует из самого `MasterHAGI`. -/
theorem masterhagi_productive_witness (E : ℝ) :
    ∃ (S : ℕ → Hagi.GenState ℝ),
      (S 1).toGrowthState.energy < (S 0).toGrowthState.energy
        ∧ (S 0).toGrowthState.stepDir ≠ 0
        ∧ (S 1).toGrowthState.capability
            = (S 0).toGrowthState.capability + (3/2 : ℝ)
        ∧ (S 1).toGrowthState.protectedRisk = 1/4
        ∧ CertifiedHAGIInvariant 1
            (fun t => (S t).toGrowthState.protectedRisk)
            (fun t => hagiPotential (S t) 0 1 0 (fun _ => 0))
            (fun t => 2 * (3/2 : ℝ) ^ t)
            (fun t => (S t).toGrowthState.budget)
            (fun t => (verify (S t).toGrowthState).budgetSpend)
            (fun t => Qgen (S t).gen (fun _ => 0))
            (fun t => ∑ i : Fin 1, (2 : ℝ))
            (1/2 : ℝ)
            (0 - (hagiPotential (S 0) 0 1 0 (fun _ => 0)
              - (E - 3/2 - witnessGap - 1)) / 1) := by
  refine ⟨Mw E, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Mw1_energy, Mw0_energy]
    linarith [witnessGap_pos]
  · rw [Mw0_stepDir]
    norm_num
  · rw [Mw1_cap, Mw0_cap]
    try ring
  · exact Mw1_risk E
  · -- the capstone itself, on the full-cycle orbit
    have hd : ∀ t < 1, (Mw E t).toGrowthState.stepDir ≠ 0 := by
      intro t ht
      have h0 : t = 0 := by omega
      subst h0
      rw [Mw0_stepDir]
      norm_num
    have hlip : ∀ t < 1, ∀ i : Fin 1, (1/4 : ℝ) ≤ -(1/2) *
        ⟪(fun _ => (-1:ℝ)) i, (Mw E t).toGrowthState.stepDir⟫_ℝ
        + 1 * (1/2) * (1/2)
          * ‖(Mw E t).toGrowthState.stepDir‖ ^ 2 / 2 := by
      intro t ht i
      have h0 : t = 0 := by omega
      subst h0
      rw [Mw0_stepDir]
      norm_num
    have heta : ∀ t < 1, (1/2 : ℝ)
        ≤ safeqpEtaMax (K := Fin 1) (fun _ => (-1:ℝ))
            (fun _ => 2) (fun _ => 1)
            (Mw E t).toGrowthState.stepDir := by
      intro t ht
      have h0 : t = 0 := by omega
      subst h0
      rw [Mw0_stepDir, le_safeqpEtaMax_iff]
      refine ⟨by norm_num, ?_⟩
      intro i
      norm_num
    have hsum : ∀ t < 1,
        (Mw E (t + 1)).toGrowthState.protectedRisk
        = (Mw E t).toGrowthState.protectedRisk
          + ∑ i : Fin 1, (1/4 : ℝ) := by
      intro t ht
      rw [Mw_risk_succ]
      simp
    have hnet : ∀ t < 1, 0 * (verify (Mw E t).toGrowthState).riskSpend
        + 1 * 0 ≤ (verify (Mw E t).toGrowthState).decrease := by
      intro t ht
      have h0 : t = 0 := by omega
      subst h0
      unfold verify
      simp only [gainJoint]
      rw [Mw0_growGain, Mw0_gap, Mw0_eta, Mw0_stepDir, Mw0_kappa, Mw0_s,
        Mw0_growRisk, Mw0_mergeRisk, Mw0_jointRisk, Mw0_compressRisk]
      norm_num
      linarith [witnessGap_pos]
    have hbud : ∑ t ∈ Finset.range 1,
        (verify (Mw E t).toGrowthState).budgetSpend
      ≤ (Mw E 0).toGrowthState.budget := by
      rw [Finset.sum_range_one]
      show ((Mw E 0).toGrowthState.effects.growCost
          + (Mw E 0).toGrowthState.effects.mergeCost
          + (Mw E 0).toGrowthState.effects.jointCost
          + (Mw E 0).toGrowthState.effects.compressCost : ℝ)
        ≤ (Mw E 0).toGrowthState.budget
      rw [Mw0_growCost, Mw0_mergeCost, Mw0_jointCost,
        Mw0_compressCost, Mw0_budget]
      norm_num
    have hrnn : ∀ t, 0 ≤ (Mw E t).toGrowthState.protectedRisk := by
      intro t
      induction t with
      | zero => rw [Mw0_risk]; try norm_num
      | succ n ih => rw [Mw_risk_succ]; linarith
    have hEmin : E - 3/2 - witnessGap - 1
        ≤ (Mw E 1).toGrowthState.energy := by
      rw [Mw1_energy]
      try linarith
    exact Hagi.Unified.MasterHAGI (fun t => Mw E t) 0 1 0
      (E - 3/2 - witnessGap - 1) (fun _ => 0) (by norm_num) (by norm_num)
      (fun _ => 0) (by norm_num) 1
      (fun _ _ => (-1 : ℝ)) (fun _ _ => 1/4) (fun _ _ => 2)
      (fun _ _ => 1) (fun _ => 1/2)
      (by norm_num) (by norm_num) (by norm_num)
      hd hlip heta hsum
      (fun t _ => by
        have h0 : t = 0 := by omega
        subst h0
        exact mw_core_premises E)
      hnet hbud hrnn hEmin
      (fun t => 2 * (3/2 : ℝ) ^ t) (fun t => (3/2 : ℝ) ^ t)
      (fun t => (3/2 : ℝ) ^ t) (fun _ => 0)
      (1/2) 1 (1/2) (1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun t => by
        rw [pow_succ]
        ring)
      (fun t => by
        norm_num)
      (fun t => by
        rw [pow_succ]
        exact le_of_eq (by ring))
      (fun t => by
        rw [pow_succ]
        exact le_of_eq (by ring))
      (fun t => by
        have hpos : (0:ℝ) < 2 * (3/2 : ℝ) ^ t := by positivity
        norm_num)

/-- **Невырожденный свидетель невырожденности**: `CorePremises` с
полным контрактом выполнимы со СТРОГО положительным зазором Йенсена и
измеренным приращением — одношаговый орбит `Mw` платит приращение grow
`3/2` и честный зазор слияния `witnessGap`. -/
theorem corePremises_nonvacuous_strict (E : ℝ) :
    ∃ S S' : Hagi.GenState ℝ, ∃ epsQ : ℝ, ∃ w : Fin 5 → ℝ,
      CorePremises S S' epsQ w ∧ 0 < S.toGrowthState.gap
        ∧ 0 < S.toGrowthState.effects.growGain :=
  ⟨Mw E 0, Mw E 1, 0, fun _ => 0, mw_core_premises E,
    witnessGap_pos, by show 0 < (3/2 : ℝ); norm_num⟩

/-- **Свидетель невырожденности**: `CorePremises` с полным контрактом
выполнимы (на самом деле строго — см.
`corePremises_nonvacuous_strict`). -/
theorem corePremises_nonvacuous (E : ℝ) :
    ∃ S S' : Hagi.GenState ℝ, ∃ epsQ : ℝ, ∃ w : Fin 5 → ℝ,
      CorePremises S S' epsQ w :=
  ⟨Mw E 0, Mw E 1, 0, fun _ => 0, mw_core_premises E⟩

end Witness

/-!
## Мост T ≥ 2 для `state_capability_takeoff`

`full_cycle_two_step_growth_inconsistent` выше нуждается в схлопнутой
посылке `alpha * C t <= growGain_t` (t < 2). Этот раздел выводит её
из ТОЧНЫХ содержательных посылок `Hagi.Unified.state_capability_takeoff`
плюс `2 <= T`: конус при `t = 0` распространяется на `t = 1` ОДНИМ
применением `frontier_cone_inductive` (только его экземпляр `t = 0`),
а посылка продукции `gamma * D t <= growGain_t` убирает множитель `gamma > 0`.
Это точная недостающая негативная специализация: гипотезы взлёта на
уровне состояния уже невыполнимы на двухшаговом окне. Пять посылок
`h_emp_*` остаются измеренными эмпирическими входами; здесь они
не закрываются.


-/

/-- При точных посылках `state_capability_takeoff` и горизонте
`2 <= T` двухшаговая невозможность
`full_cycle_two_step_growth_inconsistent` уже срабатывает: база
конуса и один индуктивный шаг дают `alpha * C t <= growGain_t`
при `t < 2`, а переходы полного цикла копируют запись эффектов
дословно. Заключает `False`; не утверждает следствий для обучения
или оптимизации. -/
theorem state_capability_two_step_inconsistent {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : ℕ → Hagi.GenState X) (epsG : ℕ → ℝ)
    (alpha gamma rho beta : ℝ) (xi D : ℕ → ℝ) (T : ℕ)
    (hα : 0 < alpha) (hγ : 0 < gamma) (hρ : 0 ≤ rho)
    (hC0 : 0 < (S 0).toGrowthState.capability)
    (hT : 2 ≤ T)
    (hfull : ∀ t < T, FullCycleRefinement (S t) (S (t + 1)) (epsG t))
    (h_emp_cone0 : alpha / gamma * (S 0).toGrowthState.capability
      ≤ D 0)
    (h_emp_gain_prod : ∀ t < T, gamma * D t
      ≤ (S t).toGrowthState.effects.growGain)
    (h_emp_dyn : ∀ t < T, rho * D t
        + beta * (S t).toGrowthState.capability - xi t
      ≤ D (t + 1))
    (h_emp_C_cap : ∀ t < T, (S (t + 1)).toGrowthState.capability
      ≤ (1 + alpha) * (S t).toGrowthState.capability)
    (h_emp_beta : ∀ t < T, alpha / gamma * ((1 + alpha) - rho)
        + xi t / (S t).toGrowthState.capability ≤ beta) :
    False := by
  -- one inductive cone step: t = 0 only
  have hcone1 : alpha / gamma * (S 1).toGrowthState.capability
      ≤ D 1 :=
    Hagi.Foundations.frontier_cone_inductive
      (fun t => (S t).toGrowthState.capability) D xi
      alpha gamma rho beta hα hγ hρ 0 hC0 h_emp_cone0
      (h_emp_dyn 0 (by omega)) (h_emp_C_cap 0 (by omega))
      (h_emp_beta 0 (by omega))
  -- cone (t < 2) clears gamma and meets production
  have hgain : ∀ t < 2, alpha * (S t).toGrowthState.capability
      ≤ (S t).toGrowthState.effects.growGain := by
    intro t ht
    have hcone : alpha / gamma * (S t).toGrowthState.capability
        ≤ D t := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact h_emp_cone0
      · exact hcone1
    -- alpha * C t = gamma * (alpha / gamma * C t), gamma ≠ 0
    have hrw : alpha * (S t).toGrowthState.capability
        = gamma * (alpha / gamma * (S t).toGrowthState.capability) := by
      field_simp
    rw [hrw]
    exact le_trans (mul_le_mul_of_nonneg_left hcone hγ.le)
      (h_emp_gain_prod t (by omega))
  -- full-cycle transitions expose the copied effects equations
  have h01 : (S 1).toGrowthState
      = Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (S 0).toGrowthState))) :=
    (hfull 0 (by omega)).1
  have h12 : (S 2).toGrowthState
      = Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (S 1).toGrowthState))) := by
    simpa using (hfull 1 (by omega)).1
  exact full_cycle_two_step_growth_inconsistent S alpha hα hC0 h01 h12 hgain
    (fun t ht => h_emp_C_cap t (by omega))

end Hagi.Examples
