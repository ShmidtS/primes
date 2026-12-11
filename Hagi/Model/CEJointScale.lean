/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.CEGroupedScale

/-!
# CEJointScale — канон совместной шкалы/шкалы выбора

Включает общий сертифицированный конечный интерфейс выбора шкалы
(`ScaleChoice`).  Пространства имён без изменений.
-/

/-!
# Связанная сертификация на конечных диадических шкалах

Для носителя из полных пяти ячеек `CEGroupedScale` этот модуль минимизирует
`min (Σg blockPenalty_g, jointObservedPenalty)` по полному конечному
пространству функций `Fin G → DyadicScaleCode`.  Ветка совместного наблюдаемого
штрафа выявляет возможное сокращение между блоками; ветка раздельного штрафа
сохраняет раздельный сертификат `CEGroupedScale`.  Ни одна ветка не является
точным изменением кросс-энтропии, а для выбранного назначения не заявлена
минимальность фактической кросс-энтропии.
Полный логический перебор содержит `CEGroupedScale.jointCandidateCount G = 255 ^ G`
назначений.  Это не оптимизатор `255 * G` и не утверждение о нативном исполнении,
хранении или тайминге.  Результат о кодеке фиксированной ширины касается только
существующего конечного семейства.  Здесь ничего не утверждается о качестве вне
выборки, произвольном дополнении размерности, энтропийно-оптимальном хранении
или универсальном оптимуме архитектуры.
Формы доказательств адаптируют `CEQuantized.ceOneHot_le_of_abs_sub_le`, точное
совместное разложение и конечный селектор `CEGroupedScale`, а также фактические
упакованные соглашения о преемнике из `CEPackedStep`.
-/

set_option relaxedAutoImplicit false
set_option linter.style.openClassical false

open scoped Matrix

namespace Hagi.Model.CEJointScale

open Hagi.Model
open Hagi.Model.CEGroupedScale

/-- Удвоенное фактическое суммарное абсолютное смещение логитов одного совместного обновления. -/
noncomputable def jointObservedPenalty {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) : ℝ :=
  2 * ∑ v, |ceLogits X (jointParameters e w scales) v - ceLogits X w v|

/-- Точный совместный наблюдаемый штраф неотрицателен для произвольных вещественных данных. -/
theorem jointObservedPenalty_nonneg {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    0 ≤ jointObservedPenalty e X w scales := by
  unfold jointObservedPenalty
  positivity

/-- Каждое смещение совместного логита ограничено одноэлементным слагаемым
наблюдаемого штрафа; посылка о непустом словаре не нужна. -/
theorem abs_ceLogits_joint_sub_le_jointObservedPenalty_half {G : ℕ}
    {V : Type} [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) (v : V) :
    |ceLogits X (jointParameters e w scales) v - ceLogits X w v| ≤
      jointObservedPenalty e X w scales / 2 := by
  have h := Finset.single_le_sum
    (fun u _hu => abs_nonneg
      (ceLogits X (jointParameters e w scales) u - ceLogits X w u))
    (Finset.mem_univ v)
  unfold jointObservedPenalty
  linarith

/-- Фактическая one-hot CE возрастает не более чем на точное совместное наблюдаемое значение. -/
theorem ceOneHot_joint_le_jointObservedPenalty {G : ℕ} {V : Type} [Fintype V]
    [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    Hagi.ceOneHot t (ceLogits X (jointParameters e w scales)) ≤
      Hagi.ceOneHot t (ceLogits X w) + jointObservedPenalty e X w scales := by
  have hce := CEQuantized.ceOneHot_le_of_abs_sub_le t
    (ceLogits X (jointParameters e w scales)) (ceLogits X w)
    (jointObservedPenalty e X w scales / 2)
    (abs_ceLogits_joint_sub_le_jointObservedPenalty_half e X w scales)
  have htwice : 2 * (jointObservedPenalty e X w scales / 2) =
      jointObservedPenalty e X w scales := by ring
  rw [htwice] at hce
  exact hce

/-- Связанное наблюдаемое смещение не больше суммы локальных наблюдаемых
смещений.  Значения локальной CE никогда не складываются. -/
theorem jointObservedPenalty_le_sum_groupObservedPenalty {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    jointObservedPenalty e X w scales ≤
      ∑ g, groupObservedPenalty e X w g (scales g) := by
  unfold jointObservedPenalty groupObservedPenalty
  calc
    2 * ∑ v, |ceLogits X (jointParameters e w scales) v - ceLogits X w v| ≤
        2 * ∑ v, ∑ g,
          |ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply Finset.sum_le_sum
      intro v _hv
      rw [ceLogits_joint_sub_eq_sum_blocks]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = 2 * ∑ g, ∑ v,
          |ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v| := by
      rw [Finset.sum_comm]
    _ = ∑ g, 2 * ∑ v,
          |ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v| := by
      rw [Finset.mul_sum]

/-- Переиспользуемая поточечная оценка через полный раздельный сертификат.  Она следует
из точного разложения `CEGroupedScale` и его независимо сертифицированной локальной оценки. -/
theorem abs_ceLogits_joint_sub_le_sum_blockPenalties_half {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) (v : V) :
    |ceLogits X (jointParameters e w scales) v - ceLogits X w v| ≤
      (∑ g, blockPenalty e X w g (scales g)) / 2 := by
  rw [ceLogits_joint_sub_eq_sum_blocks]
  calc
    |∑ g, (ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v)| ≤
        ∑ g, |ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, blockPenalty e X w g (scales g) / 2 := by
      apply Finset.sum_le_sum
      intro g _hg
      exact abs_blockLogit_le_blockPenalty_half e X w g (scales g) v
    _ = (∑ g, blockPenalty e X w g (scales g)) / 2 := by
      rw [Finset.sum_div]

/-- Сертифицированная связанная целевая функция: лучшее из двух независимо
доказанных верхних оценок.  Это не знаковое точное изменение CE. -/
noncomputable def coupledPenalty {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) : ℝ :=
  min (∑ g, blockPenalty e X w g (scales g)) (jointObservedPenalty e X w scales)

/-- Обе ветки, а значит и их минимум, неотрицательны. -/
theorem coupledPenalty_nonneg {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    0 ≤ coupledPenalty e X w scales := by
  apply le_min
  · apply Finset.sum_nonneg
    intro g _hg
    exact blockPenalty_nonneg e X w g (scales g)
  · exact jointObservedPenalty_nonneg e X w scales

/-- Связанная целевая функция сохраняет полную ветку верхней оценки с раздельным штрафом. -/
theorem coupledPenalty_le_sum_blockPenalties {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    coupledPenalty e X w scales ≤ ∑ g, blockPenalty e X w g (scales g) := by
  exact min_le_left _ _

/-- Фактическая совместная CE ограничена сырой CE плюс связанный сертификат.  Ветки
раздельного и наблюдаемого штрафа выбираются только после их собственных доказательств. -/
theorem ceOneHot_joint_le_coupledPenalty {G : ℕ} {V : Type} [Fintype V]
    [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    Hagi.ceOneHot t (ceLogits X (jointParameters e w scales)) ≤
      Hagi.ceOneHot t (ceLogits X w) + coupledPenalty e X w scales := by
  by_cases h : (∑ g, blockPenalty e X w g (scales g)) ≤
      jointObservedPenalty e X w scales
  · rw [coupledPenalty, min_eq_left h]
    exact CEGroupedScale.ceOneHot_joint_le_blockPenalties e X t w scales
  · have h' : jointObservedPenalty e X w scales ≤
        ∑ g, blockPenalty e X w g (scales g) := le_of_not_ge h
    rw [coupledPenalty, min_eq_right h']
    exact ceOneHot_joint_le_jointObservedPenalty e X t w scales

/-- Точный конечный минимизатор связанного сертификата по всем назначениям.
Функция-константа с известным кодом свидетельствует лишь о непустоте; она не
ограничивает полное пространство поиска из `255 ^ G` назначений. -/
noncomputable def selectedCoupledScales {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) :
    Fin G → Hagi.Runtime.DyadicScaleCode :=
  Classical.choose
    (Finset.exists_min_image
      (Finset.univ : Finset (Fin G → Hagi.Runtime.DyadicScaleCode))
      (coupledPenalty e X w)
      ⟨fun _ => Hagi.Runtime.knownSampleScale, Finset.mem_univ _⟩)

/-- Выбранное полное назначение принадлежит полному конечному пространству функций
и минимизирует там заявленную связанную целевую функцию. -/
theorem selectedCoupledScales_spec {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) :
    selectedCoupledScales e X w ∈
        (Finset.univ : Finset (Fin G → Hagi.Runtime.DyadicScaleCode)) ∧
      ∀ scales ∈ (Finset.univ : Finset (Fin G → Hagi.Runtime.DyadicScaleCode)),
        coupledPenalty e X w (selectedCoupledScales e X w) ≤
          coupledPenalty e X w scales := by
  exact Classical.choose_spec
    (Finset.exists_min_image
      (Finset.univ : Finset (Fin G → Hagi.Runtime.DyadicScaleCode))
      (coupledPenalty e X w)
      ⟨fun _ => Hagi.Runtime.knownSampleScale, Finset.mem_univ _⟩)

/-- Выбранное связанное значение не больше, чем у любой полной альтернативы. -/
theorem selectedCoupledScales_score_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (alternative : Fin G → Hagi.Runtime.DyadicScaleCode) :
    coupledPenalty e X w (selectedCoupledScales e X w) ≤
      coupledPenalty e X w alternative :=
  (selectedCoupledScales_spec e X w).2 alternative (Finset.mem_univ alternative)

/-- Каждый уровень выбранного полного назначения положителен. -/
theorem selectedCoupledScales_level_pos {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    0 < Hagi.Runtime.dyadicLevel (selectedCoupledScales e X w g) :=
  Hagi.Runtime.dyadicLevel_pos _

/-- Полный связанный минимум не больше выбранного раздельного значения `CEGroupedScale`.
Последнее используется как один полный кандидат, а не как ограничение только
константами, и это не упорядочивает два фактических значения CE. -/
theorem selectedCoupledScales_le_selectedGroupScales_total {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G))) :
    coupledPenalty e X w (selectedCoupledScales e X w) ≤
      ∑ g, blockPenalty e X w g (selectedGroupScales e X w g) := by
  calc
    coupledPenalty e X w (selectedCoupledScales e X w) ≤
        coupledPenalty e X w (selectedGroupScales e X w) :=
      selectedCoupledScales_score_le e X w (selectedGroupScales e X w)
    _ ≤ ∑ g, blockPenalty e X w g (selectedGroupScales e X w g) :=
      coupledPenalty_le_sum_blockPenalties e X w (selectedGroupScales e X w)

/-- Любое полное назначение, допустимое в связанной ветке, делает выбранный
полный минимум допустимым для остатка безопасного шага точного `CEDescent`. -/
theorem selectedCoupledScales_strict_margin_of_exists {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (θ : EuclideanSpace ℝ (Fin (5 * G)))
    (t : V)
    (h : ∃ scales : Fin G → Hagi.Runtime.DyadicScaleCode,
      coupledPenalty e X (ceNextParameters X θ t (safeStepSize X θ t)) scales <
        2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    coupledPenalty e X (ceNextParameters X θ t (safeStepSize X θ t))
        (selectedCoupledScales e X
          (ceNextParameters X θ t (safeStepSize X θ t))) <
      2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2 := by
  obtain ⟨scales, hscales⟩ := h
  exact lt_of_le_of_lt
    (selectedCoupledScales_score_le e X
      (ceNextParameters X θ t (safeStepSize X θ t)) scales) hscales

/-- Условный строгий спуск фактической CE выбранного связанного преемника на
фактическом безопасном шаге.  Используются один безопасный остаток и одно
возрастание сертификата; эмпирический переход или безусловный спуск не утверждаются. -/
theorem selectedCoupledScales_strict_descent_of_exists {G : ℕ} {V : Type}
    [Fintype V] [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (θ : EuclideanSpace ℝ (Fin (5 * G)))
    (t : V) (hr : 0 < ceStepRange X θ t)
    (h : ∃ scales : Fin G → Hagi.Runtime.DyadicScaleCode,
      coupledPenalty e X (ceNextParameters X θ t (safeStepSize X θ t)) scales <
        2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    Hagi.ceOneHot t (ceLogits X
        (jointParameters e (ceNextParameters X θ t (safeStepSize X θ t))
          (selectedCoupledScales e X
            (ceNextParameters X θ t (safeStepSize X θ t))))) <
      Hagi.ceOneHot t (ceLogits X θ) := by
  have hquant := ceOneHot_joint_le_coupledPenalty e X t
    (ceNextParameters X θ t (safeStepSize X θ t))
    (selectedCoupledScales e X
      (ceNextParameters X θ t (safeStepSize X θ t)))
  have hmargin := selectedCoupledScales_strict_margin_of_exists e X θ t h
  have hsafe := ceOneHot_safeStep_le_residual X θ t hr
  change Hagi.ceOneHot t (ceLogits X
      (ceNextParameters X θ t (safeStepSize X θ t))) ≤ _ at hsafe
  linarith

/-- Нулевой совместный наблюдаемый штраф влечёт поточечное равенство совместных и
сырых логитов.  Это остаётся утверждением о данных признаках и значениях. -/
theorem ceLogits_joint_eq_of_jointObservedPenalty_eq_zero {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : jointObservedPenalty e X w scales = 0) (v : V) :
    ceLogits X (jointParameters e w scales) v = ceLogits X w v := by
  have hsum : ∑ u, |ceLogits X (jointParameters e w scales) u - ceLogits X w u| =
      0 := by
    have hnonneg : 0 ≤
        ∑ u, |ceLogits X (jointParameters e w scales) u - ceLogits X w u| :=
      Finset.sum_nonneg (fun u _hu => abs_nonneg _)
    unfold jointObservedPenalty at h
    linarith
  have hv := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _hu => abs_nonneg
      (ceLogits X (jointParameters e w scales) u - ceLogits X w u))).mp
    hsum v (Finset.mem_univ v)
  exact sub_eq_zero.mp (abs_eq_zero.mp hv)

/-- Нулевой связанный штраф вынуждает нулевой совместный наблюдаемый штраф.  Если минимум —
раздельная ветка, поточечная структурная оценка существенна: нуль минимума
сам по себе не влечёт нуль его другой ветки. -/
theorem jointObservedPenalty_eq_zero_of_coupledPenalty_eq_zero {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : coupledPenalty e X w scales = 0) :
    jointObservedPenalty e X w scales = 0 := by
  by_cases hmin : (∑ g, blockPenalty e X w g (scales g)) ≤
      jointObservedPenalty e X w scales
  · rw [coupledPenalty, min_eq_left hmin] at h
    have habs : ∀ v,
        |ceLogits X (jointParameters e w scales) v - ceLogits X w v| = 0 := by
      intro v
      have hv := abs_ceLogits_joint_sub_le_sum_blockPenalties_half e X w scales v
      rw [h] at hv
      exact le_antisymm (by simpa using hv) (abs_nonneg _)
    unfold jointObservedPenalty
    have hsum : ∑ v, |ceLogits X (jointParameters e w scales) v - ceLogits X w v| =
        0 := by
      apply Finset.sum_eq_zero
      intro v _hv
      exact habs v
    rw [hsum]
    norm_num
  · have h' : jointObservedPenalty e X w scales ≤
        ∑ g, blockPenalty e X w g (scales g) := le_of_not_ge hmin
    rw [coupledPenalty, min_eq_right h'] at h
    exact h

/-- Нулевой связанный штраф даёт точное равенство логитов выбранного значения,
в том числе когда нуль пришёл из раздельной ветки. -/
theorem ceLogits_joint_eq_of_coupledPenalty_eq_zero {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : coupledPenalty e X w scales = 0) (v : V) :
    ceLogits X (jointParameters e w scales) v = ceLogits X w v := by
  exact ceLogits_joint_eq_of_jointObservedPenalty_eq_zero e X w scales
    (jointObservedPenalty_eq_zero_of_coupledPenalty_eq_zero e X w scales h) v

/-- Нулевой связанный штраф даёт равенство фактической one-hot CE на непустых словарях. -/
theorem ceOneHot_joint_eq_of_coupledPenalty_eq_zero {G : ℕ} {V : Type} [Fintype V]
    [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : coupledPenalty e X w scales = 0) :
    Hagi.ceOneHot t (ceLogits X (jointParameters e w scales)) =
      Hagi.ceOneHot t (ceLogits X w) := by
  have hlogits : ceLogits X (jointParameters e w scales) = ceLogits X w := by
    funext v
    exact ceLogits_joint_eq_of_coupledPenalty_eq_zero e X w scales h v
  rw [hlogits]

/-- Фактическая упакованная полезная нагрузка каждой группы использует выбранную связанную
шкалу и фактический сырой пятиячеечный блок на той же шкале. -/
noncomputable def packedCoupledScales {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) : Fin G → BitVec 16 := fun g =>
  Hagi.Runtime.dyadicBlock (selectedCoupledScales e X w g) (fun i =>
    Hagi.Runtime.ternaryValueEncode
      (Hagi.Runtime.dyadicLevel (selectedCoupledScales e X w g))
      (blockWeights e w g i))

/-- Декодирование фактической полезной нагрузки нового селектора возвращает точно
его выбранный квантованный блок; селектор и шкала не взяты из упаковки `CEGroupedScale`. -/
theorem decodeStep_packedCoupledScales {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    CEPackedStep.decodeStep (packedCoupledScales e X w g) =
      some (quantizedBlock e w g (selectedCoupledScales e X w g)) := by
  unfold CEPackedStep.decodeStep packedCoupledScales quantizedBlock
  rw [Hagi.Runtime.dyadicBlockDecode_encode]
  simp only [Option.map_some]
  congr 1
  ext i
  exact Hagi.Runtime.ternaryValueDecode_encode _ _

/-- Декодированный выбранный блок совпадает покоординатно с полным выбранным
совместным вектором через данную эквивалентность. -/
theorem jointParameters_selectedCoupled_eq_quantizedBlock {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (g : Fin G) (i : Fin 5) :
    (jointParameters e w (selectedCoupledScales e X w)).ofLp (e (g, i)) =
      (quantizedBlock e w g (selectedCoupledScales e X w g)).ofLp i := by
  rw [jointParameters_own]
  rfl

/-- На каноническом носителе из одного блока любое совместное назначение — в точности
существующий квантователь с общей шкалой на его единственном выбранном уровне. -/
theorem jointParameters_one_eq_ternaryCEParameters
    (w : EuclideanSpace ℝ (Fin (5 * 1)))
    (scales : Fin 1 → Hagi.Runtime.DyadicScaleCode) :
    jointParameters (canonicalBlockEquiv 1) w scales =
      CEQuantized.ternaryCEParameters
        (Hagi.Runtime.dyadicLevel (scales 0)) w := by
  ext j
  obtain ⟨⟨g, i⟩, rfl⟩ := (canonicalBlockEquiv 1).surjective j
  have hg : g = 0 := Subsingleton.elim _ _
  subst g
  rw [jointParameters_own, canonicalBlockEquiv_one_apply]
  rfl

/-- Назначение-константа с известным кодом фиксирует фактического сырого безопасного преемника
на невырожденном свидетеле из одного блока. -/
theorem ceQuantWitness_jointParameters_knownSample :
    jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
        (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) =
      CEPackedStep.rawSuccessor := by
  rw [jointParameters_one_eq_ternaryCEParameters,
    Hagi.Runtime.knownSampleScale_level]
  change CEQuantized.ternaryCEParameters (1 / 4)
    (ceNextParameters CEQuantized.ceQuantWitnessFeatures 0 0
      (safeStepSize CEQuantized.ceQuantWitnessFeatures 0 0)) = _
  exact CEQuantized.ceQuantWitness_ternaryCEParameters

/-- Ветка совместного наблюдаемого штрафа нулевая на фактическом назначении в четвертной шкале. -/
theorem ceQuantWitness_knownSample_jointObservedPenalty :
    jointObservedPenalty (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
      (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) = 0 := by
  unfold jointObservedPenalty
  rw [ceQuantWitness_jointParameters_knownSample]
  simp

/-- Раздельное значение тоже равно нулю на этом полном назначении. -/

theorem ceQuantWitness_knownSample_separablePenalty :
    (∑ g, blockPenalty (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor g
      ((fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) g)) = 0 := by
  rw [Fin.sum_univ_one]
  exact CEGroupedScale.ceQuantWitness_knownSample_blockPenalty 0

/-- Обе нулевые ветки дают нулевой фактический связанный сертификат для известного назначения. -/
theorem ceQuantWitness_knownSample_coupledPenalty :
    coupledPenalty (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
      (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) = 0 := by
  rw [coupledPenalty, ceQuantWitness_knownSample_separablePenalty,
    ceQuantWitness_knownSample_jointObservedPenalty, min_self]

/-- Минимизация по полным функциям и неотрицательность вынуждают равенство выбранного
связанного сертификата нулю; само выбранное назначение намеренно не идентифицируется. -/
theorem ceQuantWitness_selectedCoupledScales_score :
    coupledPenalty (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
      (selectedCoupledScales (canonicalBlockEquiv 1)
        CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor) = 0 := by
  apply le_antisymm
  · exact (selectedCoupledScales_score_le (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
      (fun _ => Hagi.Runtime.knownSampleScale)).trans_eq
      ceQuantWitness_knownSample_coupledPenalty
  · exact coupledPenalty_nonneg _ _ _ _

/-- Выбранные совместные логиты одного блока равны фактическим логитам raw-safe. -/
theorem ceQuantWitness_selectedCoupledScales_ceLogits :
    ceLogits CEQuantized.ceQuantWitnessFeatures
      (jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
        (selectedCoupledScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor)) =
      ceLogits CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor := by
  funext v
  exact ceLogits_joint_eq_of_coupledPenalty_eq_zero (canonicalBlockEquiv 1)
    CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor _
    ceQuantWitness_selectedCoupledScales_score v

/-- Выбранные совместные значения одного блока равны фактическим значениям raw-safe. -/
theorem ceQuantWitness_selectedCoupledScales_ce :
    Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
      (jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
        (selectedCoupledScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor))) =
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
        CEPackedStep.rawSuccessor) := by
  rw [ceQuantWitness_selectedCoupledScales_ceLogits]

/-- Какое бы полное назначение ни было выбрано, его фактическая совместная CE строго
убывает ниже CE с нулевым параметром на невырожденном свидетеле. -/
theorem ceQuantWitness_selectedCoupledScales_strict_descent :
    Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
      (jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
        (selectedCoupledScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor))) <
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  rw [ceQuantWitness_selectedCoupledScales_ce]
  have hstrict := CEQuantized.ceQuantWitness_strict_descent
  rw [CEQuantized.ceQuantWitness_ternaryCEParameters] at hstrict
  change Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
    CEPackedStep.rawSuccessor) < _ at hstrict
  exact hstrict

/-- На одном блоке выбранный полный совместный вектор — в точности вектор,
представленный его фактической упакованной связанной полезной нагрузкой. -/
theorem ceQuantWitness_joint_selectedCoupled_eq_quantizedBlock (g : Fin 1) :
    jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
        (selectedCoupledScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor) =
      quantizedBlock (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor g
        (selectedCoupledScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor g) := by
  have hg : g = 0 := Subsingleton.elim _ _
  subst g
  ext j
  obtain ⟨⟨h, i⟩, rfl⟩ := (canonicalBlockEquiv 1).surjective j
  have hh : h = 0 := Subsingleton.elim _ _
  subst h
  rw [jointParameters_selectedCoupled_eq_quantizedBlock,
    canonicalBlockEquiv_one_apply]

/-- Реальный связанный упакованный блок даёт декодированный вектор с фактическим строгим
спуском CE выбранного совместного преемника. -/
theorem ceQuantWitness_decoded_packedCoupledScales_strict_descent :
    ∃ decoded_w : EuclideanSpace ℝ (Fin 5),
      CEPackedStep.decodeStep
          (packedCoupledScales (canonicalBlockEquiv 1)
            CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor 0) =
        some decoded_w ∧
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures decoded_w) <
        Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  refine ⟨jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
    (selectedCoupledScales (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor), ?_, ?_⟩
  · rw [decodeStep_packedCoupledScales,
      ceQuantWitness_joint_selectedCoupled_eq_quantizedBlock]
  · exact ceQuantWitness_selectedCoupledScales_strict_descent

end Hagi.Model.CEJointScale

set_option linter.style.header false

/-!
# Общий сертифицированный конечный интерфейс выбора шкалы

Обе настройки выбора шкалы в цепочке CE выбирают элемент конечной кодовой
книги, минимизируя заявленный неотрицательный штраф, через
`Finset.exists_min_image` из Mathlib.  Этот модуль один раз фиксирует эту общую
форму: `ScaleChoice` связывает выбранный код с его принадлежностью кодовой
книге и его сертификатом доминирования, а одна обобщённая раздельная
теорема (`scaleChoiceSum_le`) доказывает оценку объединения в форме суммы
для произвольного типа индексов и кодовой книги.

Мосты `grouped_scale_choice` и `joint_scale_choice` конкретизируют запись
для независимого селектора по группам из
`CEGroupedScale.selectedGroupScales` и для связанного селектора из
`CEJointScale.selectedCoupledScales`, чья кодовая книга — полное
пространство назначений.  Следствия ниже выведены через общие теоремы
без повторения этих селекторов.

Что намеренно остаётся вне интерфейса: специфичные для связанной ветки факты
(сравнение с раздельным итогом, коллапс при нулевом штрафе, возможное
сокращение внутри совместного наблюдаемого штрафа) остаются в своих
модулях, и никаких утверждений об истинной кросс-энтропии, качестве вне
выборки или физическом хранении не делается.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Model.CEScaleChoice

open Hagi.Model

/-- Сертифицированный выбор из конечной кодовой книги: выбранный элемент,
его принадлежность кодовой книге и доказательство того, что его штраф
не больше штрафа каждого элемента кодовой книги. -/
structure ScaleChoice {κ : Type} (penalty : κ → ℝ) (s : Finset κ) where
  /-- Выбранный элемент кодовой книги. -/
  chosen : κ
  /-- Выбор принадлежит заявленной конечной кодовой книге. -/
  chosen_mem : chosen ∈ s
  /-- Штраф выбора минимален на кодовой книге. -/
  min_le : ∀ k ∈ s, penalty chosen ≤ penalty k

/-- Штраф выбора не больше штрафа любого элемента кодовой книги;
это поточечная лемма доминирования интерфейса. -/
theorem le_of_mem {κ : Type} (penalty : κ → ℝ) {s : Finset κ}
    (c : ScaleChoice penalty s) (k : κ) (hk : k ∈ s) :
    penalty c.chosen ≤ penalty k :=
  c.min_le k hk

/-- Обобщённая раздельная оценка объединения: если каждый индекс независимо
несёт сертифицированный выбор из кодовой книги, то сумма выбранных
штрафов не больше суммы штрафов любого альтернативного назначения со
значениями в кодовой книге.  Доказательство существует здесь один раз;
конкретные селекторы по блокам его конкретизируют, а не повторяют. -/
theorem scaleChoiceSum_le {ι κ : Type} [Fintype ι] (s : Finset κ)
    (penalty : ι → κ → ℝ)
    (c : ∀ g : ι, ScaleChoice (penalty g) s)
    (alternative : ι → κ) (halt : ∀ g, alternative g ∈ s) :
    ∑ g, penalty g (c g).chosen ≤ ∑ g, penalty g (alternative g) := by
  apply Finset.sum_le_sum
  intro g _hg
  exact (c g).min_le (alternative g) (halt g)

/-- Мост к независимому селектору по группам: в каждой группе
зафиксированный `CEGroupedScale.selectedGroupScales` — сертифицированный выбор
из полного конечного семейства кодов. -/
noncomputable def grouped_scale_choice {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    ScaleChoice (CEGroupedScale.blockPenalty e X w g)
      (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode) where
  chosen := CEGroupedScale.selectedGroupScales e X w g
  chosen_mem := (CEGroupedScale.selectedGroupScales_spec e X w g).1
  min_le := fun k _hk => CEGroupedScale.selectedGroupScales_score_le e X w g k

/-- Мост к связанному селектору: зафиксированный
`CEJointScale.selectedCoupledScales` — сертифицированный выбор, чья
кодовая книга — полное конечное пространство назначений. -/
noncomputable def joint_scale_choice {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) :
    ScaleChoice (CEJointScale.coupledPenalty e X w)
      (Finset.univ : Finset (Fin G → Hagi.Runtime.DyadicScaleCode)) where
  chosen := CEJointScale.selectedCoupledScales e X w
  chosen_mem := (CEJointScale.selectedCoupledScales_spec e X w).1
  min_le := fun scales _hs =>
    CEJointScale.selectedCoupledScales_score_le e X w scales

/-- Раздельный итог зафиксированных выборов по группам не больше раздельного
итога любого альтернативного назначения; выведен через обобщённую оценку
объединения, а не повторением её доказательства. -/
theorem grouped_scale_choice_sum_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (alternative : Fin G → Hagi.Runtime.DyadicScaleCode) :
    ∑ g, CEGroupedScale.blockPenalty e X w g
        (CEGroupedScale.selectedGroupScales e X w g) ≤
      ∑ g, CEGroupedScale.blockPenalty e X w g (alternative g) :=
  scaleChoiceSum_le (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode)
    (CEGroupedScale.blockPenalty e X w) (grouped_scale_choice e X w)
    alternative (fun _g => Finset.mem_univ _)

/-- Связанное значение зафиксированного связанного выбора не больше связанного
значения любой полной альтернативы; выведен через лемму доминирования
интерфейса на полном пространстве назначений. -/
theorem joint_scale_choice_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (alternative : Fin G → Hagi.Runtime.DyadicScaleCode) :
    CEJointScale.coupledPenalty e X w
        (CEJointScale.selectedCoupledScales e X w) ≤
      CEJointScale.coupledPenalty e X w alternative :=
  (joint_scale_choice e X w).min_le alternative
    (Finset.mem_univ alternative)

end Hagi.Model.CEScaleChoice
