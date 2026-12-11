/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.CEJointScale

/-!
# Быстрый путь с нулевым сертификатом и точным связанным обходом

Предоставленное полное назначение масштабов используется, когда его связанный штраф
равен нулю; иначе сохраняется полный связанный минимизатор `CEJointScale`. Таким
образом, обе ветки минимизируют одну и ту же объявленную связанную оценку по всем
полным назначениям. Только ветка с нулём — логическая проверка одного кандидата;
обход по-прежнему выполняет полный экспоненциальный конечный перебор.

Результаты касаются логических скоров, точных равенств raw/joint и условного
фактического спуска CE. Они не утверждают скорость нативного исполнения,
фактический минимум CE, упорядочение разных преемников, обобщающую способность,
экономию физической памяти или поддержку дополнения произвольной размерности.
Шаблоны доказательства и кодека взяты из `CEJointScale`; строгий спуск raw — из `CEDescent`.
-/

set_option relaxedAutoImplicit false
set_option linter.style.openClassical false

open scoped Matrix

namespace Hagi.Model.CECoupledShortcut

open Hagi.Model
open Hagi.Model.CEGroupedScale
open Hagi.Model.CEJointScale

/-- Использовать полного кандидата с нулевым сертификатом или точный полный
связанный минимизатор, когда его сертификат ненулевой. -/
noncomputable def shortcutScales {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) :
    Fin G → Hagi.Runtime.DyadicScaleCode := by
  classical
  exact if coupledPenalty e X w fast = 0 then fast else selectedCoupledScales e X w

/-- Быстрый кандидат с нулём возвращается без изменений. -/
theorem shortcutScales_eq_fast_of_coupledPenalty_eq_zero {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : coupledPenalty e X w fast = 0) : shortcutScales e X w fast = fast := by
  unfold shortcutScales
  rw [ite_eq_left h]

/-- Ненулевой быстрый кандидат выбирает точный полный связанный обход. -/
theorem shortcutScales_eq_selectedCoupled_of_coupledPenalty_ne_zero {G : ℕ}
    {V : Type} [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : coupledPenalty e X w fast ≠ 0) :
    shortcutScales e X w fast = selectedCoupledScales e X w := by
  unfold shortcutScales
  rw [ite_eq_right h]

/-- Каждый представленный уровень назначения быстрого пути положителен. -/
theorem shortcutScales_level_pos {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) (g : Fin G) :
    0 < Hagi.Runtime.dyadicLevel (shortcutScales e X w fast g) :=
  Hagi.Runtime.dyadicLevel_pos _

/-- Быстрый путь минимизирует точно объявленную связанную оценку по всем
полным альтернативам: в быстрой ветке достаточно нуля и неотрицательности;
иначе применяется полный связанный минимум. -/
theorem shortcutScales_score_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast alternative : Fin G → Hagi.Runtime.DyadicScaleCode) :
    coupledPenalty e X w (shortcutScales e X w fast) ≤
      coupledPenalty e X w alternative := by
  by_cases h : coupledPenalty e X w fast = 0
  · rw [shortcutScales_eq_fast_of_coupledPenalty_eq_zero e X w fast h, h]
    exact coupledPenalty_nonneg e X w alternative
  · rw [shortcutScales_eq_selectedCoupled_of_coupledPenalty_ne_zero e X w fast h]
    exact selectedCoupledScales_score_le e X w alternative

/-- Скор быстрого пути равен полному связанному минимуму, без отождествления
выбранных назначений или их фактических значений CE. -/
theorem shortcutScales_score_eq_selectedCoupled {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) :
    coupledPenalty e X w (shortcutScales e X w fast) =
      coupledPenalty e X w (selectedCoupledScales e X w) := by
  apply le_antisymm
  · exact shortcutScales_score_le e X w fast (selectedCoupledScales e X w)
  · exact selectedCoupledScales_score_le e X w (shortcutScales e X w fast)

/-- Скор быстрого пути сохраняет сравнение `CEJointScale` с выбранным
разделимым скором; это не упорядочение фактических значений кросс-энтропии. -/
theorem shortcutScales_le_selectedGroupScales_total {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) :
    coupledPenalty e X w (shortcutScales e X w fast) ≤
      ∑ g, blockPenalty e X w g (selectedGroupScales e X w g) := by
  rw [shortcutScales_score_eq_selectedCoupled]
  exact selectedCoupledScales_le_selectedGroupScales_total e X w

/-- Фактическая совместная CE после быстрого пути ограничена raw CE плюс её
точный связанный сертификат. -/
theorem ceOneHot_joint_shortcut_le_coupledPenalty {G : ℕ} {V : Type} [Fintype V]
    [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) :
    Hagi.ceOneHot t (ceLogits X
      (jointParameters e w (shortcutScales e X w fast))) ≤
      Hagi.ceOneHot t (ceLogits X w) +
        coupledPenalty e X w (shortcutScales e X w fast) :=
  ceOneHot_joint_le_coupledPenalty e X t w (shortcutScales e X w fast)

/-- Предоставленный кандидат с нулём делает каждый совместный логит быстрого
пути равным его raw логиту; импликация от разделимого к наблюдаемому остаётся
внутри леммы `CEJointScale`. -/
theorem ceLogits_joint_shortcut_eq_of_coupledPenalty_eq_zero {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : coupledPenalty e X w fast = 0) (v : V) :
    ceLogits X (jointParameters e w (shortcutScales e X w fast)) v =
      ceLogits X w v := by
  rw [shortcutScales_eq_fast_of_coupledPenalty_eq_zero e X w fast h]
  exact ceLogits_joint_eq_of_coupledPenalty_eq_zero e X w fast h v

/-- Кандидат с нулём даёт точное равенство фактической совместной CE и raw CE. -/
theorem ceOneHot_joint_shortcut_eq_of_coupledPenalty_eq_zero {G : ℕ} {V : Type}
    [Fintype V] [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode)
    (h : coupledPenalty e X w fast = 0) :
    Hagi.ceOneHot t (ceLogits X
      (jointParameters e w (shortcutScales e X w fast))) =
      Hagi.ceOneHot t (ceLogits X w) := by
  rw [shortcutScales_eq_fast_of_coupledPenalty_eq_zero e X w fast h]
  exact ceOneHot_joint_eq_of_coupledPenalty_eq_zero e X t w fast h

/-- Кандидат с нулём на фактическом безопасном raw преемнике напрямую наследует
строгий фактический спуск CE из `CEDescent`, без отдельной посылки
допустимости. -/
theorem shortcutScales_strict_descent_of_coupledPenalty_eq_zero {G : ℕ}
    {V : Type} [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (θ : EuclideanSpace ℝ (Fin (5 * G)))
    (t : V) (fast : Fin G → Hagi.Runtime.DyadicScaleCode)
    (hr : 0 < ceStepRange X θ t)
    (h : coupledPenalty e X (ceNextParameters X θ t (safeStepSize X θ t)) fast = 0) :
    Hagi.ceOneHot t (ceLogits X
      (jointParameters e (ceNextParameters X θ t (safeStepSize X θ t))
        (shortcutScales e X (ceNextParameters X θ t (safeStepSize X θ t)) fast))) <
      Hagi.ceOneHot t (ceLogits X θ) := by
  rw [ceOneHot_joint_shortcut_eq_of_coupledPenalty_eq_zero e X t
    (ceNextParameters X θ t (safeStepSize X θ t)) fast h]
  have hsafe := ceOneHot_safeStep_lt X θ t hr
  change Hagi.ceOneHot t (ceLogits X
    (ceNextParameters X θ t (safeStepSize X θ t))) < _ at hsafe
  exact hsafe

/-- При явно связанно-допустимом назначении либо нулевая быстрая ветка,
либо точный выбранный обход даёт строгий фактический спуск CE. -/
theorem shortcutScales_strict_descent_of_exists {G : ℕ} {V : Type} [Fintype V]
    [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (θ : EuclideanSpace ℝ (Fin (5 * G)))
    (t : V) (fast : Fin G → Hagi.Runtime.DyadicScaleCode)
    (hr : 0 < ceStepRange X θ t)
    (h : ∃ scales : Fin G → Hagi.Runtime.DyadicScaleCode,
      coupledPenalty e X (ceNextParameters X θ t (safeStepSize X θ t)) scales <
        2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    Hagi.ceOneHot t (ceLogits X
      (jointParameters e (ceNextParameters X θ t (safeStepSize X θ t))
        (shortcutScales e X (ceNextParameters X θ t (safeStepSize X θ t)) fast))) <
      Hagi.ceOneHot t (ceLogits X θ) := by
  by_cases hfast : coupledPenalty e X
      (ceNextParameters X θ t (safeStepSize X θ t)) fast = 0
  · exact shortcutScales_strict_descent_of_coupledPenalty_eq_zero e X θ t fast hr hfast
  · rw [shortcutScales_eq_selectedCoupled_of_coupledPenalty_ne_zero e X
      (ceNextParameters X θ t (safeStepSize X θ t)) fast hfast]
    exact selectedCoupledScales_strict_descent_of_exists e X θ t hr h

/-- Фактическая полезная нагрузка несёт уровень быстрого пути и raw слово из
пяти ячеек, закодированное на том же уровне, включая нулевую быструю ветку. -/
noncomputable def packedShortcutScales {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) : Fin G → BitVec 16 := fun g =>
  Hagi.Runtime.dyadicBlock (shortcutScales e X w fast g) (fun i =>
    Hagi.Runtime.ternaryValueEncode
      (Hagi.Runtime.dyadicLevel (shortcutScales e X w fast g))
      (blockWeights e w g i))

/-- Декодирование фактической нагрузки быстрого пути возвращает ровно её
квантованный блок; некорректные внешние входы — вне этой теоремы о кодеке. -/
theorem decodeStep_packedShortcutScales {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) (g : Fin G) :
    CEPackedStep.decodeStep (packedShortcutScales e X w fast g) =
      some (quantizedBlock e w g (shortcutScales e X w fast g)) := by
  unfold CEPackedStep.decodeStep packedShortcutScales quantizedBlock
  rw [Hagi.Runtime.dyadicBlockDecode_encode]
  simp only [Option.map_some]
  congr 1
  ext i
  exact Hagi.Runtime.ternaryValueDecode_encode _ _

/-- Каждая координата декодированного блока совпадает с параметром совместного
быстрого пути в координате, заданной явной эквивалентностью. -/
theorem jointParameters_shortcut_eq_quantizedBlock {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (w : EuclideanSpace ℝ (Fin (5 * G)))
    (fast : Fin G → Hagi.Runtime.DyadicScaleCode) (g : Fin G) (i : Fin 5) :
    (jointParameters e w (shortcutScales e X w fast)).ofLp (e (g, i)) =
      (quantizedBlock e w g (shortcutScales e X w fast g)).ofLp i := by
  rw [jointParameters_own]
  rfl

/-- На свидетеле из одного блока явный кандидат по известной выборке идёт в нулевую
ветку, так что быстрый путь — в точности это предоставленное назначение. -/
theorem ceQuantWitness_shortcutScales_eq_knownSample :
    shortcutScales (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
      CEPackedStep.rawSuccessor (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) =
      (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) := by
  exact shortcutScales_eq_fast_of_coupledPenalty_eq_zero _ _ _ _
    ceQuantWitness_knownSample_coupledPenalty

/-- Явный совместный вектор быстрого пути на одном блоке — фактический raw преемник. -/
theorem ceQuantWitness_jointParameters_shortcut :
    jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
      (shortcutScales (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
        CEPackedStep.rawSuccessor
        (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale)) =
      CEPackedStep.rawSuccessor := by
  rw [ceQuantWitness_shortcutScales_eq_knownSample]
  exact ceQuantWitness_jointParameters_knownSample

/-- Общая теорема о нулевом быстром пути даёт фактический строгий спуск CE
для явного быстрого пути на одном блоке, ниже CE при нулевом параметре. -/
theorem ceQuantWitness_shortcutScales_strict_descent :
    Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
      (jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
        (shortcutScales (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
          CEPackedStep.rawSuccessor
          (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale)))) <
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  apply shortcutScales_strict_descent_of_coupledPenalty_eq_zero (canonicalBlockEquiv 1)
    CEQuantized.ceQuantWitnessFeatures 0 0
    (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale)
  · rw [CEQuantized.ceQuantWitness_range]
    norm_num
  · exact ceQuantWitness_knownSample_coupledPenalty

/-- На одном блоке полный вектор явного быстрого пути равен блоку,
закодированному его собственной полезной нагрузкой быстрого пути. -/
theorem ceQuantWitness_joint_shortcut_eq_quantizedBlock (g : Fin 1) :
    jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
      (shortcutScales (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
        CEPackedStep.rawSuccessor
        (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale)) =
      quantizedBlock (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor g
        (shortcutScales (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
          CEPackedStep.rawSuccessor
          (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) g) := by
  have hg : g = 0 := Subsingleton.elim _ _
  subst g
  ext j
  obtain ⟨⟨h, i⟩, rfl⟩ := (canonicalBlockEquiv 1).surjective j
  have hh : h = 0 := Subsingleton.elim _ _
  subst h
  rw [jointParameters_shortcut_eq_quantizedBlock, canonicalBlockEquiv_one_apply]

/-- Фактическая упакованная нагрузка явного быстрого пути имеет декодированный вектор
параметров со строгим фактическим спуском CE на свидетеле из одного блока. -/
theorem ceQuantWitness_decoded_packedShortcutScales_strict_descent :
    ∃ decoded_w : EuclideanSpace ℝ (Fin 5),
      CEPackedStep.decodeStep
        (packedShortcutScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
          (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale) 0) = some decoded_w ∧
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures decoded_w) <
        Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  refine ⟨jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
    (shortcutScales (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
      CEPackedStep.rawSuccessor
      (fun _ : Fin 1 => Hagi.Runtime.knownSampleScale)), ?_, ?_⟩
  · rw [decodeStep_packedShortcutScales, ceQuantWitness_joint_shortcut_eq_quantizedBlock]
  · exact ceQuantWitness_shortcutScales_strict_descent

end Hagi.Model.CECoupledShortcut
