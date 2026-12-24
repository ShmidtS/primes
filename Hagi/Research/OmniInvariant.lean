/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Step.Dominate
import Hagi.Research.CrossModalGap
/-!
Карантин (происхождение): архивный исследовательский код, вне сборки по
умолчанию; не живой код.

# Рост омни-способности

Одношаговое обновление способности `omniStep C gIntra gCross cComp
cRisk = C + gIntra + gCross - cComp - cRisk` с вентилями допуска:
неотрицательный чистый прирост сохраняет способность, строгий чистый
прирост строго увеличивает её, а строго зависимая пара модальностей
(непроизведённый совместный закон) с неотрицательным внутримодальным
приростом и стоимостями, ограниченными приростами, строго растит
способность.
-/

namespace Hagi.Omni

/-- Одношаговое обновление омни-способности:
C + внутримодальный прирост + межмодальный прирост − стоимость сжатия −
стоимость риска. -/
def omniStep (C gIntra gCross cComp cRisk : ℝ) : ℝ :=
  C + gIntra + gCross - cComp - cRisk

/-- If `cComp + cRisk ≤ gIntra + gCross` then
`C ≤ omniStep C gIntra gCross cComp cRisk`. -/
theorem omniGrowth_admits (C gIntra gCross cComp cRisk : ℝ)
    (hnet : cComp + cRisk ≤ gIntra + gCross) :
    C ≤ omniStep C gIntra gCross cComp cRisk := by
  unfold omniStep
  linarith

/-- If `cComp + cRisk < gIntra + gCross` then
`C < omniStep C gIntra gCross cComp cRisk`. -/
theorem omniGrowth_positive (C gIntra gCross cComp cRisk : ℝ)
    (hnet : cComp + cRisk < gIntra + gCross) :
    C < omniStep C gIntra gCross cComp cRisk := by
  unfold omniStep
  linarith

/-- Если совместный закон `p` не является произведением своих маргиналов
(значит `crossModalGap p > 0` по `crossModalGap_zero_iff_indep`),
`0 ≤ gIntra` и `cComp + cRisk ≤ gIntra`, то
`C < omniStep C gIntra (crossModalGap p) cComp cRisk`. -/
theorem omniGate_crossModal {X Y : Type} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1)
    (C gIntra cComp cRisk : ℝ)
    (_hgIntra : 0 ≤ gIntra)
    (hdep : ¬ ∀ x y, p (x, y) = margX p x * margY p y)
    (hcost : cComp + cRisk ≤ gIntra) :
    C < omniStep C gIntra (crossModalGap p) cComp cRisk := by
  -- строгая зависимость ⟹ строго положительный зазор
  have hpos : 0 < crossModalGap p := by
    by_contra hle
    have h0 : crossModalGap p = 0 := by
      have := crossModalGap_nonneg p hp hsum
      linarith [this, hle]
    exact hdep ((crossModalGap_zero_iff_indep p hp hsum).mp h0)
  exact omniGrowth_positive C gIntra (crossModalGap p) cComp cRisk
    (by linarith)

end Hagi.Omni

/-!
# OmniSafeStep — защита приобретённых модальностей при совместном обучении

Если каждый градиент модальности `gi` имеет неотрицательное выравнивание
с консенсусным направлением `gs` и `d = c • gs` с `c ≥ 0`, то каждая
модальность спускается вдоль `d` (`omniSafeStep`), как и их сумма
(`omniSafeStep_sum`); `omniGate_complete` сочетает это со строгим ростом
способности из `omniGate_crossModal`.
-/

namespace Hagi.Omni

open Finset InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ### Безвредность шага консенсуса -/

/-- Если `d = c • gs` с `c ≥ 0` и `0 ≤ ⟪gis i, gs⟫` для
каждого `i`, то `0 ≤ ⟪gis i, d⟫` для каждого `i`. -/
theorem omniSafeStep (d gs : X) (c : ℝ) (hc : 0 ≤ c)
    (hd : d = c • gs) {k : ℕ} (gis : Fin k → X)
    (halign : ∀ i, 0 ≤ ⟪gis i, gs⟫_ℝ) :
    ∀ i, 0 ≤ ⟪gis i, d⟫_ℝ := by
  intro i
  exact Hagi.safe_consensus_harmless d gs (gis i) (halign i)
    ⟨c, hc, hd⟩

/-- При гипотезах `omniSafeStep`:
`0 ≤ ⟪∑ i, gis i, d⟫`. -/
theorem omniSafeStep_sum (d gs : X) (c : ℝ) (hc : 0 ≤ c)
    (hd : d = c • gs) {k : ℕ} (gis : Fin k → X)
    (halign : ∀ i, 0 ≤ ⟪gis i, gs⟫_ℝ) :
    0 ≤ ⟪∑ i, gis i, d⟫_ℝ := by
  have hterm : ∀ i : Fin k, 0 ≤ ⟪gis i, d⟫_ℝ :=
    omniSafeStep d gs c hc hd gis halign
  rw [sum_inner]
  exact Finset.sum_nonneg fun i _ => hterm i

/-! ### Полный цикл омни-допуска -/

/-- Сочетает `omniGate_crossModal` с `omniSafeStep` и
`omniSafeStep_sum`: при зависимом `p`, неотрицательном `gIntra`,
стоимостях, покрытых `gIntra`, и неотрицательных выравниваниях
с консенсусом способность строго растёт, а каждый градиент модальности
(и их сумма) имеет неотрицательное выравнивание с `d`. -/
theorem omniGate_complete {X' : Type*} [NormedAddCommGroup X']
    [InnerProductSpace ℝ X']
    (d gs : X') (c : ℝ) (hc : 0 ≤ c) {k : ℕ} (gis : Fin k → X')
    (halign : ∀ i, 0 ≤ ⟪gis i, gs⟫_ℝ) (hd : d = c • gs)
    {Y1 Y2 : Type} [Fintype Y1] [DecidableEq Y1] [Nonempty Y1]
    [Fintype Y2] [DecidableEq Y2] [Nonempty Y2]
    (p : Y1 × Y2 → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1)
    (C gIntra cComp cRisk : ℝ) (hgIntra : 0 ≤ gIntra)
    (hdep : ¬ ∀ x y, p (x, y) = margX p x * margY p y)
    (hcost : cComp + cRisk ≤ gIntra) :
    C < omniStep C gIntra (crossModalGap p) cComp cRisk
      ∧ (∀ i, 0 ≤ ⟪gis i, d⟫_ℝ)
      ∧ 0 ≤ ⟪∑ i, gis i, d⟫_ℝ := by
  refine ⟨omniGate_crossModal p hp hsum C gIntra cComp cRisk
      hgIntra hdep hcost, ?_, ?_⟩
  · exact omniSafeStep d gs c hc hd gis halign
  · exact omniSafeStep_sum d gs c hc hd gis halign

end Hagi.Omni

/-!
# OmniInvariant — Φ-монотонность омни-цикла

Потенциал `omniPhi risk cap = risk - cap`. Результаты: потенциал не
возрастает (`omniPhi_step`) / строго убывает (`omniPhi_strict`) за цикл с
допущенной модальностью, когда прирост риска `eps` покрыт чистым
приростом способности; `omniInvariant_preserved` сочетает это со строгим
ростом способности и неотрицательным остатком бюджета.
-/

namespace Hagi.Omni

/-! ### Омни-потенциал -/

/-- Омни-потенциал: Φ_omni = риск − способность (меньше — лучше; рост
способности толкает Φ вниз, риск — вверх; стоимость способности цикла
платится внутри omniStep, бюджетный учёт ведётся отдельно). -/
def omniPhi (risk cap : ℝ) : ℝ := risk - cap

/-- Если `p` не является произведением своих маргиналов, то
`0 < crossModalGap p`. -/
theorem crossModalGap_pos_of_dep {Y1 Y2 : Type} [Fintype Y1]
    [DecidableEq Y1] [Nonempty Y1] [Fintype Y2] [DecidableEq Y2]
    [Nonempty Y2] (p : Y1 × Y2 → ℝ) (hp : ∀ z, 0 < p z)
    (hsum : ∑ z, p z = 1)
    (hdep : ¬ ∀ x y, p (x, y) = margX p x * margY p y) :
    0 < crossModalGap p := by
  by_contra hle
  have h0 : crossModalGap p = 0 := by
    have := crossModalGap_nonneg p hp hsum
    linarith [this, hle]
  exact hdep ((crossModalGap_zero_iff_indep p hp hsum).mp h0)

/-- Если `p` зависим и
`eps ≤ gIntra + crossModalGap p - cComp - cRisk`, то
`omniPhi (risk + eps) (omniStep cap gIntra (crossModalGap p) cComp cRisk) ≤ omniPhi risk cap`. -/
theorem omniPhi_step {Y1 Y2 : Type} [Fintype Y1] [DecidableEq Y1]
    [Nonempty Y1] [Fintype Y2] [DecidableEq Y2] [Nonempty Y2]
    (p : Y1 × Y2 → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1)
    (risk cap gIntra cComp cRisk eps : ℝ)
    (hdep : ¬ ∀ x y, p (x, y) = margX p x * margY p y)
    (hcover : eps ≤ gIntra + crossModalGap p - cComp - cRisk) :
    omniPhi (risk + eps)
        (omniStep cap gIntra (crossModalGap p) cComp cRisk)
      ≤ omniPhi risk cap := by
  have hpos := crossModalGap_pos_of_dep p hp hsum hdep
  unfold omniPhi omniStep
  linarith

/-- Как `omniPhi_step`, но со строгим покрытием
`eps < gIntra + crossModalGap p - cComp - cRisk`: потенциал
строго убывает. -/
theorem omniPhi_strict {Y1 Y2 : Type} [Fintype Y1] [DecidableEq Y1]
    [Nonempty Y1] [Fintype Y2] [DecidableEq Y2] [Nonempty Y2]
    (p : Y1 × Y2 → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1)
    (risk cap gIntra cComp cRisk eps : ℝ)
    (hdep : ¬ ∀ x y, p (x, y) = margX p x * margY p y)
    (hcover : eps < gIntra + crossModalGap p - cComp - cRisk) :
    omniPhi (risk + eps)
        (omniStep cap gIntra (crossModalGap p) cComp cRisk)
      < omniPhi risk cap := by
  have hpos := crossModalGap_pos_of_dep p hp hsum hdep
  unfold omniPhi omniStep
  linarith

/-- При указанных гипотезах (зависимый `p`, неотрицательный `gIntra`,
покрытые стоимости, покрытый `eps`, неотрицательный остаток бюджета):
Φ не возрастает, способность строго растёт, оценка покрытия выполнена,
а остаток бюджета неотрицателен. -/
theorem omniInvariant_preserved {Y1 Y2 : Type} [Fintype Y1]
    [DecidableEq Y1] [Nonempty Y1] [Fintype Y2] [DecidableEq Y2]
    [Nonempty Y2] (p : Y1 × Y2 → ℝ) (hp : ∀ z, 0 < p z)
    (hsum : ∑ z, p z = 1)
    (risk cap budget gIntra cComp cRisk eps : ℝ)
    (hgIntra : 0 ≤ gIntra)
    (hdep : ¬ ∀ x y, p (x, y) = margX p x * margY p y)
    (hcost : cComp + cRisk ≤ gIntra)
    (hcover : eps ≤ gIntra + crossModalGap p - cComp - cRisk)
    (hbudget : 0 ≤ budget - (cComp + cRisk)) :
    omniPhi (risk + eps)
        (omniStep cap gIntra (crossModalGap p) cComp cRisk)
      ≤ omniPhi risk cap
      ∧ cap < omniStep cap gIntra (crossModalGap p) cComp cRisk
      ∧ eps ≤ gIntra + crossModalGap p - cComp - cRisk
      ∧ 0 ≤ budget - (cComp + cRisk) := by
  refine ⟨omniPhi_step p hp hsum risk cap gIntra cComp cRisk eps
      hdep hcover, ?_, ?_, hbudget⟩
  · exact omniGate_crossModal p hp hsum cap gIntra cComp cRisk
      hgIntra hdep hcost
  · exact hcover

end Hagi.Omni
