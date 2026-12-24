/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Foundations.ConeTakeoff
import Hagi.Math.Foundations.Potential
import Hagi.System.GrowthState
import Hagi.System.GrowthComputed

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-!
# Состояние режима обобщения

Определения: `GenMetrics`/`Qvec`/`Qgen` (вектор телеметрии обобщения
по пяти пробам, все значения измерены, и
его скаляризация с неотрицательными весами), `GenState`
(`GrowthState` плюс вектор проб), объект Ляпунова
`hagiPotential` = energy + lam * protectedRisk +
nu * max(0, Qtarget - Qgen), и предикат `ModeDrop`.

Результаты:
* `Qgen_le`, `Qgen_drop_bound` — покомпонентная монотонность
  и учёт падения по отдельным пробам для скаляризации.
* `generalization_safe_step`,
  `generalization_safe_step_at_target` — Φ_HAGI убывает на
  величину подгонки минус `lam * budget` минус (общий случай)
  `nu * ε_Q`, при посылках об измерённой подгонке/пробах и ограниченной
  регрессии защищённого риска.
* `modeDrop_rejected` — сертифицированный допуск пробы, строго
  ниже порога падения режима, противоречит `ModeDrop`.
* Выбор контрольной точки Парето (`scalarized_argmin_pareto`,
  `pareto_frontier_nonempty`, `selector_skips_dominated`) —
  аргмины взвешенной скаляризации со строго положительными весами
  оптимальны по Парето и никогда не возвращают строго доминируемую
  checkpoint;
* `qgen_frontier_bridge`(_invariant) — шаг конуса/инвариант
  при динамиках инъекции с ΔQ-бустом и смягчённым
  β-threshold.

Открыто: Парето ⟹ ∃ веса (нужно выпуклое пространство целей);
динамика проб не выведена.
-/

open Real Finset

namespace Hagi.System

section ModeState

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ## Вектор проб и его скаляризация -/

/-- Пять измеренных проб обобщения: `transfer`,
`shallowCue`, `truthSeeking`, `reflective`, `multiHop`. -/
structure GenMetrics where
  /-- Счёт пробы переноса (измерен). -/
  transfer : ℝ
  /-- Опора на поверхностные сигналы (измерено; больше = больше сокращений). -/
  shallowCue : ℝ
  /-- Счёт пробы поиска истины (измерен). -/
  truthSeeking : ℝ
  /-- Счёт пробы рефлексивного рассуждения (измерен). -/
  reflective : ℝ
  /-- Счёт пробы с многими переходами (измерен). -/
  multiHop : ℝ

/-- Вектор проб `m`; учёт по отдельным пробам (см.
`Qgen_drop_bound`, `ModeDrop`) использует его, поскольку
скаляризация `Qgen` может скрыть падение одной пробы. -/
def Qvec (m : GenMetrics) : Fin 5 → ℝ :=
  ![m.transfer, m.shallowCue, m.truthSeeking, m.reflective, m.multiHop]

/-- Взвешенная скаляризация ∑ w i * Qvec m i с
неотрицательными весами; взвешенная сумма может скрыть падение
одной пробы (см. `Qvec`). -/
def Qgen (m : GenMetrics) (w : Fin 5 → ℝ) : ℝ :=
  ∑ i, w i * Qvec m i

/-- Покомпонентная монотонность скаляризации. -/
theorem Qgen_le {m m' : GenMetrics} {w : Fin 5 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, Qvec m i ≤ Qvec m' i) :
    Qgen m w ≤ Qgen m' w :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-- Если `Qvec m i - ε i ≤ Qvec m' i` для каждой пробы `i` и
веса неотрицательны, то
`Qgen m w - ∑ w i * ε i ≤ Qgen m' w`. -/
theorem Qgen_drop_bound {m m' : GenMetrics} {w : Fin 5 → ℝ}
    {ε : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h_emp_G : ∀ i, Qvec m i - ε i ≤ Qvec m' i) :
    Qgen m w - ∑ i, w i * ε i ≤ Qgen m' w := by
  have hsplit : Qgen m' w - Qgen m w = ∑ i, w i * (Qvec m' i - Qvec m i) := by
    simp only [Qgen, mul_sub, Finset.sum_sub_distrib]
  have hle : ∑ i, w i * (-(ε i)) ≤ ∑ i, w i * (Qvec m' i - Qvec m i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by linarith [h_emp_G i]) (hw i)
  have hsl : ∑ i, w i * (-(ε i)) = -∑ i, w i * ε i := by
    simp [mul_neg, Finset.sum_neg_distrib]
  have hsr : ∑ i, w i * (Qvec m' i - Qvec m i) = Qgen m' w - Qgen m w := hsplit.symm
  linarith

/-! ## Состояние и Φ_HAGI -/

/-- `GrowthState`, расширенный измеренным вектором проб
обобщения `gen`. -/
structure GenState (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] extends GrowthState X where
  /-- Измеренный вектор проб обобщения. -/
  gen : GenMetrics

/-- Потенциал Ляпунова `energy + lam * protectedRisk +
nu * max(0, Qtarget - Qgen S.gen w)`. -/
noncomputable def hagiPotential (S : GenState X) (lam nu Qtarget : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  -- канонический скалярный потенциал (Foundations.Potential)
  -- применённый к спроецированным полям состояния.
  Hagi.Foundations.hagiPotential S.toGrowthState.energy
    S.toGrowthState.protectedRisk nu Qtarget (Qgen S.gen w) lam

/-! ## ModeDrop: именованный режим отказа -/

/-- Предикат: энергия улучшается минимум на `ε_E`, а
скаляризованная проба падает минимум на `ε_Q`. Именованный режим отказа,
а не теорема; контроллер, сертифицирующий `ΔQ ≥ −ε_Q` при
`ε_Q < ε_Q^mode`, его исключает (`modeDrop_rejected`).
(source: arXiv:2609.33150) -/
def ModeDrop (S S' : GenState X) (ε_E ε_Q : ℝ) (w : Fin 5 → ℝ) : Prop :=
  S'.toGrowthState.energy ≤ S.toGrowthState.energy - ε_E
    ∧ Qgen S'.gen w ≤ Qgen S.gen w - ε_Q

/-! ## Gen-безопасный шаг -/

/-- Лемма о сдвиге шарнира: если a' ≥ a − ε (при ε ≥ 0), то шарнир
в точке a' превышает шарнир в точке a не более чем на ε. -/
private theorem relu_shift_le (t a a' ε : ℝ) (hε : 0 ≤ ε) (h : a - ε ≤ a') :
    max 0 (t - a') ≤ max 0 (t - a) + ε := by
  have hle : t - a' ≤ (t - a) + ε := by linarith
  have h1 : max 0 (t - a') ≤ max 0 ((t - a) + ε) :=
    max_le_max (le_refl _) hle
  -- max 0 (x + ε) ≤ max 0 x + ε for ε ≥ 0
  have h2 : max 0 ((t - a) + ε) ≤ max 0 (t - a) + ε := by
    rcases le_total 0 (t - a) with hx | hx
    · rw [max_eq_right hx, max_eq_right (by linarith)]
    · rcases le_total 0 ((t - a) + ε) with hy | hy
      · rw [max_eq_right hy, max_eq_left hx]; linarith
      · rw [max_eq_left hy, max_eq_left hx]; linarith
  linarith

/-- Если измеренная подгонка улучшается на `ε_E`, регрессия
защищённого риска не больше `budget`, а для пробы сертифицировано
`Qgen S.gen w - ε_Q ≤ Qgen S'.gen w` (with `ε_Q ≥ 0`), then
Φ_HAGI убывает минимум на `ε_E - lam * budget - nu * ε_Q`. -/
theorem generalization_safe_step (S S' : GenState X)
    (lam nu Qtarget : ℝ) (w : Fin 5 → ℝ)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu)
    (ε_E ε_Q budget : ℝ) (hε_Q : 0 ≤ ε_Q)
    (h_emp_fit : S'.toGrowthState.energy
      ≤ S.toGrowthState.energy - ε_E)
    (h_risk : S'.toGrowthState.protectedRisk
      - S.toGrowthState.protectedRisk ≤ budget)
    (h_emp_G : Qgen S.gen w - ε_Q ≤ Qgen S'.gen w) :
    hagiPotential S' lam nu Qtarget w
      ≤ hagiPotential S lam nu Qtarget w - ε_E + lam * budget + nu * ε_Q := by
  -- штраф может ВЫРАСТИ не более чем на ν·ε_Q (убывание не предполагается)
  have hpen : max 0 (Qtarget - Qgen S'.gen w)
      ≤ max 0 (Qtarget - Qgen S.gen w) + ε_Q :=
    relu_shift_le Qtarget (Qgen S.gen w) (Qgen S'.gen w) ε_Q
      hε_Q h_emp_G
  have hνm : nu * max 0 (Qtarget - Qgen S'.gen w)
      ≤ nu * (max 0 (Qtarget - Qgen S.gen w) + ε_Q) :=
    mul_le_mul_of_nonneg_left hpen hnu
  have hrisks : S'.toGrowthState.protectedRisk
      ≤ S.toGrowthState.protectedRisk + budget := by linarith
  have hlamM : lam * S'.toGrowthState.protectedRisk
      ≤ lam * (S.toGrowthState.protectedRisk + budget) :=
    mul_le_mul_of_nonneg_left hrisks hlam
  unfold hagiPotential Hagi.Foundations.hagiPotential
  linarith

/-- Как `generalization_safe_step`, но с дополнительным предположением
`Qtarget ≤ Qgen S'.gen w`: штраф в `S'` равен нулю, поэтому
оценка теряет член `nu * ε_Q`. -/
theorem generalization_safe_step_at_target (S S' : GenState X)
    (lam nu Qtarget : ℝ) (w : Fin 5 → ℝ)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu)
    (ε_E budget : ℝ)
    (h_emp_fit : S'.toGrowthState.energy
      ≤ S.toGrowthState.energy - ε_E)
    (h_risk : S'.toGrowthState.protectedRisk
      - S.toGrowthState.protectedRisk ≤ budget)
    (htgt : Qtarget ≤ Qgen S'.gen w) :
    hagiPotential S' lam nu Qtarget w
      ≤ hagiPotential S lam nu Qtarget w - ε_E + lam * budget := by
  have h0 : max 0 (Qtarget - Qgen S'.gen w) = 0 :=
    max_eq_left (by linarith)
  have hge : (0:ℝ) ≤ max 0 (Qtarget - Qgen S.gen w) :=
    le_max_left 0 _
  unfold hagiPotential Hagi.Foundations.hagiPotential
  rw [h0, mul_zero, add_zero]
  have hνm : (0:ℝ) ≤ nu * max 0 (Qtarget - Qgen S.gen w) :=
    mul_nonneg hnu hge
  have hrisks : S'.toGrowthState.protectedRisk
      ≤ S.toGrowthState.protectedRisk + budget := by linarith
  have hlamM : lam * S'.toGrowthState.protectedRisk
      ≤ lam * (S.toGrowthState.protectedRisk + budget) :=
    mul_le_mul_of_nonneg_left hrisks hlam
  linarith

/-- Шаг квадратичного роста на состоянии обобщения: веса и
энергия `growthQuad weights` вычисляются тем же переходом;
`protectedRisk`, прочие поля времени выполнения и пробы
удерживаются определением. Не теорема о произвольной
динамике обучения или телеметрии проб. -/
noncomputable def computedGenStep (S : GenState X) (eta : ℝ) : GenState X where
  toGrowthState :=
    -- обновление структуры: ФП в Lean, «Structures» (обновление с сохранением полей).
    { S.toGrowthState with
      weights := Hagi.System.GrowthComputed.growthStep S.weights eta
      energy := Hagi.System.GrowthComputed.growthQuad
        (Hagi.System.GrowthComputed.growthStep S.weights eta) }
  gen := S.gen

/-- Точное убывание энергии для `computedGenStep`, через `growthQuad_step`. -/
theorem computedGenStep_energy (S : GenState X) (eta : ℝ) :
    (computedGenStep S eta).toGrowthState.energy =
      (1 - eta) ^ 2 * Hagi.System.GrowthComputed.growthQuad S.weights := by
  simpa only [computedGenStep] using
    (Hagi.System.GrowthComputed.growthQuad_step S.weights eta)

/-- На квадратичном носителе вычисленная hold-модель даёт
строго положительное падение потенциала при ненулевых весах и
`0 < eta < 2`. -/
theorem generalization_safe_step_computed (S : GenState X)
    (lam nu Qtarget eta : ℝ) (w : Fin 5 → ℝ)
    (hcanon : S.toGrowthState.energy =
      Hagi.System.GrowthComputed.growthQuad S.weights)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu)
    (h0 : 0 < eta) (h2 : eta < 2)
    (hw : ∑ i, S.weights i ^ 2 ≠ 0) :
    hagiPotential (computedGenStep S eta) lam nu Qtarget w ≤
        hagiPotential S lam nu Qtarget w -
          ((1 - (1 - eta) ^ 2) *
            Hagi.System.GrowthComputed.growthQuad S.weights) ∧
      0 < (1 - (1 - eta) ^ 2) *
        Hagi.System.GrowthComputed.growthQuad S.weights := by
  have hdescent := Hagi.System.GrowthComputed.growthQuad_descent
    S.weights eta h0 h2 hw
  rw [Hagi.System.GrowthComputed.growthQuad_step] at hdescent
  have hdrop : 0 < (1 - (1 - eta) ^ 2) *
      Hagi.System.GrowthComputed.growthQuad S.weights := by
    nlinarith
  have hfit : (computedGenStep S eta).toGrowthState.energy ≤
      S.toGrowthState.energy -
        (1 - (1 - eta) ^ 2) *
          Hagi.System.GrowthComputed.growthQuad S.weights := by
    rw [computedGenStep_energy, hcanon]
    apply le_of_eq
    ring
  constructor
  · have hstep := generalization_safe_step S (computedGenStep S eta)
      lam nu Qtarget w hlam hnu
      ((1 - (1 - eta) ^ 2) *
        Hagi.System.GrowthComputed.growthQuad S.weights) 0 0 (le_refl 0)
      hfit (by simp [computedGenStep]) (by simp [computedGenStep])
    simpa using hstep
  · exact hdrop

/-- Если накопленный риск есть `S'.protectedRisk =
S.protectedRisk + ∑ dL i` with `dL i ≤ eps i` for every `i`,
то регрессия риска не больше `∑ eps i`. -/
theorem safeqp_risk_bound_compose {K : Type*} [Fintype K]
    (S S' : GenState X) (dL eps : K → ℝ)
    (hacc : S'.toGrowthState.protectedRisk
      = S.toGrowthState.protectedRisk + ∑ i, dL i)
    (hqp : ∀ i, dL i ≤ eps i) :
    S'.toGrowthState.protectedRisk - S.toGrowthState.protectedRisk
      ≤ ∑ i, eps i := by
  rw [hacc]
  have hle : (∑ i, dL i) ≤ (∑ i, eps i) :=
    Finset.sum_le_sum fun i _ => hqp i
  simp only [add_sub_cancel_left]
  exact hle

/-- `ModeDrop` с порогом `ε_Qmode` противоречит сертификату
`Qgen S.gen w - ε_Q ≤ Qgen S'.gen w`, как только
`ε_Q < ε_Qmode`. -/
theorem modeDrop_rejected (S S' : GenState X) (ε_E ε_Q ε_Qmode : ℝ)
    (w : Fin 5 → ℝ)
    (hmd : ModeDrop S S' ε_E ε_Qmode w)
    (h_emp_G : Qgen S.gen w - ε_Q ≤ Qgen S'.gen w)
    (hstrict : ε_Q < ε_Qmode) : False := by
  obtain ⟨_, hQ⟩ := hmd
  linarith

end ModeState

/-! ## Выбор контрольной точки Парето -/

section CheckpointPareto

variable {Ck : Type*} [Fintype Ck] [Nonempty Ck]

/-- Слабое доминирование по трём целям контрольной точки:
E ↓ (подгонка), Q ↑ (проба обобщения), cost ↓. `dominates x y`
читается «x не хуже y на ВСЕХ трёх». -/
def dominates (E Q cost : Ck → ℝ) (x y : Ck) : Prop :=
  E x ≤ E y ∧ Q y ≤ Q x ∧ cost x ≤ cost y

/-- Принадлежность фронту Парето: x — точка фронта, когда
ничто не доминирует его слабо, не будучи доминируемым в ответ, т.е.
ни одна контрольная точка не строго лучше по всем фронтам. -/
def IsPareto (E Q cost : Ck → ℝ) (x : Ck) : Prop :=
  ∀ y, dominates E Q cost y x → dominates E Q cost x y

/-- Взвешенная скаляризация со строго положительными весами (минимизируется):
w_E·E − w_Q·Q + w_C·cost with w_E, w_Q, w_C > 0. -/
private def scalarScore (E Q cost : Ck → ℝ) (wE wQ wC : ℝ) (x : Ck) : ℝ :=
  wE * E x - wQ * Q x + wC * cost x

/-- Любой минимизатор взвешенного счёта со строго положительными
весами `scalarScore` оптимален по Парето. Обратное требует выпуклости
и не утверждается. -/
theorem scalarized_argmin_pareto (E Q cost : Ck → ℝ) (wE wQ wC : ℝ)
    (hwE : 0 < wE) (hwQ : 0 < wQ) (hwC : 0 < wC) (x : Ck)
    (hmin : ∀ y, scalarScore E Q cost wE wQ wC x
      ≤ scalarScore E Q cost wE wQ wC y) :
    IsPareto E Q cost x := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := hy
  -- доминирование даёт σ y ≤ σ x; минимальность даёт равенство
  have hσy : scalarScore E Q cost wE wQ wC y
      ≤ scalarScore E Q cost wE wQ wC x := by
    unfold scalarScore
    nlinarith [mul_le_mul_of_nonneg_left h1 hwE.le,
      mul_le_mul_of_nonneg_right h2 hwQ.le,
      mul_le_mul_of_nonneg_left h3 hwC.le]
  have hσx : scalarScore E Q cost wE wQ wC x
      ≤ scalarScore E Q cost wE wQ wC y := hmin y
  -- σ y = σ x обращает взвешенную сумму зазоров в нуль; каждый зазор
  -- неположителен из-за доминирования, значит, каждый равен нулю
  have hd : wE * (E y - E x) + wQ * (Q x - Q y) + wC * (cost y - cost x)
      = (wE * E y - wQ * Q y + wC * cost y)
        - (wE * E x - wQ * Q x + wC * cost x) := by ring
  have hzero : wE * (E y - E x) + wQ * (Q x - Q y)
      + wC * (cost y - cost x) = 0 := by
    unfold scalarScore at hσy hσx
    linarith
  -- вспомогательное извлечение: умножение на положительный вес есть
  -- injective
  have hext : ∀ u v : ℝ, 0 < v → v * u = 0 → u = 0 := by
    intro u v hv hvu
    rcases mul_eq_zero.mp hvu with h | h
    · exact absurd h (ne_of_gt hv)
    · exact h
  have hA : wE * (E y - E x) ≤ 0 := by nlinarith
  have hB : wQ * (Q x - Q y) ≤ 0 := by nlinarith
  have hC : wC * (cost y - cost x) ≤ 0 := by nlinarith
  have e1 : E y - E x = 0 := by
    have hz : wE * (E y - E x) = 0 := le_antisymm hA (by linarith)
    exact hext _ _ hwE hz
  have e2 : Q x - Q y = 0 := by
    have hz : wQ * (Q x - Q y) = 0 := le_antisymm hB (by linarith)
    exact hext _ _ hwQ hz
  have e3 : cost y - cost x = 0 := by
    have hz : wC * (cost y - cost x) = 0 := le_antisymm hC (by linarith)
    exact hext _ _ hwC hz
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Фронт непуст на любом конечном непустом
множестве контрольных точек: аргмин скаляризации с единичными весами существует
(finiteness) and is Pareto by
`scalarized_argmin_pareto`. -/
theorem pareto_frontier_nonempty (E Q cost : Ck → ℝ) :
    ∃ x, IsPareto E Q cost x := by
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun x => scalarScore E Q cost 1 1 1 x) Finset.univ_nonempty
  exact ⟨x, scalarized_argmin_pareto E Q cost 1 1 1
    (by norm_num) (by norm_num) (by norm_num) x
    (fun y => hmin y (Finset.mem_univ y))⟩

/-- Если `last` строго доминируется `y` (слабо по всем
трём целям, строго по одной), ни один минимизатор `x` счёта
со строго положительными весами не равен `last`. -/
theorem selector_skips_dominated (E Q cost : Ck → ℝ) (wE wQ wC : ℝ)
    (hwE : 0 < wE) (hwQ : 0 < wQ) (hwC : 0 < wC)
    (last y : Ck)
    (hdom : dominates E Q cost y last)
    (hstrict : E y < E last ∨ Q last < Q y ∨ cost y < cost last)
    (x : Ck) (hmin : ∀ z, scalarScore E Q cost wE wQ wC x
      ≤ scalarScore E Q cost wE wQ wC z) :
    x ≠ last := by
  intro heq
  obtain ⟨h1, h2, h3⟩ := hdom
  -- строгое доминирование с положительными весами есть строгое падение оценки
  have hstrict' : scalarScore E Q cost wE wQ wC y
      < scalarScore E Q cost wE wQ wC last := by
    unfold scalarScore
    rcases hstrict with hs | hs | hs
    · nlinarith
    · nlinarith
    · nlinarith
  have hsx := hmin y
  rw [heq] at hsx
  linarith

end CheckpointPareto

/-! ## Мост Qgen → фронт -/

section QgenFrontier

/-! Динамики инъекции с ΔQ-бустом смягчают β-порог
условия конуса: при инъекции
`ρ·D_t + β·C_t + η_Q·max(0, ΔQ_t) − ξ_t ≤ D_{t+1}`, the
threshold `α/γ·((1+α) − ρ) + ξ_t/C_t ≤ β` becomes
`α/γ·((1+α) − ρ) + (ξ_t − η_Q·max(0, ΔQ_t))/C_t ≤ β`. -/

/-- Один шаг конуса при динамике с ΔQ-бустом: при
`h_emp_dyn`, `h_C_cap`, `0 < C t` и смягчённом пороге
`hβ_eased`, the cone `α/γ * C (t+1) ≤ D (t+1)` holds. -/
theorem qgen_frontier_bridge (C D ξ ΔQ : ℕ → ℝ) (α γ ρ β ηQ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (_hηQ : 0 ≤ ηQ)
    (t : ℕ) (hCpos : 0 < C t)
    (hcone : α / γ * C t ≤ D t)
    (h_emp_dyn : ρ * D t + β * C t + ηQ * max 0 (ΔQ t) - ξ t
      ≤ D (t + 1))
    (h_C_cap : C (t + 1) ≤ (1 + α) * C t)
    (hβ_eased : α / γ * ((1 + α) - ρ)
      + (ξ t - ηQ * max 0 (ΔQ t)) / C t ≤ β) :
    α / γ * C (t + 1) ≤ D (t + 1) := by
  -- эффективная скорость производства и два её тождества
  have hmul : (β + ηQ * max 0 (ΔQ t) / C t) * C t
      = β * C t + ηQ * max 0 (ΔQ t) := by
    field_simp
  have hdiv : (ξ t - ηQ * max 0 (ΔQ t)) / C t
      = ξ t / C t - ηQ * max 0 (ΔQ t) / C t :=
    sub_div _ _ _
  -- динамика с β_eff
  have h_dyn_eff : ρ * D t + (β + ηQ * max 0 (ΔQ t) / C t) * C t - ξ t
      ≤ D (t + 1) := by
    rw [hmul]; linarith
  -- порог выполнен для β_eff
  have hβ_eff : α / γ * ((1 + α) - ρ) + ξ t / C t
      ≤ β + ηQ * max 0 (ΔQ t) / C t := by
    rw [hdiv] at hβ_eased
    linarith
  exact Hagi.frontier_cone_inductive C D ξ α γ ρ
    (β + ηQ * max 0 (ΔQ t) / C t)
    hα hγ hρ t hCpos hcone h_dyn_eff h_C_cap hβ_eff

/-- Если конус выполнен при `t = 0` и гипотезы
`qgen_frontier_bridge` выполнены при каждом `t`, то
`α/γ * C t ≤ D t` for every `t`. -/
theorem qgen_frontier_bridge_invariant (C D ξ ΔQ : ℕ → ℝ)
    (α γ ρ β ηQ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hηQ : 0 ≤ ηQ)
    (hCpos : ∀ t, 0 < C t)
    (h_cone0 : α / γ * C 0 ≤ D 0)
    (h_emp_dyn : ∀ t, ρ * D t + β * C t + ηQ * max 0 (ΔQ t) - ξ t
      ≤ D (t + 1))
    (h_C_cap : ∀ t, C (t + 1) ≤ (1 + α) * C t)
    (hβ_eased : ∀ t, α / γ * ((1 + α) - ρ)
      + (ξ t - ηQ * max 0 (ΔQ t)) / C t ≤ β) :
    ∀ t, α / γ * C t ≤ D t := by
  intro t
  induction t with
  | zero => exact h_cone0
  | succ t ih =>
      exact qgen_frontier_bridge C D ξ ΔQ α γ ρ β ηQ hα hγ hρ hηQ t
        (hCpos t) ih (h_emp_dyn t) (h_C_cap t) (hβ_eased t)

end QgenFrontier

end Hagi.System

namespace Hagi
export Hagi.System (GenMetrics Qvec Qgen GenState hagiPotential generalization_safe_step safeqp_risk_bound_compose)
end Hagi
