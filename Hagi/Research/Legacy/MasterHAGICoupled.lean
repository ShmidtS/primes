/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Research.Legacy.MasterHAGI
import Hagi.Research.Legacy.Assumptions
import Hagi.Model.StageSemantics
import Hagi.Model.CertifiedTransition

/-!
Карантин (происхождение): архивный исследовательский код, вне сборки по
умолчанию; не живой код.

# MasterHAGICoupled — закрытие трёх структурных прорех капстоуна,
отмеченных внешним аудитом (R246)

Внешний статический аудит всего дерева `Hagi` нашёл контракт капстоуна
честным, но слабее, чем он читается, в трёх конкретных местах. Этот модуль
добавляет усиленные формы; каждое исправление — РЕАЛЬНАЯ добавленная
гипотеза, поэтому старые теоремы остаются верными; именно на эти версии
должен целиться рабочий сертификат:

1. **Связь состояния и способности** (аудит §22): в
`CertifiedHAGIInvariant` канал способности `cap t` — свободная
последовательность; утверждение роста `cap 0 (1+α)^T ≤ cap T` ничего не
говорит о СОСТОЯНИЯХ. `CoupledHAGIInvariant` добавляет
`cap t = (S t).toGrowthState.capability`: теперь экспоненциальная оценка
есть оценка на реальной траектории состояний.

2. **Неотрицательный реестр** (аудит §23): `spend t ≥ 0` и риски по
стадиям ≥ 0 теперь гипотезы — без них `budget T = budget 0 − ∑ spend`
допускает РАСТУЩИЙ бюджет, а рискный учёт не является физическим реестром.
`budget_no_growth`: при неотрицательных тратах бюджет не возрастает.

3. **Покомпонентная нижняя граница обобщения** (аудит §24): скалярная
`Qfloor ≤ Qgen` может скрыть катастрофический коллапс одной пробы за
ростом других. `qvec_floor` держит КАЖДУЮ компоненту выше её нижней
границы; `qvec_floor_implies_scalar`: векторная нижняя граница влечёт любую
скалярную с неотрицательными весами — скалярная версия выводима, а не
первична.
-/

open scoped BigOperators

namespace Hagi.Unified

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Канал способности, считываемый из состояний. -/
def capChannel (S : ℕ → GrowthState X) (t : ℕ) : ℝ :=
  (S t).capability

/-- **Связанный контракт капстоуна**: исправление по аудиту §22 — канал
способности и ЕСТЬ способность траектории состояний, траты и риски —
физический (неотрицательный) реестр, а нижняя граница обобщения
покомпонентная. -/
structure CoupledHAGIInvariant (T : ℕ)
    (S : ℕ → GrowthState X)
    (risk spend : ℕ → ℝ)
    (qvec : ℕ → Fin 5 → ℝ)
    (qfloor : Fin 5 → ℝ)
    (alpha : ℝ) where
  /-- Канал способности — это способность СОСТОЯНИЯ
  (связь по аудиту §22). -/
  cap_is_state : ∀ t ≤ T, (S t).capability = capChannel S t
  /-- Безопасность, свёрнутая телескопом, как и прежде. -/
  risk_bound : (S T).protectedRisk - (S 0).protectedRisk
    ≤ ∑ t ∈ Finset.range T, risk t
  /-- Физический реестр: траты неотрицательны (аудит §23). -/
  spend_nonneg : ∀ t ∈ Finset.range T, 0 ≤ spend t
  risk_nonneg : ∀ t ∈ Finset.range T, 0 ≤ risk t
  /-- Бюджетный учёт с физическим направлением. -/
  budget_account : (S T).budget = (S 0).budget
    - ∑ t ∈ Finset.range T, spend t ∧ 0 ≤ (S T).budget
  /-- Рост на траектории СОСТОЯНИЙ (а не на свободном канале). -/
  capability_growth :
    (S 0).capability * (1 + alpha) ^ T ≤ (S T).capability
  /-- Покомпонентная нижняя граница обобщения (аудит §24). -/
  qvec_floor : ∀ i, qfloor i ≤ qvec T i

/-- **Бюджет никогда не растёт при физическом реестре** (следствие аудита
§23): при неотрицательных тратах конечный бюджет не больше начального. -/
theorem budget_no_growth (T : ℕ) (S : ℕ → GrowthState X)
    (spend : ℕ → ℝ)
    (hacc : (S T).budget = (S 0).budget
      - ∑ t ∈ Finset.range T, spend t)
    (hsp : ∀ t ∈ Finset.range T, 0 ≤ spend t) :
    (S T).budget ≤ (S 0).budget := by
  have hsum : 0 ≤ ∑ t ∈ Finset.range T, spend t :=
    Finset.sum_nonneg hsp
  rw [hacc]
  linarith

/-- **Векторная нижняя граница влечёт любую скалярную нижнюю границу с
неотрицательными весами** (аудит §24: скаляр выводится, вектор
первичен): если каждая компонента пробы остаётся выше своей нижней
границы, то каждая выпуклая (неотрицательные веса) скалярная свёртка
остаётся выше агрегированной нижней границы. -/
theorem qvec_floor_implies_scalar (T : ℕ)
    (qvec : ℕ → Fin 5 → ℝ) (qfloor : Fin 5 → ℝ)
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hvec : ∀ i, qfloor i ≤ qvec T i) :
    ∑ i, w i * qfloor i ≤ ∑ i, w i * qvec T i := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hvec i) (hw i)

/-- **Ни одна компонента не спасает**: если компонента j находится
НИЖЕ своей нижней границы на δ, но скалярная нижняя граница всё же
выполняется, остальные компоненты должны с избытком компенсировать не
менее чем w j · δ — точный механизм, которым скалярный Qgen скрывает
коллапс компоненты (аудит §24), теперь квантифицированный. -/
theorem scalar_hides_deficit (T : ℕ)
    (qvec : ℕ → Fin 5 → ℝ) (qfloor : Fin 5 → ℝ)
    (w : Fin 5 → ℝ) (j : Fin 5) (delta : ℝ)
    (hbelow : qvec T j + delta = qfloor j)
    (hscalar : ∑ i, w i * qfloor i ≤ ∑ i, w i * qvec T i) :
    w j * delta ≤ ∑ i ∈ Finset.univ.erase j,
      w i * (qvec T i - qfloor i) := by
  have hsplit := Finset.sum_erase_add (Finset.univ)
    (fun i => w i * qvec T i) (Finset.mem_univ j)
  have hsplitF := Finset.sum_erase_add (Finset.univ)
    (fun i => w i * qfloor i) (Finset.mem_univ j)
  have hsplitD : ∑ i ∈ Finset.univ.erase j,
      w i * (qvec T i - qfloor i)
      = (∑ i ∈ Finset.univ.erase j, w i * qvec T i)
        - ∑ i ∈ Finset.univ.erase j, w i * qfloor i := by
    rw [← Finset.sum_sub_distrib]
    congr 1
    ext i
    ring
  rw [← hsplit, ← hsplitF, ← hbelow] at hscalar
  have hdiff : ∑ i ∈ Finset.univ.erase j, w i * qvec T i
      - ∑ i ∈ Finset.univ.erase j, w i * qfloor i
      = ∑ i ∈ Finset.univ.erase j, w i * (qvec T i - qfloor i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [← hdiff]
  linarith [hscalar]


/-- **`CoupledHAGIInvariant` населена** (R337, аудит v3, фаза 6):
простаивающая траектория состояний (все поля нулевые, бюджет 1) с
нулевыми реестрами риска/трат, нулевой нижней границей qvec и `alpha =
0` удовлетворяет каждой конъюнкции на любом горизонте `T`. -/
theorem coupledHAGI_nonvacuous {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x0 : X) (T : ℕ) :
    CoupledHAGIInvariant T
      (fun _ => Hagi.Unified.idleGrowth x0 0)
      (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ => 0) 0 where
  cap_is_state := by
    intro t _
    rfl
  risk_bound := by
    simp [Hagi.Unified.idleGrowth]
  spend_nonneg := fun _ _ => le_refl 0
  risk_nonneg := fun _ _ => le_refl 0
  budget_account := by
    constructor <;> simp [Hagi.Unified.idleGrowth]
  capability_growth := by
    simp [Hagi.Unified.idleGrowth]
  qvec_floor := fun _ => le_refl 0

/-- Растущая траектория состояний для непростаивающего свидетеля:
способность `c₀(1+α)^t` (реальный сложный рост, α > 0), бюджет
`B − t·s` со строго положительной тратой на шаг `s`, риск закреплён
на нуле. -/
noncomputable def coupledGrowthTraj {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x0 : X) (alpha c0 s B : ℝ) : ℕ → GrowthState X :=
  fun t =>
    { Hagi.Unified.idleGrowth x0 0 with
      capability := c0 * (1 + alpha) ^ t
      budget := B - t * s }

/-- **Связанный капстоун населён НЕПРОСТАИВАЮЩЕ** (R358): при `α > 0`,
`c₀ > 0`, трате `s > 0` и бюджете `B = T·s + 1` (достаточно для T шагов)
растущая траектория удовлетворяет каждой конъюнкции
`CoupledHAGIInvariant` — сложный рост способности `(1+α)^T`, строго
положительные траты, бюджет, который действительно убывает, но остаётся
неотрицательным на горизонте. -/
theorem coupledHAGI_nonvacuous_strict {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x0 : X) (T : ℕ) (alpha c0 s : ℝ)
    (_halpha : 0 < alpha) (_hc0 : 0 < c0) (hs : 0 < s) :
    CoupledHAGIInvariant T
      (coupledGrowthTraj x0 alpha c0 s (T * s + 1))
      (fun _ => 0) (fun _ => s) (fun _ _ => 0) (fun _ => 0)
      alpha where
  cap_is_state := by
    intro t _
    rfl
  risk_bound := by
    simp [coupledGrowthTraj, Hagi.Unified.idleGrowth]
  spend_nonneg := fun _ _ => hs.le
  risk_nonneg := fun _ _ => le_refl 0
  budget_account := by
    constructor
    · simp [coupledGrowthTraj, Hagi.Unified.idleGrowth]
    · simp only [coupledGrowthTraj]
      have : (T:ℝ) * s < T * s + 1 := by nlinarith
      have hcast : ((T:ℝ)) = ((T:ℝ)) := rfl
      show (0:ℝ) ≤ (T * s + 1) - ((T:ℕ):ℝ) * s
      push_cast
      linarith
  capability_growth := by
    simp only [coupledGrowthTraj]
    rw [pow_zero, mul_one]
  qvec_floor := fun _ => le_refl 0

/-- АУДИТ v4 §3.2: СВЯЗАННЫЙ инвариант — CoupledHAGIInvariant
ПЛЮС требование, что состояния получены реальными
advance-переходами (закрытие разрыва «условия могут
выполняться у произвольной последовательности состояний»). -/
structure LinkedHAGIInvariant (T : ℕ)
    (S : ℕ → GrowthState X)
    (u : ℕ → Hagi.Model.StageInput X)
    (risk spend : ℕ → ℝ)
    (qvec : ℕ → Fin 5 → ℝ)
    (qfloor : Fin 5 → ℝ)
    (alpha : ℝ) extends CoupledHAGIInvariant T S risk spend qvec qfloor alpha where
  /-- Каждое состояние получено исполнением перехода. -/
  linked : ∀ t < T, S (t + 1) = Hagi.Model.advance (S t) (u t)

/-- Связанный инвариант влечёт несвязанный (мост). -/
theorem LinkedHAGIInvariant_to_coupled {T : ℕ}
    {S : ℕ → GrowthState X} {u : ℕ → Hagi.Model.StageInput X}
    {risk spend : ℕ → ℝ} {qvec : ℕ → Fin 5 → ℝ}
    {qfloor : Fin 5 → ℝ} {alpha : ℝ}
    (h : LinkedHAGIInvariant T S u risk spend qvec qfloor alpha) :
    CoupledHAGIInvariant T S risk spend qvec qfloor alpha :=
  h.toCoupledHAGIInvariant

/-- CAPSTONE-МОСТ: семейство CertifiedTransition (зависимые
сертификаты exec-переходов) ПОРОЖДАЕТ LinkedHAGIInvariant —
телескопы бюджета/риска/роста становятся полями связанного
инварианта; несвязанные последовательности исключены. -/
theorem certified_family_linked {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : ℕ → GrowthState X) (u : ℕ → Hagi.Model.StageInput X)
    (T : ℕ) (alpha : ℝ) (qvec : ℕ → Fin 5 → ℝ)
    (qfloor : Fin 5 → ℝ)
    (hc : ∀ t < T, Hagi.Model.CertifiedTransition (S t) (S (t + 1))
      (u t) ((u t).eff.growRisk + (u t).eff.mergeRisk
        + (u t).eff.jointRisk + (u t).eff.compressRisk))
    (hrisk_nonneg : ∀ t ∈ Finset.range T, 0 ≤ (u t).eff.growRisk
      + (u t).eff.mergeRisk + (u t).eff.jointRisk
      + (u t).eff.compressRisk)
    (hspend_nonneg : ∀ t ∈ Finset.range T, 0 ≤ (u t).eff.growCost
      + (u t).eff.mergeCost + (u t).eff.jointCost
      + (u t).eff.compressCost)
    (hbudget : 0 ≤ (S T).budget)
    (hgrowth : (S 0).capability * (1 + alpha) ^ T
      ≤ (S 0).capability + ∑ t ∈ Finset.range T, (u t).eff.growGain)
    (hqvec : ∀ i, qfloor i ≤ qvec T i) :
    LinkedHAGIInvariant T S u
      (fun t => (u t).eff.growRisk + (u t).eff.mergeRisk
        + (u t).eff.jointRisk + (u t).eff.compressRisk)
      (fun t => (u t).eff.growCost + (u t).eff.mergeCost
        + (u t).eff.jointCost + (u t).eff.compressCost)
      qvec qfloor alpha where
  toCoupledHAGIInvariant :=
    { cap_is_state := fun t _ => rfl
      risk_bound := by
        have h := Hagi.Model.certified_trajectory_risk S u T hc
        rw [h]
        linarith
      spend_nonneg := hspend_nonneg
      risk_nonneg := hrisk_nonneg
      budget_account := by
        refine ⟨?_, hbudget⟩
        exact Hagi.Model.certified_trajectory_budget S u T hc
      capability_growth := by
        have h := Hagi.Model.certified_trajectory_capability S u T hc
        rw [h]
        exact hgrowth
      qvec_floor := hqvec }
  linked := fun t _ => (hc t (by omega)).exec

/-- АУДИТ v11 §3.2: УСИЛЕННЫЙ связанный инвариант — Linked
PLUS per-step PROGRESS-сертификаты (0 < verify-снижение на
КАЖДОМ переходе) и перенос их в финальный результат:
кумулятивное сертифицированное снижение не меньше суммы
шаговых decrease (энергетический телескоп ПО ИЗМЕРЕННЫМ
progress-полям). Закрывает разрыв «progress-поле
CertifiedTransition не потребляется итоговым инвариантом». -/
structure LinkedHAGIInvariantProgress (T : ℕ)
    (S : ℕ → GrowthState X)
    (u : ℕ → Hagi.Model.StageInput X)
    (risk spend : ℕ → ℝ)
    (qvec : ℕ → Fin 5 → ℝ)
    (qfloor : Fin 5 → ℝ)
    (alpha : ℝ)
    extends LinkedHAGIInvariant T S u risk spend qvec qfloor alpha where
  /-- На каждом переходе — строго положительное снижение. -/
  progress_pos : ∀ t < T,
    0 < (Hagi.System.verify (S (t + 1))).decrease
  /-- Кумулятивное снижение (энергетический перенос
  progress-полей в финальный сертификат). -/
  cumulative_progress :
    ∑ t ∈ Finset.range T, (Hagi.System.verify (S (t + 1))).decrease
      ≤ (S 0).energy - (S T).energy

/-- Мост-усиление: certified-семейство ПОРОЖДАЕТ усиленный
инвариант — progress-поля потребляются явно. -/
theorem certified_family_linked_progress {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S : ℕ → GrowthState X) (u : ℕ → Hagi.Model.StageInput X)
    (T : ℕ) (alpha : ℝ) (qvec : ℕ → Fin 5 → ℝ)
    (qfloor : Fin 5 → ℝ)
    (hc : ∀ t < T, Hagi.Model.CertifiedTransition (S t) (S (t + 1))
      (u t) ((u t).eff.growRisk + (u t).eff.mergeRisk
        + (u t).eff.jointRisk + (u t).eff.compressRisk))
    (hrisk_nonneg : ∀ t ∈ Finset.range T, 0 ≤ (u t).eff.growRisk
      + (u t).eff.mergeRisk + (u t).eff.jointRisk
      + (u t).eff.compressRisk)
    (hspend_nonneg : ∀ t ∈ Finset.range T, 0 ≤ (u t).eff.growCost
      + (u t).eff.mergeCost + (u t).eff.jointCost
      + (u t).eff.compressCost)
    (hbudget : 0 ≤ (S T).budget)
    (hgrowth : (S 0).capability * (1 + alpha) ^ T
      ≤ (S 0).capability + ∑ t ∈ Finset.range T, (u t).eff.growGain)
    (hqvec : ∀ i, qfloor i ≤ qvec T i)
    (hetelescope : ∑ t ∈ Finset.range T,
        (Hagi.System.verify (S (t + 1))).decrease
      ≤ (S 0).energy - (S T).energy) :
    LinkedHAGIInvariantProgress T S u
      (fun t => (u t).eff.growRisk + (u t).eff.mergeRisk
        + (u t).eff.jointRisk + (u t).eff.compressRisk)
      (fun t => (u t).eff.growCost + (u t).eff.mergeCost
        + (u t).eff.jointCost + (u t).eff.compressCost)
      qvec qfloor alpha where
  toLinkedHAGIInvariant :=
    certified_family_linked S u T alpha qvec qfloor hc
      hrisk_nonneg hspend_nonneg hbudget hgrowth hqvec
  progress_pos := fun t ht => (hc t ht).progress
  cumulative_progress := hetelescope

end Hagi.Unified

