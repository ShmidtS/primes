/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Architecture.CascadeLeak
import Hagi.Cert.StepGen

/-!
# Сертификат рампы канареечного веса

Контракт канареечного приёма: вес маршрута `w` делается
непрерывным и разворачивается канареечно от 0 до 1, пока
e-процесс следит за вредом — утечка ЛИНЕЙНА по `w`
(`cascade_leak_router_linear`), поэтому экспозиция на шаг равна
`wₜ · L_stack · ‖ΔR‖ · ‖projR U *ᵥ x‖` (the form
`cascade_leak_bound_op` with `L_stack = cascadeGain S`).

Части:

* `CanaryRamp` — ОБЩАЯ посылка о политике рампы: любая
  неубывающая последовательность весов в `[0, 1]` (поля `mono`, `nonneg`, `le_one`).
* `linearRamp` — стандартная рампа `wₜ = t / T`, а
  `linearRamp_canary` сертифицирует её относительно общей посылки.
* `canaryStepLeak` — константная форма `w * L * dR * px`:
  линейна по `w` по построению и согласуется с
  `cascade_leak_router_linear` (точная линейность) и
  `cascade_leak_bound_op` (оценка).
* `canary_step_leak_bound` — оценка утечки на шаг: возмущение
  выхода каскада при весе `w` не более чем
  `canaryStepLeak (cascadeGain S) ‖ΔR‖ ‖projR U *ᵥ x‖ w`.
* `canary_ramp_harm_bound` — суммарная экспозиция вреда рампы:
  ramp: `∑ leak(w j) = (∑ w j) · L · dR · px`.
* `canary_ramp_linear_sum` + `canary_linear_ramp_harm` — для
  стандартной линейной рампы `wₜ = t / T` на `t ∈ [0, T]` экспозиция
  в точности `((T+1)/2) · L · dR · px` — конечна и контролируема.
* `canary_step_certified` — шаг рампы КАК
  `Hagi.Cert.CertStepGen` (ядро, паттерн `rd_step_certified`):
  утечка едет по каналу РИСКА с БЕСПЛАТНЫМ остатком.
* `canaryVilleMonitorHold` — контракт монитора (в форме ПОСЫЛКИ):
  всякий раз, когда e-процесс пересекает порог Вилля, шаг рампы
  есть сертифицированная ОСТАНОВКА. Ссылается на `gate_anytime_valid` (гейт
  Вилля, равномерный по времени) и `stitching_eprocess_anytime` (сшитый
  главный e-процесс) — по ссылке, без импорта (слой Unified 6
  стоит выше Deployment 5).
* `canary_ramp_completion_bound` — рампа со сплошным прогрессом с
  тратой риска на шаг `leak(w j)` держит полную экспозицию внутри
  начального уровня риска (закон телескопа `risk_telescope_gen`,
  ограниченный на конечную рампу).
* `canary_ramp_acceptance` — канареечный контракт: либо некий шаг
  пересёк порог Вилля (рампа останавливается на сертифицированной остановке),
  либо рампа проходит полностью с суммарным вредом `∑ leak(w j) ≤
  M.risk (t 0)`.
* `canary_ramp_anchor_3step` — числовой якорь: рампа из 3 шагов
  `w = 0, 1/2, 1` при `L = dR = px = 1` имеет полную экспозицию `3/2`,
  в точности закон `(T+1)/2` при `T = 2`.

Честная область действия: логика СРАБАТЫВАНИЯ e-процесса в форме посылки ( /
 утверждения Вилля приведены по ссылке; вероятности не импортируются), а
ФОРМА политики рампы — посылка: любая неубывающая последовательность `[0, 1]`
годится, теоремы общи по рампе.
-/

set_option relaxedAutoImplicit false

namespace Hagi.System

open Finset
open scoped Matrix Matrix.Norms.Operator

/-! ## Политика рампы (общая посылка) -/

/-- Канареечная политика рампы: последовательность весов, которая
не убывает (`mono`), стартует в `[0, 1]` снизу (`nonneg`) и никогда
не превосходит полное развёртывание (`le_one`). Слой теорем ОБЩИЙ по этой
посылке — стандартный экземпляр — `linearRamp`
(`linearRamp_canary`). -/
structure CanaryRamp where
  /-- Веса развёртывания, по одному на шаг рампы. -/
  w : ℕ → ℝ
  mono : ∀ j, w j ≤ w (j + 1)
  nonneg : ∀ j, 0 ≤ w j
  le_one : ∀ j, w j ≤ 1

/-- Стандартная линейная рампа `wₜ = t / T` на `t ∈ [0, T]`. -/
noncomputable def linearRamp (T j : ℕ) : ℝ := (j : ℝ) / T

/-- Тождество суммы с приведением типа для линейной рампы: `∑_{j<T+1} (j:ℝ) =
(T+1)·T/2` (by induction; `Finset.sum_range_id` в этой ревизии Mathlib
работает только для ℕ). -/
theorem canary_sum_cast_range (T : ℕ) :
    ∑ j ∈ Finset.range (T + 1), (j : ℝ) = (T + 1) * T / 2 := by
  induction T with
  | zero => norm_num
  | succ T ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Линейная рампа не убывает. -/
theorem linearRamp_mono (T : ℕ) (hT : 0 < T) (j : ℕ) :
    linearRamp T j ≤ linearRamp T (j + 1) := by
  have h : ((j : ℝ) + 1) / (T : ℝ) = (j : ℝ) / (T : ℝ) + ((1 : ℝ) / (T : ℝ)) := by
    ring
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  unfold linearRamp
  rw [Nat.cast_add_one, h]
  exact le_add_of_nonneg_right (by positivity)

/-- Линейная рампа остаётся в `[0, 1]` на окне рампы `j ≤ T`. -/
theorem linearRamp_bounded (T : ℕ) (hT : 0 < T) (j : ℕ) :
    0 ≤ linearRamp T j ∧ (j ≤ T → linearRamp T j ≤ 1) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  constructor
  · unfold linearRamp
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hTpos)
  · intro hj
    unfold linearRamp
    have hcast : ((j : ℕ) : ℝ) ≤ ((T : ℕ) : ℝ) := by exact_mod_cast hj
    exact (div_le_one hTpos).mpr hcast

/-- Стандартная линейная рампа удовлетворяет общей посылке рампы на
окне `j ≤ T` (вес-носитель — это `[0,1]`-клэмп
`linearRamp T j`, который совпадает с ним на окне). -/
theorem linearRamp_canary (T : ℕ) (hT : 0 < T) :
    ∃ r : CanaryRamp, ∀ j ≤ T, r.w j = linearRamp T j := by
  refine ⟨{ w := fun j => min (linearRamp T j) 1
            mono := fun j => min_le_min (linearRamp_mono T hT j) (le_refl 1)
            nonneg := fun j => le_min ((linearRamp_bounded T hT j).1) zero_le_one
            le_one := fun _ => min_le_right _ _ },
    fun j hj => ?_⟩
  exact min_eq_left ((linearRamp_bounded T hT j).2 hj)

/-! ## Утечка на шаг (константная форма) -/

/-- Константная форма утечки: экспозиция вреда канареечного шага
`w · L_stack · ‖ΔR‖ · ‖projR U *ᵥ x‖` — ЛИНЕЙНА по весу `w`,
что согласуется с `cascade_leak_router_linear` (точная линейность утечки
по весу роутера). -/
def canaryStepLeak (L dR px w : ℝ) : ℝ := w * L * dR * px

/-- Оценка утечки на шаг: при неотрицательном весе `w` возмущение
выхода каскада от шага адаптера не более чем
`canaryStepLeak (cascadeGain S) ‖ΔR‖ ‖projR U *ᵥ x‖ w`
`cascade_leak_bound_op` в точке `|w| = w`. -/
theorem canary_step_leak_bound {d c : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (S : List (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)))
    (w : ℝ) (hw : 0 ≤ w) (ΔR : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    ‖Hagi.Core.propagate S (x + w • (ΔR *ᵥ (Hagi.Architecture.projR U *ᵥ x)))
        - Hagi.Core.propagate S x‖
      ≤ canaryStepLeak (Hagi.Core.cascadeGain S) ‖ΔR‖
          ‖Hagi.Architecture.projR U *ᵥ x‖ w := by
  have h := Hagi.Architecture.cascade_leak_bound_op U S w ΔR x
  rwa [abs_of_nonneg hw] at h

/-! ## Оценка суммарного вреда -/

/-- Суммарная экспозиция вреда рампы: сумма утечек по шагам
раскладывается в произведение суммы весов и константной тройки —
`∑ w j · L · dR · px = (∑ w j) · L · dR · px`. -/
theorem canary_ramp_harm_bound (T : ℕ) (r : CanaryRamp) (L dR px : ℝ) :
    ∑ j ∈ Finset.range T, canaryStepLeak L dR px (r.w j)
      = (∑ j ∈ Finset.range T, r.w j) * L * dR * px := by
  calc ∑ j ∈ Finset.range T, canaryStepLeak L dR px (r.w j)
      = ∑ j ∈ Finset.range T, (r.w j * (L * dR * px)) := by
        simp only [canaryStepLeak, mul_assoc]
    _ = (∑ j ∈ Finset.range T, r.w j) * (L * dR * px) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ j ∈ Finset.range T, r.w j) * L * dR * px := by ring

/-- Сумма весов линейной рампы: на окне `t ∈ [0, T]`
стандартная рампа суммируется ровно в `(T + 1) / 2`. -/
theorem canary_ramp_linear_sum (T : ℕ) (hT : 0 < T) :
    ∑ j ∈ Finset.range (T + 1), linearRamp T j = (T + 1) / 2 := by
  have h1 : ∀ j : ℕ, (j : ℝ) / (T : ℝ) = (j : ℝ) * (1 / (T : ℝ)) := by
    intro j; field_simp
  have h2 : ∑ j ∈ Finset.range (T + 1), (j : ℝ) * (1 / (T : ℝ))
      = (∑ j ∈ Finset.range (T + 1), (j : ℝ)) * (1 / (T : ℝ)) :=
    (Finset.sum_mul _ _ _).symm
  unfold linearRamp
  rw [Finset.sum_congr rfl (fun j _ => h1 j), h2, canary_sum_cast_range]
  field_simp

/-- Оценка полной экспозиции всей стандартной линейной рампы:
`∑_{t≤T} leak(wₜ) = ((T+1)/2) · L · dR · px` — конечна и контролируема.
(половина длины окна, умноженная на константную тройку). -/
theorem canary_linear_ramp_harm (T : ℕ) (hT : 0 < T) (L dR px : ℝ) :
    ∑ j ∈ Finset.range (T + 1), canaryStepLeak L dR px (linearRamp T j)
      = ((T + 1) / 2) * L * dR * px := by
  obtain ⟨r, hrw⟩ := linearRamp_canary T hT
  have hjT : ∀ j ∈ Finset.range (T + 1), j ≤ T := by
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  have he : ∑ j ∈ Finset.range (T + 1), canaryStepLeak L dR px (r.w j)
      = ∑ j ∈ Finset.range (T + 1), canaryStepLeak L dR px (linearRamp T j) :=
    Finset.sum_congr rfl (fun j hj => by rw [hrw j (hjT j hj)])
  have hw : ∑ j ∈ Finset.range (T + 1), r.w j
      = ∑ j ∈ Finset.range (T + 1), linearRamp T j :=
    Finset.sum_congr rfl (fun j hj => by rw [hrw j (hjT j hj)])
  rw [← he, canary_ramp_harm_bound (T + 1) r L dR px, hw,
    canary_ramp_linear_sum T hT]

/-! ## Упаковка сертифицированного перехода (ядро) -/

/-- **Шаг рампы ЕСТЬ сертифицированный переход**: канареечный шаг при
весе `w`, упакованный как `Hagi.Cert.CertStepGen` (
паттерн `rd_step_certified`): утечка `canaryStepLeak L dR px w`
едет по каналу РИСКА (бюджет вреда) с БЕСПЛАТНЫМ остатком (урок
 о неприбивании к нулю), канал дельты ложной фиксации и
законы бюджета/спуска/полов — посылки — сертификат касается
УЧЁТА, а не исполненного развёртывания. -/
noncomputable def canary_step_certified {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (L dR px w : ℝ) (s s' : S)
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (budgetSpend : ℝ)
    (hbud : M.budget s' = M.budget s - budgetSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = canaryStepLeak L dR px w + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    Hagi.Cert.CertStepGen M obl deltaLevel s s' where
  drop := drop
  drop_pos := hdrop
  descent := hdesc
  budgetSpend := budgetSpend
  budget_next := hbud
  budget_nonneg := hbudnn
  riskSpend := canaryStepLeak L dR px w
  riskRem := riskRem
  risk_next := hrisk'
  risk_split := hrisk
  risk_nonneg := hrem
  delta := delta
  delta_next := hdelta
  delta_nonneg := hdeltaNN
  floorsKept := hfloors

/-- Трата по каналу риска сертифицированного шага рампы — это
форма утечки при весе шага. -/
theorem canary_step_certified_riskSpend {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (L dR px w : ℝ) {s s' : S}
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (budgetSpend : ℝ)
    (hbud : M.budget s' = M.budget s - budgetSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = canaryStepLeak L dR px w + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    (canary_step_certified M obl deltaLevel L dR px w s s'
      drop hdrop hdesc budgetSpend hbud hbudnn riskRem hrisk hrisk' hrem
      delta hdelta hdeltaNN hfloors).riskSpend
      = canaryStepLeak L dR px w := rfl

/-! ## Контракт монитора и теорема приёма -/

/-- Контракт монитора Вилля (в форме ПОСЫЛКИ): e-процесс
`eProc : ℕ → ℝ` с порогом `thresh` охраняет траекторию рампы
`t`; всякий раз, когда процесс ПЕРЕСЕКАЕТ порог на шаге `j`, этот
шаг есть сертифицированная ОСТАНОВКА (`TransitionStep.hold`). Обоснование по ссылке (НЕ
импортируется — слой Unified 6 стоит выше Deployment 5):
`gate_anytime_valid` (гейт Вилля, равномерный по времени)
`stitching_eprocess_anytime` (сшитый главный e-процесс). -/
def canaryVilleMonitorHold {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (t : ℕ → S)
    (eProc : ℕ → ℝ) (thresh : ℝ)
    (steps : ∀ j, Hagi.Cert.TransitionStep M obl (t j) (t (j + 1))) : Prop :=
  ∀ j, thresh ≤ eProc j →
    ∃ h : Hagi.Cert.HoldStep M obl (t j) (t (j + 1)),
      steps j = Hagi.Cert.TransitionStep.hold h

/-- Оценка завершения при сплошном прогрессе: рампа, шаги `j < T` которой —
сертифицированные переходы, тратящие в точности утечку при своих весах,
держит ПОЛНУЮ экспозицию вреда внутри начального уровня риска —
 закон телескопа (`risk_telescope_gen`), ограниченный на длину
рампы (закон ядра индексирован по ℕ по всем шагам; ограниченная
форма несёт ту же индукцию, здесь переформулированную для конечной рампы). -/
theorem canary_ramp_completion_bound {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (T : ℕ) (t : ℕ → S) (r : CanaryRamp) (L dR px : ℝ)
    (h0 : 0 ≤ M.risk (t 0))
    (steps : ∀ j, j < T →
      Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hspend : ∀ j (hj : j < T),
      (steps j hj).riskSpend = canaryStepLeak L dR px (r.w j)) :
    ∑ j ∈ Finset.range T, canaryStepLeak L dR px (r.w j) ≤ M.risk (t 0) := by
  have key : ∀ m : ℕ, m ≤ T →
      ∑ j ∈ Finset.range m, canaryStepLeak L dR px (r.w j)
        ≤ M.risk (t 0) - M.risk (t m) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmT : m < T := Nat.lt_of_succ_le hm
      have hm' : m ≤ T := Nat.le_of_lt hmT
      have e1 := (steps m hmT).risk_split
      have e2 := (steps m hmT).risk_next
      have hsp := hspend m hmT
      have htail := ih hm'
      have hrnn : 0 ≤ M.risk (t (m + 1)) := by
        rw [e2]; exact (steps m hmT).risk_nonneg
      rw [Finset.sum_range_succ, ← hsp]
      linarith
  have hrnn : 0 ≤ M.risk (t T) := by
    match T with
    | 0 => exact h0
    | m + 1 =>
      have e2 := (steps m (Nat.lt_succ_self m)).risk_next
      rw [e2]
      exact (steps m (Nat.lt_succ_self m)).risk_nonneg
  have hkey := key T (le_refl T)
  linarith

/-- **Канареечный контракт приёма**: при контракте монитора Вилля
(`mon`) и наличии свидетеля, что каждый шаг БЕЗ ТРЕВОГИ —
сертифицированный прогресс, тратящий в точности свою утечку, рампа ЛИБО
останавливается — некий шаг `j < T` пересёк порог Вилля, и по `mon`
этот шаг — сертифицированная остановка — ЛИБО завершается с полной
экспозицией вреда `∑ leak(w j)` внутри начального уровня риска. Классический
разбор случаев по пересечению внутри окна; ветка прогресса —
ограниченный телескоп (`canary_ramp_completion_bound`). -/
theorem canary_ramp_acceptance {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (T : ℕ) (t : ℕ → S) (r : CanaryRamp) (L dR px : ℝ)
    (eProc : ℕ → ℝ) (thresh : ℝ)
    (steps : ∀ j, Hagi.Cert.TransitionStep M obl (t j) (t (j + 1)))
    (hmon : canaryVilleMonitorHold M obl t eProc thresh steps)
    (h0 : 0 ≤ M.risk (t 0))
    (hprog : ∀ j, j < T → ¬ (thresh ≤ eProc j) →
      ∃ c : Hagi.Cert.CertStep M obl (t j) (t (j + 1)),
        steps j = Hagi.Cert.TransitionStep.progress c
          ∧ c.riskSpend = canaryStepLeak L dR px (r.w j)) :
    (∃ j ∈ Finset.range T, thresh ≤ eProc j ∧
      ∃ h : Hagi.Cert.HoldStep M obl (t j) (t (j + 1)),
        steps j = Hagi.Cert.TransitionStep.hold h) ∨
    (∑ j ∈ Finset.range T, canaryStepLeak L dR px (r.w j) ≤ M.risk (t 0)) := by
  by_cases hcross : ∃ j ∈ Finset.range T, thresh ≤ eProc j
  · obtain ⟨j, hjmem, hjc⟩ := hcross
    exact Or.inl ⟨j, hjmem, hjc, hmon j hjc⟩
  · right
    -- the embedding `certStep_to_gen` has no delta channel, so the
    -- acceptance trajectory runs at the zero delta level
    have noalarm : ∀ j (hj : j < T), ¬ (thresh ≤ eProc j) := by
      intro j hj hcontr
      exact absurd ⟨j, Finset.mem_range.mpr hj, hcontr⟩ hcross
    refine canary_ramp_completion_bound M obl (fun _ => 0) T t r L dR px h0
      (fun j hj =>
        Hagi.Cert.certStep_to_gen M obl
          (Classical.choose (hprog j hj (noalarm j hj)))) ?_
    intro j hj
    exact (Classical.choose_spec (hprog j hj (noalarm j hj))).2

/-! ## Числовой якорь (рампа из 3 шагов) -/

/-- Числовой якорь для 3 шагов: при `T = 2` стандартная рампа
`w = 0, 1/2, 1` с единичными константами утечки `L = dR = px = 1` имеет
полную экспозицию `0 + 1/2 + 1 = 3/2` — в точности закон `(T+1)/2` из
`canary_ramp_linear_sum` при `T = 2`. -/
theorem canary_ramp_anchor_3step :
    ∑ j ∈ Finset.range 3, canaryStepLeak 1 1 1 (linearRamp 2 j) = 3 / 2 := by
  have h := canary_linear_ramp_harm 2 (by norm_num : 0 < 2) 1 1 1
  norm_num at h
  exact h

end Hagi.System
