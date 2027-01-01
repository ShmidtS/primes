/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Research.Legacy.MasterHAGITrunc
import Hagi.Research.LinearCone
import Hagi.Probability.GibbsThermo


/-!
Карантин (происхождение): архивный исследовательский код, вне сборки по
умолчанию; не живой код.

# R263 (аудит §7.2): сводная запись предпосылок

Претензия аудита: капстоуны принимают свои измеренные посылки как РАЗБРОС
позиционных гипотез (`h_emp_grow`, `h_emp_merge`, ..., 24 биндера-гипотезы на
`MasterHAGI_trunc`) без единого именованного дома.

Этот модуль собирает посылки горизонта `MasterHAGI_trunc` в ОДНУ структуру
с именованными полями:

* `Assumptions.Trunc` — набор посылок усечённого горизонта
  (ядра стадий, сетевая оболочка, бюджет, неотрицательность риска, нижняя
  граница энергии), параметризованный последовательностью состояний;
* `masterhagi_trunc_of_assumptions` — инвариант капстоуна из записи:
  `MasterHAGI_trunc` со ВСЕМИ позиционными биндерами, подставленными из
  именованных полей.

Здесь нет новой математики — это связка «Assumptions.lean» из аудита:
те же посылки, один именованный дом, одна теорема-мост.
-/

open Real Finset InnerProductSpace Hagi Hagi.Foundations

namespace Hagi.Unified

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Запись посылок усечённого горизонта (аудит, этап 7.2):
каждый биндер `h_emp_*` из `MasterHAGI_trunc` как именованное поле. -/
structure Trunc (S : ℕ → Hagi.GenState X) (lam nu Qtarget Emin : ℝ)
    (T : ℕ) where
  /-- Веса скаляризации Qgen (фиксированы на протяжении прогона). -/
  w : Fin 5 → ℝ
  hlam : 0 ≤ lam
  hnu : 0 < nu
  epsQ : ℕ → ℝ
  h_epsQ : ∀ t, 0 ≤ epsQ t
  h_core : ∀ t < T, CorePremises (S t) (S (t + 1)) (epsQ t) w
  h_net : ∀ t < T, lam * (verify (S t).toGrowthState).riskSpend
    + nu * epsQ t ≤ (verify (S t).toGrowthState).decrease
  h_budget0 : ∑ t ∈ Finset.range T,
      (verify (S t).toGrowthState).budgetSpend
    ≤ (S 0).toGrowthState.budget
  h_risk_nn : ∀ t, 0 ≤ (S t).toGrowthState.protectedRisk
  h_Emin : Emin ≤ (S T).toGrowthState.energy

/-- Инвариант капстоуна из сводной записи:
`MasterHAGI_trunc`, где каждый позиционный биндер подставлен из
именованных полей `Assumptions.Trunc` плюс телеметрия блока роста. -/
theorem masterhagi_trunc_of_assumptions
    {K : Type*} [Fintype K] [Nonempty K]
    (S : ℕ → Hagi.GenState X) (lam nu Qtarget Emin : ℝ) (T : ℕ)
    (gd : Trunc S lam nu Qtarget Emin T)
    (g : ℕ → K → X)
    (dL eps L : ℕ → K → ℝ) (etaq : ℕ → ℝ)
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
    (C G D xi : ℕ → ℝ) (alpha gamma rho beta : ℝ)
    (hα : 0 < alpha) (hγ : 0 < gamma) (hρ : 0 ≤ rho)
    (hC0 : 0 < C 0)
    (h_emp_cone0 : alpha / gamma * C 0 ≤ D 0)
    (h_emp_step : ∀ t < T, C (t + 1) = C t + G t)
    (h_emp_gain_prod : ∀ t < T, gamma * D t ≤ G t)
    (h_emp_dyn : ∀ t < T, rho * D t + beta * C t - xi t ≤ D (t + 1))
    (h_emp_C_cap : ∀ t < T, C (t + 1) ≤ (1 + alpha) * C t)
    (h_emp_beta : ∀ t < T,
      alpha / gamma * ((1 + alpha) - rho) + xi t / C t ≤ beta) :
    CertifiedHAGIInvariant T
      (fun t => (S t).toGrowthState.protectedRisk)
      (fun t => hagiPotential (S t) lam nu Qtarget gd.w)
      C
      (fun t => (S t).toGrowthState.budget)
      (fun t => (verify (S t).toGrowthState).budgetSpend)
      (fun t => Qgen (S t).gen gd.w)
      (fun t => ∑ i, eps t i)
      alpha
      (Qtarget - (hagiPotential (S 0) lam nu Qtarget gd.w - Emin) / nu) :=
  MasterHAGI_trunc S lam nu Qtarget Emin gd.w gd.hlam gd.hnu gd.epsQ
    gd.h_epsQ T g dL eps L etaq hLq hepsq hetaq hd h_lipline h_eta h_sumdL
    gd.h_core gd.h_net gd.h_budget0 gd.h_risk_nn gd.h_Emin
    C G D xi alpha gamma rho beta hα hγ hρ hC0 h_emp_cone0
    h_emp_step h_emp_gain_prod h_emp_dyn h_emp_C_cap h_emp_beta

/-! ## Нетривиальность: конкретный свидетель простаивающей траектории (R336, аудит v3,
фаза 6)

`trunc_nonvacuous`: структура посылок `Trunc` населена постоянной
простаивающей траекторией — каждая стадия на равенстве
(нулевые усиление/зазор/риск/стоимость, `stepDir = 0`, `quantErr = 0`,
`sp = {eta := 0, L := 1, kappa := 0, s := 0}`), все энергии стадий
равны `E0`, бюджет 1. На этой траектории составной цикл оставляет
неизменными energy/protectedRisk/budget, поэтому каждая конъюнкция
`CorePremises` выполняется с `epsQ = 0`, `h_net` на равенстве, а сумма по
бюджету равна 0. Это структурный спутник арифметических свидетелей
(`masterhagi_growth_witness`, `cert_horizon_witness`): невырожденная
(T произвольно, E0 произвольно) допустимая траектория формализованной
системы. -/

/-- Константы простаивающей стадии: `eta = 0`, `L = 1`, `kappa = 0`, `s = 0`. -/
def idleSp : Hagi.StageParams where
  eta := 0
  L := 1
  kappa := 0
  s := 0

/-- Простаивающее состояние роста: все энергии стадий `E0`, все
усиления/зазоры/риски/стоимости нулевые, `stepDir = 0`, бюджет 1. -/
def idleGrowth {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x0 : X) (E0 : ℝ) : Hagi.GrowthState X where
  weightDim := 0
  weights := Fin.elim0
  params := x0
  experts := 0
  energy := E0
  protectedRisk := 0
  budget := 1
  gap := 0
  dataField := 0
  capability := 0
  verifier := 0
  runtimeError := 0
  stepDir := 0
  grad := 0
  sp := idleSp
  effects := {
    growGain := 0
    growCost := 0
    growRisk := 0
    growEnergy := E0
    mergeEnergy := E0
    mergeRisk := 0
    mergeCost := 0
    jointEnergy := E0
    jointRisk := 0
    jointCost := 0
    quantErr := 0
    compressEnergy := E0
    compressRisk := 0
    compressCost := 0
  }

/-- Простаивающий GenState: простаивающее состояние роста с нулевым
вектором проб (все компоненты `Qvec` равны 0, значит `Qgen · w = 0` для
любого `w`). -/
def idleGen {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x0 : X) (E0 : ℝ) : Hagi.GenState X where
  toGrowthState := idleGrowth x0 E0
  gen := ⟨0, 0, 0, 0, 0⟩

/-- На простаивающем состоянии составной цикл оставляет неизменными три
носителя учёта. -/
theorem idle_cycle_fixed {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x0 : X) (E0 : ℝ) :
    (Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (idleGrowth x0 E0))))).energy
      = (idleGrowth x0 E0).energy
    ∧ (Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (idleGrowth x0 E0))))).protectedRisk
      = (idleGrowth x0 E0).protectedRisk
    ∧ (Hagi.compress (Hagi.joint (Hagi.merge (Hagi.grow (idleGrowth x0 E0))))).budget
      = (idleGrowth x0 E0).budget := by
  simp [Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress, idleGrowth, idleSp]

/-- Нулевой вектор проб скаляризуется в 0 при любых весах. -/
theorem idle_Qgen_zero (w : Fin 5 → ℝ) :
    Hagi.Qgen (⟨0, 0, 0, 0, 0⟩ : Hagi.GenMetrics) w = 0 := by
  unfold Hagi.Qgen Hagi.Qvec
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i <;> simp

/-- Траектория ПРОСТАИВАЮЩЕЙ ОРБИТЫ (аудит v8 §2.3): полный контракт
перехода привязывает `S'` к составному циклу как к целой записи, и цикл
увеличивает `experts` — поэтому честная простаивающая траектория — это
орбита `experts := t`, где каждый измеренный носитель закреплён на своём
простаивающем значении. -/
noncomputable def idleTraj {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x0 : X) (E0 : ℝ) (t : ℕ) : Hagi.GenState X :=
  { idleGen x0 E0 with
    toGrowthState := { (idleGen x0 E0).toGrowthState with experts := t } }

noncomputable def trunc_idle_witness {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x0 : X) (E0 : ℝ) (T : ℕ) :
    Trunc (fun t => idleTraj x0 E0 t) 1 1 0 E0 T where
  w := 0
  hlam := by norm_num
  hnu := one_pos
  epsQ := 0
  h_epsQ := fun _ => le_refl 0
  h_core := by
    intro t _
    unfold Hagi.CorePremises idleTraj
    simp only [idleGen, Hagi.grow, Hagi.merge, Hagi.joint, Hagi.compress,
      idleGrowth, idleSp, Hagi.gainJoint, Hagi.Qgen, Hagi.Qvec,
      zero_smul, sub_zero, smul_zero]
    norm_num
  h_net := by
    intro t _
    have hv : ∀ s : ℕ,
        (Hagi.verify (idleTraj x0 E0 s).toGrowthState).riskSpend = 0
        ∧ (Hagi.verify (idleTraj x0 E0 s).toGrowthState).decrease = 0 := by
      intro s
      constructor <;>
        simp [Hagi.verify, idleTraj, idleGen, idleGrowth, idleSp, Hagi.gainJoint]
    obtain ⟨hvr, hvd⟩ := hv t
    rw [hvr, hvd]
    norm_num
  h_budget0 := by
    have hv : ∀ s : ℕ,
        (Hagi.verify (idleTraj x0 E0 s).toGrowthState).budgetSpend = 0 := by
      intro s
      simp [Hagi.verify, idleTraj, idleGen, idleGrowth]
    rw [Finset.sum_congr rfl (fun t (_ : t ∈ Finset.range T) => hv t)]
    simp [idleTraj, idleGen, idleGrowth]
  h_risk_nn := fun _ => by simp [idleTraj, idleGen, idleGrowth]
  h_Emin := le_refl E0

/-- **`Trunc` населена** (R336, аудит v3, фаза 6): траектория простаивающей
орбиты — допустимый набор посылок для любого горизонта `T` и любой
простаивающей энергии `E0` — структурный спутник арифметических
свидетелей. -/
theorem trunc_nonvacuous {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x0 : X) (E0 : ℝ) (T : ℕ) :
    Nonempty (Trunc (fun t => idleTraj x0 E0 t) 1 1 0 E0 T) :=
  ⟨trunc_idle_witness x0 E0 T⟩

/-- ЗАМЫКАНИЕ МАСТЕР-ЦЕПОЧКИ: конусный блок эмпирических
посылок trunc + шаги C/G дают экспоненциальный takeoff
(trunc_premises_geometric_growth), закрывающий capability_growth-поле
CertifiedHAGIInvariant; остальные поля (risk/phi/budget/gen) —
операционные посылки. Инвариант следует без старой
статичной effects-семантики. -/
theorem premises_to_certified (T : ℕ)
    (risk phi C budget spend genq epsReg : ℕ → ℝ)
    (G D ξ : ℕ → ℝ) (α γ ρ β Qfloor : ℝ)
    (hα : 0 ≤ α) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 < C t)
    (hcone0 : α / γ * C 0 ≤ D 0)
    (hcap : ∀ t, C (t + 1) ≤ (1 + α) * C t)
    (hdyn : ∀ t, ρ * D t + β * C t - ξ t ≤ D (t + 1))
    (hbeta : ∀ t, α / γ * ((1 + α) - ρ) + ξ t / C t ≤ β)
    (hstepC : ∀ t, C (t + 1) = C t + G t)
    (hgain : ∀ t, γ * D t ≤ G t)
    (hrisk : risk T - risk 0
      ≤ ∑ t ∈ Finset.range T, epsReg t)
    (hphi : phi T ≤ phi 0)
    (hbudget : budget T
      = budget 0 - ∑ t ∈ Finset.range T, spend t ∧ 0 ≤ budget T)
    (hgen : Qfloor ≤ genq T) :
    CertifiedHAGIInvariant T risk phi C budget spend genq
      epsReg α Qfloor := by
  refine ⟨hrisk, hphi, ?_, hbudget, hgen⟩
  have h := Hagi.Foundations.trunc_premises_geometric_growth C D G ξ α γ ρ β
    hα hγ hρ hC hcone0 hcap hdyn hbeta hstepC hgain T
  rwa [mul_comm] at h

end Hagi.Unified