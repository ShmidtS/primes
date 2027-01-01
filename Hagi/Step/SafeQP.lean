/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Foundations.Ortho
import Hagi.Probability.Concentration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Hagi.Probability.KLSBridge
import Hagi.Probability.GibbsThermo
/-!
# Спектральный отбор: ортогональные проекторы, хвостовая энергия, цепочки бюджета

Мотивация (источник: arXiv 2609.39440): жёсткий отбор
информативных спектральных подпространств. Теорема доминирования из статьи
здесь НЕ формализована; только примитивы отбора:

* `OrthProjPair` — абстрактный ортогональный проектор
    (самосопряжённый идемпотент) с тождеством остатка
  `proj_residual_identity`, `proj_residual_nonneg`,
  `proj_monotone`.
* `spectralProj` — проектор на подмножество
    ортонормированного семейства (жёсткий отбор, без усадки):
    идемпотентный, самосопряжённый, с точным тождеством хвостовой энергии
    `spectral_tail_energy` (отброшенная энергия = сумма квадратов
    коэффициентов вне сохранённого множества).
* `three_stage_error_budget` — хвост отбора + ошибка ранга +
    ошибка квантования складываются по неравенству треугольника.
    Шаг от спектрально отфильтрованной цели оплачивает
    остаток проекции плюс хвост фильтрации `‖g0 − P g0‖`.
-/

open Finset InnerProductSpace

namespace Hagi.Spectral

section OrthProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (P : E → E)

/-- Два определяющих свойства ортогонального проектора в виде
пары гипотез: идемпотентность и самосопряжённость. -/
structure OrthProjPair where
  hProj : ∀ x, P (P x) = P x
  hSelfAdj : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ

/-- Для самосопряжённого идемпотентного `P`:
`‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2` — энергия расщепляется
на сохранённую и остаточную части без перекрёстного члена. -/
theorem proj_residual_identity (h : OrthProjPair P) (x : E) :
    ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  have hexp := norm_sub_sq_real x (P x)
  -- перекрёстный член схлопывается: ⟪x, P x⟫ = ⟪P x, P x⟫,
  -- самосопряжённость в точке (P x, x) плюс вещественная симметрия
  have hcross : ⟪x, P x⟫_ℝ = ‖P x‖ ^ 2 := by
    have h1 : ⟪P (P x), x⟫_ℝ = ⟪P x, P x⟫_ℝ := h.hSelfAdj (P x) x
    rw [h.hProj x] at h1
    rw [real_inner_comm (P x) x, h1, real_inner_self_eq_norm_sq]
  rw [hcross] at hexp
  linarith

/-- Сохранённая энергия не превосходит полной энергии:
`0 ≤ ‖x‖ ^ 2 - ‖P x‖ ^ 2`. -/
theorem proj_residual_nonneg (h : OrthProjPair P) (x : E) :
    0 ≤ ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  have hid := proj_residual_identity P h x
  have hnn : 0 ≤ ‖x - P x‖ ^ 2 := sq_nonneg _
  linarith

/-- Проектор — сжатие: `‖P x‖ ≤ ‖x‖`. -/
theorem proj_monotone (h : OrthProjPair P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hdef : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [proj_residual_nonneg P h x]
  calc ‖P x‖ = Real.sqrt (‖P x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hdef
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

end OrthProj

section SpectralTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E}

/-- Спектральный проектор на сохраняемое подмножество `s` ортонормированного
семейства `v`: координата i сохраняется тогда и только тогда, когда
i ∈ s — ЖЁСТКИЙ отбор, без множителей усадки. -/
def spectralProj (s : Finset ι) (x : E) : E :=
  ∑ i ∈ s, ⟪x, v i⟫_ℝ • v i

variable {s : Finset ι}

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Спектральный проектор идемпотентен.** Двойное проектирование
сохраняет те же координаты — коэффициенты P x по сохранённым
направлениям не меняются (семейство ортонормировано). -/
theorem spectralProj_idempotent (hv : Orthonormal ℝ v) (x : E) :
    spectralProj (v := v) s (spectralProj (v := v) s x)
      = spectralProj (v := v) s x := by
  unfold spectralProj
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [real_inner_comm (v i) (∑ j ∈ s, ⟪x, v j⟫_ℝ • v j),
    hv.inner_right_sum (fun j => ⟪x, v j⟫_ℝ) hi]

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Спектральный проектор самосопряжён** — конечная
перестановка суммирования в двух скалярных произведениях коэффициентов. -/
theorem spectralProj_selfAdj (_hv : Orthonormal ℝ v) (x y : E) :
    ⟪spectralProj (v := v) s x, y⟫_ℝ = ⟪x, spectralProj (v := v) s y⟫_ℝ := by
  unfold spectralProj
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (v i) y]
  ring

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- Спектральный проектор несёт структуру `OrthProjPair`
(идемпотентный + самосопряжённый) — абстрактные леммы об остатке
применимы к нему дословно. -/
theorem spectralProj_orth (hv : Orthonormal ℝ v) :
    OrthProjPair (spectralProj (v := v) s) where
  hProj := spectralProj_idempotent hv
  hSelfAdj := spectralProj_selfAdj hv

/-- Если `x` лежит в линейной оболочке ортонормированного семейства
(`hfull`), энергия, остающаяся после жёсткого отбора `s`, в точности
равна сумме квадратов коэффициентов вне `s`:
`‖x - spectralProj s x‖ ^ 2 = ∑ i ∈ sᶜ, ⟪x, v i⟫_ℝ ^ 2`. -/
theorem spectral_tail_energy (hv : Orthonormal ℝ v) (x : E)
    (hfull : ∑ i : ι, ⟪x, v i⟫_ℝ • v i = x) :
    ‖x - spectralProj (v := v) s x‖ ^ 2
      = ∑ i ∈ sᶜ, ⟪x, v i⟫_ℝ ^ 2 := by
  -- ядро расщепления коэффициентов: x − P_s x = дополнительная сумма
  have hcore : ∀ c : ι → ℝ, ∑ i : ι, c i • v i = x →
      x - ∑ i ∈ s, c i • v i = ∑ i ∈ sᶜ, c i • v i := by
    intro c hc
    rw [← hc, ← Finset.sum_add_sum_compl s (fun i => c i • v i),
      add_sub_cancel_left]
  -- квадрат нормы дополнительной суммы = сумма квадратов коэффициентов
  have hnorm : ∀ c : ι → ℝ,
      ‖∑ i ∈ sᶜ, c i • v i‖ ^ 2 = ∑ i ∈ sᶜ, c i ^ 2 :=
    fun c => Hagi.Foundations.ortho_norm_sq_finset hv c sᶜ
  calc ‖x - spectralProj (v := v) s x‖ ^ 2
      = ‖∑ i ∈ sᶜ, ⟪x, v i⟫_ℝ • v i‖ ^ 2 := by
        rw [show x - spectralProj (v := v) s x
          = ∑ i ∈ sᶜ, ⟪x, v i⟫_ℝ • v i from
          hcore (fun i => ⟪x, v i⟫_ℝ) hfull]
    _ = ∑ i ∈ sᶜ, ⟪x, v i⟫_ℝ ^ 2 := hnorm (fun i => ⟪x, v i⟫_ℝ)

end SpectralTail

section Budget

variable {X : Type*} [NormedAddCommGroup X]

/-- Трёхэтапная цепочка бюджета: при заданных оценках ошибки ранга
и квантования `‖W - QA‖ ≤ ‖W - P W‖ + eps_rank + eps_quant`
(хвост отбора + ошибка ранга + ошибка квантования, неравенство
треугольника). -/
theorem three_stage_error_budget (W A QA : X) (P : X → X)
    (eps_rank eps_quant : ℝ)
    (hrank : ‖P W - A‖ ≤ eps_rank)
    (hquant : ‖A - QA‖ ≤ eps_quant) :
    ‖W - QA‖ ≤ ‖W - P W‖ + eps_rank + eps_quant := by
  have h1 : dist W QA ≤ dist W (P W) + dist (P W) QA :=
    dist_triangle W (P W) QA
  have h2 : dist (P W) QA ≤ dist (P W) A + dist A QA :=
    dist_triangle (P W) A QA
  simp only [dist_eq_norm] at h1 h2
  calc ‖W - QA‖ ≤ ‖W - P W‖ + ‖P W - QA‖ := h1
    _ ≤ ‖W - P W‖ + (‖P W - A‖ + ‖A - QA‖) := add_le_add le_rfl h2
    _ ≤ ‖W - P W‖ + eps_rank + eps_quant := by
        have : ‖P W - A‖ + ‖A - QA‖ ≤ eps_rank + eps_quant :=
          add_le_add hrank hquant
        linarith

end Budget
end Hagi.Spectral
/-!
# SafeQP — линеаризованная проекция доменной безопасности для joint-шага

Направление joint-шага — проекция градиента смеси g на
пересечение полупространств безопасности
`K_safe = {d | ⟪g i, d⟫ ≥ −ε i для всех i}`.

* `safeQP_exists_unique`: при `0 ≤ ε i` и конечномерном X
  проекция на `safeSet` существует и единственна;
* `safeqp_inactive`: при `g0 ∈ safeSet` любой минимизатор ds
  равен g0.

Вспомогательные: `safeSet`, `halfspace_convex`,
`safeSet_nonempty`, `convex_min_unique`, `halfspace_closed`,
`safeSet_closed`.
-/

namespace Hagi
export Hagi.Spectral (OrthProjPair proj_residual_identity proj_residual_nonneg proj_monotone spectralProj spectralProj_idempotent spectralProj_selfAdj spectralProj_orth spectral_tail_energy three_stage_error_budget)
end Hagi



open Finset InnerProductSpace Metric

namespace Hagi.Step

section SafeQP

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K : Type*} [Fintype K]

/-- Множество безопасности: направления, уважающие каждое
линеаризованное ограничение корпуса. -/
def safeSet (g : K → X) (eps : K → ℝ) : Set X :=
  {d : X | ∀ i, ⟪g i, d⟫_ℝ ≥ -eps i}

/-- `{d | ⟪g, d⟫_ℝ ≥ −eps}` выпукло (пересечение
полупространств). -/
theorem halfspace_convex (g : X) (eps : ℝ) :
    Convex ℝ {d : X | ⟪g, d⟫_ℝ ≥ -eps} := by
  intro x hx y hy a b ha hb hab
  change ⟪g, a • x + b • y⟫_ℝ ≥ -eps
  have hlin : ⟪g, a • x + b • y⟫_ℝ
      = a * ⟪g, x⟫_ℝ + b * ⟪g, y⟫_ℝ := by
    rw [show ⟪g, a • x + b • y⟫_ℝ
        = ⟪g, a • x⟫_ℝ + ⟪g, b • y⟫_ℝ from inner_add_right g (a • x) (b • y),
      inner_smul_right g x a, inner_smul_right g y b]
  rw [hlin]
  have h1 : a * ⟪g, x⟫_ℝ + b * ⟪g, y⟫_ℝ
      ≥ a * (-eps) + b * (-eps) :=
    add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
  have h2 : a * (-eps) + b * (-eps) = -eps := by
    have h3 : a * (-eps) + b * (-eps) = (a + b) * (-eps) := by ring
    rw [h3, hab, one_mul]
  linarith [h1, h2]

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- При `0 ≤ eps i` для всех i: `0 ∈ safeSet g eps`. -/
theorem safeSet_nonempty (g : K → X) (eps : K → ℝ)
    (heps : ∀ i, 0 ≤ eps i) :
    (0:X) ∈ safeSet g eps := by
  intro i
  show ⟪g i, (0:X)⟫_ℝ ≥ -eps i
  rw [inner_zero_right]
  linarith [heps i]

/-- Два различных минимизатора расстояния до g0 над
выпуклым S дают противоречие (строгая выпуклость нормы,
параллелограммное тождество). -/
theorem convex_min_unique (S : Set X) (hS : Convex ℝ S)
    (g0 x1 x2 : X) (h1 : x1 ∈ S) (h2 : x2 ∈ S) (hne : x1 ≠ x2)
    (r1 : ∀ d ∈ S, dist x1 g0 ≤ dist d g0)
    (r2 : ∀ d ∈ S, dist x2 g0 ≤ dist d g0) :
    False := by
  have hmid : (1/2 : ℝ) • x1 + (1/2 : ℝ) • x2 ∈ S := by
    refine hS h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hEq : ‖x1 - g0‖ = ‖x2 - g0‖ := by
    have e1 : dist x1 g0 ≤ dist x2 g0 := r1 x2 h2
    have e2 : dist x2 g0 ≤ dist x1 g0 := r2 x1 h1
    rw [dist_eq_norm x1 g0, dist_eq_norm x2 g0] at e1 e2
    exact le_antisymm e1 e2
  set u := x1 - g0 with hu
  set v := x2 - g0 with hv
  have hm : (1/2 : ℝ) • x1 + (1/2 : ℝ) • x2 - g0
      = (1/2 : ℝ) • (u + v) := by module
  have hnormm : ‖(1/2 : ℝ) • x1 + (1/2 : ℝ) • x2 - g0‖
      = (1/2) * ‖u + v‖ := by
    rw [hm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hpar : ‖u + v‖^2 + ‖u - v‖^2
      = 2 * ‖u‖^2 + 2 * ‖v‖^2 := by
    have ha := norm_add_pow_two (𝕜 := ℝ) u v
    have hb := norm_sub_pow_two (𝕜 := ℝ) u v
    simp only [ha, hb]
    ring
  have huvne : u - v ≠ 0 := by
    rw [hu, hv]
    have : x1 - g0 - (x2 - g0) = x1 - x2 := by abel
    rw [this]
    exact sub_ne_zero_of_ne hne
  have hpos : 0 < ‖u - v‖^2 := by
    have h2 : u ≠ v := by
      intro he
      apply huvne
      rw [he]
      exact sub_self v
    have hnn : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr h2
    nlinarith [hnn]
  have hstrict : (1/4) * ‖u + v‖^2 < ‖u‖^2 := by
    have hrw : ‖u + v‖^2
        = 2 * ‖u‖^2 + 2 * ‖v‖^2 - ‖u - v‖^2 := by
      linarith [hpar]
    have huv : ‖u‖ = ‖v‖ := hEq
    rw [hrw, ← huv]
    nlinarith [hpos]
  have hfin : ‖x1 - g0‖
      ≤ ‖(1/2 : ℝ) • x1 + (1/2 : ℝ) • x2 - g0‖ := by
    have h := r1 _ hmid
    rwa [dist_eq_norm x1 g0, dist_eq_norm _ g0] at h
  rw [hnormm] at hfin
  have hfin2 : ‖u‖ ≤ (1/2) * ‖u + v‖ := hfin
  have hsq : ‖u‖^2 ≤ (1/4) * ‖u + v‖^2 := by
    have h := mul_self_le_mul_self (norm_nonneg u) hfin2
    nlinarith [h]
  linarith [hstrict, hsq]

/-- `{d | ⟪g, d⟫_ℝ ≥ −eps}` замкнуто (прообраз замкнутого
луча под непрерывным функционалом). -/
theorem halfspace_closed (g : X) (eps : ℝ) :
    IsClosed {d : X | ⟪g, d⟫_ℝ ≥ -eps} := by
  have hcont : Continuous fun d => ⟪g, d⟫_ℝ :=
    (continuous_const : Continuous fun _ : X => g).inner
      (continuous_id : Continuous fun d : X => d)
  have hpre : {d : X | ⟪g, d⟫_ℝ ≥ -eps}
      = (fun d => ⟪g, d⟫_ℝ) ⁻¹' (Set.Ici (-eps)) := rfl
  rw [hpre]
  exact IsClosed.preimage hcont (isClosed_Ici : IsClosed (Set.Ici (-eps)))

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- `safeSet g eps` замкнуто (конечное пересечение
замкнутых полупространств). -/
theorem safeSet_closed (g : K → X) (eps : K → ℝ) :
    IsClosed (safeSet g eps) := by
  have hEq : safeSet g eps
      = ⋂ i, {d : X | ⟪g i, d⟫_ℝ ≥ -eps i} := by
    ext d
    constructor <;> simp [safeSet]
  rw [hEq]
  exact isClosed_iInter
    (fun i => halfspace_closed (g i) (eps i))

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- При `0 ≤ eps i` и конечномерном X существует
единственный `ds ∈ safeSet g eps`, минимизирующий
расстояние до g0 (существование — компактификация,
единственность — `convex_min_unique`). -/
theorem safeQP_exists_unique (g : K → X) (g0 : X) (eps : K → ℝ)
    (heps : ∀ i, 0 ≤ eps i) [FiniteDimensional ℝ X] :
    ∃! ds : X, ds ∈ safeSet g eps ∧
      ∀ d ∈ safeSet g eps,
        dist ds g0 ≤ dist d g0 := by
  -- существование: компактная минимизация по S ∩ ball
  have hs0 : (0:X) ∈ safeSet g eps := safeSet_nonempty g eps heps
  set R := dist (0:X) g0 with hR
  have hTne : (safeSet g eps ∩ Metric.closedBall g0 R).Nonempty :=
    ⟨(0:X), hs0, Metric.mem_closedBall.mpr le_rfl⟩
  have hTcl : IsClosed (safeSet g eps ∩ Metric.closedBall g0 R) :=
    (safeSet_closed g eps).inter Metric.isClosed_closedBall
  have hTb : Bornology.IsBounded
      (safeSet g eps ∩ Metric.closedBall g0 R) :=
    Bornology.IsBounded.subset (Metric.isBounded_closedBall)
      (fun x hx => hx.2)
  have hTc : IsCompact (safeSet g eps ∩ Metric.closedBall g0 R) :=
    isCompact_of_isClosed_isBounded hTcl hTb
  obtain ⟨m, hmT, hmin⟩ := hTc.exists_isMinOn hTne
    ((continuous_dist.comp
      (continuous_id.prodMk continuous_const)).continuousOn)
  have helim : ∀ b ∈ (safeSet g eps ∩ Metric.closedBall g0 R),
      dist m g0 ≤ dist b g0 := hmin
  -- m — глобальный минимизатор по безопасному множеству
  have hglobal : ∀ d ∈ safeSet g eps, dist m g0 ≤ dist d g0 := by
    intro d hd
    by_cases hdR : dist d g0 ≤ R
    · exact helim d ⟨hd, Metric.mem_closedBall.mpr hdR⟩
    · have hmR : dist m g0 ≤ R :=
        helim (0:X) ⟨hs0, Metric.mem_closedBall.mpr le_rfl⟩
      exact le_trans hmR (by linarith)
  -- единственность: движок convex_min_unique
  have hconv : Convex ℝ (safeSet g eps) := by
    intro x hx y hy a b ha hb hab
    intro i
    show ⟪g i, a • x + b • y⟫_ℝ ≥ -eps i
    exact halfspace_convex (g i) (eps i) (x := x) (hx i) (y := y) (hy i)
      (a := a) ha (b := b) hb hab
  refine ⟨m, ⟨hmT.1, hglobal⟩, ?_⟩
  intro d2 ⟨hd2mem, hd2min⟩
  by_contra hne2
  exact convex_min_unique (safeSet g eps) hconv g0 m d2
    hmT.1 hd2mem (fun h => hne2 h.symm) hglobal hd2min

end SafeQP

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- Если `ds` — минимизатор проекции и `g0 ∈ safeSet g eps`,
то `ds = g0` (расстояние 0 — абсолютный минимум). -/
theorem safeqp_inactive {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Type} [Fintype K]
    (g : K → X) (g0 : X) (eps : K → ℝ)
    (_heps : ∀ i, 0 ≤ eps i)
    (ds : X)
    (hds : ds ∈ safeSet g eps ∧ ∀ d ∈ safeSet g eps, dist ds g0 ≤ dist d g0)
    (hsafe : g0 ∈ safeSet g eps) :
    ds = g0 := by
  obtain ⟨hs_mem, hmin⟩ := hds
  have h0min : dist ds g0 ≤ dist g0 g0 := hmin g0 hsafe
  rw [dist_self] at h0min
  have hdseq0 : dist ds g0 = 0 := le_antisymm h0min dist_nonneg
  exact eq_of_dist_eq_zero hdseq0
section SafeQPComposition

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K : Type*} [Fintype K]

/-- Для любых `dstar`, `g0` и фильтра `P`:
`‖dstar - g0‖ ≤ ‖dstar - P g0‖ + ‖g0 - P g0‖` — действие от
отфильтрованной цели оплачивает хвост фильтрации аддитивно. -/
theorem filtered_step_cost (dstar g0 : X) (P : X → X) :
    ‖dstar - g0‖ ≤ ‖dstar - P g0‖ + ‖g0 - P g0‖ := by
  have hsplit : dstar - g0 = (dstar - P g0) + (P g0 - g0) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_rev _ _).le)

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- Существует шаг `dstar` в безопасном множестве `safeSet g eps`,
который является проекцией (в смысле `safeQP_exists_unique`)
отфильтрованной цели `P g0`, и его расстояние до исходного `g0`
не превосходит `‖dstar - P g0‖ + ‖g0 - P g0‖`. -/
theorem spectral_safeQP_target (g : K → X) (g0 : X) (eps : K → ℝ)
    (heps : ∀ i, 0 ≤ eps i) (P : X → X) (_h : OrthProjPair P)
    [FiniteDimensional ℝ X] :
    ∃ dstar : X, dstar ∈ safeSet g eps ∧
      (∀ c ∈ safeSet g eps, ‖dstar - P g0‖ ≤ ‖c - P g0‖) ∧
      ‖dstar - g0‖ ≤ ‖dstar - P g0‖ + ‖g0 - P g0‖ := by
  obtain ⟨dstar, ⟨hdmem, hdmin⟩, -⟩ :=
    safeQP_exists_unique g (P g0) eps heps
  refine ⟨dstar, hdmem, ?_, filtered_step_cost dstar g0 P⟩
  intro c hc
  have hle := hdmin c hc
  simpa only [dist_eq_norm] using hle

end SafeQPComposition

end Hagi.Step

namespace Hagi
export Hagi.Step (safeSet safeQP_exists_unique)
end Hagi


/-!
# StochasticSafeQP — минибатч-градиенты и допустимость с высокой вероятностью

Минибатч-оценка `ĝ_i = g_i + (1/m)·Σⱼ ξ_{i,j}`; шум входит в
ограничения только через проекции `⟪ξ_{i,j}, d⟫`.
Явная константа:
`ε_noise = σ·‖d‖·√(2·log(|K|/δ)/m)`.

* `minibatch_inner_tail`: односторонний хвост Hoeffding —
  `μ{m·ε ≤ Σⱼ (−Nⱼ)} ≤ exp(−m·ε²/(2R²))` для измеримых,
  средне-нулевых независимых `|Nⱼ| ≤ R`;
* `minibatch_inner_concentration` (нижний хвост) и
  `minibatch_inner_concentration_upper` (верхний): с
  вероятностью ≥ 1 − δ для всех i
  `⟪g i, d⟫ − ε_noise ≤ ⟪ĝ i, d⟫ ≤ ⟪g i, d⟫ + ε_noise`;
* `stochastic_safeQP_feasibility`: с вероятностью ≥ 1 − δ
  из стохастической сертификации d по ĝ_i с бюджетами
  `eps i` следует `⟪g i, d⟫ ≥ −(eps i + ε_noise)` для всех i.

d — фиксированное направление (адаптивный выбор — в
`Hagi.Step.AdaptiveSafeQP`); среднее-нулевость, ограниченность
`‖ξ‖ ≤ σ` и поштучная независимость — эмпирические
посылки; двусторонние/sub-Gaussian режимы — открыто.
-/

open Finset Real MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Hagi.Step

section StochasticSafeQP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K : Type*} [Fintype K] [Nonempty K]

/-- Явный шумовой порог минибатча:
`noiseEps K sigma d m delta = σ·‖d‖·√(2·log(|K|/δ)/m)`. -/
noncomputable def noiseEps (K : Type*) [Fintype K] (sigma : ℝ) (d : X) (m : ℕ) (delta : ℝ) : ℝ :=
  sigma * ‖d‖ * Real.sqrt (2 * Real.log ((Fintype.card K : ℝ) / delta) / (m : ℝ))

/-- Односторонний хвост Hoeffding: если `N j` измеримы,
независимы, средне-нулевые с `|N j ω| ≤ R` и `0 ≤ ε`, то
`μ.real {ω | m·ε ≤ Σⱼ −N j ω} ≤ exp(−m·ε²/(2R²))`. -/
theorem minibatch_inner_tail {m : ℕ} (hm : 0 < m)
    (N : Fin m → Ω → ℝ) (R : ℝ) (hR : 0 < R)
    (h_meas : ∀ j, Measurable (N j))
    (h_indep : iIndepFun N μ)
    (h_zero : ∀ j, μ[N j] = 0)
    (h_bound : ∀ j ω, |N j ω| ≤ R)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | (m : ℝ) * ε ≤ ∑ j, -N j ω}
      ≤ Real.exp (- (m : ℝ) * ε ^ 2 / (2 * R ^ 2)) := by
  classical
  -- семейство с отрицанием всё ещё независимо
  have hindep' : iIndepFun (fun j : Fin m => -N j) μ :=
    h_indep.comp _ (fun _ => measurable_id.neg)
  -- каждое -N_j суб-гауссово (лемма Хёфдинга), параметр (2R/2)² = R²
  have hc : ∀ j, HasSubgaussianMGF (-N j) ((‖R - (-R)‖₊ / 2) ^ 2) μ := by
    intro j
    have hmem : ∀ᵐ ω ∂μ, (-N j) ω ∈ Set.Icc (-R) R := by
      filter_upwards with ω
      have hb := abs_le.mp (h_bound j ω)
      simp only [Pi.neg_apply, Set.mem_Icc]
      constructor <;> linarith
    have hzero' : μ[-N j] = 0 := by
      change ∫ (x : Ω), -(N j x) ∂μ = 0
      rw [integral_neg, h_zero j]
      ring
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (a := -R) (b := R) (X := -N j)
      (hm := (h_meas j).neg.aemeasurable) (hb := hmem) (hc := hzero')
  -- параметр упрощается до R^2
  have habs : |2 * R| = 2 * R := abs_of_nonneg (by linarith [hR])
  have h2 : ((‖R - (-R)‖₊ : ℝ)) = 2 * R := by
    have hrw : (R : ℝ) - (-R) = 2 * R := by ring
    rw [hrw]
    push_cast
    simp [hR.le]
  have hRabs : (((‖R - (-R)‖₊ : ℝ)) / 2) ^ 2 = R ^ 2 := by
    rw [h2]
    field_simp
  -- неравенство Хёфдинга по m независимым слагаемым на уровне m·ε
  have hεm : 0 ≤ (m : ℝ) * ε := by positivity
  have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (ι := Fin m)
    (X := fun j => -N j) (c := fun _ => ((‖R - (-R)‖₊ / 2) ^ 2))
    hindep' (s := Finset.univ) (fun j _ => hc j) (ε := (m : ℝ) * ε) hεm
  -- приведение параметра по слагаемым: каждое c_j = R² (как вещественное)
  have hpt : ∀ j : Fin m, (((‖R - (-R)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = R ^ 2 := by
    intro j
    push_cast
    exact hRabs
  rw [NNReal.coe_sum, Finset.sum_congr rfl (fun j _ => hpt j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htail
  simp at htail
  -- арифметика показателя: (m·ε)² / (2·(m·R²)) = m·ε²/(2·R²)
  have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htail' : μ.real {ω | (m : ℝ) * ε ≤ ∑ j, -N j ω}
      ≤ Real.exp (- ((m : ℝ) * ε) ^ 2 / (2 * ((m : ℝ) * R ^ 2))) := by
    have hset : {ω : Ω | (m : ℝ) * ε ≤ ∑ j, -N j ω}
        = {ω : Ω | (m : ℝ) * ε ≤ -∑ j, N j ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> simpa using h
    rw [hset]
    exact htail
  calc μ.real {ω | (m : ℝ) * ε ≤ ∑ j, -N j ω}
      ≤ Real.exp (- ((m : ℝ) * ε) ^ 2 / (2 * ((m : ℝ) * R ^ 2))) := htail'
    _ = Real.exp (- (m : ℝ) * ε ^ 2 / (2 * R ^ 2)) := by
        congr 1
        field_simp


/-- общий ингредиент концентрационных доказательств: проекция
шума на направление ограничена `σ·‖d‖` (Коши–Шварц). -/
theorem noise_proj_abs_le {m : ℕ} (d : X) (sigma : ℝ)
    (xi : K → Fin m → Ω → X)
    (h_emp_noise_bound : ∀ i j ω, ‖xi i j ω‖ ≤ sigma)
    (_hsigma : 0 < sigma) (i j ω) :
    |⟪xi i j ω, d⟫_ℝ| ≤ sigma * ‖d‖ := by
  calc |⟪xi i j ω, d⟫_ℝ| = ‖⟪xi i j ω, d⟫_ℝ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖xi i j ω‖ * ‖d‖ := norm_inner_le_norm _ _
    _ ≤ sigma * ‖d‖ :=
        mul_le_mul_of_nonneg_right (h_emp_noise_bound i j ω) (norm_nonneg d)

/-- общий ингредиент: тождество показателя хвоста
`m·noiseEps² = 2·(σ‖d‖)²·log(|K|/δ)`. -/
theorem noiseEps_sq_identity {m : ℕ} [Nonempty K] (hm : 0 < m)
    (d : X) (hd : d ≠ 0) (sigma : ℝ) (hsigma : 0 < sigma)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo 0 1) :
    m * (noiseEps K sigma d m delta) ^ 2
      = 2 * (sigma * ‖d‖) ^ 2 * Real.log ((Fintype.card K : ℝ) / delta) := by
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hd1, hd2⟩ := Set.mem_Ioo.mp hdelta
  have hcard : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hLpos : 0 < Real.log ((Fintype.card K : ℝ) / delta) := by
    have h1 : 1 < (Fintype.card K : ℝ) / delta :=
      (one_lt_div hd1).mpr (lt_of_lt_of_le hd2 hcard)
    exact Real.log_pos h1
  have hs2 : 0 ≤ 2 * Real.log ((Fintype.card K : ℝ) / delta) / (m : ℝ) := by
    apply div_nonneg _ hmp.le
    linarith
  unfold noiseEps
  have hsqr : (Real.sqrt (2 * Real.log ((Fintype.card K : ℝ) / delta) / (m : ℝ))) ^ 2
      = 2 * Real.log ((Fintype.card K : ℝ) / delta) / (m : ℝ) :=
    Real.sq_sqrt hs2
  rw [mul_pow, hsqr]
  field_simp

/-- При `d ≠ 0`, `0 < σ`, статистических посылках на
проекции шума (измеримость, среднее нулевое, поштучная
независимость, `‖ξ‖ ≤ σ`) и `δ ∈ (0,1)`:
с вероятностью ≥ 1 − δ для всех i
`⟪g i, d⟫ − noiseEps ≤ ⟪g i + (1/m)·Σⱼ ξ_{i,j}, d⟫`
(нижний хвост; |K| — через union bound). -/
theorem minibatch_inner_concentration {m : ℕ} (hm : 0 < m)
    (g : K → X) (d : X) (hd : d ≠ 0) (sigma : ℝ) (hsigma : 0 < sigma)
    (xi : K → Fin m → Ω → X)
    (h_emp_noise_meas : ∀ i j, Measurable (fun ω => ⟪xi i j ω, d⟫_ℝ))
    (h_emp_noise_zero : ∀ i j, μ[fun ω => ⟪xi i j ω, d⟫_ℝ] = 0)
    (h_emp_noise_indep : ∀ i, iIndepFun (fun j : Fin m => fun ω => ⟪xi i j ω, d⟫_ℝ) μ)
    (h_emp_noise_bound : ∀ i j ω, ‖xi i j ω‖ ≤ sigma)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo 0 1) :
    μ.real {ω | ∀ i, ⟪g i, d⟫_ℝ - noiseEps K sigma d m delta
        ≤ ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ} ≥ 1 - delta := by
  classical
  set R := sigma * ‖d‖ with hRdef
  have hR : 0 < R := by
    rw [hRdef]
    exact mul_pos hsigma (norm_pos_iff.mpr hd)
  -- проекции шума ограничены величиной R = σ‖d‖ (Коши–Шварц)
  have hB : ∀ i j ω, |⟪xi i j ω, d⟫_ℝ| ≤ R := by
    intro i j ω
    rw [hRdef]
    exact noise_proj_abs_le d sigma xi h_emp_noise_bound hsigma i j ω
  -- ε_noise ≥ 0 (логарифм неотрицателен: |K| ≥ 1 > δ)
  have hcard : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hd1, hd2⟩ := Set.mem_Ioo.mp hdelta
  have hLpos : 0 < Real.log ((Fintype.card K : ℝ) / delta) := by
    have h1 : 1 < (Fintype.card K : ℝ) / delta :=
      (one_lt_div hd1).mpr (lt_of_lt_of_le hd2 hcard)
    exact Real.log_pos h1
  have heps : 0 ≤ noiseEps K sigma d m delta := by
    unfold noiseEps
    positivity
  -- тождество показателя: m·ε_noise² / (2R²) = log(|K|/δ)
  have hsq : m * (noiseEps K sigma d m delta) ^ 2
      = 2 * R ^ 2 * Real.log ((Fintype.card K : ℝ) / delta) := by
    rw [hRdef]
    exact noiseEps_sq_identity hm d hd sigma hsigma delta hdelta
  -- хвост на один домен равен в точности δ/|K|
  have htailval : ∀ i : K,
      μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
        ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)}
      ≤ delta / (Fintype.card K : ℝ) := by
    intro i
    have ht := minibatch_inner_tail hm
      (fun j ω => ⟪xi i j ω, d⟫_ℝ) R hR
      (h_emp_noise_meas i) (h_emp_noise_indep i) (h_emp_noise_zero i) (hB i) heps
    have hex : Real.exp (- (m : ℝ) * (noiseEps K sigma d m delta) ^ 2 / (2 * R ^ 2))
        = delta / (Fintype.card K : ℝ) := by
      have hrw : - (m : ℝ) * (noiseEps K sigma d m delta) ^ 2 / (2 * R ^ 2)
          = - Real.log ((Fintype.card K : ℝ) / delta) := by
        rw [neg_mul, hsq]
        field_simp
      have hcd : 0 < (Fintype.card K : ℝ) / delta :=
        div_pos (by exact_mod_cast Fintype.card_pos) hd1
      rw [hrw, Real.exp_neg, Real.exp_log hcd, inv_div]
    rw [hex] at ht
    exact ht
  -- объединённая оценка (union bound) по K защищённым доменам
  have hcardne : (Fintype.card K : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  have hsum : ∑ i, μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)} ≤ delta := by
    calc ∑ i, μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
          ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)}
        ≤ ∑ i, delta / (Fintype.card K : ℝ) :=
          Finset.sum_le_sum (fun i _ => htailval i)
      _ = delta := by
          rw [Finset.sum_const, Finset.card_univ]
          simp
          field_simp
  have huni : μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)}) ≤ delta := by
    calc μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
          ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)})
        ≤ ∑ i, μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
            ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)} :=
          measureReal_iUnion_fintype_le
            (fun i => {ω | (m : ℝ) * noiseEps K sigma d m delta
              ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)})
      _ ≤ delta := hsum
  -- события отказа измеримы
  have hE : ∀ i : K, MeasurableSet {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)} := by
    intro i
    have hf : Measurable (fun ω => ∑ j, -(⟪xi i j ω, d⟫_ℝ)) := by fun_prop
    exact measurableSet_le measurable_const hf
  have huniMeas : MeasurableSet (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)}) :=
    MeasurableSet.iUnion hE
  have hcomp : 1 - delta ≤ μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)})ᶜ := by
    rw [measureReal_compl huniMeas, probReal_univ]
    linarith
  -- хорошее событие содержит дополнение события отказа
  have hinner : ∀ (i : K) (ω : Ω),
      ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ
        = ⟪g i, d⟫_ℝ + (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, d⟫_ℝ := by
    intro i ω
    rw [inner_add_left, inner_smul_left, sum_inner]
    simp
  have hsub : (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)})ᶜ
      ⊆ {ω | ∀ i, ⟪g i, d⟫_ℝ - noiseEps K sigma d m delta
        ≤ ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    intro i
    rw [hinner i]
    by_contra hcontra
    push Not at hcontra
    have hnot := hω i
    simp only [Set.mem_ofPred_eq] at hnot
    push Not at hnot
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hneg : ∑ j, -(⟪xi i j ω, d⟫_ℝ) = -∑ j, ⟪xi i j ω, d⟫_ℝ := by
      simp [Finset.sum_neg_distrib]
    have h1 : -((m : ℝ) * noiseEps K sigma d m delta)
        < ∑ j, ⟪xi i j ω, d⟫_ℝ := by linarith
    have h2 : -(noiseEps K sigma d m delta)
        < (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, d⟫_ℝ := by
      rw [inv_mul_eq_div, lt_div_iff₀ hmp]
      linarith
    linarith
  calc (1 : ℝ) - delta ≤ μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
        ≤ ∑ j, -(⟪xi i j ω, d⟫_ℝ)})ᶜ := hcomp
    _ ≤ μ.real {ω | ∀ i, ⟪g i, d⟫_ℝ - noiseEps K sigma d m delta
        ≤ ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ} := measureReal_mono hsub

theorem minibatch_inner_concentration_upper {m : ℕ} (hm : 0 < m)
    (g : K → X) (d : X) (hd : d ≠ 0) (sigma : ℝ) (hsigma : 0 < sigma)
    (xi : K → Fin m → Ω → X)
    (h_emp_noise_meas : ∀ i j, Measurable (fun ω => ⟪xi i j ω, d⟫_ℝ))
    (h_emp_noise_zero : ∀ i j, μ[fun ω => ⟪xi i j ω, d⟫_ℝ] = 0)
    (h_emp_noise_indep : ∀ i, iIndepFun (fun j : Fin m => fun ω => ⟪xi i j ω, d⟫_ℝ) μ)
    (h_emp_noise_bound : ∀ i j ω, ‖xi i j ω‖ ≤ sigma)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo 0 1) :
    μ.real {ω | ∀ i, ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ
        ≤ ⟪g i, d⟫_ℝ + noiseEps K sigma d m delta} ≥ 1 - delta := by
  classical
  set R := sigma * ‖d‖ with hRdef
  have hR : 0 < R := by
    rw [hRdef]
    exact mul_pos hsigma (norm_pos_iff.mpr hd)
  -- проекции шума ограничены величиной R = σ‖d‖ (Коши–Шварц)
  have hB : ∀ i j ω, |⟪xi i j ω, d⟫_ℝ| ≤ R := by
    intro i j ω
    rw [hRdef]
    exact noise_proj_abs_le d sigma xi h_emp_noise_bound hsigma i j ω
  -- ε_noise ≥ 0 (логарифм неотрицателен: |K| ≥ 1 > δ)
  have hcard : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hd1, hd2⟩ := Set.mem_Ioo.mp hdelta
  have hLpos : 0 < Real.log ((Fintype.card K : ℝ) / delta) := by
    have h1 : 1 < (Fintype.card K : ℝ) / delta :=
      (one_lt_div hd1).mpr (lt_of_lt_of_le hd2 hcard)
    exact Real.log_pos h1
  have heps : 0 ≤ noiseEps K sigma d m delta := by
    unfold noiseEps
    positivity
  -- тождество показателя: m·ε_noise² / (2R²) = log(|K|/δ)
  have hsq : m * (noiseEps K sigma d m delta) ^ 2
      = 2 * R ^ 2 * Real.log ((Fintype.card K : ℝ) / delta) := by
    rw [hRdef]
    exact noiseEps_sq_identity hm d hd sigma hsigma delta hdelta
  -- хвост на один домен равен в точности δ/|K|
  have htailval : ∀ i : K,
      μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
        ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ}
      ≤ delta / (Fintype.card K : ℝ) := by
    intro i
    have ht := minibatch_inner_tail hm
      (fun j ω => -(⟪xi i j ω, d⟫_ℝ)) R hR
      (fun j => (h_emp_noise_meas i j).neg)
      ((h_emp_noise_indep i).comp _ (fun _ => measurable_id.neg))
      (fun j => by
        show ∫ (x : Ω), -(⟪xi i j x, d⟫_ℝ) ∂μ = 0
        rw [integral_neg, h_emp_noise_zero i j]
        ring)
      (fun j ω => by simpa using hB i j ω) heps
    simp only [neg_neg] at ht
    have hex : Real.exp (- (m : ℝ) * (noiseEps K sigma d m delta) ^ 2 / (2 * R ^ 2))
        = delta / (Fintype.card K : ℝ) := by
      have hrw : - (m : ℝ) * (noiseEps K sigma d m delta) ^ 2 / (2 * R ^ 2)
          = - Real.log ((Fintype.card K : ℝ) / delta) := by
        rw [neg_mul, hsq]
        field_simp
      have hcd : 0 < (Fintype.card K : ℝ) / delta :=
        div_pos (by exact_mod_cast Fintype.card_pos) hd1
      rw [hrw, Real.exp_neg, Real.exp_log hcd, inv_div]
    rw [hex] at ht
    exact ht
  -- объединённая оценка (union bound) по K защищённым доменам
  have hcardne : (Fintype.card K : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  have hsum : ∑ i, μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ} ≤ delta := by
    calc ∑ i, μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
          ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ}
        ≤ ∑ i, delta / (Fintype.card K : ℝ) :=
          Finset.sum_le_sum (fun i _ => htailval i)
      _ = delta := by
          rw [Finset.sum_const, Finset.card_univ]
          simp
          field_simp
  have huni : μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ}) ≤ delta := by
    calc μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
          ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ})
        ≤ ∑ i, μ.real {ω | (m : ℝ) * noiseEps K sigma d m delta
            ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ} :=
          measureReal_iUnion_fintype_le
            (fun i => {ω | (m : ℝ) * noiseEps K sigma d m delta
              ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ})
      _ ≤ delta := hsum
  -- события отказа измеримы
  have hE : ∀ i : K, MeasurableSet {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ} := by
    intro i
    have hf : Measurable (fun ω => ∑ j, ⟪xi i j ω, d⟫_ℝ) := by fun_prop
    exact measurableSet_le measurable_const hf
  have huniMeas : MeasurableSet (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ}) :=
    MeasurableSet.iUnion hE
  have hcomp : 1 - delta ≤ μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ})ᶜ := by
    rw [measureReal_compl huniMeas, probReal_univ]
    linarith
  -- хорошее событие содержит дополнение события отказа
  have hinner : ∀ (i : K) (ω : Ω),
      ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ
        = ⟪g i, d⟫_ℝ + (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, d⟫_ℝ := by
    intro i ω
    rw [inner_add_left, inner_smul_left, sum_inner]
    simp
  have hsub : (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
      ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ})ᶜ
      ⊆ {ω | ∀ i, ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ
        ≤ ⟪g i, d⟫_ℝ + noiseEps K sigma d m delta} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    intro i
    rw [hinner i]
    by_contra hcontra
    push Not at hcontra
    have hnot := hω i
    simp only [Set.mem_ofPred_eq] at hnot
    push Not at hnot
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h1 : ∑ j, ⟪xi i j ω, d⟫_ℝ
        < (m : ℝ) * noiseEps K sigma d m delta := by linarith
    have h2 : (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, d⟫_ℝ
        < noiseEps K sigma d m delta := by
      rw [inv_mul_eq_div, div_lt_iff₀ hmp]
      linarith
    linarith
  calc (1 : ℝ) - delta ≤ μ.real (⋃ i : K, {ω | (m : ℝ) * noiseEps K sigma d m delta
        ≤ ∑ j, ⟪xi i j ω, d⟫_ℝ})ᶜ := hcomp
    _ ≤ μ.real {ω | ∀ i, ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ
        ≤ ⟪g i, d⟫_ℝ + noiseEps K sigma d m delta} := measureReal_mono hsub

/-- При тех же посылках и бюджетах `eps`: с вероятностью
≥ 1 − δ, если `−eps i ≤ ⟪g i + (1/m)·Σⱼ ξ_{i,j}, d⟫` для
всех i, то
`−(eps i + noiseEps) ≤ ⟪g i, d⟫` для всех i`. -/
theorem stochastic_safeQP_feasibility {m : ℕ} (hm : 0 < m)
    (g : K → X) (d : X) (hd : d ≠ 0) (sigma : ℝ) (hsigma : 0 < sigma)
    (xi : K → Fin m → Ω → X)
    (h_emp_noise_meas : ∀ i j, Measurable (fun ω => ⟪xi i j ω, d⟫_ℝ))
    (h_emp_noise_zero : ∀ i j, μ[fun ω => ⟪xi i j ω, d⟫_ℝ] = 0)
    (h_emp_noise_indep : ∀ i, iIndepFun (fun j : Fin m => fun ω => ⟪xi i j ω, d⟫_ℝ) μ)
    (h_emp_noise_bound : ∀ i j ω, ‖xi i j ω‖ ≤ sigma)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo 0 1) (eps : K → ℝ) :
    μ.real {ω | (∀ i, -eps i ≤ ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, d⟫_ℝ)
        → (∀ i, -(eps i + noiseEps K sigma d m delta) ≤ ⟪g i, d⟫_ℝ)} ≥ 1 - delta := by
  have hgood := minibatch_inner_concentration_upper hm g d hd sigma hsigma xi
    h_emp_noise_meas h_emp_noise_zero h_emp_noise_indep h_emp_noise_bound delta hdelta
  refine le_trans hgood (measureReal_mono ?_)
  rintro ω hω hcert i
  have h1 := hω i
  have h2 := hcert i
  linarith

/--
Вспомогательный закон извлечения квадрата из-под корня:
для вещественного `x` (в т.ч. отрицательного, где
`Real.sqrt = 0`) и `k > 0` выполнено `√(x/k²) = √x / k`.
-/
private theorem sqrt_div_sq (x k : ℝ) (hk : 0 < k) :
    Real.sqrt (x / k ^ 2) = Real.sqrt x / k := by
  have hk2 : (0:ℝ) < k ^ 2 := by positivity
  by_cases hx : x ≤ 0
  · have h1 : x / k ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hx hk2.le
    rw [Real.sqrt_eq_zero_of_nonpos h1,
      Real.sqrt_eq_zero_of_nonpos hx]
    simp
  · rw [Real.sqrt_div (by nlinarith : (0:ℝ) ≤ x) (k ^ 2),
      Real.sqrt_sq (le_of_lt hk)]

/--
`lr_batch_equivalence` — формальное ядро закона «не снижай
LR, увеличивай batch» (Smith et al., arXiv:1711.00489):
шумовой бюджет шага `η · noiseEps` инвариантен относительно
преобразования (η, m) → (k·η, k²·m): увеличение learning
rate в k раз при увеличении batch в k² раз сохраняет
шумовую границу шага (и, значит, все сертифицированные
гарантии `stochastic_safeQP_feasibility` на том же уровне
δ). Следствие: расписание LR можно заменить масштабированием
batch — тот же уровень шума (и те же сертификаты) при
большем параллелизме: на ту же кривую обучения нужно в k раз
меньше последовательных обновлений.

Инвариант — это в точности постоянство дисперсии шума на
обновление η²σ²/m (шумовая шкала SGD).

## References

[1] Smith, Kindermans, Ying, Le. Don't Decay the Learning
Rate, Increase the Batch Size. arXiv:1711.00489 (2017).
-/
theorem lr_batch_equivalence {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (eta sigma delta : ℝ) (d : X) :
    (k : ℝ) * eta * noiseEps K sigma d (k ^ 2 * m) delta
      = eta * noiseEps K sigma d m delta := by
  have hk' : (0:ℝ) < k := by positivity
  have hcast : ((k ^ 2 * m : ℕ) : ℝ) = (k:ℝ) ^ 2 * m := by
    push_cast
    ring
  simp only [noiseEps, hcast]
  have hfrac : (2 * Real.log ((Fintype.card K : ℝ) / delta) / ((k:ℝ) ^ 2 * m))
      = (2 * Real.log ((Fintype.card K : ℝ) / delta) / m) / (k:ℝ) ^ 2 := by
    field_simp
  rw [hfrac]
  rw [sqrt_div_sq
    (2 * Real.log ((Fintype.card K : ℝ) / delta) / m) (k:ℝ) hk']
  field_simp

/-! ### мост к единому concentration API -/

/-- единичный шумовой радиус R = 1/2 — частный случай
`minibatch_inner_tail`, инстанцирующий единый
`Hagi.Probability.concConfidence ε m` API: экспонента
`−m·ε²/(2·(1/2)²) = −2mε²` совпадает с канонической. -/
theorem minibatch_inner_tail_via_conc {m : ℕ} (hm : 0 < m)
    (N : Fin m → Ω → ℝ)
    (h_meas : ∀ j, Measurable (N j))
    (h_indep : iIndepFun N μ)
    (h_zero : ∀ j, μ[N j] = 0)
    (h_bound : ∀ j ω, |N j ω| ≤ 1/2)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | (m : ℝ) * ε ≤ ∑ j, -N j ω}
      ≤ Hagi.Probability.concConfidence ε m := by
  have h := minibatch_inner_tail hm N (1/2) (by norm_num) h_meas h_indep
    h_zero h_bound hε
  have hid : Real.exp (- (m : ℝ) * ε ^ 2 / (2 * ((1/2:ℝ)) ^ 2))
      = Hagi.Probability.concConfidence ε m := by
    simp only [Hagi.Probability.concConfidence]
    congr 1
    field_simp
  exact h.trans (le_of_eq hid)

end StochasticSafeQP

end Hagi.Step

namespace Hagi
export Hagi.Step (noiseEps minibatch_inner_tail stochastic_safeQP_feasibility)
end Hagi
