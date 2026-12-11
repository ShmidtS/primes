/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Contracts.GradientBottleneckIdentification
import Hagi.Cert.StepGen
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Инференс, сертифицированный по
разреженности: спектральная маска и отношение
вычислений

Аудит §8 («Ранг и биты — по water-filling») — сторона ИНФЕРЕНСА разреженности:
формальные гарантии того, что ограничение веса его сингулярным
подпространством ранга k (спектральная маска в форме посылки) сохраняет
функцию в рамках бюджета спектрального хвоста, а стоимость matvec падает до
ранговой доли плотного. Каждый ингредиент цитируется из своего носителя; новой
является только УПАКОВКА:

* закон ошибки маски — Эккарт–Янг, процитирован ТОЧНО как
  `Hagi.Contracts.GradientBottleneckIdentification.
  eckart_young_lower_bound_rect_true_tail` истинно прямоугольный хвост, и
  `k`-приближение не превосходит хвост, цитируется прямо в местах посылки
  `hE`; здесь не доказывается заново;
* перенос на уровень функции — маршрут липшицева считывания (паттерн
  `Hagi.Budget.rd_step_error_bound`): ошибка в пространстве весов становится
  ошибкой функции через посылку о чувствительности `sens`
  (`sparse_inference_error`);
* семейство подсчёта операций — дисциплина модели работы
  (`Hagi.Model.EnergyReasoning.localField_dense_work` и др.): определения как
  произведения по ℕ, теоремы только ОБ этих произведениях (`denseMatVecWork`,
  `lowRankMatVecWork`, `lowrank_op_count_le/lt`, `lowrank_op_ratio`);
* сертифицированный переход — упаковка (паттерн
  `Hagi.Budget.rd_step_certified`) над ядром (`Hagi.Cert.CertStepGen`):
  `sparse_step_certified` тратит работу низкорангового matvec в канале бюджета
  (учёт вычислений), а сертифицированную ошибку функции в канале риска, с
  явными неотрицательными остатками.

Честный охват:

* только СПЕКТРАЛЬНАЯ (низкоранговая) разреженность. Маска — это «B живёт в
  верхнем k-мерном сингулярном подпространстве» — посылка `hE` в
  `sparse_inference_error` (маска ДОСТИГАЕТ оценки хвоста; точное равенство
  верно для усечённой спектральной маски в квадратном случае,
  `frobenius_error_truncatedSVD` в Flywheel; прямоугольный случай:
  `Hagi.Contracts.TruncatedSVDTail.truncated_svd_error_eq_tail`, форма
  Фробениуса при посылке SVD).
* НЕСТРУКТУРИРОВАННАЯ (поэлементная) разреженность НЕ утверждается:
  оптимальная поэлементная маска при бюджете ошибки NP-трудна (Natarajan 1995,
  линия трудности разреженной аппроксимации) — признано здесь, не
  формализовано.
* Модель работы: чтения элементов; честный двухпроходный факторизованный
  matvec стоит `2·k·n` чтений против `n²` у плотного; отношение за проход
  `k/n` появляется в docstring, точное тождество — в `lowrank_op_ratio`.
* Никакой вероятности; никаких эмпирических констант в формулировках теорем.
-/

open Matrix Finset
open Hagi.External.Flywheel
open Hagi.Contracts.GradientBottleneckIdentification (rectangularTail
  eckart_young_lower_bound_rect_true_tail)
open scoped BigOperators

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

namespace Hagi.Contracts.SparseInferenceCert

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ## Оценка ошибки сертифицированной разреженности -/

set_option linter.unusedSectionVars false in
/-- **ГЛАВНАЯ — инференс, сертифицированный по разреженности, уровень функции**:
если спектральная маска `B` ранга `k`
достигает оценки ошибки спектрального хвоста
(посылка `hE : ‖A − B‖ ≤ (∑ i, (rectangularTail A k i)²)^{1/2}`; истинно с
равенством для усечённой спектральной маски — квадратный случай
`frobenius_error_truncatedSVD`, и неулучшаемо по
`eckart_young_lower_bound_rect_true_tail`), то всякое `sens`-липшицево считывание
`phi` (паттерн: возмущение входа головы через чувствительность остова) меняется не
более чем в `sens` раз корня хвоста: `|phi B − phi A| ≤ sens · (∑ tail²)^{1/2}`.
Структура маски — посылка; теорема о хвосте цитируется — единственное новое
содержание есть композиция. -/
theorem sparse_inference_error
    (A B : Matrix m n ℂ) (k : ℕ)
    (hE : ‖A - B‖ ≤ (∑ i, (rectangularTail A k i)^2).sqrt)
    (phi : Matrix m n ℂ → ℝ) (sens : ℝ) (hsens : 0 ≤ sens)
    (hlip : ∀ X Y : Matrix m n ℂ,
      |phi X - phi Y| ≤ sens * ‖X - Y‖) :
    |phi B - phi A| ≤ sens * (∑ i, (rectangularTail A k i)^2).sqrt := by
  calc |phi B - phi A| ≤ sens * ‖B - A‖ := hlip B A
    _ = sens * ‖A - B‖ := by rw [norm_sub_rev]
    _ ≤ sens * (∑ i, (rectangularTail A k i)^2).sqrt :=
      mul_le_mul_of_nonneg_left hE hsens

/-! ## Семейство подсчёта операций (дисциплина модели работы) -/

/-- Работа плотного matvec (определение модели работы в стиле
`localField_dense_work`): применение
веса `n×n` читает все `n²` элементов. -/
def denseMatVecWork (n : ℕ) : ℕ := n * n

/-- Работа низкорангового matvec (определение модели работы): применение явной
факторизации ранга `k` `A_k = ∑_{i<k} σᵢ uᵢ vᵢ*` стоит на каждое сохранённое
направление ОДНО скалярное произведение длины `n` (`vᵢᵀ x`) и ОДНО масштабируемое
накопление длины `n` — честный итог ДВУХ
проходов `2·k·n` чтений элементов. Каждый
отдельный проход стоит `k·n = (k/n)·n²` — доля `k/n` от плотного за проход. -/
def lowRankMatVecWork (k n : ℕ) : ℕ := 2 * k * n

/-- Оценка числа операций: `2k ≤ n` делает
двухпроходный низкоранговый matvec дешевле
плотного (простая арифметика ℕ на произведениях модели работы). -/
theorem lowrank_op_count_le (k n : ℕ) (h : 2 * k ≤ n) :
    lowRankMatVecWork k n ≤ denseMatVecWork n := by
  unfold lowRankMatVecWork denseMatVecWork
  nlinarith

/-- СТРОГОЕ преимущество по числу операций: `2k < n` строго дешевле (посылка
необходима: `2k = n` уравнивает произведения). -/
theorem lowrank_op_count_lt (k n : ℕ) (h : 2 * k < n) :
    lowRankMatVecWork k n < denseMatVecWork n := by
  unfold lowRankMatVecWork denseMatVecWork
  nlinarith

/-- Точное отношение вычислений: работа низкорангового matvec ЕСТЬ `(2k/n)` работы
плотного (`0 < n`); за проход множитель
равен `k/n` — учёт минимизации вычислений (то
же `k`, которое water-filling выбрал для битов, покупает долю FLOPs). -/
theorem lowrank_op_ratio (k n : ℕ) (hn : 0 < n) :
    (lowRankMatVecWork k n : ℝ) = (2 * (k : ℝ) / n) * (denseMatVecWork n : ℝ) := by
  unfold lowRankMatVecWork denseMatVecWork
  push_cast
  field_simp

/-! ## Сертифицированный переход (упаковка над ядром) -/

/-- **Шаг разреживания ЕСТЬ сертифицированный переход**: шаг со спектральной
маской, упакованный как `Hagi.Cert.CertStepGen`
(паттерн `rd_step_certified`):
канал бюджета тратит `workSpend` (подставить `lowRankMatVecWork k n` — учёт
вычислений), канал риска тратит `errSpend` (подставить
`sens * (∑ tail²)^{1/2}` — сертифицированная оценка из
`sparse_inference_error`) с ЯВНЫМ неотрицательным остатком, канал дельты
ложной фиксации в форме посылки, спуск в форме drop `obj s' ≤ obj s − drop`
(полярность LossCeiling). -/
noncomputable def sparse_step_certified {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (workSpend errSpend : ℝ) (s s' : S)
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - workSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = errSpend + riskRem)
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
  budgetSpend := workSpend
  budget_next := hbud
  budget_nonneg := hbudnn
  riskSpend := errSpend
  riskRem := riskRem
  risk_next := hrisk'
  risk_split := hrisk
  risk_nonneg := hrem
  delta := delta
  delta_next := hdelta
  delta_nonneg := hdeltaNN
  floorsKept := hfloors

/-- Трата вычислений упакованного шага равна аргументу работы. -/
theorem sparse_step_certified_budgetSpend {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (workSpend errSpend : ℝ) {s s' : S}
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - workSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = errSpend + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    (sparse_step_certified M obl deltaLevel workSpend errSpend s s' drop hdrop
      hdesc hbud hbudnn riskRem hrisk hrisk' hrem delta hdelta hdeltaNN
      hfloors).budgetSpend = workSpend := rfl

/-- Трата риска упакованного шага равна
аргументу сертифицированной ошибки. -/
theorem sparse_step_certified_errorSpend {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (workSpend errSpend : ℝ) {s s' : S}
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - workSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = errSpend + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    (sparse_step_certified M obl deltaLevel workSpend errSpend s s' drop hdrop
      hdesc hbud hbudnn riskRem hrisk hrisk' hrem delta hdelta hdeltaNN
      hfloors).riskSpend = errSpend := rfl

/-! ## Числовые якоря: экземпляр 2×3 ранга 1 -/

namespace Anchor

/-- Множитель `U` ранга один у якорной матрицы (2×1). -/
private def Uex : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ => if i = 0 then (1 : ℂ) else 0

/-- Множитель `V` ранга один у якорной матрицы (1×3). -/
private def Vex : Matrix (Fin 1) (Fin 3) ℂ :=
  Matrix.of fun _ j => if j = 0 then (1 : ℂ) else 0

/-- Якорная матрица: 2×3, `Aex = Uex * Vex` — одно сохранённое направление
(масштабированное `e₀ ⊗ e₀`). -/
private def Aex : Matrix (Fin 2) (Fin 3) ℂ := Uex * Vex

/-- Ранг якорной матрицы не больше единицы: оценка ранга произведения множителей
(`rank_mul_le_left` + `rank_le_card_width`
— `factor_update_rank_le`, форма над ℂ). -/
private theorem Aex_rank_le : Aex.rank ≤ 1 := by
  have h1 : (Uex * Vex).rank ≤ Uex.rank := rank_mul_le_left Uex Vex
  have h2 : Uex.rank ≤ 1 := by simpa using rank_le_card_width Uex
  unfold Aex
  exact le_trans h1 h2

private theorem hmin_eq :
    min (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) = 2 := by simp

private def idx0 : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 3))) :=
  ⟨0, by simp [hmin_eq]⟩

private def idx1 : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 3))) :=
  ⟨1, by simp [hmin_eq]⟩

private theorem idx0_le_idx1 : idx0 ≤ idx1 := by
  simp [idx1, idx0, Fin.mk_le_mk]

/-- **Хвост численно при k = 1**: у якоря 2×3 ранга 1 спектральный хвост
`∑ i ≥ 1 σᵢ² = 0` — маска ранга 1 ТОЧНА.
(Голова спектра за пределами ранга исчезает:
антитонность + `rank_eq_card_nonzero_singularValues_rect`; два ненулевых сингулярных
числа вынудили бы ранг ≥ 2 > 1. НЕНУЛЕВОЙ числовой хвост пока не механизируем —
сортировка корней charpoly, отложено.) -/
private theorem tail_zero :
    ∑ i, (rectangularTail Aex 1 i)^2 = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold rectangularTail
  split
  · rename_i h
    have hσ1 : Matrix.SVD.Rectangular.singularValues Aex idx1 = 0 := by
      by_contra hne
      have hanti := Matrix.SVD.Rectangular.singularValues_antitone Aex
      have hle : Matrix.SVD.Rectangular.singularValues Aex idx1 ≤
          Matrix.SVD.Rectangular.singularValues Aex idx0 := hanti idx0_le_idx1
      have hnn0 : Matrix.SVD.Rectangular.singularValues Aex idx0 ≠ 0 := by
        intro h0
        rw [h0] at hle
        have hp := Matrix.SVD.Rectangular.singularValues_nonneg Aex idx1
        exact hne (le_antisymm hle hp)
      have hcard := Matrix.SVD.Rectangular.rank_eq_card_nonzero_singularValues_rect Aex
      have hge : (2 : ℕ) ≤ Fintype.card
          {i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 3))) //
            Matrix.SVD.Rectangular.singularValues Aex i ≠ 0} := by
        have h2min : (2 : ℕ) ≤ min
            (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) := by simp
        have hinj : Function.Injective
            (fun (b : Fin 2) => (⟨Fin.castLE h2min b, by
              fin_cases b <;> first | exact hnn0 | exact hne⟩ :
              {i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 3))) //
                Matrix.SVD.Rectangular.singularValues Aex i ≠ 0})) := by
          intro a b hab
          have h1 : (Fin.castLE h2min a : Fin (min
              (Fintype.card (Fin 2)) (Fintype.card (Fin 3)))) =
              (Fin.castLE h2min b) := congrArg Subtype.val hab
          have h2 : (a : ℕ) = (b : ℕ) := by
            simpa [Fin.val_castLE] using congrArg Fin.val h1
          exact Fin.ext h2
        simpa using Fintype.card_le_of_injective _ hinj
      rw [← hcard] at hge
      have := Aex_rank_le
      omega
    have hanti := Matrix.SVD.Rectangular.singularValues_antitone Aex
    have hpos := Matrix.SVD.Rectangular.singularValues_nonneg Aex i
    have h1i : idx1 ≤ i := by
      have hv : idx1.val = 1 := by simp [idx1]
      exact Fin.le_def.mpr (by rw [hv]; exact h)
    have hle := hanti h1i
    rw [hσ1] at hle
    rw [le_antisymm hle hpos]
    simp
  · simp

/-- **Якорь ошибки инференса**: при `k = 1` точная (ранга 1) маска даёт
сертифицированную оценку функции `sens · 0` — главная теорема в экземпляре, а не голое
вычисление. -/
theorem anchor_error (phi : Matrix (Fin 2) (Fin 3) ℂ → ℝ) (sens : ℝ)
    (hsens : 0 ≤ sens)
    (hlip : ∀ X Y : Matrix (Fin 2) (Fin 3) ℂ,
      |phi X - phi Y| ≤ sens * ‖X - Y‖) :
    |phi Aex - phi Aex| ≤ sens * 0 := by
  have h := sparse_inference_error Aex Aex 1 (by
    rw [tail_zero, Real.sqrt_zero]; simp) phi sens hsens hlip
  simpa using h

/-- **Якорь вычислений**: matvec ранга 1 на стороне ширины 3 стоит `2·1·3 = 6` чтений
против плотных `3² = 9` (`decide`). -/
theorem anchor_count : lowRankMatVecWork 1 3 ≤ denseMatVecWork 3 := by
  decide

/-- **Якорь отношения**: `6 = (2/3)·9` — тождество точного отношения в экземпляре
якоря (`k/n = 1/3` за проход). -/
theorem anchor_ratio :
    (lowRankMatVecWork 1 3 : ℝ) = (2 / 3 : ℝ) * (denseMatVecWork 3 : ℝ) := by
  norm_num [lowrank_op_ratio]

end Anchor

end Hagi.Contracts.SparseInferenceCert
