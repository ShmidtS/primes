/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
import Hagi.Core.Concat
import Hagi.Energy.PairwiseCategorical
import Hagi.Optimization.InexactContraction
import Hagi.Energy.SingleCellDescent
import Mathlib
import Hagi.Runtime.BF16Delta
import Hagi.Probability.MirrorHedgeMWU
import Hagi.Cert.Core
import Hagi.Cert.StepGen
import Hagi.Probability.Concentration
import Hagi.Model.CEGradient
import Hagi.Probability.FiniteFamilyConfidence
import Hagi.Model.EnergyReasoning.Pseudolikelihood.Mixing

set_option linter.style.header false
/-!
# Псевдоправдоподобие как перекрёстная энтропия свободной клетки по локальному полю с β

CRAM (arXiv:2611.17309): псевдоправдоподобие
категориальной парной энергии сводится ТОЧНО к перекрёстной энтропии
по ЛОКАЛЬНОМУ ПОЛЮ — энергия вне `i` не зависит от
значения кандидата и сокращается как константа
(энергия вне `i` рассматривается как константа), для любой
обратной температуры β и по СВОБОДНЫМ клеткам задачи CRAM.

* `CRAMProblem` — конкретный носитель ограничений: допустимые
  множества по клеткам, необязательные данности (данности живут внутри
  допустимых множеств), непустые допустимые множества; `CRAMProblem.freeCells` —
  маска свободных клеток `{i : given i = none}`.
* `symmetrizeCoupling` / `symmetric_parameterization_preserves_hK`
  — конструктивный симметризатор `(Kt + Ktᵀ)/2` по построению
  удовлетворяет посылке симметричного K основных тождеств.
* `conditionalLogit_eq_neg_localField_add_const` —
  при симметричном `K`: `−H(y^{i←a}) = −L_i(a) + C_i(y)`, где
  `C_i(y) = L_i(y_i) − H(y)` — константа по `a`:
  тождество дельты для одной клетки (используется дословно),
  прочитанное как постоянный сдвиг.
* `conditionalDist_eq_localField_softmax` — локальное условное
  Гиббса удовлетворяет `softDef(−β·H(y^{i←a})) =
  softDef(−β·L_i)` for EVERY β: the constant `β·C_i(y)` cancels
  в softmax (инвариантность сдвига; леммы частные для этого файла).
* `localFieldLogit` — вектор логитов локального поля с масштабом −β:
  `z_i(a) = −β·L_i(a)` (локальные обучающие логиты).
* `freeCellPseudolikelihood` — PL-функционал по свободным клеткам
  (среднее по свободным клеткам CE логитов энергии
  с масштабом −β).
* `pseudolikelihood_eq_local_CE_beta` — псевдоправдоподобие
  по свободным клеткам равно среднему по свободным клеткам от
  `ceOneHot (y i) (−β·L_i)` — константы сокращаются и в CE.
* `pseudolikelihood_local_field_gradient` — градиент в форме
  посылки: для любого дифференцируемого семейства локальных полей
  (посылка HasFDerivAt Lmap Lmap' θ) производная локальной CE равна
  Σ_v (q_v − 1[v = t]) · (−β · Lmap' h v) — СУЩЕСТВУЮЩАЯ
  `Hagi.Model.CEGradient.fderiv_ceOneHot_comp_apply`,
  конкретизированная на отображении логитов масштабированного локального поля.
* `pseudolikelihood_freeCell_B_gradient` — следствие по цепному
  правилу: `B` входит в `L_i` аффинно (производная `proj i`),
  поэтому градиент PL по свободным клеткам в точке `B` по направлению `h` равен
  `(1/|F|) Σ_{i∈F} Σ_a (q_i(a) − 1[a = y_i]) · (−β · h i a)`.

## Честные границы

* Градиент по K НЕ утверждается: `K` входит в `L_i` через
  литералы соседей `y_j`; его производная — оператор ранга один
  на параметр — только форма посылки.
* Утверждений о спуске/сходимости нет: это точные тождества и
  ФОРМУЛА градиента, а не сертификат обучения.
* Тождества по свободным клеткам — алгебра без посылок (верны для
  любого `y`, любого `β`, даже для пустого множества свободных клеток); `hK`
  (симметричный `K`) — настоящая посылка сокращения, а не
  украшение.
-/

namespace Hagi.Model.EnergyReasoning

/-! ## Словарь перегрузок: `MetricDirection`
Канон-носитель направления метрики в CRAM-псевдоправдоподобии —
этот файл; одноимённые объявления внутри него различают
нормировки.
-/

open Hagi.Energy (pairwiseEnergy localField)
open Hagi.Core (ceOneHot lse)
open Hagi.Prelude (softDef)

section Carrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Конкретный носитель ограничений CRAM: допустимые значения
по клеткам, необязательные данности с `hgiven` (каждая данность лежит в
своём допустимом множестве) и `hnonempty` (каждое допустимое множество непусто).
Свободные клетки задачи — те, где НЕТ данности: клетки,
на которых обучается псевдоправдоподобие. -/
structure CRAMProblem (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : Type*) [Fintype α] [DecidableEq α] where
  /-- Допустимые значения по клеткам (множества ограничений). -/
  allowed : ι → Finset α
  /-- Необязательные данности по клеткам (подсказки головоломки). -/
  givens : ι → Option α
  /-- Каждая данность допустима: `given i = some a → a ∈ allowed i`. -/
  hgiven : ∀ i a, givens i = some a → a ∈ allowed i
  /-- Каждое допустимое множество непусто (у каждой клетки есть кандидат). -/
  hnonempty : ∀ i, (allowed i).Nonempty

/-- Маска свободных клеток `{i : P.given i = none}` — клетки без
данности; по ним функционал псевдоправдоподобия и усредняется.
 -/
def CRAMProblem.freeCells (P : CRAMProblem ι α) : Finset ι :=
  Finset.univ.filter (fun i => P.givens i = none)

end Carrier

section Symmetrizer

variable {ι : Type*} {α : Type*}

/-- Конструктивный симметризатор `(Kt + Ktᵀ)/2`:
`symmetrizeCoupling K̃ i j a b = (Kt i j a b + Kt j i b a) / 2` —
хранение верхнего треугольника, поднятое до симметричной связи. -/
noncomputable def symmetrizeCoupling (Kt : ι → ι → α → α → ℝ) :
    ι → ι → α → α → ℝ :=
  fun i j a b => (Kt i j a b + Kt j i b a) / 2

/-- Конструктивный симметризатор удовлетворяет посылке симметричного
K — `hK` — тождеств локального поля ПО ПОСТРОЕНИЮ
(дешёвая лемма isSymm: поменять `i↔j`, `a↔b` местами и применить ring). -/
theorem symmetric_parameterization_preserves_hK (Kt : ι → ι → α → α → ℝ)
    (i j : ι) (a b : α) :
    symmetrizeCoupling Kt i j a b = symmetrizeCoupling Kt j i b a := by
  unfold symmetrizeCoupling
  ring

end Symmetrizer

section Shift

/-! ## Минимальные леммы об инвариантности сдвига (частные)

В Prelude (`InfoCore`), `Core.Concat` или
`Numerics.Numerics` НЕТ леммы о сдвиге softmax/CE на константу —
есть только `softDef_pos`, `softDef_sum_one`,
`softDef_eq_exp_sub_lse`, `temperature_*`. Эти два спутника — частные для файла. -/

variable {k : Type*} [Fintype k]

/-- Softmax инвариантен добавлению константы ко всем логитам:
`softDef (z + const c) = softDef z` (множитель `e^c` сокращается
между числителем и нормировкой). -/
private theorem softDef_add_const [Nonempty k] (z : k → ℝ) (c : ℝ) :
    (fun a => softDef (fun a => z a + c) a) = softDef z := by
  have hsum : ∑ b, Real.exp (z b + c) = Real.exp c * ∑ b, Real.exp (z b) := by
    rw [Finset.sum_congr rfl (fun b _ => Real.exp_add (z b) c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hpos : 0 < ∑ b, Real.exp (z b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  funext a
  unfold softDef
  rw [hsum, Real.exp_add]
  field_simp

/-- One-hot перекрёстная энтропия инвариантна добавлению константы
ко всем логитам: `ceOneHot t (z + const c) = ceOneHot t z` (нормировка lse
сдвигается ровно на `c`, компенсируя сдвиг целевого). -/
private theorem ceOneHot_add_const [Nonempty k] (t : k) (z : k → ℝ) (c : ℝ) :
    ceOneHot t (fun a => z a + c) = ceOneHot t z := by
  have hsum : ∑ b, Real.exp (z b + c) = Real.exp c * ∑ b, Real.exp (z b) := by
    rw [Finset.sum_congr rfl (fun b _ => Real.exp_add (z b) c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hpos : 0 < ∑ b, Real.exp (z b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlse : lse (fun a => z a + c) = c + lse z := by
    unfold lse
    rw [hsum, Real.log_mul (Real.exp_pos _).ne' (ne_of_gt hpos), Real.log_exp]
  unfold ceOneHot
  rw [hlse]
  ring

end Shift

section LocalFieldBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- При симметричном `K` локальный условный логит
раскладывается как `−H(y^{i←a}) = −L_i(a) + C_i(y)` с константой
`C_i(y) = L_i(y_i) − H(y)`, НЕ ЗАВИСЯЩЕЙ от `a`: энергия вне `i` —
константа по значению кандидата: это тождество
дельты для одной клетки (`single_cell_move_energy_delta_symm`,
используемое дословно), прочитанное как постоянный сдвиг. -/
theorem conditionalLogit_eq_neg_localField_add_const
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a)
    (y : ι → α) (i : ι) (a : α) :
    conditionalLogit B K y i a
      = -localField B K y i a
        + (localField B K y i (y i) - pairwiseEnergy B K y) := by
  have hd := Hagi.Energy.single_cell_move_energy_delta_symm B K hK y i a
  unfold conditionalLogit
  linarith

omit [DecidableEq α] in
/-- Локальное условное Гиббса на логитах энергии с масштабом −β
равно softmax ЛОКАЛЬНОГО ПОЛЯ с масштабом −β для КАЖДОГО β
(нет посылки о знаке или положительности β: константа `β·C_i(y)`
сокращается в softmax безусловно). -/
theorem conditionalDist_eq_localField_softmax [Nonempty α]
    (β : ℝ) (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a)
    (y : ι → α) (i : ι) :
    (fun a => softDef (fun a => -β * pairwiseEnergy B K (Function.update y i a)) a)
      = softDef (fun a => -β * localField B K y i a) := by
  have key : (fun a => -β * pairwiseEnergy B K (Function.update y i a))
      = fun a => -β * localField B K y i a
        + β * (localField B K y i (y i) - pairwiseEnergy B K y) := by
    funext a
    have h := conditionalLogit_eq_neg_localField_add_const B K hK y i a
    unfold conditionalLogit at h
    have hPE : pairwiseEnergy B K (Function.update y i a)
        = pairwiseEnergy B K y + localField B K y i a
          - localField B K y i (y i) := by linarith
    rw [hPE]
    ring
  conv_lhs => rw [key]
  exact softDef_add_const _ _

end LocalFieldBridge

section FreeCells

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Вектор логитов локального поля клетки `i` с масштабом −β
(`z_i(a) = −β·L_i(a)` — локальные обучающие логиты после
сокращения константы вне `i`). -/
noncomputable def localFieldLogit (β : ℝ) (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (y : ι → α) (i : ι) : α → ℝ :=
  fun a => -β * localField B K y i a

/-- Функционал псевдоправдоподобия по свободным клеткам (форма энергии):
`J = (1/|F|) Σ_{i∈F} ceOneHot (y i) (a ↦ −β·H(y^{i←a}))` over
по свободным клеткам `F = P.freeCells` — средняя локальная перекрёстная энтропия
против условных Гиббса с масштабом −β, ограниченная на
клетки без данностей. -/
noncomputable def freeCellPseudolikelihood (β : ℝ) (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (P : CRAMProblem ι α) (y : ι → α) : ℝ :=
  (∑ i ∈ P.freeCells,
      ceOneHot (y i) (fun a => -β * pairwiseEnergy B K (Function.update y i a)))
    / (P.freeCells.card : ℝ)

/-- Псевдоправдоподобие по свободным клеткам равно среднему по
СВОБОДНЫМ клеткам локальной перекрёстной энтропии на логитах ЛОКАЛЬНОГО ПОЛЯ
`−β·L_i`: константа `β·C_i(y)` клетки сокращается в
`ceOneHot` точно так же, как в softmax. Без посылок по
`y` и по множеству свободных клеток (пустое `F` даёт одно и то же
среднее `0/0` с обеих сторон) — `hK` есть настоящая посылка
сокращения. -/
theorem pseudolikelihood_eq_local_CE_beta [Nonempty α]
    (β : ℝ) (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a)
    (P : CRAMProblem ι α) (y : ι → α) :
    freeCellPseudolikelihood β B K P y
      = (∑ i ∈ P.freeCells, ceOneHot (y i) (localFieldLogit β B K y i))
        / (P.freeCells.card : ℝ) := by
  have hterm : ∀ (i : ι),
      (fun a => -β * pairwiseEnergy B K (Function.update y i a) : α → ℝ)
        = fun a => -β * localField B K y i a
          + β * (localField B K y i (y i) - pairwiseEnergy B K y) := by
    intro i
    funext a
    have h := conditionalLogit_eq_neg_localField_add_const B K hK y i a
    unfold conditionalLogit at h
    have hPE : pairwiseEnergy B K (Function.update y i a)
        = pairwiseEnergy B K y + localField B K y i a
          - localField B K y i (y i) := by linarith
    rw [hPE]
    ring
  unfold freeCellPseudolikelihood
  refine congrArg (· / (P.freeCells.card : ℝ)) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm i]
  exact ceOneHot_add_const (y i) (fun a => -β * localField B K y i a) _

end FreeCells

section Gradient

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- (форма посылки) Градиент локальной CE на дифференцируемом
семействе локальных полей: если `θ ↦ Lmap θ` имеет производную Lmap' в
`θ`, то производная `a ↦ ceOneHot t (−β · Lmap θ a)` в
`θ` по направлению `h` равна
Σ_v (q_v − 1[v = t]) · (−β · Lmap' h v) with
`q = softDef (−β · Lmap θ)` — СУЩЕСТВУЮЩАЯ
`Hagi.Model.CEGradient.fderiv_ceOneHot_comp_apply`
конкретизированная на отображении логитов масштабированного локального поля (новой
техники CE-исчисления нет; дифференцируемость `Lmap` — честная
посылка). -/
theorem pseudolikelihood_local_field_gradient (β : ℝ)
    (Lmap : E → (V → ℝ)) (Lmap' : E →L[ℝ] (V → ℝ)) (θ h : E) (t : V)
    (hg : HasFDerivAt Lmap Lmap' θ) :
    fderiv ℝ (fun w => ceOneHot t (fun a => -β * Lmap w a)) θ h
      = ∑ v, (softDef (fun a => -β * Lmap θ a) v
          - if v = t then 1 else 0) * (-β * Lmap' h v) :=
  Hagi.Model.CEGradient.fderiv_ceOneHot_comp_apply
    ((-β : ℝ) • Lmap) ((-β : ℝ) • Lmap') θ h t (hg.const_smul (-β))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Nonempty ι] in
/-- Градиент псевдоправдоподобия по свободным клеткам
относительно `B`: `B` входит в локальное поле АФФИННО
(производная `proj i`), поэтому производная функционала в
`B` in direction `h` is
`(1/|F|) Σ_{i∈F} Σ_a (q_i(a) − 1[a = y_i]) · (−β · h i a)`, где
`q_i = softDef (−β · L_i)` — остаточная форма
`pseudolikelihood_local_field_gradient`, просуммированная по свободным
клеткам. Носитель значений зафиксирован как `α : Type`, потому что хребет
CEGradient живёт на уровне `Type` (вселенная 0); градиент по K
НЕ утверждается (см. честные границы модуля). -/
theorem pseudolikelihood_freeCell_B_gradient {α : Type} [Fintype α]
    [DecidableEq α] [Nonempty α] (β : ℝ) (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a)
    (P : CRAMProblem ι α) (y : ι → α)
    (h : ι → α → ℝ) :
    fderiv ℝ (fun B' => freeCellPseudolikelihood β B' K P y) B h
      = (∑ i ∈ P.freeCells, ∑ a,
          (softDef (localFieldLogit β B K y i) a
            - if a = y i then 1 else 0) * (-β * h i a))
        / (P.freeCells.card : ℝ) := by
  -- reduce to the local-field form (constants cancel, termwise)
  have hfun : (fun B' => freeCellPseudolikelihood β B' K P y)
      = fun B' => (∑ i ∈ P.freeCells,
          ceOneHot (y i) (localFieldLogit β B' K y i))
          / (P.freeCells.card : ℝ) :=
    funext fun B' => pseudolikelihood_eq_local_CE_beta β B' K hK P y
  rw [hfun]
  -- the local-field map of cell i is affine in B: deriv = proj i
  have hL : ∀ i : ι,
      HasFDerivAt (fun B' : ι → α → ℝ => localField B' K y i)
        (ContinuousLinearMap.proj i :
          (ι → α → ℝ) →L[ℝ] (α → ℝ)) B := by
    intro i
    have h1 : HasFDerivAt (fun B' : ι → α → ℝ => (fun a => B' i a : α → ℝ))
        (ContinuousLinearMap.proj i :
          (ι → α → ℝ) →L[ℝ] (α → ℝ)) B :=
      ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj i :
          (ι → α → ℝ) →L[ℝ] (α → ℝ))
    have h2 : HasFDerivAt
        (fun _ : ι → α → ℝ =>
          (fun a => ∑ j ∈ Finset.univ \ {i}, K i j a (y j) : α → ℝ))
        (0 : (ι → α → ℝ) →L[ℝ] (α → ℝ)) B :=
      hasFDerivAt_const _ B
    have h3 := h1.add h2
    rw [add_zero] at h3
    convert h3 using 1
    rfl
  -- per-cell derivative applied to a direction (residual · proj pairs)
  have hLcell : ∀ (i : ι) (u : ι → α → ℝ),
      (∑ a, (softDef (localFieldLogit β B K y i) a
            - if a = y i then 1 else 0)
          • (-β • ((ContinuousLinearMap.proj a :
                (α → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i :
                (ι → α → ℝ) →L[ℝ] (α → ℝ))))
        : (ι → α → ℝ) →L[ℝ] ℝ) u
      = ∑ a, (softDef (localFieldLogit β B K y i) a
          - if a = y i then 1 else 0) * (-β * u i a) := by
    intro i u
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
  have hcell : ∀ i ∈ P.freeCells,
      HasFDerivAt (fun B' : ι → α → ℝ =>
          ceOneHot (y i) (localFieldLogit β B' K y i))
        (∑ a, (softDef (localFieldLogit β B K y i) a
            - if a = y i then 1 else 0)
          • (-β • ((ContinuousLinearMap.proj a :
                (α → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i :
                (ι → α → ℝ) →L[ℝ] (α → ℝ))))) B := by
    intro i _
    have hg' : HasFDerivAt
        ((-β : ℝ) • (fun B' : ι → α → ℝ => localField B' K y i))
        ((-β : ℝ) • (ContinuousLinearMap.proj i :
          (ι → α → ℝ) →L[ℝ] (α → ℝ))) B :=
      (hL i).const_smul (-β)
    have hdiff : DifferentiableAt ℝ
        (fun B' : ι → α → ℝ => ceOneHot (y i) (localFieldLogit β B' K y i)) B :=
      Hagi.Model.CEGradient.differentiableAt_ceOneHot_comp
        ((-β : ℝ) • (fun B' : ι → α → ℝ => localField B' K y i)) B (y i)
        hg'.differentiableAt
    refine hdiff.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun u => ?_)
    have hval := pseudolikelihood_local_field_gradient β
      (fun B' : ι → α → ℝ => localField B' K y i)
      (ContinuousLinearMap.proj i :
        (ι → α → ℝ) →L[ℝ] (α → ℝ)) B u (y i) (hL i)
    change (fderiv ℝ (fun B' : ι → α → ℝ =>
      ceOneHot (y i) (fun a => -β * localField B' K y i a)) B) u = _
    rw [hval, hLcell i]
    rfl
  -- sum over free cells, then scale by the constant cardinality
  have hsum : HasFDerivAt
      (fun B' => ∑ i ∈ P.freeCells,
        ceOneHot (y i) (localFieldLogit β B' K y i))
      (∑ i ∈ P.freeCells,
        ∑ a, (softDef (localFieldLogit β B K y i) a
            - if a = y i then 1 else 0)
          • (-β • ((ContinuousLinearMap.proj a :
                (α → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i :
                (ι → α → ℝ) →L[ℝ] (α → ℝ))))) B := by
    convert HasFDerivAt.sum hcell using 1
    funext B'
    simp
  have hEq3 :
      (fun B' => (∑ i ∈ P.freeCells,
          ceOneHot (y i) (localFieldLogit β B' K y i))
          / ((P.freeCells.card : ℝ)))
      = fun B' => (∑ i ∈ P.freeCells,
          ceOneHot (y i) (localFieldLogit β B' K y i))
          * ((P.freeCells.card : ℝ)⁻¹) := by
    funext B'
    field_simp
  have hdiv := hsum.mul_const ((P.freeCells.card : ℝ)⁻¹)
  rw [hEq3, hdiv.fderiv]
  simp only [smul_apply, smul_eq_mul, sum_apply, hLcell,
    div_eq_inv_mul, mul_comm]

end Gradient

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

/-!
# Типизированные контракты переходов CRAM с мостом к ядру Cert

Переходы CRAM становятся ТИПИЗИРОВАННЫМИ контрактами в форме посылок над носителем `CRAMState`
с точными законами ресурсов (budget' = budget − cost, неотрицательный
остаток) и мостом в каноническое ядро сертификации
`Hagi.Cert`, чтобы применялся сертифицированный телескоп.

* `MetricDirection` — типизированная полярность метрики: `UtilityFloor`
  (больше — лучше; обязательства — нижние границы) против
  `LossCeiling` (меньше — лучше: спуск энергии/loss;
  обязательства — верхние потолки).  `MetricDirection.kept` и
  `MetricDirection.improves` — индексированные по направлению
  предикаты обязательства/улучшения; мост через отрицание
  `MetricDirection.kept_lossCeiling_neg` — ИСПРАВЛЕНИЕ полярности для
  формы границ ядра `FloorsKept`: loss читается через
  отрицание целевого функционала — типизированно и явно, а не путано.
* `CRAMState` — носитель перехода: задача, доска, необязательная
  латентная конфигурация, бюджеты (поиск на натуральных числах, вычисления вещественные),
  остатки риска и дельты, с покомпонентной экстенсиональностью.
* `CRAMTrainStep` — контракт обучения параметров на функционале
  псевдоправдоподобия по свободным клеткам: посылка ИЗМЕРЕННОГО падения (без
  доказательства градиента и утверждения о сходимости) плюс точные законы бюджета;
  `CRAMTrainStep.measured_of_majorizer` — вход через мажоризатор
  (суррогат, заякоренный в старых параметрах).
* `CRAMEnergyDescentStep` — спуск энергии по одной клетке из
  зазора строгого падения с учётом MarginBudget (сертифицированный
  зазор вычитается из остатка риска);
  `strictDrop` дословно переиспользует `strict_drop_of_positive_margin`;
  `toLossCeilingDrop` подключает полярность LossCeiling.
* `CRAMExplorationStep` — легальный переход исследования: положительная
  масса ядра, посылка стохастичности ядра по строкам (
  форма посылки `mixture_rowsum`), данности (зажимы) сохранены,
  бюджет поиска потрачен.  УТВЕРЖДЕНИЯ О СПУСКЕ НЕТ: исследование может
  ПОВЫСИТЬ энергию (стационарность — не монотонность).
* `CRAMAcceptedSolution` — сертификат продукции:
  `ValidityCertificate` (данности сохранены + ограничения
  выполнены `EnergyStop`), согласованный с доской,
  с НЕОБЯЗАТЕЛЬНОЙ оценкой энергии.
* `CRAMEnergyDescentStep.toKernelCertStep` — мост в каноническое ядро
  (паттерн: `HonestTransition.toKernelCertStep`):
  при явных посылках на считывание метрик шаг спуска есть
  `Hagi.Cert.CertStep`, поэтому телескоп ядра применим.
* `HoldStep.cram_state_components` — удержание ядра на носителе CRAM
  фиксирует ПОЛНОЕ состояние (задача, доска, латента, бюджеты,
  риск, дельта): Hold = равенство полных состояний, документировано.

## Честные границы

* Шаг обучения: измеренное падение и свойства мажоризатора —
  ПОСЫЛКИ; формула градиента существует
  (`pseudolikelihood_freeCell_B_gradient`), но спуск из неё
  здесь не доказывается.
* Исследование не утверждает спуск и не несёт поля энергии.
* Принятое решение: валидность ничего не говорит об энергии (это
  разделение) — оценка энергии необязательна.
* Считывания метрик адаптером ядра — явные посылки; внешние
  `SystemMetrics` для `CRAMState` не постулируются.
* `MetricDirection.kept_floor_iff` (обратное направление) требует
  `[Nonempty TaskId]`: при пустом пространстве задач `FloorsKept` ядра
  пуст — посылка несущая, а не
  украшение.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy (pairwiseEnergy localField)

/-! ## Типизированная полярность метрики -/

/-- Типизированная полярность метрики.  `UtilityFloor`: больше целевой
функционал — лучше, обязательства — НИЖНИЕ границы (`floor ≤ objective`).
`LossCeiling`: меньше — лучше (спуск энергии/loss),
обязательства — ВЕРХНИЕ потолки (`objective ≤ ceiling`). -/
inductive MetricDirection where
  /-- Полярность полезности: обязательства — нижние границы. -/
  | UtilityFloor
  /-- Полярность loss/энергии: обязательства — потолки. -/
  | LossCeiling

/-- Индексированный по направлению предикат сохранения обязательства: на
уровне `lvl` состояние `s` сохраняет обязательство относительно считывания `obj`. -/
def MetricDirection.kept {S : Type*} (dir : MetricDirection)
    (obj : S → ℝ) (lvl : ℝ) (s : S) : Prop :=
  match dir with
  | UtilityFloor => lvl ≤ obj s
  | LossCeiling => obj s ≤ lvl

/-- Индексированное по направлению улучшение: считывание улучшается от `s`
к `s'` минимум на `δ` в полярности направления. -/
def MetricDirection.improves {S : Type*} (dir : MetricDirection)
    (obj : S → ℝ) (s s' : S) (δ : ℝ) : Prop :=
  match dir with
  | UtilityFloor => obj s + δ ≤ obj s'
  | LossCeiling => obj s' ≤ obj s - δ

/-- Прямой мост к контракту границ ядра: сохранённое обязательство
UtilityFloor влечёт `FloorsKept` ядра на
постоянной границе `lvl` (всегда, без посылок о пространстве
задач). -/
theorem MetricDirection.kept_floor_forwards {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId) (lvl : ℝ) (s : S)
    (h : MetricDirection.kept MetricDirection.UtilityFloor
        M.objective lvl s) :
    Hagi.Cert.FloorsKept M { floor := fun _ => lvl } s :=
  fun _ => h

/-- Обратный мост: `FloorsKept` ядра на постоянной границе
влечёт сохранённое обязательство UtilityFloor, ПРИ УСЛОВИИ существования
метки задачи — при пустом пространстве задач `FloorsKept` пуст, поэтому
посылка `[Nonempty TaskId]` честная и несущая. -/
theorem MetricDirection.kept_floor_iff {S TaskId : Type*}
    [Nonempty TaskId] (M : Hagi.Cert.SystemMetrics S TaskId)
    (lvl : ℝ) (s : S)
    (h : Hagi.Cert.FloorsKept M { floor := fun _ => lvl } s) :
    MetricDirection.kept MetricDirection.UtilityFloor M.objective
        lvl s :=
  h (Classical.arbitrary TaskId)

/-- ИСПРАВЛЕНИЕ полярности, типизированное: обязательство LossCeiling на потолке
`c` — это в точности обязательство UtilityFloor на границе `−c` для
ОТРИЦАНИЯ целевого функционала — `FloorsKept` канонического ядра в форме
границ читает loss через отрицание, и эта эквивалентность делает
перевод явным, а не путаным. -/
theorem MetricDirection.kept_lossCeiling_neg {S : Type*}
    (obj : S → ℝ) (c : ℝ) (s : S) :
    MetricDirection.kept MetricDirection.LossCeiling obj c s
      ↔ MetricDirection.kept MetricDirection.UtilityFloor
          (fun t => -obj t) (-c) s := by
  simp only [MetricDirection.kept]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Спуск в форме падения — типизированное улучшение LossCeiling. -/
theorem MetricDirection.improves_lossCeiling_intro {S : Type*}
    (obj : S → ℝ) (s s' : S) (δ : ℝ)
    (h : obj s' ≤ obj s - δ) :
    MetricDirection.improves MetricDirection.LossCeiling obj s s'
        δ := h

/-! ## Носитель состояния CRAM -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Носитель состояния перехода CRAM: задача, текущая
доска, необязательная латентная конфигурация, бюджет поиска
(натуральный: один шаг исследования стоит единиц), бюджет вычислений
(вещественный), остаток бюджета риска-зазора и остаток бюджета дельты
(вероятность ложной фиксации). -/
structure CRAMState (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : Type*) [Fintype α] [DecidableEq α] where
  /-- Задача CRAM (носитель ограничений). -/
  problem : CRAMProblem ι α
  /-- Текущая конфигурация доски. -/
  board : ι → α
  /-- Необязательная латентная конфигурация (двухфазный протокол). -/
  latent : Option (ι → α)
  /-- Бюджет шагов поиска (тратится исследованием). -/
  searchBudget : ℕ
  /-- Бюджет вычислений (тратится обучением и спуском). -/
  computeBudget : ℝ
  /-- Остаток бюджета риска-зазора (тратится зазорами спуска). -/
  riskRem : ℝ
  /-- Остаток бюджета дельты (ложная фиксация). -/
  deltaRem : ℝ

/-- Покомпонентное равенство состояний CRAM равносильно равенству. -/
theorem CRAMState.ext_iff (s s' : CRAMState ι α) :
    s = s' ↔ s.problem = s'.problem ∧ s.board = s'.board
      ∧ s.latent = s'.latent ∧ s.searchBudget = s'.searchBudget
      ∧ s.computeBudget = s'.computeBudget ∧ s.riskRem = s'.riskRem
      ∧ s.deltaRem = s'.deltaRem := by
  constructor
  · intro h
    exact ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h],
      by rw [h], by rw [h]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    cases s
    cases s'
    simp_all

/-! ## CRAMTrainStep: форма посылок измеренного падения / мажоризатора -/

/-- Контракт обучения параметров на функционале псевдоправдоподобия
по свободным клеткам: посылка ИЗМЕРЕННОГО падения — новые параметры
дают не больше старого функционала минус падение —
плюс точные законы ресурсов.  Форма посылок: доказательства градиента и
утверждения о сходимости нет (ФОРМУЛА градиента есть в
`pseudolikelihood_freeCell_B_gradient`; выводить сертифицированное падение
из неё здесь нарочно НЕ делается). -/
structure CRAMTrainStep (β : ℝ) (K : ι → ι → α → α → ℝ)
    (P : CRAMProblem ι α) (y : ι → α)
    (oldB newB : ι → α → ℝ) (s s' : CRAMState ι α) where
  /-- Сертифицированное (измеренное) падение PL-функционала по свободным клеткам. -/
  drop : ℝ
  /-- Падение неотрицательно (нулевое падение — пустой шаг —
  разрешено; прогресс этот контракт не утверждает). -/
  drop_nonneg : 0 ≤ drop
  /-- Посылка ИЗМЕРЕННОГО падения: новые параметры дают не больше
  старого функционала минус падение. -/
  measured : freeCellPseudolikelihood β newB K P y
    ≤ freeCellPseudolikelihood β oldB K P y - drop
  /-- Обучение не двигает доску. -/
  board_next : s'.board = s.board
  /-- Обучение не меняет задачу. -/
  problem_next : s'.problem = s.problem
  /-- Обучение не меняет латенту. -/
  latent_next : s'.latent = s.latent
  /-- Бюджет поиска, потраченный шагом обучения. -/
  searchCost : ℕ
  /-- Точный закон бюджета поиска (аддитивная форма: без усечённого
  вычитания натуральных). -/
  search_next : s'.searchBudget + searchCost = s.searchBudget
  /-- Бюджет вычислений, потраченный шагом обучения. -/
  computeCost : ℝ
  /-- Точный закон бюджета вычислений. -/
  compute_next : s'.computeBudget = s.computeBudget - computeCost
  /-- Неотрицательный остаток вычислений. -/
  compute_nonneg : 0 ≤ s'.computeBudget
  /-- Обучение не тратит зазор риска. -/
  risk_next : s'.riskRem = s.riskRem
  /-- Обучение не тратит дельту. -/
  delta_next : s'.deltaRem = s.deltaRem

/-- Вход через мажоризатор в посылку измеренного падения
(majorize-minimize, форма посылок): если суррогат ЗЯКОРЕН в
старых параметрах (равен старому функционалу там) и новый
функционал побеждает суррогат на `drop`, то измеренное падение
выполнено.  Свойства суррогата — посылки, а не выводятся. -/
theorem CRAMTrainStep.measured_of_majorizer (β : ℝ)
    (K : ι → ι → α → α → ℝ) (P : CRAMProblem ι α) (y : ι → α)
    (oldB newB : ι → α → ℝ) (maj : ℝ) (drop : ℝ)
    (hAnchor : freeCellPseudolikelihood β oldB K P y = maj)
    (hNew : freeCellPseudolikelihood β newB K P y ≤ maj - drop) :
    freeCellPseudolikelihood β newB K P y
      ≤ freeCellPseudolikelihood β oldB K P y - drop := by
  rw [hAnchor]
  exact hNew

/-! ## CRAMEnergyDescentStep: строгое падение + MarginBudget -/

/-- Контракт спуска энергии по одной клетке: строго положительный
зазор локального поля (форма) сертифицирует строгое падение энергии
`E(y^{i←a}) < E(y)`; сертифицированный зазор ВЫЧИТАЕТСЯ из
остатка риска (учёт MarginBudget), бюджет вычислений
тратится точно, а доска сдвигается обновлением одной клетки. -/
structure CRAMEnergyDescentStep (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (s s' : CRAMState ι α) where
  /-- Посылка симметричной связи (несущая для
  теоремы строгого падения; выполнена конструктивным симметризатором
  `symmetrizeCoupling`). -/
  hK : ∀ i j a b, K i j a b = K j i b a
  /-- Двигаемая клетка. -/
  cell : ι
  /-- Новое значение в двигаемой клетке. -/
  move : α
  /-- Сертифицированный зазор локального поля. -/
  margin : ℝ
  /-- Строго положительный зазор, форма:
  `L_i(y_i) − L_i(move) > 0`. -/
  margin_pos : 0 < localField B K s.board cell (s.board cell)
    - localField B K s.board cell move
  /-- Доска сдвигается обновлением одной клетки. -/
  board_next : s'.board = Function.update s.board cell move
  /-- Задача не меняется. -/
  problem_next : s'.problem = s.problem
  /-- Латента не меняется. -/
  latent_next : s'.latent = s.latent
  /-- Бюджет поиска, потраченный шагом спуска. -/
  searchCost : ℕ
  /-- Точный закон бюджета поиска. -/
  search_next : s'.searchBudget + searchCost = s.searchBudget
  /-- Бюджет вычислений, потраченный шагом спуска. -/
  computeCost : ℝ
  /-- Точный закон бюджета вычислений. -/
  compute_next : s'.computeBudget = s.computeBudget - computeCost
  /-- Неотрицательный остаток вычислений. -/
  compute_nonneg : 0 ≤ s'.computeBudget
  /-- Учёт MarginBudget: сертифицированный зазор вычитается
  из остатка риска. -/
  risk_next : s'.riskRem = s.riskRem - margin
  /-- Неотрицательный остаток риска. -/
  risk_nonneg : 0 ≤ s'.riskRem
  /-- Спуск не тратит дельту. -/
  delta_next : s'.deltaRem = s.deltaRem

/-- Строгое падение дословно: положительный зазор локального поля
даёт `E(s'.board) < E(s.board)` — существующая
`strict_drop_of_positive_margin`, применённая к обновлению доски. -/
theorem CRAMEnergyDescentStep.strictDrop (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) {s s' : CRAMState ι α}
    (h : CRAMEnergyDescentStep B K s s') :
    pairwiseEnergy B K s'.board < pairwiseEnergy B K s.board := by
  rw [h.board_next]
  exact Hagi.Energy.strict_drop_of_positive_margin B K h.hK
    s.board h.cell h.move h.margin_pos

/-- Строгое падение, упакованное в типизированный сертификат LossCeiling:
падение `E(s.board) − E(s'.board)` положительно, точно
(energy_next — равенство) и есть улучшение `MetricDirection.improves`
по LossCeiling — полярность подключена типами, а не
соглашением. -/
noncomputable def CRAMEnergyDescentStep.toLossCeilingDrop (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) {s s' : CRAMState ι α}
    (h : CRAMEnergyDescentStep B K s s') :
    { drop : ℝ // 0 < drop
        ∧ pairwiseEnergy B K s'.board
            = pairwiseEnergy B K s.board - drop
        ∧ MetricDirection.improves MetricDirection.LossCeiling
            (fun t : CRAMState ι α => pairwiseEnergy B K t.board)
            s s' drop } where
  val := pairwiseEnergy B K s.board - pairwiseEnergy B K s'.board
  property :=
    ⟨by linarith [h.strictDrop], by linarith,
      MetricDirection.improves_lossCeiling_intro _ _ _ _ (by linarith)⟩

/-- Мост в каноническое ядро (паттерн:
`HonestTransition.toKernelCertStep`): при ЯВНЫХ посылках
на считывание метрик (метрики ядра читают энергию доски,
бюджет вычислений и остаток риска) `CRAMEnergyDescentStep` ЕСТЬ
канонический `Hagi.Cert.CertStep`:
положительное падение, реальный спуск, точные законы траты бюджета/риска
с неотрицательными остатками, границы сохранены в состоянии после шага.  Поэтому
с неотрицательными остатками, границы сохранены в состоянии после шага.
  Поэтому телескоп ядра применим к сертифицированным траекториям спуска CRAM. -/
noncomputable def CRAMEnergyDescentStep.toKernelCertStep {TaskId : Type*}
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    {s s' : CRAMState ι α} (h : CRAMEnergyDescentStep B K s s')
    (M : Hagi.Cert.SystemMetrics (CRAMState ι α) TaskId)
    (hobj : M.objective = fun t => pairwiseEnergy B K t.board)
    (hbud : M.budget = fun t => t.computeBudget)
    (hrisk : M.risk = fun t => t.riskRem)
    (obl : Hagi.Cert.StepObligations TaskId)
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    Hagi.Cert.CertStep M obl s s' where
  drop := pairwiseEnergy B K s.board - pairwiseEnergy B K s'.board
  drop_pos := by linarith [h.strictDrop]
  descent := by
    simp only [hobj]
    linarith [h.strictDrop]
  budgetSpend := h.computeCost
  budget_next := by simp only [hbud]; exact h.compute_next
  budget_nonneg := by simp only [hbud]; exact h.compute_nonneg
  riskSpend := h.margin
  risk_next := by simp only [hrisk]; exact h.risk_next
  risk_nonneg := by simp only [hrisk]; exact h.risk_nonneg
  floorsKept := hfloors

/-! ## CRAMExplorationStep: легальный ход, БЕЗ утверждения о спуске -/

/-- Легальный переход исследования: новая доска имеет ПОЛОЖИТЕЛЬНУЮ
массу ядра при СТОХАСТИЧЕСКОМ ПО СТРОКАМ ядре (
форма посылки `mixture_rowsum` — ядро является посылкой, напр.
фокусированная тепловая смесь), каждая данность (зажим) сохранена
точно, а бюджет поиска ПОТРАЧЕН (строго положительная
cost).

УТВЕРЖДЕНИЯ О СПУСКЕ НЕТ: этот контракт нарочно не несёт поля энергии
и не доказывает убывания — исследование при стационарном
ядре может ПОВЫСИТЬ энергию (стационарность — не монотонность;
см. `focused_mixture_stationary`).  Спуск утверждается ТОЛЬКО в
`CRAMEnergyDescentStep`. -/
structure CRAMExplorationStep (s s' : CRAMState ι α) where
  /-- Ядро перехода (данные в форме посылки; напр. фокусированная
  тепловая смесь). -/
  kernel : (ι → α) → (ι → α) → ℝ
  /-- Легальность: новая доска имеет положительную массу перехода. -/
  legality : 0 < kernel s.board s'.board
  /-- Посылка стохастичности по строкам (форма `mixture_rowsum`):
  every row of the kernel sums to one. -/
  rowStochastic : ∀ y, ∑ z, kernel y z = 1
  /-- Зажимы сохранены: каждое данное значение неизменно. -/
  clampsPreserved : ∀ i a, s.problem.givens i = some a →
    s'.board i = a
  /-- Задача не меняется. -/
  problem_next : s'.problem = s.problem
  /-- Латента не меняется. -/
  latent_next : s'.latent = s.latent
  /-- Бюджет поиска, потраченный шагом исследования. -/
  searchCost : ℕ
  /-- Исследование ТРАТИТ бюджет поиска (строго). -/
  searchCost_pos : 0 < searchCost
  /-- Точный закон бюджета поиска. -/
  search_next : s'.searchBudget + searchCost = s.searchBudget
  /-- Бюджет вычислений, потраченный шагом исследования. -/
  computeCost : ℝ
  /-- Точный закон бюджета вычислений. -/
  compute_next : s'.computeBudget = s.computeBudget - computeCost
  /-- Неотрицательный остаток вычислений. -/
  compute_nonneg : 0 ≤ s'.computeBudget
  /-- Исследование не тратит зазор риска. -/
  risk_next : s'.riskRem = s.riskRem
  /-- Исследование не тратит дельту. -/
  delta_next : s'.deltaRem = s.deltaRem

/-! ## CRAMAcceptedSolution: сертификат продукции -/

/-- Сертификат продукции: `ValidityCertificate` (данности
сохранены + ограничения выполнены `EnergyStop`),
согласованный с текущей доской, с НЕОБЯЗАТЕЛЬНОЙ оценкой энергии.
Валидность НИЧЕГО не говорит об энергии (оценка —
optional data, and an energy threshold alone certifies nothing). -/
structure CRAMAcceptedSolution (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (C : ι → α → Prop)
    (s : CRAMState ι α) where
  /-- Сертификат валидности. -/
  cert : ValidityCertificate s.problem.givens C
  /-- Сертифицированная конфигурация ЕСТЬ текущая доска. -/
  board_agrees : ∀ i, cert.y i = s.board i
  /-- Необязательная сертифицированная оценка энергии (`none` = без утверждения). -/
  energyBound : Option ℝ
  /-- Оценка энергии, если есть, выполняется для сертифицированной
  configuration. -/
  energy_ok : ∀ τ, energyBound = some τ →
    pairwiseEnergy B K cert.y ≤ τ

/-! ## Hold: равенство полного состояния на носителе CRAM -/

/-- Удержание ядра на носителе CRAM фиксирует ПОЛНОЕ состояние:
задача, доска, латента, оба бюджета, остатки риска и дельты
не меняются (Hold = равенство полного состояния; `HoldStep` ядра
переиспользуется как есть, `CRAMState.ext_iff` даёт покомпонентное чтение). -/
theorem _root_.Hagi.Cert.HoldStep.cram_state_components {TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics (CRAMState ι α) TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (s s' : CRAMState ι α)
    (h : Hagi.Cert.HoldStep M obl s s') :
    s'.problem = s.problem ∧ s'.board = s.board
      ∧ s'.latent = s.latent ∧ s'.searchBudget = s.searchBudget
      ∧ s'.computeBudget = s.computeBudget ∧ s'.riskRem = s.riskRem
      ∧ s'.deltaRem = s.deltaRem := by
  have e : s' = s := h.hold
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Адаптер: CRAMEnergyDescentStep → общее ядро CertStepGen

Спускной шаг CRAM как шаг общего ядра `Hagi.Cert.CertStepGen`.
Отличия от моста `toKernelCertStep`: остаток риска — чтение носителя
`s'.riskRem` (ненулевой остаток допустим), δ-канал ядра живёт на
носителе `deltaRem` (спуск δ не тратит — запись явная). -/

/-- спускной шаг CRAM — шаг общего ядра (premise-form:
метрики читают энергию доски, вычислительный бюджет и остаток
риска; δ-канал — на носителе `deltaRem`, спуск δ не тратит;
неотрицательность δ-остатка — явная посылка `hdelta` — в самом
`CRAMState` ограничения на `deltaRem` нет). -/
noncomputable def CRAMEnergyDescentStep.toCertStepGen {TaskId : Type*}
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    {s s' : CRAMState ι α} (h : CRAMEnergyDescentStep B K s s')
    (M : Hagi.Cert.SystemMetrics (CRAMState ι α) TaskId)
    (hobj : M.objective = fun t => pairwiseEnergy B K t.board)
    (hbud : M.budget = fun t => t.computeBudget)
    (hrisk : M.risk = fun t => t.riskRem)
    (obl : Hagi.Cert.StepObligations TaskId)
    (hfloors : Hagi.Cert.FloorsKept M obl s')
    (hdelta : 0 ≤ s.deltaRem) :
    Hagi.Cert.CertStepGen M obl (fun t => t.deltaRem) s s' where
  drop := pairwiseEnergy B K s.board - pairwiseEnergy B K s'.board
  drop_pos := by linarith [h.strictDrop]
  descent := by
    simp only [hobj]
    linarith [h.strictDrop]
  budgetSpend := h.computeCost
  budget_next := by simp only [hbud]; exact h.compute_next
  budget_nonneg := by simp only [hbud]; exact h.compute_nonneg
  riskSpend := h.margin
  riskRem := s'.riskRem
  risk_next := by simp only [hrisk]
  risk_split := by
    simp only [hrisk]
    have e := h.risk_next
    linarith
  risk_nonneg := h.risk_nonneg
  delta := 0
  delta_next := by simp; exact h.delta_next
  delta_nonneg := by
    have e := h.delta_next
    simp
    linarith
  floorsKept := hfloors

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

/-!
# Обобщение на конечном классе для обучаемых энергетических моделей

Какое утверждение об обобщении ИСТИННО и дёшево доказуемо для решателя
с обучаемой энергией.  Честная двухуровневая структура:

* УРОВЕНЬ 1 (корректность, ТОЧНО): принятые выходы валидируются
  независимым сертификатом `CRAMAcceptedSolution` (данности сохранены +
  ограничения выполнены).  Корректность НЕ зависит ни от какой
  оценки обобщения — обучаемая энергия помещена в карантин эффективности.
* УРОВЕНЬ 2 (эффективность, ОБУЧЕНА): над КОНЕЧНЫМ классом гипотез из
  таблиц энергии, индексированным `Fintype ι`, равномерная сходимость ограниченного [0,1]
  PL-loss следует через объединение конечного семейства и
  API концентрации (`concRadius`, `concRadius_valid`) — без новой
  математики концентрации.

Что НЕ утверждается: нет непрерывных
  классов, аппарата Радемахера/VC, стабильности, утверждения, что малый PL-
  loss влечёт валидность (это и есть неразделённость), нет
  распределительных предположений помимо явного независимого конечного произведения.

Оценка `[0,1]` на loss `X k` — ПОСЫЛКА (маршрут масштаба `[0,L]`
существует через `FiniteFamilyConfidence.populationMean_le_empiricalMean_of_scale`).
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Probability Hagi.Probability.FiniteFamilyConfidence

/-! ## Уровень 2: равномерная сходимость над конечным классом энергий -/

variable {V : Type} [Fintype V] [Nonempty V]

/-- ГЛАВНАЯ (равномерная сходимость, конечный класс): для КОНЕЧНОГО класса
таблиц энергии, индексированного `ι`, с PL-loss `X k`, нормированными в `[0,1]`,
с вероятностью ≥ `1 − δ` популяционный PL-loss КАЖДОЙ гипотезы отличается
от её эмпирического loss не более чем на `concRadius (δ/|ι|) n`.  Это граница
объединения конечного семейства (`finite_family_upper_confidence`) на радиусе
`concRadius (δ/|class|) n` (`concRadius_valid`): штраф за размер класса
есть стандартный член структурного риска `log |class|` на конечном классе. -/
theorem finite_class_pl_uniform {n : ℕ} {ι : Type} [Fintype ι]
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : ι → Fin n → V → ℝ) (hX : ∀ k i v, 0 ≤ X k i v ∧ X k i v ≤ 1)
    (hn : 0 < n) {delta : ℝ} (hd1 : 0 < delta) (hd2 : delta < 1)
    (hcard : 0 < Fintype.card ι) :
    1 - delta ≤ prodPq p (fun ω => ∀ k,
      populationMean p (X k) ≤ empiricalMean (X k) ω +
        concRadius (delta / (Fintype.card ι : ℝ)) n) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by positivity
  have hc1 : (1:ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hcard
  have hlt : delta / (Fintype.card ι : ℝ) < 1 :=
    (div_lt_one₀ hc).mpr (lt_of_lt_of_le hd2 hc1)
  have hdv : concConfidence
        (concRadius (delta / (Fintype.card ι : ℝ)) n) n ≤
      delta / (Fintype.card ι : ℝ) :=
    concRadius_valid (div_pos hd1 hc) hlt hn
  have hrpos : 0 < concRadius (delta / (Fintype.card ι : ℝ)) n := by
    unfold concRadius
    refine Real.sqrt_pos.mpr (div_pos ?_ (by positivity))
    exact Real.log_pos (by
      rw [lt_div_iff₀ (div_pos hd1 hc), one_mul]
      exact hlt)
  have hconf := finite_family_upper_confidence p hp X hX hn _ hrpos
  have hbudget : (Fintype.card ι : ℝ) * concConfidence
      (concRadius (delta / (Fintype.card ι : ℝ)) n) n ≤ delta := by
    have h2 := mul_le_mul_of_nonneg_left hdv hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at h2
    exact h2
  calc 1 - delta ≤ 1 - (Fintype.card ι : ℝ) * concConfidence
        (concRadius (delta / (Fintype.card ι : ℝ)) n) n := by
          refine le_of_eq_of_le rfl ?_
          rw [sub_le_sub_iff_left]
          exact hbudget
    _ ≤ prodPq p (fun ω => ∀ k,
        populationMean p (X k) ≤ empiricalMean (X k) ω +
          concRadius (delta / (Fintype.card ι : ℝ)) n) := by
          exact hconf

/-- следствие о зазоре (идентификация argmax на конечном классе): на
одновременном двустороннем событии из `finite_family_abs_error_confidence`
если зазор эмпирического победителя `best` над каждой другой
гипотезой не меньше `2 * eps`, то `best` — ИСТИННАЯ лучшая по популяции
гипотеза: популяционный loss `best` ≤ популяционному loss каждого `k`.
Стандартная идентификация на конечном классе (неформальное условие "зазор > 2·радиус";
нестрогая форма `≤` здесь его покрывает). -/
theorem finite_class_pl_margin_argmax {n : ℕ} {ι : Type} [Fintype ι]
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : ι → Fin n → V → ℝ) (hX : ∀ k i v, 0 ≤ X k i v ∧ X k i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) (best : ι)
    (hmargin : ∀ ω k,
      2 * eps ≤ empiricalMean (X k) ω - empiricalMean (X best) ω) :
    1 - 2 * (Fintype.card ι : ℝ) * Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤
      prodPq p (fun ω => ∀ k,
        populationMean p (X best) ≤ populationMean p (X k)) := by
  refine le_trans (finite_family_abs_error_confidence p hp X hX hn eps heps) ?_
  apply prodPq_mono p hp
  intro ω hω k
  by_cases hk : k = best
  · subst hk
    exact le_refl _
  · have hb := abs_le.mp (hω best)
    have hkk := abs_le.mp (hω k)
    have hm := hmargin ω k
    have h1 : populationMean p (X best) - empiricalMean (X best) ω ≤ eps := hb.2
    have h2 : empiricalMean (X k) ω - populationMean p (X k) ≤ eps := by
      have := hkk.1
      linarith
    linarith

/-! ## Уровень 1: точная корректность через независимый валидатор -/

section Solver

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- ГЛАВНАЯ УРОВНЯ 1 (точная корректность, без энергии): любое ПРИНЯТОЕ
решение решателя с обучаемой энергией — приём идёт через
независимый сертификат `CRAMAcceptedSolution`, никогда через
энергию — сохраняет каждую данную клетку И в сертификате, И НА
ДОСКЕ и удовлетворяет каждому ограничению на доске.  Корректность не
зависит ни от какой оценки обобщения: формулировка по построению не
упоминает ни выборку, ни энергию. -/
theorem learned_solver_correctness_exact {B : ι → α → ℝ}
    {K : ι → ι → α → α → ℝ} {C : ι → α → Prop} {s : CRAMState ι α}
    (sol : CRAMAcceptedSolution B K C s) :
    (∀ i a, s.problem.givens i = some a →
        sol.cert.y i = a ∧ s.board i = a) ∧
      ∀ i, C i (s.board i) := by
  constructor
  · intro i a h
    exact ⟨sol.cert.preserves_givens i a h,
      (sol.board_agrees i).symm.trans (sol.cert.preserves_givens i a h)⟩
  · intro i
    have hci := sol.cert.satisfies_constraints i
    exact sol.board_agrees i ▸ hci

/-- КАРАНТИН (двухуровневое разделение, сторона сбоя): даже на
ДОПОЛНЕНИИ события равномерной сходимости из `finite_class_pl_uniform`
каждое принятое решение ВСЁ РАВНО валидно.  Долг обобщения ограничен
эффективностью (как часто поиск успешен, насколько точна необязательная оценка
энергии), но не корректностью. -/
theorem accepted_solution_valid_of_generalization_failure
    {n : ℕ} {V : Type} [Fintype V] [Nonempty V] {ι : Type}
    [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : ι → Fin n → V → ℝ) (hX : ∀ k i v, 0 ≤ X k i v ∧ X k i v ≤ 1)
    (hn : 0 < n) {delta : ℝ} (hd1 : 0 < delta) (hd2 : delta < 1)
    (hcard : 0 < Fintype.card ι)
    (hfail : ¬ (1 - delta ≤ prodPq p (fun ω => ∀ k,
      populationMean p (X k) ≤ empiricalMean (X k) ω +
        concRadius (delta / (Fintype.card ι : ℝ)) n)))
    {B : ι → α → ℝ} {K : ι → ι → α → α → ℝ} {C : ι → α → Prop}
    {s : CRAMState ι α}
    (sol : CRAMAcceptedSolution B K C s) :
    (∀ i a, s.problem.givens i = some a →
        sol.cert.y i = a ∧ s.board i = a) ∧
      ∀ i, C i (s.board i) :=
  learned_solver_correctness_exact sol

end Solver

/-! ## Числовой якорь -/

/-- числовой якорь: при `m = 1000` выборках, размере класса `|ι| = 10`,
`δ = 0.05` бюджет на класс равен `δ/|ι| = 0.005`, а радиус равен
`concRadius 0.005 1000 = sqrt (log 200 / 2000) ≈ 0.0515` (float, только
для ориентации).  ДОКАЗАННАЯ оценка — честная свободная форма
`≤ 1/15 ≈ 0.0667` через `log 200 ≤ 8` (так как `200 ≤ 2 ^ 8 ≤ e ^ 8`,
по `2 = 1 + 1 ≤ exp 1`). -/
theorem concRadius_anchor_315 :
    concRadius (0.05 / 10) 1000 ≤ 1 / 15 := by
  have h200 : (1:ℝ) / (0.05 / 10) = 200 := by norm_num
  have hlog : Real.log 200 ≤ 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc 200 ≤ (2:ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 :=
          pow_le_pow_left₀ (by norm_num)
            (le_trans (by rw [add_comm]; norm_num) (Real.add_one_le_exp 1)) 8
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have hnum : Real.log (1 / (0.05 / 10)) / (2 * (1000 : ℝ)) ≤ (1 / 15) ^ 2 := by
    have hdiv : Real.log 200 / (2 * (1000 : ℝ)) ≤ (1 / 15) ^ 2 := by
      have h8 : (8:ℝ) / (2 * 1000) ≤ (1 / 15) ^ 2 := by norm_num
      calc Real.log 200 / (2 * (1000 : ℝ))
          ≤ 8 / (2 * (1000 : ℝ)) :=
            div_le_div_of_nonneg_right hlog (by norm_num)
        _ ≤ (1 / 15) ^ 2 := h8
    rw [h200]
    exact hdiv
  unfold concRadius
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1 / 15)]
  exact Real.sqrt_le_sqrt hnum

end Hagi.Model.EnergyReasoning

