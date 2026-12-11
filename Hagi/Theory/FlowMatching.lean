/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Semantics.Split
import Hagi.Probability.Freedman
import Hagi.Theory.CEChain

/-!
# Сертифицированный мост к дискретному Flow Matching

Мост между Conditional Flow Matching (Lipman et al.,
Flow Matching for Generative Modeling) и сертифицированным
стеком обучения этого репозитория — ЧЕСТНОЕ ДИСКРЕТНОЕ ядро,
без выходов в непрерывное время:

* условный путь и векторное поле OT (уравнения статьи для
  `μ_t = t·x₁`, `σ_t = 1 − (1 − σ_min)·t`): `cfmPsi` (аффинная
  интерполяция `ψ_t`), `cfmOtField` (условное векторное поле OT в замкнутой
  форме, дробь статьи с тем же знаменателем `σ_t`);
* дискретная цель CFM `cfmLoss`: конечное (`Fintype`) ожидание
  (`pmfMean`, связыватель шума на конечном Ω — гауссов априор
  НЕ строится, его несёт любой `PMF Ω`) квадрата разности —
  loss на выборке `cfmSampleLoss` — по конечной временной сетке,
  распределению данных и распределению шума;
* конкретизация на стороне цели: `cfmSampleLoss` — ЭТО
  `Hagi.Semantics.sqDiffObjective`, вычисленная на предсказании
  скорости `v t (ψ_t x₀)` против цели — поля OT; мост
  `cfmSampleLoss_eq_sqDiff` дефиниционален;
* мост несмещённости `cfm_expected_diff` (вместе с
  `cfmLoss_nested`, законом полного ожидания через `pmfMean_bind`):
  оценатор РАЗНОСТИ loss на выборке по условию несмещён —
  дискретный аналог РОЛИ теоремы статьи (равенство целей CFM и FM
  с точностью до константы, не зависящей от θ; значит градиенты
  равны);
* сертифицированный микропоход FM `cfmLinStep`: линеаризованный
  параметр скорости (постоянное поле) несёт структуру
  `Hagi.Theory.CEChain.UniversalSafeStep`, чей закон мажоранты —
  РАВЕНСТВО, поэтому `cfm_lin_descent` конкретизирует
  универсальный сертифицированный спуск, а `cfm_lin_safe_step_zero`
  показывает, что универсальный безопасный размер шага `A / (2 * C)`
  доводит loss на выборке ровно до нуля (попадает в поле OT за сертифицированный шаг).

## Пределы

- Непрерывная теория CNF / уравнения неразрывности и равенство
  статьи `L_CFM = L_FM` (её теорема о маргинальных векторных
  полях) здесь НЕ формализованы: ни одно утверждение их не заявляет.
  Утверждение о несмещённости ниже — конечное (`Fintype`) вычисление.
- Гауссово сэмплирование — связыватель: шум живёт на конечном `Ω`
  с `PMF Ω`; гауссова мера не строится.
- Существование маргинального VF постулируется рамкой и не доказывается.
- Выпуклость по параметру скорости верна лишь в линеаризованной
  конкретизации `cfmLinStep` (квадратичный loss); утверждения о
  выпуклости по `v` в общем виде нет.
- `cfmOtField` делит на `cfmSigma`; режим самой статьи держит
  знаменатель положительным, и ни одна теорема здесь не зависит
  от знака частного.

## О прямолинейности (пути OT ↔ слежение с нулевым сносом)

Условный путь OT `cfmPsi` аффинен по `t`, поэтому его
условное векторное поле ПОСТОЯННО вдоль пути — дискретная тень
обсуждения прямолинейности в статье. В рамке слежения
`Hagi.Theory.OnlinePL` прямой путь — режим нулевого сноса:
цель не движется, рекурсия слежения сжимается без радиуса
стационарного режима. Это задокументированная аналогия,
а не теорема.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.FlowMatching

open Hagi.Probability (pmfMean pmfMean_bind pmfMean_map pmfMean_sub
  pmfMean_congr PMF.uniformOfFinset)
open scoped BigOperators

/-! ## Условный путь и векторное поле OT -/

variable {V : Type} [Fintype V] [Nonempty V]

/-- Знаменатель расписания OT `σ_t = 1 − (1 − σ_min) · t`
(уравнение статьи для `σ_t(x)` пути OT). -/
def cfmSigma (σmin t : ℝ) : ℝ := 1 - (1 - σmin) * t

/-- Условный путь OT `ψ_t(x₀) = σ_t · x₀ + t · x₁` (уравнение
статьи: `ψ_t(x) = (1 − (1 − σ_min) t) x + t x₁`): аффинная
интерполяция от шума `x₀` к данным `x₁`. -/
def cfmPsi (σmin t : ℝ) (x0 x1 : V → ℝ) : V → ℝ :=
  fun i => cfmSigma σmin t * x0 i + t * x1 i

/-- Условное векторное поле OT в замкнутой форме (уравнение статьи:
`u_t(x | x₁) = (x₁ − (1 − σ_min) x) / (1 − (1 − σ_min) t)`) как
поле над словарём `V`. Знаменатель — `cfmSigma`; о делении см.
пределы модуля. -/
noncomputable def cfmOtField (σmin t : ℝ) (x0 x1 : V → ℝ) : V → ℝ :=
  fun i => (x1 i - (1 - σmin) * x0 i) / cfmSigma σmin t

/-! ## Loss на выборке как конкретизация ObjectiveSpec -/

/-- Loss CFM на выборке: квадрат разности между предсказанием
скорости `v t (ψ_t x₀)` и целью — условным полем OT.
Дефинициональный мост: это ЦЕЛЬ
`Hagi.Semantics.sqDiffObjective`, вычисленная на предсказании и
цели — см. `cfmSampleLoss_eq_sqDiff`. -/
noncomputable def cfmSampleLoss (σmin t : ℝ)
    (v : ℝ → (V → ℝ) → (V → ℝ)) (x0 x1 : V → ℝ) : ℝ :=
  Hagi.Semantics.sqDiffObjective.loss (v t (cfmPsi σmin t x0 x1))
    (cfmOtField σmin t x0 x1)

omit [Nonempty V] in
/-- Закон нижней грани переносится со стороны цели: loss на выборке
неотрицателен. -/
theorem cfmSampleLoss_nonneg (σmin t : ℝ)
    (v : ℝ → (V → ℝ) → (V → ℝ)) (x0 x1 : V → ℝ) :
    0 ≤ cfmSampleLoss σmin t v x0 x1 :=
  Hagi.Semantics.sqDiffObjective.loss_nonneg _ _

omit [Nonempty V] in
/-- Дефинициональный мост к стороне цели: loss CFM на выборке —
это `Hagi.Semantics.sqDiffObjective` на паре
(предсказание скорости в интерполированной точке, цель — поле OT). -/
theorem cfmSampleLoss_eq_sqDiff (σmin t : ℝ)
    (v : ℝ → (V → ℝ) → (V → ℝ)) (x0 x1 : V → ℝ) :
    cfmSampleLoss σmin t v x0 x1
      = Hagi.Semantics.sqDiffObjective.loss
          (v t (cfmPsi σmin t x0 x1)) (cfmOtField σmin t x0 x1) :=
  rfl

/-! ## Дискретная цель CFM: ожидание на конечной сетке -/

section Objective
variable {D Ω : Type} [Fintype D] [Fintype Ω]

/-- Совместное распределение сэмплирования дискретной цели CFM:
равномерный закон на конечной временной сетке `Fin m`, закон данных `q`
и закон шума `p` (конечное `Ω` — связыватель гауссова априорного распределения). -/
noncomputable def cfmJoint (m : ℕ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (q : PMF D) (p : PMF Ω) : PMF (Fin m × D × Ω) :=
  (PMF.uniformOfFinset (Finset.univ : Finset (Fin m)) hm).bind fun j =>
    q.bind fun d => p.map fun ω => (j, d, ω)

/-- Дискретная цель CFM: `pmfMean` loss на выборке
по совместному закону. Данные `x₁` и поле шума `x₀` —
детерминированные функции своих конечных пространств выборки (шаблон
конечного Ω из `Hagi.Probability.FreedmanTwoSided`). -/
noncomputable def cfmLoss (m : ℕ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) (σmin : ℝ)
    (T : Fin m → ℝ) (q : PMF D) (p : PMF Ω) (n : Ω → V → ℝ)
    (x1 : D → V → ℝ) (v : ℝ → (V → ℝ) → (V → ℝ)) : ℝ :=
  pmfMean (cfmJoint m hm q p) fun s =>
    cfmSampleLoss σmin (T s.1) v (n s.2.2) (x1 s.2.1)

omit [Nonempty V] in
/-- Закон полного ожидания в форме CFM: совместная цель
раскладывается во вложенные условные ожидания по временной сетке,
закону данных и закону шума (`pmfMean_bind`, `pmfMean_map`). -/
theorem cfmLoss_nested (m : ℕ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) (σmin : ℝ)
    (T : Fin m → ℝ) (q : PMF D) (p : PMF Ω) (n : Ω → V → ℝ)
    (x1 : D → V → ℝ) (v : ℝ → (V → ℝ) → (V → ℝ)) :
    cfmLoss m hm σmin T q p n x1 v
      = pmfMean (PMF.uniformOfFinset (Finset.univ : Finset (Fin m)) hm)
          fun j => pmfMean q fun d =>
            pmfMean p fun ω => cfmSampleLoss σmin (T j) v (n ω) (x1 d) := by
  simp only [cfmLoss, cfmJoint, pmfMean_bind, pmfMean_map]

omit [Nonempty V] in
/-- Мост несмещённости — честный дискретный аналог
РОЛИ теоремы CFM/FM статьи (там две цели совпадают с точностью до
константы, не зависящей от θ, значит их градиенты равны, и
условный оценатор на выборке несмещён). Здесь, в конечном контуре
`Fintype`: ожидание оценатора РАЗНОСТИ loss на выборке равно
разности целей (`pmfMean_sub`), поэтому минимизация условного
(посэмплового) критерия и минимизация совместной цели выбирают
одно и то же поле. Сама непрерывная теорема НЕ формализована
(раздел Limits). -/
theorem cfm_expected_diff (m : ℕ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) (σmin : ℝ)
    (T : Fin m → ℝ) (q : PMF D) (p : PMF Ω) (n : Ω → V → ℝ)
    (x1 : D → V → ℝ) (v w : ℝ → (V → ℝ) → (V → ℝ)) :
    pmfMean (cfmJoint m hm q p) (fun s =>
      cfmSampleLoss σmin (T s.1) v (n s.2.2) (x1 s.2.1)
        - cfmSampleLoss σmin (T s.1) w (n s.2.2) (x1 s.2.1))
      = cfmLoss m hm σmin T q p n x1 v
        - cfmLoss m hm σmin T q p n x1 w :=
  pmfMean_sub _ _ _

end Objective

/-! ## Сертифицированный микропоход: линеаризованное VF как UniversalSafeStep -/

omit [Nonempty V] in
/-- РАВЕНСТВО мажоранты на одной выборке для линеаризованного параметра
скорости: при постоянном поле `v ≡ θ` loss CFM на выборке
квадратичен по `θ`, и градиентный шаг `θ − η · ∇` удовлетворяет
мажоранте `L(step) = L − η·A + η²·C` с `A = C = 4·∑(θ − u)²` как
тождество (выпуклость верна точно в этой конкретизации — область
утверждения о выпуклости здесь задаёт раздел Limits). -/
theorem cfmLin_majorizer_eq (σmin t : ℝ) (x0 x1 θ : V → ℝ) (η : ℝ) :
    cfmSampleLoss σmin t
        (fun _ _ i => θ i - η * (2 * (θ i - cfmOtField σmin t x0 x1 i))) x0 x1
    = cfmSampleLoss σmin t (fun _ _ => θ) x0 x1
        - η * (4 * ∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2)
        + η ^ 2 * (4 * ∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2) := by
  unfold cfmSampleLoss Hagi.Semantics.sqDiffObjective
  have key : ∀ i : V,
      (θ i - η * (2 * (θ i - cfmOtField σmin t x0 x1 i))
          - cfmOtField σmin t x0 x1 i) ^ 2
        = (θ i - cfmOtField σmin t x0 x1 i) ^ 2
            - η * (4 * (θ i - cfmOtField σmin t x0 x1 i) ^ 2)
            + η ^ 2 * (4 * (θ i - cfmOtField σmin t x0 x1 i) ^ 2) :=
    fun i => by ring
  calc ∑ i, (θ i - η * (2 * (θ i - cfmOtField σmin t x0 x1 i))
        - cfmOtField σmin t x0 x1 i) ^ 2
      = ∑ i, ((θ i - cfmOtField σmin t x0 x1 i) ^ 2
            - η * (4 * (θ i - cfmOtField σmin t x0 x1 i) ^ 2)
            + η ^ 2 * (4 * (θ i - cfmOtField σmin t x0 x1 i) ^ 2)) :=
        Finset.sum_congr rfl fun i _ => key i
    _ = (∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2)
            - η * (4 * ∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2)
            + η ^ 2 * (4 * ∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [Finset.mul_sum]

/-- Сертифицированный микропоход FM: линеаризованный (постоянное поле)
параметр скорости `θ` как `Hagi.Theory.CEChain.UniversalSafeStep`
 на ОДНОЙ выборке — форма микропохода TT-CAT, способная двигать
обучение FM. Согласование и кривизна совпадают (`A = C = 4‖θ −
u‖²`), и закон мажоранты — равенство
`cfmLin_majorizer_eq`. -/
noncomputable def cfmLinStep (σmin t : ℝ) (x0 x1 : V → ℝ) :
    Hagi.Theory.CEChain.UniversalSafeStep (V → ℝ) where
  loss θ := cfmSampleLoss σmin t (fun _ _ => θ) x0 x1
  step θ η := fun i =>
    θ i - η * (2 * (θ i - cfmOtField σmin t x0 x1 i))
  alignment θ := 4 * ∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2
  curvature θ := 4 * ∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2
  alignment_nonneg θ := by positivity
  curvature_nonneg θ := by positivity
  majorizes θ η _ := le_of_eq (cfmLin_majorizer_eq σmin t x0 x1 θ η)

omit [Nonempty V] in
/-- Сертифицированный спуск в форме FM (цепочка): универсальная
теорема безопасного шага из `Hagi.Theory.CEChain` дословно
применима к линеаризованному параметру скорости — при положительной
кривизне безопасный шаг уменьшает loss CFM на выборке не менее чем
на сертифицированный спуск `A ^ 2 / (4 * C)`. -/
theorem cfm_lin_descent (σmin t : ℝ) (x0 x1 θ : V → ℝ)
    (hC : 0 < (cfmLinStep σmin t x0 x1).curvature θ) :
    (cfmLinStep σmin t x0 x1).loss
        ((cfmLinStep σmin t x0 x1).step θ
          (Hagi.Theory.CEChain.universalStepSize (cfmLinStep σmin t x0 x1) θ))
      ≤ (cfmLinStep σmin t x0 x1).loss θ
        - Hagi.Theory.CEChain.universalDrop (cfmLinStep σmin t x0 x1) θ :=
  Hagi.Theory.CEChain.universal_descent _ θ hC

omit [Nonempty V] in
/-- Сертифицированный микроцикл на одной выборке замыкается точно:
при ненулевой ошибке универсальный безопасный размер шага `A / (2 * C) = 1 / 2`,
и шаг `θ − (1/2) · 2 (θ − u)` попадает в само поле OT `u`,
поэтому loss CFM на выборке после безопасного шага — НОЛЬ. Одна
выборка, конкретизация постоянным полем (раздел Limits) — не утверждение
о полной динамике обучения FM. -/
theorem cfm_lin_safe_step_zero (σmin t : ℝ) (x0 x1 θ : V → ℝ)
    (hE : ∑ i, (θ i - cfmOtField σmin t x0 x1 i) ^ 2 ≠ 0) :
    (cfmLinStep σmin t x0 x1).loss
      ((cfmLinStep σmin t x0 x1).step θ
        (Hagi.Theory.CEChain.universalStepSize (cfmLinStep σmin t x0 x1) θ))
      = 0 := by
  have hhalf : Hagi.Theory.CEChain.universalStepSize
      (cfmLinStep σmin t x0 x1) θ = 1 / 2 := by
    simp only [Hagi.Theory.CEChain.universalStepSize, cfmLinStep]
    field_simp
  rw [hhalf]
  unfold cfmLinStep cfmSampleLoss Hagi.Semantics.sqDiffObjective
  have hstep : ∀ i : V,
      θ i - (1 / 2) * (2 * (θ i - cfmOtField σmin t x0 x1 i))
        = cfmOtField σmin t x0 x1 i := fun i => by ring
  simp only [hstep]
  simp

end Hagi.Theory.FlowMatching
