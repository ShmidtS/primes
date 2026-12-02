import Hagi.Probability.FiniteLogScore

/-!
# TotalCorrelationGap — закон сохранения сложности блоковой дистилляции

Одношаговая дистилляция блока `(X, Y)` (два элемента блока; общий блок `B` — индукция
по цепному правилу) в независимый предиктор `q(x, y) = q_X(x)·q_Y(y)` с маргиналами
учителя `p_X, p_Y` платит точный зазор:
`CE_indep − CE_joint = KL(p_{XY} ‖ p_X ⊗ p_Y) = I(X; Y) = Σ_x p_X(x)·KL(p(·|x) ‖ p_Y) ≥ 0`,
и зазор равен нулю **тогда и только тогда**, когда элементы блока условно независимы.
Это «Стена 1» иерархической дистилляции 0D → 1D → …: без латента `z`, обнуляющего
`I(X_j; X_{<j} | past, z)`, однопроходная дистилляция блока не может быть безубыточной.
-/

set_option relaxedAutoImplicit false
set_option linter.style.header false

namespace Hagi.Probability.TotalCorrelationGap

open Finset
open Hagi.Prelude Hagi.Probability.FiniteJointLogScore Hagi.Probability.FiniteLogScore

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]

/-- Независимый предиктор с маргиналами `p`: `p_X(x)·p_Y(y)`. -/
noncomputable def indepProd (p : X × Y → ℝ) : X × Y → ℝ :=
  fun z => leftMarginal p z.1 * leftMarginal (fun z => p (z.2, z.1)) z.2

/-- Правый маргинал `p` через перестановку пары. -/
noncomputable def rightMarginal (p : X × Y → ℝ) : Y → ℝ :=
  leftMarginal (fun z : Y × X => p (z.2, z.1))

omit [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] in
theorem indepProd_def (p : X × Y → ℝ) (x : X) (y : Y) :
    indepProd p (x, y) = leftMarginal p x * rightMarginal p y := rfl

section Lemmas

variable (p : X × Y → ℝ)

/-- Посылки: `p` — строго положительное распределение на `X × Y`. -/
def JointPMF (p : X × Y → ℝ) : Prop := (∀ z, 0 < p z) ∧ (∑ z, p z = 1)

omit [Fintype X] [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] in
theorem lM_nonneg (hp : ∀ z, 0 ≤ p z) (x : X) : 0 ≤ leftMarginal p x :=
  Finset.sum_nonneg fun y _ => hp (x, y)

omit [Nonempty X] [DecidableEq X] [DecidableEq Y] in
theorem lM_pos (hp : JointPMF p) (x : X) : 0 < leftMarginal p x := by
  have : (0 : ℝ) < ∑ y, p (x, y) := Finset.sum_pos (fun y _ => hp.1 (x, y)) Finset.univ_nonempty
  exact this

omit [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] in
theorem lM_sum (hp : JointPMF p) : ∑ x, leftMarginal p x = 1 :=
  (Fintype.sum_prod_type p).symm.trans hp.2

omit [Nonempty Y] [DecidableEq X] [DecidableEq Y] in
theorem rM_pos (hp : JointPMF p) (y : Y) : 0 < rightMarginal p y := by
  show (0 : ℝ) < ∑ x, p (x, y)
  exact Finset.sum_pos (fun x _ => hp.1 (x, y)) Finset.univ_nonempty

omit [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] in
theorem rM_sum (hp : JointPMF p) : ∑ y, rightMarginal p y = 1 := by
  show (∑ y, ∑ x, p (x, y)) = 1
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type p).symm.trans hp.2

omit [Nonempty X] [DecidableEq X] [DecidableEq Y] in
theorem lM_pmf (hp : JointPMF p) : KLSupported (leftMarginal p) (leftMarginal p) :=
  ⟨lM_nonneg (X := X) (Y := Y) p (fun z => (hp.1 z).le), lM_sum p hp, lM_pos p hp, lM_sum p hp⟩

omit [Nonempty Y] [DecidableEq X] [DecidableEq Y] in
theorem rM_pmf (hp : JointPMF p) : KLSupported (rightMarginal p) (rightMarginal p) :=
  ⟨lM_nonneg _ (fun z => (fun z => (hp.1 z).le) (z.2, z.1)), rM_sum p hp, rM_pos p hp, rM_sum p hp⟩

omit [Nonempty X] [DecidableEq X] [DecidableEq Y] in
theorem cond_eq (hp : JointPMF p) (x : X) (y : Y) : conditionalRow p x y = p (x, y) / leftMarginal p x := by
  simp only [conditionalRow, if_pos (lM_pos p ‹_› x)]

omit [Nonempty X] [DecidableEq X] [DecidableEq Y] in
theorem cond_pmf (hp : JointPMF p) (x : X) : KLSupported (conditionalRow p x) (conditionalRow p x) := by
  have hx := lM_pos p hp x
  have hsum : (∑ y : Y, p (x, y)) / leftMarginal p x = (∑ y : Y, p (x, y) / leftMarginal p x) := by
    rw [Finset.sum_div]
  refine ⟨fun y => by rw [cond_eq p hp x y]; exact div_nonneg (hp.1 _).le (lM_pos p hp x).le, ?_,
    fun y => by rw [cond_eq p hp x y]; exact div_pos (hp.1 _) (lM_pos p hp x), ?_⟩
  · simp only [cond_eq p hp x]
    rw [← hsum]
    show (∑ y : Y, p (x, y)) / (∑ y : Y, p (x, y)) = 1
    exact div_self hx.ne'
  · simp only [cond_eq p hp x]
    rw [← hsum]
    show (∑ y : Y, p (x, y)) / (∑ y : Y, p (x, y)) = 1
    exact div_self hx.ne'
omit [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] in
theorem leftMarginal_indepProd (hp : JointPMF p) :
    leftMarginal (indepProd p) = leftMarginal p := by
  funext x
  show (∑ y : Y, leftMarginal p x * rightMarginal p y) = ∑ y : Y, p (x, y)
  rw [← Finset.mul_sum, rM_sum p hp, mul_one]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem indep_pmf (hp : JointPMF p) : KLSupported (indepProd p) (indepProd p) := by
  have h' : (∑ z : X × Y, indepProd p z) = (∑ x, leftMarginal p x) * (∑ y, rightMarginal p y) := by
    rw [Fintype.sum_prod_type (α₁ := X) (α₂ := Y), Finset.sum_mul_sum]
    rfl
  refine ⟨fun z => mul_nonneg (lM_nonneg (X := X) (Y := Y) p (fun z => (hp.1 z).le) _) (lM_nonneg (X := Y) (Y := X) _ (fun z => (hp.1 (z.2, z.1)).le) _), ?_,
    fun z => mul_pos (lM_pos p hp _) (rM_pos p hp _), ?_⟩
  · rw [h', lM_sum p hp, rM_sum p hp, one_mul]
  · rw [h', lM_sum p hp, rM_sum p hp, one_mul]

end Lemmas

section Gap

variable (p : X × Y → ℝ)


omit [Nonempty X] [DecidableEq X] [DecidableEq Y] in
theorem condRow_indepProd (hp : JointPMF p) (x : X) (y : Y) :
    conditionalRow (indepProd p) x y = rightMarginal p y := by
  have hx : 0 < leftMarginal (indepProd p) x := by
    rw [leftMarginal_indepProd p hp]; exact lM_pos p hp x
  rw [conditionalRow, if_pos hx, indepProd, leftMarginal_indepProd p hp]
  show leftMarginal p x * rightMarginal p y / leftMarginal p x = rightMarginal p y
  exact mul_div_cancel_left₀ (rightMarginal p y) (lM_pos p hp x).ne'

omit [DecidableEq X] [DecidableEq Y] in
/-- **Зазор независимой дистилляции — это взаимная информация**:
`CE(p, p_X ⊗ p_Y) − CE(p, p) = Σ_x p_X(x)·KL(p(·|x) ‖ p_Y)`. -/
theorem indep_gap_eq_mutual (hp : JointPMF p) :
    ceDef p (indepProd p) - ceDef p p
      = ∑ x, leftMarginal p x * klDef (conditionalRow p x) (rightMarginal p) := by
  have hchain_q := ceDef_chain (X := X) (Y := Y) p (indepProd p) (fun z => (hp.1 z).le)
    (fun z _ => mul_pos (lM_pos p hp _) (rM_pos p hp _))
    (fun x _ => by rw [leftMarginal_indepProd p hp]; exact lM_pos p hp x)
  have hchain_p := ceDef_chain (X := X) (Y := Y) p p (fun z => (hp.1 z).le) (fun z _ => hp.1 _) (fun x _ => lM_pos p hp x)
  rw [hchain_q, hchain_p, leftMarginal_indepProd p hp]
  have hz : ceDef (leftMarginal p) (leftMarginal p)
      + ∑ x, leftMarginal p x * ceDef (conditionalRow p x) (conditionalRow (indepProd p) x)
      - (ceDef (leftMarginal p) (leftMarginal p)
      + ∑ x, leftMarginal p x * ceDef (conditionalRow p x) (conditionalRow p x))
      = (∑ x, leftMarginal p x * ceDef (conditionalRow p x) (conditionalRow (indepProd p) x))
        - ∑ x, leftMarginal p x * ceDef (conditionalRow p x) (conditionalRow p x) := by ring
  rw [hz]
  have hterm : ∀ x, leftMarginal p x * ceDef (conditionalRow p x) (conditionalRow (indepProd p) x)
      - leftMarginal p x * ceDef (conditionalRow p x) (conditionalRow p x)
      = leftMarginal p x * klDef (conditionalRow p x) (rightMarginal p) := by
    intro x
    have hcond : ∀ y, conditionalRow (indepProd p) x y = rightMarginal p y := condRow_indepProd p hp x
    have hce : ceDef (conditionalRow p x) (conditionalRow (indepProd p) x)
        = ceDef (conditionalRow p x) (rightMarginal p) := by
      unfold ceDef
      congr 1
      exact Finset.sum_congr rfl fun y _ => by rw [hcond y]
    rw [hce, ← mul_sub]
    rw [klDef_eq_ceDef_sub (conditionalRow p x) (rightMarginal p) (fun y => (rM_pos p hp y).ne')]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => hterm x)

omit [DecidableEq X] [DecidableEq Y] in
/-- **Зазор — это KL(joint ‖ indep)**, значит неотрицателен. -/
theorem indep_gap_nonneg (hp : JointPMF p) :
    0 ≤ ceDef p (indepProd p) - ceDef p p := by
  rw [indep_gap_eq_mutual p hp]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (lM_nonneg (X := X) (Y := Y) p (fun z => (hp.1 z).le) x)
    (klDef_nonneg_of_support _ _ (cond_pmf p hp x).1 (rM_pmf p hp).1
      (cond_pmf p hp x).2.1 (rM_pmf p hp).2.1 (fun y _ => (rM_pmf p hp).2.2.1 y))

omit [DecidableEq X] [DecidableEq Y] in
/-- **Безубыточность ⇔ независимость**: зазор нулевой тогда и только тогда, когда
`p(x,y) = p_X(x)·p_Y(y)` для всех `x, y` (для строго положительного `p`). -/
theorem indep_gap_eq_zero_iff_indep (hp : JointPMF p) :
    ceDef p (indepProd p) - ceDef p p = 0 ↔ ∀ z, p z = indepProd p z := by
  constructor
  · intro h0
    rw [indep_gap_eq_mutual p hp] at h0
    have hsum : (∑ x, leftMarginal p x * klDef (conditionalRow p x) (rightMarginal p)) = 0 := h0
    have hterm : ∀ x, leftMarginal p x * klDef (conditionalRow p x) (rightMarginal p) = 0 := by
      intro x
      have hnn : ∀ x ∈ Finset.univ, 0 ≤ leftMarginal p x * klDef (conditionalRow p x) (rightMarginal p) :=
        fun x _ => mul_nonneg (lM_nonneg (X := X) (Y := Y) p (fun z => (hp.1 z).le) x)
          (klDef_nonneg_of_support _ _ (cond_pmf p hp x).1 (rM_pmf p hp).1
            (cond_pmf p hp x).2.1 (rM_pmf p hp).2.1 (fun y _ => (rM_pmf p hp).2.2.1 y))
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum x (Finset.mem_univ x)
    intro z
    have hx : klDef (conditionalRow p z.1) (rightMarginal p) = 0 :=
      (mul_eq_zero.mp (hterm z.1)).resolve_left (lM_pos p hp z.1).ne'
    have hrow : conditionalRow p z.1 = rightMarginal p :=
      ((klDef_eq_zero_iff_of_support _ _ (cond_pmf p hp z.1).1 (rM_pmf p hp).1
        (cond_pmf p hp z.1).2.1 (rM_pmf p hp).2.1 (fun y _ => (rM_pmf p hp).2.2.1 y)).mp hx).symm
    have hrow' := congrFun hrow z.2
    rw [cond_eq p hp z.1 z.2] at hrow'
    show p (z.1, z.2) = leftMarginal p z.1 * rightMarginal p z.2
    rw [mul_comm]
    exact ((div_eq_iff (lM_pos p hp z.1).ne').mp hrow')
  · intro h
    have hi : p = indepProd p := funext h
    rw [← hi, sub_self]

end Gap

section Latent

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Условное совместное распределение `(X, Y) | Z = z`. -/
noncomputable def condJoint (p : X × Y × Z → ℝ) (z : Z) : X × Y → ℝ :=
  fun w => p (w.1, w.2, z) / ∑ u : X × Y, p (u.1, u.2, z)

/-- **Латент не обнуляет зазор бесплатно**: при фиксированном `z` зазор независимого
предиктора равен `I(X; Y | Z = z) ≥ 0`; усреднённый по `z` зазор — это `I(X; Y | Z)`,
и латент полезен ровно настолько, насколько уменьшает условную взаимную информацию. -/
theorem indep_gap_cond (p : X × Y × Z → ℝ) (hp : ∀ w, 0 < p w) (z : Z) :
    ceDef (condJoint p z) (indepProd (condJoint p z)) - ceDef (condJoint p z) (condJoint p z)
      = ∑ x, leftMarginal (condJoint p z) x
          * klDef (conditionalRow (condJoint p z) x) (rightMarginal (condJoint p z)) := by
  have hz : (0 : ℝ) < ∑ u : X × Y, p (u.1, u.2, z) := Finset.sum_pos (fun u _ => hp _) Finset.univ_nonempty
  have hj : JointPMF (condJoint p z) := by
    refine ⟨?_, ?_⟩
    · intro w
      show 0 < p (w.1, w.2, z) / ∑ u : X × Y, p (u.1, u.2, z)
      exact div_pos (hp (w.1, w.2, z)) hz
    unfold condJoint
    rw [← Finset.sum_div, div_self hz.ne']
  exact indep_gap_eq_mutual (condJoint p z) hj

/-- Средний по латенту зазор — неотрицательная взвешенная сумма условных взаимных информаций. -/
theorem indep_gap_cond_nonneg (p : X × Y × Z → ℝ) (hp : ∀ w, 0 < p w) :
    0 ≤ ∑ z, (∑ u : X × Y, p (u.1, u.2, z)) *
      (ceDef (condJoint p z) (indepProd (condJoint p z)) - ceDef (condJoint p z) (condJoint p z)) := by
  refine Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun u _ => (hp (u.1, u.2, z)).le) ?_
  have hz : (0 : ℝ) < ∑ u : X × Y, p (u.1, u.2, z) := Finset.sum_pos (fun u _ => hp _) Finset.univ_nonempty
  have hj : JointPMF (condJoint p z) := by
    refine ⟨?_, ?_⟩
    · intro w
      show 0 < p (w.1, w.2, z) / ∑ u : X × Y, p (u.1, u.2, z)
      exact div_pos (hp (w.1, w.2, z)) hz
    unfold condJoint
    rw [← Finset.sum_div, div_self hz.ne']
  exact indep_gap_nonneg (condJoint p z) hj

end Latent

section Uniform

variable (p : X × Y → ℝ)

/-- Условное распределение `X | Y = y`. -/
noncomputable def conditionalCol (p : X × Y → ℝ) (y : Y) : X → ℝ :=
  fun x => p (x, y) / rightMarginal p y

theorem condCol_eq (hp : JointPMF p) (x : X) (y : Y) :
    conditionalCol p y x = p (x, y) / rightMarginal p y := rfl

theorem condCol_sum (hp : JointPMF p) (y : Y) : ∑ x, conditionalCol p y x = 1 := by
  have hr : rightMarginal p y = ∑ x, p (x, y) := by
    simp [rightMarginal, leftMarginal, Finset.sum_comm]
  simp only [conditionalCol, hr, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun x _ => hp.1 _) Finset.univ_nonempty).ne'

/-- `KL(X|y ‖ X) = −H(X|y) + ln|X|` при равномерном `X`. -/
theorem kl_condCol_uniform (hp : JointPMF p) (y : Y)
    (hu : ∀ x, leftMarginal p x = 1 / (Fintype.card X : ℝ)) :
    klDef (conditionalCol p y) (leftMarginal p)
      = -entDef (conditionalCol p y) + Real.log (Fintype.card X : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hu' : ∀ x, leftMarginal p x = (Fintype.card X : ℝ)⁻¹ := by intro x; rw [hu x]; ring
  unfold klDef entDef
  have hterm : ∀ x : X, conditionalCol p y x * Real.log (conditionalCol p y x / leftMarginal p x)
      = conditionalCol p y x * Real.log (conditionalCol p y x)
        + conditionalCol p y x * Real.log (Fintype.card X : ℝ) := by
    intro x
    have hc : 0 < conditionalCol p y x := div_pos (hp.1 _) (rM_pos p hp y)
    rw [hu', Real.log_div hc.ne' (inv_ne_zero hcard.ne'), Real.log_inv]
    linarith
  simp only [hterm, neg_neg]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, condCol_sum p hp y, one_mul]

/-- **Критерий шумового домена**: если `X` (следующий байт) равномерен по маргиналу, то
`ln|X| − Σ_y p_Y(y)·H(X | Y = y) = Σ_y p_Y(y)·KL(X|y ‖ X) = I(X;Y)`: условная энтропия
порядка-1 не ниже `(1 − τ)·ln|X|` ровно когда остаточная взаимная информация
`I(X;Y) ≤ τ·ln|X|`. Порог `0.985·ln 256` ⇔ `I ≤ 0.015·ln 256 ≈ 0.083` nat. -/
theorem uniform_cond_gap (hp : JointPMF p) (hu : ∀ x, leftMarginal p x = 1 / (Fintype.card X : ℝ)) :
    Real.log (Fintype.card X : ℝ)
        - ∑ y, rightMarginal p y * entDef (conditionalCol p y)
      = ∑ y, rightMarginal p y * klDef (conditionalCol p y) (leftMarginal p) := by
  have hsum : ∑ y, rightMarginal p y = 1 := rM_sum p hp
  have hterm : ∀ y : Y, rightMarginal p y * klDef (conditionalCol p y) (leftMarginal p)
      = rightMarginal p y * (-entDef (conditionalCol p y))
        + rightMarginal p y * Real.log (Fintype.card X : ℝ) := by
    intro y; rw [kl_condCol_uniform p hp y hu]; ring
  have h1 : ∑ y, (rightMarginal p y * -entDef (conditionalCol p y)
        + rightMarginal p y * Real.log (Fintype.card X : ℝ))
      = (∑ y, rightMarginal p y * -entDef (conditionalCol p y)) + Real.log (Fintype.card X : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  simp only [hterm]
  rw [h1]
  have h2 : ∑ y, rightMarginal p y * -entDef (conditionalCol p y)
      = -∑ y, rightMarginal p y * entDef (conditionalCol p y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [h2]; ring

end Uniform

section Optimal

variable (p : X × Y → ℝ)

/-- Произведение предикторов расщепляется: `CE(p, q_X ⊗ q_Y) = CE(p_X, q_X) + CE(p_Y, q_Y)`. -/
theorem ce_prod_split (p : X × Y → ℝ) (qX : X → ℝ) (qY : Y → ℝ)
    (hqX : ∀ x, qX x ≠ 0) (hqY : ∀ y, qY y ≠ 0) :
    ceDef p (fun z => qX z.1 * qY z.2) = ceDef (leftMarginal p) qX + ceDef (rightMarginal p) qY := by
  have hmul : ∀ x : X, ∀ y : Y, Real.log (qX x * qY y) = Real.log (qX x) + Real.log (qY y) :=
    fun x y => Real.log_mul (hqX x) (hqY y)
  rw [ceDef, Fintype.sum_prod_type]
  simp only [Prod.fst, Prod.snd]
  have hA : ∀ x : X, ∑ y, p (x, y) * Real.log (qX x) = (∑ y, p (x, y)) * Real.log (qX x) :=
    fun x => (Finset.sum_mul _ _ _).symm
  have hB : ∀ y : Y, ∑ x, p (x, y) * Real.log (qY y) = (∑ x, p (x, y)) * Real.log (qY y) :=
    fun y => (Finset.sum_mul _ _ _).symm
  have hC : ∑ x, ∑ y, p (x, y) * Real.log (qY y) = ∑ y, (∑ x, p (x, y)) * Real.log (qY y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y _ => hB y)
  simp only [hmul, mul_add, Finset.sum_add_distrib, hA, hC]
  simp only [ceDef, leftMarginal, rightMarginal]
  ring

/-- **Собственный продукт оптимален среди продуктов**: для любого `p` независимый предиктор
`p_X ⊗ p_Y` минимизирует `CE(p, q_X ⊗ q_Y)` по `q_X`, `q_Y`. На шумовом домене
(`p = p_X ⊗ p_Y`, `indep_gap_eq_zero_iff_indep`) он оптимален среди всех предикторов:
наблюдаемое «улучшение» опоры там — флуктуация (HAGI_v2 bb8bb58). -/
theorem indep_optimal_on_noise (hp : JointPMF p) (qX : X → ℝ) (qY : Y → ℝ)
    (hqX : ∀ x, 0 < qX x) (hqY : ∀ y, 0 < qY y)
    (hsX : ∑ x, qX x = 1) (hsY : ∑ y, qY y = 1) :
    ceDef p (indepProd p) ≤ ceDef p (fun z => qX z.1 * qY z.2) := by
  have hx : ∀ x, leftMarginal p x ≠ 0 := fun x => (lM_pos p hp x).ne'
  have hy : ∀ y, rightMarginal p y ≠ 0 := fun y => (rM_pos p hp y).ne'
  have hx' : ∀ x, qX x ≠ 0 := fun x => (hqX x).ne'
  have hy' : ∀ y, qY y ≠ 0 := fun y => (hqY y).ne'
  have hs := ce_prod_split p qX qY hx' hy'
  have hself : ceDef p (indepProd p) = entDef (leftMarginal p) + entDef (rightMarginal p) :=
    ce_prod_split p (leftMarginal p) (rightMarginal p) hx hy
  have h1 := kl_nonneg_of_nonneg (leftMarginal p) qX (fun x => (lM_pos p hp x).le) hqX (lM_sum p hp) hsX
  have hrn : ∀ y, 0 ≤ rightMarginal p y := fun y => Finset.sum_nonneg fun x _ => (hp.1 (x, y)).le
  have h2 := kl_nonneg_of_nonneg (rightMarginal p) qY hrn hqY (rM_sum p hp) hsY
  rw [klDef_eq_ceDef_sub (leftMarginal p) qX hx', ceDef_self (leftMarginal p)] at h1
  rw [klDef_eq_ceDef_sub (rightMarginal p) qY hy', ceDef_self (rightMarginal p)] at h2
  calc ceDef p (indepProd p) = entDef (leftMarginal p) + entDef (rightMarginal p) := hself
    _ ≤ ceDef (leftMarginal p) qX + ceDef (rightMarginal p) qY := by linarith
    _ = ceDef p (fun z => qX z.1 * qY z.2) := hs.symm

end Optimal

section Chain

variable (p : X × Y → ℝ)

/-- **Цепное тождество (условная энтропия)**: `H(X, Y) = H(X) + Σ_x p_X(x)·H(Y | X = x)`.
Следствие `ceDef_chain` при `q = p`: сколько контекста ни добавляй, энтропия блока
расщепляется на маргинальную плюс среднюю условную — выигрыш следующего контекста
`H(Y | X_1..X_k) − H(Y | X_1..X_{k+1}) = I(Y; X_{k+1} | X_1..X_k)` неотрицателен
(`indep_gap_cond_nonneg`), поэтому «читать дальше» полезно ровно на эту величину. -/
theorem cond_entropy_chain (hp : JointPMF p) :
    ceDef p p = entDef (leftMarginal p) + ∑ x, leftMarginal p x * entDef (conditionalRow p x) := by
  have h := ceDef_chain p p (fun z => (hp.1 z).le) (fun z _ => hp.1 z) (fun x _ => lM_pos p hp x)
  rw [ceDef_self, ceDef_self] at h
  exact h

end Chain

end Hagi.Probability.TotalCorrelationGap
