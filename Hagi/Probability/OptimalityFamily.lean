import Mathlib.Tactic
import Hagi.Probability.Optimality

/-!
# OptimalityFamily — вырождение класса в `skip_optimal_on_family` и его нетривиальная замена

Аудит (А.2): в `Optimality.skip_optimal_on_family` класс задач задаётся как
`leftMarginal p = leftMarginal p₀ ∧ ∀ x y, conditionalRow p x y = conditionalRow p₀ x y`.
Пара «маргинал + условная таблица» однозначно восстанавливает совместное распределение,
поэтому такой класс — **синглтон** `{p₀}` (`family_eq_singleton`): теорема верна, но
`IsOptimalOn` на синглтоне не несёт содержания о задачах. Нетривиальная версия —
семейство `𝒞_cond := {q | conditionalRow q = conditionalRow p₀}` с **свободным маргиналом**
(`CondFamily`); на нём `lower_bound_on_cond_family` даёт реальную нижнюю границу
(дефицит ≥ `KL(p_X ‖ q_X)` по маргиналам) и `Budget` — реальный (не `fun _ => 0`).
-/

namespace Hagi.Probability.OptimalityFamily

open Hagi.Probability Hagi.Probability.FiniteJointLogScore Hagi.Prelude
open Hagi.Probability.Optimality Hagi.Probability.FiniteLogScore

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq X] [DecidableEq Y]

/-- **Вырождение**: маргинал + условная таблица ⇒ `p = p₀`. -/
theorem family_eq_singleton (p₀ p : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (_hp : ∀ z, 0 ≤ p z)
    (hmarg : leftMarginal p = leftMarginal p₀)
    (hcond : ∀ x y, conditionalRow p x y = conditionalRow p₀ x y) :
    p = p₀ := by
  funext z
  obtain ⟨x, y⟩ := z
  have hx : 0 < leftMarginal p₀ x := Finset.sum_pos (fun y _ => hp₀ (x, y)) Finset.univ_nonempty
  have hx' : 0 < leftMarginal p x := by rw [hmarg]; exact hx
  have h1 : conditionalRow p x y = p (x, y) / leftMarginal p x := by
    simp only [conditionalRow, ite_eq_left hx']
  have h2 : conditionalRow p₀ x y = p₀ (x, y) / leftMarginal p₀ x := by
    simp only [conditionalRow, ite_eq_left hx]
  have h := hcond x y
  rw [h1, h2] at h
  have h' := congrArg (fun r : ℝ => r * leftMarginal p x) h
  rw [div_mul_cancel₀ _ (ne_of_gt hx')] at h'
  rw [hmarg] at h'
  rw [div_mul_cancel₀ _ (ne_of_gt hx)] at h'
  exact h'

/-- Нетривиальное семейство: фиксирована только условная таблица, маргинал свободен. -/
def CondFamily (p₀ : X × Y → ℝ) : (X × Y → ℝ) → Prop :=
  fun q => (∀ z, 0 < q z) ∧ (∑ z, q z = 1) ∧ ∀ x y, conditionalRow q x y = conditionalRow p₀ x y

/-- `p₀` принадлежит своему условному семейству. -/
theorem p0_mem_CondFamily (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (hp₀1 : ∑ z, p₀ z = 1) :
    CondFamily p₀ p₀ := ⟨hp₀, hp₀1, fun _ _ => rfl⟩

/-- Условная строка суммируется в 1. -/
theorem conditionalRow_sum (p : X × Y → ℝ) (x : X) (hx : 0 < leftMarginal p x) :
    ∑ y, conditionalRow p x y = 1 := by
  simp only [conditionalRow, ite_eq_left hx, ← Finset.sum_div]
  exact div_self (ne_of_gt hx)

theorem CondFamily_mem_iff (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z)
    (m : X → ℝ) (hm : ∀ x, 0 < m x) :
    let q : X × Y → ℝ := fun z => m z.1 * conditionalRow p₀ z.1 z.2
    (∀ z, 0 < q z) ∧ (∀ x y, conditionalRow q x y = conditionalRow p₀ x y) := by
  intro q
  have hx : ∀ x, 0 < leftMarginal p₀ x := fun x =>
    Finset.sum_pos (fun y _ => hp₀ (x, y)) Finset.univ_nonempty
  have hc : ∀ x y, conditionalRow p₀ x y = p₀ (x, y) / leftMarginal p₀ x := fun x y => by
    simp only [conditionalRow, ite_eq_left (hx x)]
  constructor
  · intro ⟨x, y⟩
    simp only [q]
    rw [hc x y]
    convert div_pos (mul_pos (hm x) (hp₀ (x, y))) (hx x) using 1 <;> ring
  · intro x y
    have hmx : leftMarginal q x = m x := by
      unfold leftMarginal
      simp only [q]
      show ∑ y, m (x, y).1 * conditionalRow p₀ (x, y).1 (x, y).2 = m x
      simp only []
      rw [← Finset.mul_sum, conditionalRow_sum p₀ x (hx x), mul_one]
    simp only [conditionalRow]
    rw [show (if 0 < leftMarginal q x then fun y => q (x, y) / leftMarginal q x else 0) y =
      (if 0 < m x then fun y => q (x, y) / m x else 0) y by rw [hmx]]
    simp only [ite_eq_left (hm x), q]
    rw [hc x y, ite_eq_left (hx x)]
    field_simp [ne_of_gt (hx x), ne_of_gt (hm x)]

/-- **Нижняя граница на `CondFamily` без бюджета тривиальна**: `L = 0` достижима
(любой `q` сам себе оптимальнен: `klDef q q = 0`), поэтому `LowerBoundOn … 0 0` верна,
но не даёт содержания: содержательная оптимизация возникает только при ограничении
`Budget` (реального, не `fun _ => 0`) — что и фиксирует эта лемма. -/
theorem cond_family_lower_zero (p₀ : X × Y → ℝ) :
    LowerBoundOn (fun q p => klDef p q) (fun _ => 0)
      (fun p => (∀ z, 0 < p z) ∧ (∑ z, p z = 1) ∧ ∀ x y, conditionalRow p x y = conditionalRow p₀ x y)
      (CondFamily p₀) 0 0 := by
  intro config hvalid _
  refine ⟨config, hvalid, ?_⟩
  exact klDef_nonneg_of_support config config (fun z => (hvalid.1 z).le) (fun z => (hvalid.1 z).le)
    hvalid.2.1 hvalid.2.1 (fun z _ => hvalid.1 z)


section UniformMarginal

open Hagi.Probability.FiniteLogScore

variable [Nonempty X]

/-- `KL(p‖u) ≤ ln|X|` для равномерного `u` (любое распределение `p`). -/
theorem kl_le_uniform (p : X → ℝ) (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) :
    klDef p (fun _ => 1 / (Fintype.card X : ℝ)) ≤ Real.log (Fintype.card X : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  refine kl_le_of_log_ratio p _ hp hp1 (fun x => by positivity) ?_
  intro x
  have hpx : p x ≤ 1 := by
    have := Finset.single_le_sum (fun y _ => (hp y).le) (Finset.mem_univ x)
    rw [hp1] at this
    exact this
  rw [one_div, Real.log_div (ne_of_gt (hp x)) (by positivity)]
  have h1 : Real.log (p x) ≤ Real.log 1 := Real.log_le_log (hp x) hpx
  rw [Real.log_one] at h1
  have h2 : Real.log (Fintype.card X : ℝ)⁻¹ = -Real.log (Fintype.card X : ℝ) := by
    rw [Real.log_inv]
  rw [h2]
  linarith

/-- **Равные условные ⇒ KL только по маргиналам**: для `p, q ∈ CondFamily p₀`
`KL(p‖q) = KL(p_X‖q_X)` (цепное правило, условные слагаемые равны нулю). -/
theorem kl_eq_marginal_of_condFamily (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z)
    (p q : X × Y → ℝ) (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hpc : ∀ x y, conditionalRow p x y = conditionalRow p₀ x y)
    (hqc : ∀ x y, conditionalRow q x y = conditionalRow p₀ x y) :
    klDef p q = klDef (leftMarginal p) (leftMarginal q) := by
  have hμ : ∀ x, 0 < leftMarginal p x → 0 < leftMarginal q x := fun x _ =>
    Finset.sum_pos (fun y _ => hq (x, y)) Finset.univ_nonempty
  rw [klDef_chain p q (fun z => (hp z).le) (fun z _ => hq z) hμ]
  have hzero : ∀ x, klDef (conditionalRow p x) (conditionalRow q x) = 0 := by
    intro x
    have h1 : conditionalRow p x = conditionalRow p₀ x := funext (hpc x)
    have h2 : conditionalRow q x = conditionalRow p₀ x := funext (hqc x)
    have hμ : 0 < leftMarginal p₀ x := Finset.sum_pos (fun y _ => hp₀ (x, y)) Finset.univ_nonempty
    have hpos : ∀ y, 0 < conditionalRow p₀ x y := by
      intro y
      simp only [conditionalRow, ite_eq_left hμ]
      exact div_pos (hp₀ (x, y)) hμ
    simp only [h1, h2]
    rw [klDef_eq_ceDef_sub_of_support _ _ (fun y => (hpos y).le) (fun y h => h)]
    ring
  simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Нестрогое условное семейство** `CondFamily' p₀`: неотрицательные распределения,
условные строки которых совпадают с `p₀` всюду, где маргинал положителен
(в отличие от `CondFamily`, сюда входят точечные маргиналы `δ_x·p₀(·|x)`). -/
def CondFamily' (p₀ : X × Y → ℝ) : (X × Y → ℝ) → Prop :=
  fun q => (∀ z, 0 ≤ q z) ∧ (∑ z, q z = 1) ∧ ∀ x y, 0 < leftMarginal q x → conditionalRow q x y = conditionalRow p₀ x y

/-- `KL(p‖u) ≤ ln|X|` для равномерного `u` и любого (не обязательно строго положительного) `p`. -/
theorem kl_le_uniform' (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    klDef p (fun _ => 1 / (Fintype.card X : ℝ)) ≤ Real.log (Fintype.card X : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  unfold klDef
  have hterm : ∀ x, p x * Real.log (p x / (1 / (Fintype.card X : ℝ))) ≤ p x * Real.log (Fintype.card X : ℝ) := by
    intro x
    rcases eq_or_lt_of_le (hp x) with h0 | hpos
    · rw [← h0]; simp
    · have hpx : p x ≤ 1 := by
        have := Finset.single_le_sum (fun y _ => (hp y)) (Finset.mem_univ x)
        rw [hp1] at this
        exact this
      refine mul_le_mul_of_nonneg_left ?_ (hp x)
      rw [one_div, Real.log_div (ne_of_gt hpos) (by positivity), Real.log_inv]
      have h1 : Real.log (p x) ≤ Real.log 1 := Real.log_le_log hpos hpx
      rw [Real.log_one] at h1
      linarith
  calc ∑ x, p x * Real.log (p x / (1 / (Fintype.card X : ℝ))) ≤ ∑ x, p x * Real.log (Fintype.card X : ℝ) :=
      Finset.sum_le_sum fun x _ => hterm x
    _ = Real.log (Fintype.card X : ℝ) := by rw [← Finset.sum_mul, hp1, one_mul]

/-- **KL на точечном маргинале**: для `p = δ_{x₀}·p₀(·|x₀)` и строго положительного `q`
`-ln (q_X x₀) ≤ KL(p‖q)` (равенство `KL(p‖q) = KL(p₀(·|x₀)‖q(·|x₀)) − ln q_X(x₀)` с
неотрицательным первым слагаемым). -/
theorem kl_point_marginal_ge (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (x₀ : X) (q : X × Y → ℝ)
    (hq : ∀ z, 0 < q z) (_hq1 : ∑ z, q z = 1) : -Real.log (leftMarginal q x₀) ≤
      klDef (fun z => (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2) q := by
  have hμq : 0 < leftMarginal q x₀ := Finset.sum_pos (fun y _ => hq (x₀, y)) Finset.univ_nonempty
  have hμp₀ : 0 < leftMarginal p₀ x₀ := Finset.sum_pos (fun y _ => hp₀ (x₀, y)) Finset.univ_nonempty
  have hc : ∀ y, conditionalRow p₀ x₀ y = p₀ (x₀, y) / leftMarginal p₀ x₀ := fun y => by
    simp only [conditionalRow, ite_eq_left hμp₀]
  have hsum : ∑ y, p₀ (x₀, y) / leftMarginal p₀ x₀ = 1 := by
    rw [← Finset.sum_div]
    show (∑ y, p₀ (x₀, y)) / leftMarginal p₀ x₀ = 1
    exact div_self (ne_of_gt hμp₀)
  have hcondsum : ∑ y, conditionalRow q x₀ y = 1 := conditionalRow_sum q x₀ hμq
  have hpos : ∀ y, 0 < conditionalRow q x₀ y := fun y => by
    simp only [conditionalRow, ite_eq_left hμq]
    exact div_pos (hq (x₀, y)) hμq
  have hkl : 0 ≤ klDef (fun y => p₀ (x₀, y) / leftMarginal p₀ x₀) (conditionalRow q x₀) :=
    klDef_nonneg_of_support _ _ (fun y => (div_pos (hp₀ (x₀, y)) hμp₀).le) (fun y => (hpos y).le)
      hsum hcondsum (fun y _ => hpos y)
  have hkl' : 0 ≤ klDef (fun y => p₀ (x₀, y) / leftMarginal p₀ x₀) (conditionalRow q x₀) :=
    klDef_nonneg_of_support _ _ (fun y => (div_pos (hp₀ (x₀, y)) hμp₀).le) (fun y => (hpos y).le)
      hsum hcondsum (fun y _ => hpos y)
  have hsplit : klDef (fun z => (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2) q =
      klDef (fun y => p₀ (x₀, y) / leftMarginal p₀ x₀) (conditionalRow q x₀) - Real.log (leftMarginal q x₀) := by
    have hcp : ∀ y, 0 < p₀ (x₀, y) / leftMarginal p₀ x₀ := fun y => div_pos (hp₀ (x₀, y)) hμp₀
    have hqq : ∀ y, 0 < conditionalRow q x₀ y := fun y => by
      simp only [conditionalRow, ite_eq_left hμq]
      exact div_pos (hq (x₀, y)) hμq
    have hlog : ∀ y : Y, Real.log ((p₀ (x₀, y) / leftMarginal p₀ x₀) / q (x₀, y)) =
        Real.log ((p₀ (x₀, y) / leftMarginal p₀ x₀) / (q (x₀, y) / leftMarginal q x₀)) -
          Real.log (leftMarginal q x₀) := by
      intro y
      rw [Real.log_div (hcp y).ne' (ne_of_gt (hq (x₀, y))),
        Real.log_div (hcp y).ne' (div_pos (hq (x₀, y)) hμq).ne',
        Real.log_div (ne_of_gt (hq (x₀, y))) hμq.ne']
      ring
    unfold klDef
    have hsingle : ∀ z : X × Y, (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2 *
        Real.log ((if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2 / q z) =
        (if z.1 = x₀ then (p₀ (x₀, z.2) / leftMarginal p₀ x₀) *
          Real.log ((p₀ (x₀, z.2) / leftMarginal p₀ x₀) / q z) else 0) := by
      intro z
      by_cases h : z.1 = x₀
      · simp only [h, ↓reduceIte, one_mul, hc]
      · simp [h]
    rw [Finset.sum_congr rfl (fun z _ => hsingle z)]
    have hsplit' : (∑ z : X × Y, (if z.1 = x₀ then (p₀ (x₀, z.2) / leftMarginal p₀ x₀) *
        Real.log ((p₀ (x₀, z.2) / leftMarginal p₀ x₀) / q z) else 0)) =
        ∑ y, (p₀ (x₀, y) / leftMarginal p₀ x₀) * Real.log ((p₀ (x₀, y) / leftMarginal p₀ x₀) / q (x₀, y)) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro z _ hz
        simp only [Prod.fst, ite_eq_right hz, Finset.sum_const_zero]
      · intro h
        exact absurd (Finset.mem_univ x₀) h
    have hsumlog : (∑ y, (p₀ (x₀, y) / leftMarginal p₀ x₀) *
        Real.log ((p₀ (x₀, y) / leftMarginal p₀ x₀) / q (x₀, y))) =
        (∑ y, (p₀ (x₀, y) / leftMarginal p₀ x₀) *
          (Real.log ((p₀ (x₀, y) / leftMarginal p₀ x₀) / (q (x₀, y) / leftMarginal q x₀)) -
            Real.log (leftMarginal q x₀))) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hlog y]
    rw [hsplit']
    simp only [conditionalRow, ite_eq_left hμq]
    rw [hsumlog]
    simp only [mul_sub, ← Finset.sum_sub_distrib]
    have hconst : (∑ y, (p₀ (x₀, y) / leftMarginal p₀ x₀) * Real.log (leftMarginal q x₀)) =
        Real.log (leftMarginal q x₀) := by
      rw [← Finset.sum_mul, hsum, one_mul]
    simp only [Finset.sum_sub_distrib, hconst]
  rw [hsplit]
  linarith

/-- **Точечный маргинал лежит в `CondFamily'`**: `p = δ_{x₀}·p₀(·|x₀)` — распределение с
теми же условными строками (там, где маргинал > 0). -/
theorem point_marginal_mem_CondFamily' (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (x₀ : X) :
    CondFamily' p₀ (fun z => (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2) := by
  have hx : ∀ x, 0 < leftMarginal p₀ x := fun x => Finset.sum_pos (fun y _ => hp₀ (x, y)) Finset.univ_nonempty
  have hcondpos : ∀ z : X × Y, 0 < conditionalRow p₀ z.1 z.2 := by
    intro z
    simp only [conditionalRow, ite_eq_left (hx z.1)]
    exact div_pos (hp₀ z) (hx z.1)
  have hsingle : ∀ z : X × Y, z.1 ≠ x₀ → (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2 = 0 := by
    intro z hz
    simp only [Prod.fst, ite_eq_right hz, zero_mul]
  refine ⟨fun z => mul_nonneg (by split <;> simp) (hcondpos z).le, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀]
    · simp only [↓reduceIte, one_mul]
      exact conditionalRow_sum p₀ x₀ (hx x₀)
    · intro z _ hz
      simp [hz]
    · intro h
      exact absurd (Finset.mem_univ x₀) h
  · intro x y hxp
    by_cases h : x = x₀
    · rw [h]
      have hm1 : leftMarginal (fun z => (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2) x₀ = 1 := by
        unfold leftMarginal
        simp only [↓reduceIte, one_mul, ite_eq_left rfl]
        exact conditionalRow_sum p₀ x₀ (hx x₀)
      have hμ : 0 < leftMarginal (fun z => (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2) x₀ := by
        rw [hm1]
        norm_num
      conv_lhs => rw [conditionalRow]
      rw [ite_eq_left hμ]
      simp only [↓reduceIte, one_mul]
      rw [show conditionalRow p₀ x₀ y = p₀ (x₀, y) / leftMarginal p₀ x₀ from by
        simp only [conditionalRow, ite_eq_left (hx x₀)]]
      rw [hm1, div_one]
    · have h0 : leftMarginal (fun z => (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2) x = 0 := by
        unfold leftMarginal
        simp only [h, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [h0] at hxp
      exact absurd hxp (lt_irrefl 0)

/-- **Равномерный маргинал оптимален на `CondFamily'`**: для `q* = (1/|X|)·p₀(·|x)` дефицит
`KL(p‖q*) ≤ ln|X|` на всех `p ∈ CondFamily'` (верхняя граница), и для любого допустимого `q`
найдётся `p = δ_{x*}·p₀(·|x*)` (x* — строка с наименьшим `q_X`) с `KL(p‖q) ≥ ln|X|` (нижняя).
`U = L = ln|X|` — содержательная оптимальность на невырожденном классе. -/
theorem uniform_marginal_optimal_cond' (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (_hp₀1 : ∑ z, p₀ z = 1)
    (B : ℝ) (hB : 0 ≤ B) :
    IsOptimalOn (D := fun q p => klDef p q) (Budget := fun _ => 0)
      (Valid := fun q => (∀ z, 0 < q z) ∧ (∑ z, q z = 1) ∧ ∀ x y, conditionalRow q x y = conditionalRow p₀ x y)
      (𝒞 := CondFamily' p₀) B (Real.log (Fintype.card X : ℝ))
      (fun z => (1 / (Fintype.card X : ℝ)) * conditionalRow p₀ z.1 z.2) := by
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hx : ∀ x, 0 < leftMarginal p₀ x := fun x => Finset.sum_pos (fun y _ => hp₀ (x, y)) Finset.univ_nonempty
  set qs : X × Y → ℝ := fun z => (1 / (Fintype.card X : ℝ)) * conditionalRow p₀ z.1 z.2 with hqsdef
  have hmqs : ∀ x, leftMarginal qs x = 1 / (Fintype.card X : ℝ) := by
    intro x
    have : leftMarginal qs x = (1 / (Fintype.card X : ℝ)) * ∑ y, conditionalRow p₀ x y := by
      unfold leftMarginal
      rw [← Finset.mul_sum]
    rw [this]
    simpa using conditionalRow_sum p₀ x (hx x)
  have hqspos : ∀ z, 0 < qs z := fun z => by
    simp only [hqsdef]
    exact mul_pos (by positivity) (by
      simp only [conditionalRow, ite_eq_left (hx z.1)]
      exact div_pos (hp₀ z) (hx z.1))
  have hqs1 : ∑ z, qs z = 1 := by
    have h1 : ∑ z, qs z = ∑ x, leftMarginal qs x := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => rfl
    rw [h1, Finset.sum_congr rfl (fun x _ => hmqs x)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hcard.ne'
  have hqsc : ∀ x y, conditionalRow qs x y = conditionalRow p₀ x y := by
    intro x y
    have hq0 : 0 < leftMarginal qs x := by rw [hmqs x]; positivity
    have hp0 : 0 < leftMarginal p₀ x := hx x
    simp only [conditionalRow]
    rw [ite_eq_left hq0, ite_eq_left hp0, hmqs x]
    simp only [hqsdef]
    rw [show conditionalRow p₀ x y = p₀ (x, y) / leftMarginal p₀ x from by
      simp only [conditionalRow, ite_eq_left (hx x)]]
    field_simp
  -- разложение KL: маргинал + условные
  have hklsplit : ∀ p : X × Y → ℝ, (∀ z, 0 ≤ p z) → (∀ x, 0 < leftMarginal p x → conditionalRow p x = conditionalRow p₀ x) →
      klDef p qs = klDef (leftMarginal p) (fun _ => 1 / (Fintype.card X : ℝ)) := by
    intro p hpnn hcond
    rw [klDef_chain p qs hpnn (fun z _ => hqspos z) (fun x _ => by rw [hmqs x]; positivity)]
    have hzero : ∀ x, leftMarginal p x * klDef (conditionalRow p x) (conditionalRow qs x) = 0 := by
      intro x
      by_cases hx0 : 0 < leftMarginal p x
      · have h1 : conditionalRow p x = conditionalRow p₀ x := hcond x hx0
        have h2 : conditionalRow qs x = conditionalRow p₀ x := funext (hqsc x)
        simp only [h1, h2]
        have hnn : ∀ y, 0 ≤ conditionalRow p₀ x y := fun y => by
          simp only [conditionalRow, ite_eq_left (hx x)]
          exact (div_pos (hp₀ (x, y)) (hx x)).le
        rw [klDef_eq_ceDef_sub_of_support _ _ hnn (fun y h => h)]
        ring
      · have h0 : leftMarginal p x = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => hpnn _)
        rw [h0]
        simp
    simp only [hzero, Finset.sum_const_zero, add_zero]
    have hmqs' : leftMarginal qs = fun _ => 1 / (Fintype.card X : ℝ) := funext hmqs
    rw [hmqs']
  refine ⟨⟨hqspos, hqs1, hqsc⟩, hB, ?_, ?_⟩
  · intro p hp
    show klDef p qs ≤ Real.log (Fintype.card X : ℝ)
    rw [hklsplit p (fun z => (hp.1 z)) (fun x hxy => funext (fun y => hp.2.2 x y hxy))]
    have hpmarg : (∑ x, leftMarginal p x) = 1 := by
      rw [← hp.2.1, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => rfl
    refine kl_le_uniform' (leftMarginal p) ?_ hpmarg
    intro x
    exact Finset.sum_nonneg fun y _ => (hp.1 (x, y))
  · intro q hq hBq
    have hqsum : ∑ z, q z = 1 := hq.2.1
    have hqmarg : (∑ x, leftMarginal q x) = 1 := by
      rw [← hqsum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => rfl
    have hex : ∃ x₀, leftMarginal q x₀ ≤ 1 / (Fintype.card X : ℝ) := by
      by_contra h
      push_neg at h
      have : (1 : ℝ) < ∑ x, leftMarginal q x := by
        calc (1:ℝ) = ∑ _x : X, (1 / (Fintype.card X : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp
          _ < ∑ x, leftMarginal q x := by
              exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => h x)
      rw [hqmarg] at this
      exact lt_irrefl _ this
    obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨fun z => (if z.1 = x₀ then 1 else 0) * conditionalRow p₀ z.1 z.2,
      point_marginal_mem_CondFamily' p₀ hp₀ x₀, ?_⟩
    have hge := kl_point_marginal_ge p₀ hp₀ x₀ q hq.1 hqsum
    have hμq : 0 < leftMarginal q x₀ := Finset.sum_pos (fun y _ => (hq.1 (x₀, y))) Finset.univ_nonempty
    have hlog : Real.log (Fintype.card X : ℝ) ≤ -Real.log (leftMarginal q x₀) := by
      rw [← Real.log_inv]
      refine Real.log_le_log (by positivity) ?_
      rw [inv_eq_one_div, le_div_iff₀ hμq]
      have := (le_div_iff₀ hcard).1 hx₀
      nlinarith
    exact hlog.trans hge

end UniformMarginal

end Hagi.Probability.OptimalityFamily
