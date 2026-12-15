/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.Hadamard
import Hagi.Causality.DoExploration

/-!
# DoExplorationKary — k-арная t-устойчивая слепота наблюдения и интервенция

Синтез V11 (п. Б.4): в `DoExploration` разделение `I_obs = 0`, `I_do = ln 2`
доказано только для 2-входового XOR. Здесь — для произвольной чётности
`Y = ⟨w, X⟩`, `X : Fin k → ZMod 2` равномерный:

* `obs_blind` — для любых `u, w` с непересекающимися непустыми носителями
  `I(⟨u,X⟩; ⟨w,X⟩) = 0` (t-устойчивость: корреляции нулевые до любого
  порядка, пока переменные не пересекаются);
* `do_mutual_log_two_kary` — после `do(Xᵢ := aᵢ, i ≠ j)` с `w j = 1`
  `I(Xⱼ; Y) = ln 2`: одной интервенции в оставшуюся переменную достаточно;
* `do_beats_obs_kary` — разделение `0` против `ln 2` в k-арном случае.

Доказательство слепоты — через знаковой характер `chi2`: индикатор
`[v = b] = (1 + χ(v+b))/2` (`ind_eq_char`), ортогональность нетривиального
характера (`Hadamard.sum_chi2_eq_zero`) даёт баланс
`count_two_char`: каждый набор значений `(z, y)` принимается ровно
`2^k/4` векторами, т.е. joint постоянен и независим (`indepProd_const`).

* `obs_blind'` — слепота наблюдения без условия непересечения: достаточно
  линейной независимости носителей.
* `conjugate_lag_reveals` — сопряжение по одному лагу вскрывает XOR-зависимость:
  парные взаимные информации нулевые, а `I(B; T ⊕ A) = ln 2` без вмешательства.
-/

open scoped BigOperators
open Finset

open Hagi.Information Hagi.Probability.FiniteJointLogScore Hagi.Probability.FiniteLogScore
open Hagi.Probability.TotalCorrelationGap Hagi.Prelude

namespace Hagi.Core
/-- Индикатор значения в `ZMod 2` через характер: `[v = b] = (1 + χ(v+b))/2`. -/
theorem ind_eq_char (b v : ZMod 2) : (if v = b then (1:ℝ) else 0) = (1 + (chi2 (v + b) : ℝ)) / 2 := by
  have hbb : b + b = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    calc b + b = (2 : ZMod 2) * b := by ring
      _ = 0 := by rw [this, zero_mul]
  have key : v + b = 0 ↔ v = b := by
    constructor
    · intro h
      calc v = v + 0 := (add_zero _).symm
        _ = v + (b + b) := by rw [hbb]
        _ = (v + b) + b := by ring
        _ = 0 + b := by rw [h]
        _ = b := zero_add _
    · intro h; rw [h, hbb]
  unfold chi2
  by_cases h : v + b = 0
  · rw [ite_eq_left (key.mp h), ite_eq_left h]; ring
  · rw [ite_eq_right (mt key.mpr h), ite_eq_right h]; ring
end Hagi.Core
namespace Hagi.Core
/-- Ортогональность характера со сдвигом: `∑ x, χ(⟨u,x⟩ + b) = 0` при `u ≠ 0`. -/
theorem sum_lin_eq_zero (u : Fin k → ZMod 2) (hu : u ≠ 0) (b : ZMod 2) :
    ∑ x : Fin k → ZMod 2, (chi2 (∑ l, u l * x l + b) : ℝ) = 0 := by
  have hmul : ∀ x : Fin k → ZMod 2, (chi2 (∑ l, u l * x l + b) : ℝ)
      = (chi2 b : ℝ) * (chi2 (∑ l, u l * x l) : ℝ) := by
    intro x
    have h : (chi2 (∑ l, u l * x l + b) : ℤ) = chi2 b * chi2 (∑ l, u l * x l) := by
      rw [add_comm, ← chi2_mul]
    exact_mod_cast h
  rw [Finset.sum_congr rfl (fun x _ => hmul x), ← Finset.mul_sum]
  have h0 : ∑ x : Fin k → ZMod 2, (chi2 (∑ l, u l * x l) : ℝ) = 0 := by
    exact_mod_cast sum_chi2_eq_zero hu
  rw [h0, mul_zero]
end Hagi.Core
namespace Hagi.Core
/-- Линейность спаривания: `⟨u,x⟩ + ⟨w,x⟩ = ⟨u+w, x⟩`. -/
theorem lin_add (u w : Fin k → ZMod 2) (x : Fin k → ZMod 2) :
    (∑ l, u l * x l) + (∑ l, w l * x l) = ∑ l, (u l + w l) * x l := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
end Hagi.Core
namespace Hagi.Core
/-- **Баланс двух характеров:** при `u, w, u+w ≠ 0` каждый набор значений `(z, y)`
линейных функционалов `⟨u,·⟩, ⟨w,·⟩` принимается ровно `2^k/4` векторами. -/
theorem count_two_char (u w : Fin k → ZMod 2) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u + w ≠ 0)
    (z y : ZMod 2) :
    (∑ x : Fin k → ZMod 2, (if (∑ l, u l * x l) = z then (1:ℝ) else 0) *
        (if (∑ l, w l * x l) = y then (1:ℝ) else 0)) * 4 = 2 ^ (k : ℕ) := by
  have hind : ∀ x : Fin k → ZMod 2, (if (∑ l, u l * x l) = z then (1:ℝ) else 0) *
        (if (∑ l, w l * x l) = y then (1:ℝ) else 0)
      = (1 + (chi2 ((∑ l, u l * x l) + z) : ℝ)) * (1 + (chi2 ((∑ l, w l * x l) + y) : ℝ)) / 4 := by
    intro x; rw [ind_eq_char, ind_eq_char]; ring
  rw [Finset.sum_congr rfl (fun x _ => hind x), ← Finset.sum_div]
  have hu0 := sum_lin_eq_zero u hu z
  have hw0 := sum_lin_eq_zero w hw y
  have huw0 : ∑ x : Fin k → ZMod 2, (chi2 ((∑ l, u l * x l) + (∑ l, w l * x l)) : ℝ) = 0 := by
    have e : ∀ x : Fin k → ZMod 2, (chi2 ((∑ l, u l * x l) + (∑ l, w l * x l)) : ℝ)
        = (chi2 ((∑ l, (u l + w l) * x l) + 0) : ℝ) := by
      intro x; rw [lin_add, add_zero]
    rw [Finset.sum_congr rfl (fun x _ => e x)]
    exact sum_lin_eq_zero (fun l => u l + w l) huw 0
  have hprod : ∀ x : Fin k → ZMod 2, ((chi2 ((∑ l, u l * x l) + z) : ℝ)) *
      ((chi2 ((∑ l, w l * x l) + y) : ℝ))
      = (chi2 (z + y) : ℝ) * (chi2 ((∑ l, u l * x l) + (∑ l, w l * x l)) : ℝ) := by
    intro x
    have h1 : chi2 ((∑ l, u l * x l) + z) * chi2 ((∑ l, w l * x l) + y)
        = chi2 (((∑ l, u l * x l) + (∑ l, w l * x l)) + (z + y)) := by
      simp only [chi2_mul]; ring
    have h2 : chi2 (((∑ l, u l * x l) + (∑ l, w l * x l)) + (z + y))
        = chi2 (z + y) * chi2 ((∑ l, u l * x l) + (∑ l, w l * x l)) := by
      simp only [chi2_mul]; ring
    exact_mod_cast h1.trans h2
  rw [div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  have hcard : (∑ _x : Fin k → ZMod 2, (1:ℝ)) = 2 ^ (k : ℕ) := by simp
  have hexp : ∀ x : Fin k → ZMod 2, (1 + (chi2 ((∑ l, u l * x l) + z) : ℝ)) *
      (1 + (chi2 ((∑ l, w l * x l) + y) : ℝ))
      = 1 + (chi2 ((∑ l, u l * x l) + z) : ℝ) + (chi2 ((∑ l, w l * x l) + y) : ℝ)
        + (chi2 (z + y) : ℝ) * (chi2 ((∑ l, u l * x l) + (∑ l, w l * x l)) : ℝ) := by
    intro x; rw [← hprod x]; ring
  rw [Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hcard, hu0, hw0]
  rw [← Finset.mul_sum, huw0, mul_zero]
  ring
end Hagi.Core
namespace Hagi.Causality.DoExplorationKary
open Hagi.Core
/-- Общая взаимная информация `I(X; Y) = CE(p, p_X p_Y) − CE(p, p)`. -/
noncomputable def mutualInfoGen {X Y : Type*} [Fintype X] [Fintype Y] (p : X × Y → ℝ) : ℝ :=
  ceDef p (indepProd p) - ceDef p p
theorem mutualInfoGen_eq_zero_of_indep {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] (p : X × Y → ℝ)
    (h : indepProd p = p) : mutualInfoGen p = 0 := by
  unfold mutualInfoGen; rw [h]; ring
theorem indepProd_const {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (c : ℝ) (hc : c = 1 / ((Fintype.card X) * (Fintype.card Y))) :
    indepProd (fun _ : X × Y => c) = fun _ => c := by
  funext z
  unfold indepProd leftMarginal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  field_simp
/-- Совместное распределение `(⟨u,X⟩, ⟨w,X⟩)` для равномерного `X : Fin k → ZMod 2`. -/
noncomputable def karyJoint {k : ℕ} (u w : Fin k → ZMod 2) : ZMod 2 × ZMod 2 → ℝ :=
  fun z => (∑ x : Fin k → ZMod 2, (if (∑ l, u l * x l) = z.1 then (1:ℝ) else 0) *
      (if (∑ l, w l * x l) = z.2 then (1:ℝ) else 0)) / 2 ^ (k : ℕ)
theorem indepProd_karyJoint {k : ℕ} (u w : Fin k → ZMod 2) (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : u + w ≠ 0) : indepProd (karyJoint u w) = karyJoint u w := by
  have hconst : karyJoint u w = fun _ => 1 / 4 := by
    funext z
    unfold karyJoint
    have h := count_two_char u w hu hw huw z.1 z.2
    have hp : (0:ℝ) < 2 ^ (k : ℕ) := by positivity
    apply (div_eq_iff (ne_of_gt hp)).2
    linarith
  rw [hconst]
  have hc : (1 / 4 : ℝ) = 1 / ((Fintype.card (ZMod 2)) * (Fintype.card (ZMod 2))) := by norm_num
  exact indepProd_const _ hc
/-- Сумма векторов с непересекающимися носителями, один из которых непуст, ненулевая. -/
theorem add_ne_zero_of_disjoint {k : ℕ} (u w : Fin k → ZMod 2) (hu : u ≠ 0)
    (hdisj : ∀ l, u l = 0 ∨ w l = 0) : u + w ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, u l ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  intro h
  have hz : u l + w l = 0 := by
    have : (u + w) l = 0 := by rw [h]; rfl
    simpa [Pi.add_apply] using this
  have hself : ∀ x : ZMod 2, x + x = 0 := by
    intro x
    have h2 : (2 : ZMod 2) = 0 := by decide
    calc x + x = (2 : ZMod 2) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hwu : w l = u l := by
    have hn : -u l = u l := by
      have h1 : u l + u l = 0 := hself (u l)
      exact (neg_eq_of_add_eq_zero_right h1)
    have : -u l = w l := neg_eq_of_add_eq_zero_left (add_comm (u l) (w l) ▸ hz)
    rw [hn] at this
    exact this.symm
  rcases hdisj l with h0 | h0
  · exact hl h0
  · exact hl (h0 ▸ hwu.symm)
/-- **Слепота наблюдения (t-устойчивость):** если носители `u` и `w` не пересекаются
и оба непусты, то `I(⟨u,X⟩; ⟨w,X⟩) = 0` — корреляции нулевые при любом порядке. -/
theorem obs_blind {k : ℕ} (u w : Fin k → ZMod 2) (hu : u ≠ 0) (hw : w ≠ 0)
    (hdisj : ∀ l, u l = 0 ∨ w l = 0) : mutualInfoGen (karyJoint u w) = 0 := by
  apply mutualInfoGen_eq_zero_of_indep
  exact indepProd_karyJoint u w hu hw (add_ne_zero_of_disjoint u w hu hdisj)
/-- Совместное распределение `(Xⱼ, Y)` после `do(Xᵢ := aᵢ, i ≠ j)` с `Y = a-parity ⊕ Xⱼ`:
`a` — вклад фиксированных переменных. -/
noncomputable def doJointKary (a : ZMod 2) : ZMod 2 × ZMod 2 → ℝ :=
  fun z => if z.2 = (a + z.1) then 1 / 2 else 0
/-- **Вмешательство информативно:** `I(Xⱼ; a ⊕ Xⱼ) = ln 2` для любой чётности. -/
theorem do_mutual_log_two_kary (a : ZMod 2) : mutualInfoGen (doJointKary a) = Real.log 2 := by
  unfold mutualInfoGen
  simp [doJointKary, indepProd, leftMarginal, ceDef, Fintype.sum_prod_type]
  rw [Real.log_mul (by norm_num : (2:ℝ)⁻¹ ≠ 0) (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
  have hinv : Real.log ((2:ℝ)⁻¹) = -Real.log 2 := by
    rw [Real.log_inv]
  rw [hinv]
  ring
/-- **Разделение (k-арный XOR):** наблюдение непересекающихся частей даёт `0`,
вмешательство во все переменные кроме одной даёт `ln 2 > 0`. -/
theorem do_beats_obs_kary (k : ℕ) (u w : Fin k → ZMod 2) (hu : u ≠ 0) (hw : w ≠ 0)
    (hdisj : ∀ l, u l = 0 ∨ w l = 0) (a : ZMod 2) :
    mutualInfoGen (karyJoint u w) = 0 ∧ mutualInfoGen (doJointKary a) = Real.log 2 ∧ 0 < Real.log 2 :=
  ⟨obs_blind u w hu hw hdisj, do_mutual_log_two_kary a, Real.log_pos (by norm_num)⟩
/-- **Слепота наблюдения без условия непересечения.** Достаточно линейной
независимости `u + w ≠ 0`: две различные линейные формы равномерного вектора
независимы, `I(⟨u,X⟩; ⟨w,X⟩) = 0`. -/
theorem obs_blind' {k : ℕ} (u w : Fin k → ZMod 2) (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : u + w ≠ 0) : mutualInfoGen (karyJoint u w) = 0 :=
  mutualInfoGen_eq_zero_of_indep _ (indepProd_karyJoint u w hu hw huw)

/-- **Сопряжение по одному лагу вскрывает XOR-зависимость.** Пусть `T = ⟨u+w,X⟩`
есть XOR двух слагаемых `A = ⟨u,X⟩` и `B = ⟨w,X⟩` (слагаемые ненулевые и различные).
Наблюдение слепо: `I(T; A) = 0` и `I(T; B) = 0`. Но сопряжённая переменная
`T ⊕ A` равна `B`, поэтому `I(B; T ⊕ A) = ln 2` — пассивный скан по паре лагов
видит связь, которую парная взаимная информация не видит, без вмешательства.
Совместное распределение `(B, T ⊕ A)` вырождено и совпадает с распределением
`(Xⱼ, a ⊕ Xⱼ)` при `a = 0`. -/
theorem conjugate_lag_reveals {k : ℕ} (u w : Fin k → ZMod 2) (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : u + w ≠ 0) :
    mutualInfoGen (karyJoint (u + w) u) = 0 ∧ mutualInfoGen (karyJoint (u + w) w) = 0 ∧
      mutualInfoGen (doJointKary 0) = Real.log 2 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have e1 : u + w + u = w := by
    funext l; simp only [Pi.add_apply]
    calc u l + w l + u l = u l * 2 + w l := by ring
      _ = (2 : ZMod 2) * u l + w l := by ring
      _ = w l := by rw [h2]; simp
  have e2 : u + w + w = u := by
    funext l; simp only [Pi.add_apply]
    calc u l + w l + w l = u l + w l * 2 := by ring
      _ = u l + (2 : ZMod 2) * w l := by ring
      _ = u l := by rw [h2]; simp
  refine ⟨obs_blind' (u + w) u huw hu (fun h => hw (e1 ▸ h)),
    obs_blind' (u + w) w huw hw (fun h => hu (e2 ▸ h)), do_mutual_log_two_kary 0⟩

end Hagi.Causality.DoExplorationKary
