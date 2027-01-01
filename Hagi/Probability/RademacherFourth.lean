/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Probability.RademacherSecond


/-!
# Четвёртый момент Радемахера

Произведение четырёх знаков координат — характер знака суммы этих четырёх
координат, поэтому его сумма знаков равна числу векторов знаков, когда эта
сумма обращается в нуль, и нулю иначе. Вместе со вторым моментом это
ограничивает дисперсию квадратичной формы Радемахера.
* `two_point_sum`, `diag_sum` — свёртка суммы по индикатору пары точек и по
  диагональному индикатору.
* `sum_sgnc_four'` — четвёртый момент в мультипликативной форме.
* `quad_form_sq_expand`, `quad_form_second_moment_raw` — разложение квадрата
  квадратичной формы по четвёртому моменту.
* `quad_form_second_moment` — **второй момент квадратичной формы**: сумма по
  знаковым векторам равна `2^k·((tr A)² + ∑ i ≠ j, (A i j² + A i j·A j i))`;
  для симметричной `A` с нулевой диагональю — `2^k·2·∑ i ≠ j, A i j²`.
-/

open scoped BigOperators
open Hagi.Core

namespace Hagi.Probability

/-- Вектор-индикатор координаты. -/
def evec (a : Fin k) : Fin k → ZMod 2 := fun m => if m = a then 1 else 0

theorem sum_evec_apply (a b c₁ d : Fin k) (m : Fin k) :
    (evec a + evec b + evec c₁ + evec d) m =
      (if m = a then (1 : ZMod 2) else 0) + (if m = b then (1 : ZMod 2) else 0) +
        (if m = c₁ then (1 : ZMod 2) else 0) + (if m = d then (1 : ZMod 2) else 0) := rfl

/-- Произведение четырёх знаков координат — характер знака суммы. -/
theorem sgnc_four (c : Fin k → ZMod 2) (a b c₁ d : Fin k) :
    sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d = (chi2 (c a + c b + c c₁ + c d) : ℝ) := by
  simp only [sgnc]
  simp only [← Int.cast_mul, chi2_mul]

theorem dot_evec_sum (c : Fin k → ZMod 2) (a b c₁ d : Fin k) :
    ∑ m, (evec a + evec b + evec c₁ + evec d) m * c m = c a + c b + c c₁ + c d := by
  simp only [sum_evec_apply]
  simp only [add_mul, Finset.sum_add_distrib]
  simp

/-- **Четвёртый момент Радемахера.** Сумма знаков произведения четырёх знаков
координат равна `2^k`, когда четыре координаты дают в сумме нуль в `ZMod 2`, иначе `0`. -/
theorem sum_sgnc_four (a b c₁ d : Fin k) :
    ∑ c : Fin k → ZMod 2, sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d =
      if evec a + evec b + evec c₁ + evec d = 0 then (2 : ℝ) ^ k else 0 := by
  by_cases hw : evec a + evec b + evec c₁ + evec d = 0
  · simp only [hw, ite_eq_left]
    have h1 : ∀ c : Fin k → ZMod 2, c a + c b + c c₁ + c d = 0 := by
      intro c
      have := dot_evec_sum c a b c₁ d
      rw [← this, hw]; simp
    simp_rw [sgnc_four, h1]
    simp [chi2_zero, Fintype.card_fun]
  · simp only [ite_eq_right hw]
    simp only [sgnc_four]
    have h0 := sum_chi2_eq_zero (k := k) hw
    simp_rw [← dot_evec_sum (k := k)]
    rw [← Int.cast_zero, ← Int.cast_sum]
    exact_mod_cast h0


/-- Локальная форма: поточечная сумма значений двух одинаковых индикаторов нулевая. -/
theorem evec_add_self (a : Fin k) : evec a + evec a = 0 := by
  apply funext
  intro m
  have h0 : (2 : ZMod 2) = 0 := by decide
  simp only [Pi.add_apply, evec, ← two_mul]
  split <;> simp [h0]

/-- Сумма двух индикаторов в `ZMod 2` нулевая тогда и только тогда, когда индексы
совпадают. -/
theorem evec_two_eq_zero_iff (a b : Fin k) : evec a + evec b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have hm := congrFun h a
    simp only [Pi.zero_apply, Pi.add_apply, evec, ite_eq_left, ite_eq_right hab] at hm
    exact absurd hm (by simpa)
  · rintro rfl
    exact evec_add_self a

/-- Четыре индикатора в сумме дают нуль тогда и только тогда, когда индексы
образуют две пары. -/
theorem evec_four_eq_zero_iff (a b c₁ d : Fin k) :
    evec a + evec b + evec c₁ + evec d = 0 ↔ (a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁) := by
  have step : ∀ x y z w : Fin k, x = y → evec x + evec y + evec z + evec w = evec z + evec w := by
    intro x y z w hxy
    subst hxy
    rw [add_assoc, evec_add_self, zero_add]
  constructor
  · intro h
    by_cases hab : a = b
    · rw [step a b c₁ d hab] at h
      exact Or.inl ⟨hab, (evec_two_eq_zero_iff c₁ d).mp h⟩
    · by_cases hac : a = c₁
      · have hp : evec a + evec b + evec c₁ + evec d = evec a + evec c₁ + evec b + evec d := by ring
        rw [hp, step a c₁ b d hac] at h
        exact Or.inr (Or.inl ⟨hac, (evec_two_eq_zero_iff b d).mp h⟩)
      · by_cases had : a = d
        · have hp : evec a + evec b + evec c₁ + evec d = evec a + evec d + evec b + evec c₁ := by ring
          rw [hp, step a d b c₁ had] at h
          exact Or.inr (Or.inr ⟨had, (evec_two_eq_zero_iff b c₁).mp h⟩)
        · exfalso
          have hm : (1 : ZMod 2) = 0 := by
            have hc := congrFun h a
            simpa only [Pi.zero_apply, Pi.add_apply, evec, ite_eq_left, ite_eq_right hab, ite_eq_right hac,
              ite_eq_right had, add_zero, add_zero] using hc
          exact absurd hm (by simp)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [step a a c₁ c₁ rfl]; exact evec_add_self c₁
    · have hp : evec a + evec b + evec a + evec b = evec a + evec a + evec b + evec b := by ring
      rw [hp, step a a b b rfl]; exact evec_add_self b
    · have hp : evec a + evec b + evec b + evec a = evec a + evec a + evec b + evec b := by ring
      rw [hp, step a a b b rfl]; exact evec_add_self b


/-- **Четвёртый момент в форме пар.** Усреднённое по знакам произведение четырёх
координатных знаков равно единице ровно когда индексы разбиваются на две пары
равных, и нулю иначе. -/
theorem avg_sgnc_four (a b c₁ d : Fin k) (_hk : k ≠ 0) :
    (∑ c : Fin k → ZMod 2, sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d) / (2 : ℝ) ^ k =
      if (a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁) then 1 else 0 := by
  rw [sum_sgnc_four]
  by_cases h : evec a + evec b + evec c₁ + evec d = 0
  · have hp : (a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁) :=
      (evec_four_eq_zero_iff a b c₁ d).mp h
    rw [ite_eq_left h, ite_eq_left hp, div_self (show (2 : ℝ) ^ k ≠ 0 by positivity)]
  · have hp : ¬ ((a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁)) := fun hp => h ((evec_four_eq_zero_iff a b c₁ d).mpr hp)
    rw [ite_eq_right h, ite_eq_right hp, zero_div]

/-- **Сумма по двум выделенным точкам.** Если `a ≠ b`, то суммирование `f p q`
с индикатором `{(a,b), (b,a)}` даёт ровно `f a b + f b a`. -/
theorem two_point_sum {k : ℕ} (f : Fin k → Fin k → ℝ) (a b : Fin k) (hab : a ≠ b) :
    ∑ p, ∑ q, f p q * (if (p = a ∧ q = b) ∨ (p = b ∧ q = a) then 1 else 0)
      = f a b + f b a := by
  have hcond : ∀ p q : Fin k, f p q * (if (p = a ∧ q = b) ∨ (p = b ∧ q = a) then 1 else 0)
      = if (p = a ∧ q = b) ∨ (p = b ∧ q = a) then f p q else 0 := by
    intro p q
    split_ifs <;> ring
  simp_rw [hcond, Finset.sum_ite, Finset.sum_const_zero]
  have hinner : ∀ p : Fin k,
      (∑ q ∈ Finset.univ.filter (fun q => (p = a ∧ q = b) ∨ (p = b ∧ q = a)), f p q)
        = if p = a then f a b else if p = b then f b a else 0 := by
    intro p
    by_cases hpa : p = a
    · subst hpa
      have hs : (Finset.univ.filter (fun q => (p = p ∧ q = b) ∨ (p = b ∧ q = p))) = {b} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rcases h with hq | ⟨hc, _⟩
          · exact hq
          · exact absurd hc hab
        · intro hq
          exact Or.inl hq
      rw [hs, Finset.sum_singleton]
      simp only [reduceIte]
    · by_cases hpb : p = b
      · subst hpb
        have hs : (Finset.univ.filter (fun q => (p = a ∧ q = p) ∨ (p = p ∧ q = a))) = {a} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            rcases h with ⟨hc, _⟩ | hq
            · exact absurd hc.symm hab
            · exact hq
          · intro hq
            exact Or.inr hq
        rw [hs, Finset.sum_singleton]
        simp only [hpa, reduceIte]
      · have hs : (Finset.univ.filter (fun q => (p = a ∧ q = b) ∨ (p = b ∧ q = a))) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q h
          rw [Finset.mem_filter] at h
          rcases h.2 with ⟨hc, _⟩ | ⟨hc, _⟩
          · exact hpa hc
          · exact hpb hc
        rw [hs, Finset.sum_empty]
        simp only [hpa, hpb, reduceIte]
  simp_rw [hinner]
  have hsplit : ∀ p : Fin k, (if p = a then f a b else if p = b then f b a else 0)
      = (if p = a then f a b else 0) + (if p = b then f b a else 0) := by
    intro p
    by_cases hpa : p = a
    · have hpb : ¬ p = b := fun h => hab (hpa.symm.trans h)
      simp [hpa, hpb, hab]
    · by_cases hpb : p = b
      · have hab' : b ≠ a := fun h => hab h.symm
        simp [hpa, hpb, hab']
      · simp [hpa, hpb]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]

/-- **Диагональная сумма.** Суммирование `c·A p q` с индикатором `p = q` даёт
`c·tr A`. -/
theorem diag_sum {k : ℕ} (A : Fin k → Fin k → ℝ) (c : ℝ) :
    ∑ p, ∑ q, c * A p q * (if p = q then 1 else 0) = c * ∑ p, A p p := by
  have hcond : ∀ p q : Fin k, c * A p q * (if p = q then 1 else 0)
      = (if p = q then c * A p q else 0) := by
    intro p q
    split_ifs <;> ring
  simp_rw [hcond]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]

/-- Четвёртый момент в мультипликативной форме: сумма произведения четырёх
знаков равна `2^k`, если пары индексов совпадают как мультимножества, и нулю иначе. -/
theorem sum_sgnc_four' (a b c₁ d : Fin k) (hk : k ≠ 0) :
    ∑ c : Fin k → ZMod 2, sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d
      = (2 : ℝ) ^ k * (if (a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁)
          then 1 else 0) := by
  have h := avg_sgnc_four a b c₁ d hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_eq_iff hpos.ne'] at h
  rw [h]
  ring

/-- **Квадратичная форма Радемахера, разложение квадрата.** -/
theorem quad_form_sq_expand (A : Fin k → Fin k → ℝ) (c : Fin k → ZMod 2) :
    (∑ i, ∑ j, A i j * sgnc c i * sgnc c j) ^ 2
      = ∑ i, ∑ p, ∑ j, ∑ q, A i j * A p q
          * (sgnc c i * sgnc c j * sgnc c p * sgnc c q) := by
  rw [sq]
  simp_rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Второй момент как сумма по четырём индексам с индикатором совпадения пар. -/
theorem quad_form_second_moment_raw (A : Fin k → Fin k → ℝ) (hk : k ≠ 0) :
    (∑ c : Fin k → ZMod 2, (∑ i, ∑ j, A i j * sgnc c i * sgnc c j) ^ 2)
      = ∑ i, ∑ p, ∑ j, ∑ q, A i j * A p q
          * ((2 : ℝ) ^ k * (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p)
              then 1 else 0)) := by
  calc (∑ c : Fin k → ZMod 2, (∑ i, ∑ j, A i j * sgnc c i * sgnc c j) ^ 2)
      = ∑ i, ∑ p, ∑ j, ∑ q, A i j * A p q
          * ∑ c : Fin k → ZMod 2, (sgnc c i * sgnc c j * sgnc c p * sgnc c q) := by
        simp_rw [quad_form_sq_expand]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = ∑ i, ∑ p, ∑ j, ∑ q, A i j * A p q
          * ((2 : ℝ) ^ k * (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p)
              then 1 else 0)) := by
        simp_rw [sum_sgnc_four' _ _ _ _ hk]

/-- **Квадратичная форма Радемахера: второй момент.** Для любой матрицы `A`
среднее по знаковым векторам квадрата `∑ i j, A i j·εᵢεⱼ` равно
`(tr A)² + ∑ i ≠ j, (A i j² + A i j·A j i)`: диагональ даёт квадрат следа,
каждая недиагональная пара — свой квадрат и зеркальное произведение. Для
симметричной `A` с нулевой диагональю это `2·∑ i ≠ j, A i j²`. -/
theorem quad_form_second_moment (A : Fin k → Fin k → ℝ) (hk : k ≠ 0) :
    (∑ c : Fin k → ZMod 2, (∑ i, ∑ j, A i j * sgnc c i * sgnc c j) ^ 2)
      = (2 : ℝ) ^ k * ((∑ i, A i i) ^ 2
          + ∑ i, ∑ j ∈ Finset.univ.erase i, (A i j * A i j + A i j * A j i)) := by
  rw [quad_form_second_moment_raw A hk]
  have hL : (∑ i, ∑ p, ∑ j, ∑ q, A i j * A p q
        * ((2 : ℝ) ^ k * (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p)
            then 1 else 0)))
      = (2 : ℝ) ^ k * (∑ i, ∑ p, ∑ j, ∑ q, A i j * A p q
          * (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hL]
  congr 1
  have hS : (∑ i, ∑ p, ∑ j, ∑ q, A i j * A p q
        * (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0))
      = ∑ i, ∑ j, ∑ p, ∑ q, A i j * A p q
          * (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  rw [hS]
  have hpair : ∀ i j : Fin k, (∑ p, ∑ q, A i j * A p q
        * (if (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0))
      = if i = j then A i i * (∑ p, A p p) else (A i j * A i j + A i j * A j i) := by
    intro i j
    by_cases hij : i = j
    · have hiff : ∀ p q : Fin k,
          ((i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p)) ↔ p = q := by
        intro p q
        constructor
        · rintro (⟨_, h⟩ | ⟨hp, hq⟩ | ⟨hq, hp⟩)
          · exact h
          · exact hp.symm.trans (hij.trans hq)
          · exact hp.symm.trans (hij.symm.trans hq)
        · intro h
          exact Or.inl ⟨hij, h⟩
      simp_rw [hiff]
      rw [ite_eq_left hij, hij]
      exact diag_sum A (A j j)
    · have hiff : ∀ p q : Fin k,
          ((i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p))
            ↔ (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by
        intro p q
        constructor
        · rintro (⟨h, _⟩ | ⟨hp, hq⟩ | ⟨hq, hp⟩)
          · exact absurd h hij
          · exact Or.inl ⟨hp.symm, hq.symm⟩
          · exact Or.inr ⟨hp.symm, hq.symm⟩
        · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
          · exact Or.inr (Or.inl ⟨hp.symm, hq.symm⟩)
          · exact Or.inr (Or.inr ⟨hq.symm, hp.symm⟩)
      simp_rw [hiff]
      rw [ite_eq_right hij]
      exact two_point_sum (fun p q => A i j * A p q) i j hij
  simp_rw [hpair]
  have hrow : ∀ i : Fin k,
      (∑ j, (if i = j then A i i * (∑ p, A p p) else (A i j * A i j + A i j * A j i)))
        = A i i * (∑ p, A p p)
            + ∑ j ∈ Finset.univ.erase i, (A i j * A i j + A i j * A j i) := by
    intro i
    have h1 : ∀ j : Fin k, (if i = j then A i i * (∑ p, A p p)
          else (A i j * A i j + A i j * A j i))
        = (A i j * A i j + A i j * A j i)
            + (if i = j then A i i * (∑ p, A p p) - (A i i * A i i + A i i * A i i) else 0) := by
      intro j
      by_cases h : i = j <;> simp [h] <;> ring
    calc (∑ j, (if i = j then A i i * (∑ p, A p p) else (A i j * A i j + A i j * A j i)))
        = ∑ j, ((A i j * A i j + A i j * A j i)
            + (if i = j then A i i * (∑ p, A p p) - (A i i * A i i + A i i * A i i) else 0)) :=
          Finset.sum_congr rfl fun j _ => h1 j
      _ = (∑ j, (A i j * A i j + A i j * A j i))
            + ∑ j, (if i = j then A i i * (∑ p, A p p) - (A i i * A i i + A i i * A i i) else 0) :=
          Finset.sum_add_distrib
      _ = ((∑ j ∈ Finset.univ.erase i, (A i j * A i j + A i j * A j i))
            + (A i i * A i i + A i i * A i i))
            + (A i i * (∑ p, A p p) - (A i i * A i i + A i i * A i i)) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [← @Finset.sum_erase_add _ _ _ _ Finset.univ
              (fun j => A i j * A i j + A i j * A j i) i (Finset.mem_univ i)]
      _ = A i i * (∑ p, A p p)
            + ∑ j ∈ Finset.univ.erase i, (A i j * A i j + A i j * A j i) := by ring
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, mul_comm, pow_two]


/-- **Первый момент квадратичной формы Радемахера: среднее равно следу.**
    `Σ_c Σ_i Σ_j A i j·εᵢ(c)εⱼ(c) = 2^k · tr A`: по второму моменту знаков
    (`sum_sgnc_mul_sgnc`) остаётся только диагональ. -/
theorem quad_form_first_moment (A : Fin k → Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, (∑ i, ∑ j, A i j * sgnc c i * sgnc c j))
      = (2 : ℝ) ^ k * ∑ i, A i i := by
  calc (∑ c : Fin k → ZMod 2, (∑ i, ∑ j, A i j * sgnc c i * sgnc c j))
      = ∑ i, ∑ j, A i j * ∑ c : Fin k → ZMod 2, (sgnc c i * sgnc c j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ i, ∑ j, A i j * (if i = j then (2 : ℝ) ^ k else 0) := by
        simp only [sum_sgnc_mul_sgnc]
    _ = (2 : ℝ) ^ k * ∑ i, A i i := by
        have hrow : ∀ i : Fin k,
            (∑ j, A i j * (if i = j then (2 : ℝ) ^ k else 0)) = (2 : ℝ) ^ k * A i i := by
          intro i
          rw [Finset.sum_eq_single i]
          · simp [mul_comm]
          · intro j _ hji
            have hne : ¬ (i = j) := fun h => hji h.symm
            simp [hne]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        simp only [hrow, Finset.mul_sum]

/-- **Точная дисперсия квадратичной формы Радемахера** (закрывает O8 по этой части).
    `Var(X) = E[X²] − (E X)² = Σ_{i≠j} (A i j² + A i j·A j i)`; для симметричной `A` —
    `2·Σ_{i≠j} A i j²`. Следует из `quad_form_second_moment` и `quad_form_first_moment`. -/
theorem quad_form_variance (A : Fin k → Fin k → ℝ) (hk : k ≠ 0) :
    (∑ c : Fin k → ZMod 2, (∑ i, ∑ j, A i j * sgnc c i * sgnc c j) ^ 2) / (2 : ℝ) ^ k
      - ((∑ c : Fin k → ZMod 2, (∑ i, ∑ j, A i j * sgnc c i * sgnc c j)) / (2 : ℝ) ^ k) ^ 2
      = ∑ i, ∑ j ∈ Finset.univ.erase i, (A i j * A i j + A i j * A j i) := by
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [quad_form_second_moment A hk, quad_form_first_moment A]
  field_simp
  ring


end Hagi.Probability
