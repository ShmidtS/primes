/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic




/-!
# Телескопическое распространение ошибки последовательного прохода сжатия

Ошибка последовательного (телескопического) прохода сжатия подчиняется
аффинной рекурсии `δ_{l+1} = J_l δ_l + r_l`, свёрнутой через `propagate`.

* `propagate_bound` — если `‖J_l‖ ≤ α` и `‖r_l‖ ≤ ρ` для каждого
  слоя, то `‖δ_L‖ ≤ α^L ‖δ₀‖ + ρ Σ_{i<L} αⁱ`.
* `propagate_bound_contractive` — при `α = 1` это вырождается в
  простую сумму `‖δ_L‖ ≤ ‖δ₀‖ + L ρ`.
* `propagate_sq_bound` — при гипотезе квадратичной `α`-контракции каждого
  `J_l` и ортогональности каждого нового
  остатка квадрат ошибки удовлетворяет
  `‖δ_L‖² ≤ α^(2L) ‖δ₀‖² + Σ_l w_l ρ_l²` с весами слоёв
  `w_l = Π_{k>l} α_k²`, заданными `weightedResidual`.
* `propagate_sub` — тождество аффинной разности: остатки
  двух проходов сокращаются, оставляя линейную свёртку `propagateLin`.
* `propagateLin_norm_le` — линейная свёртка сжимается на
  `cascadeGain L = ∏ ‖J_l‖` (произведение по слоям, точнее, чем
  равномерное `α ^ L`); `cascadeGain_le_one` схлопывает его для
  нерасширяющих стеков.
-/

namespace Hagi.Core

open scoped Matrix Matrix.Norms.Operator

/-- Один шаг телескопической рекурсии `δ_{l+1} = J_l δ_l + r_l`,
свёрнутый по всему списку слоёв: `propagate L δ₀` — вектор ошибки
после выполнения прохода `L` последовательного сжатия, стартуя от `δ₀`. -/
def propagate {n : Type*} [Fintype n] [DecidableEq n]
    (L : List (Matrix n n ℝ × (n → ℝ))) (δ₀ : n → ℝ) : n → ℝ :=
  L.foldl (fun δ p => p.1 *ᵥ δ + p.2) δ₀

/-- Проход по `p :: L` от `δ₀` — это проход по `L`
от одного аффинного шага `J_p δ₀ + r_p`: в этом и состоит сам принцип
телескопирования. -/
theorem propagate_cons {n : Type*} [Fintype n] [DecidableEq n]
    (p : Matrix n n ℝ × (n → ℝ)) (L : List (Matrix n n ℝ × (n → ℝ)))
    (δ₀ : n → ℝ) :
    propagate (p :: L) δ₀ = propagate L (p.1 *ᵥ δ₀ + p.2) := rfl

/-- Если `‖p.1‖ ≤ α` (операторная норма) и `‖p.2‖ ≤ ρ` для каждого слоя
`p` из `L`, то `‖propagate L δ₀‖ ≤ α ^ L.length * ‖δ₀‖ +
(∑ i ∈ Finset.range L.length, α ^ i) * ρ`. -/
theorem propagate_bound {n : Type*} [Fintype n] [DecidableEq n] (α ρ : ℝ)
    (hα : 0 ≤ α) (L : List (Matrix n n ℝ × (n → ℝ))) (δ₀ : n → ℝ)
    (hJ : ∀ p ∈ L, ‖p.1‖ ≤ α) (hr : ∀ p ∈ L, ‖p.2‖ ≤ ρ) :
    ‖propagate L δ₀‖ ≤ α ^ L.length * ‖δ₀‖ +
      (∑ i ∈ Finset.range L.length, α ^ i) * ρ := by
  induction L generalizing δ₀ with
  | nil =>
    simp [propagate]
  | cons p L ih =>
    have hJL : ∀ q ∈ L, ‖q.1‖ ≤ α := fun q hq => hJ q (List.Mem.tail p hq)
    have hrL : ∀ q ∈ L, ‖q.2‖ ≤ ρ := fun q hq => hr q (List.Mem.tail p hq)
    have hpa : ‖p.1‖ ≤ α := hJ p (List.Mem.head L)
    have hpb : ‖p.2‖ ≤ ρ := hr p (List.Mem.head L)
    have key : ‖p.1 *ᵥ δ₀‖ ≤ α * ‖δ₀‖ :=
      (Matrix.linfty_opNorm_mulVec p.1 δ₀).trans
        (mul_le_mul_of_nonneg_right hpa (norm_nonneg δ₀))
    have hstep : ‖p.1 *ᵥ δ₀ + p.2‖ ≤ α * ‖δ₀‖ + ρ :=
      (norm_add_le _ _).trans (add_le_add key hpb)
    rw [propagate_cons]
    simp only [List.length_cons]
    refine le_trans (ih (p.1 *ᵥ δ₀ + p.2) hJL hrL) ?_
    refine le_trans
      (add_le_add (mul_le_mul_of_nonneg_left hstep (pow_nonneg hα _)) le_rfl) ?_
    rw [Finset.sum_range_succ, pow_succ]
    exact le_of_eq (by ring)

/-- Если `‖p.1‖ ≤ 1` и `‖p.2‖ ≤ ρ` для каждого слоя, то
`‖propagate L δ₀‖ ≤ ‖δ₀‖ + L.length * ρ`. -/
theorem propagate_bound_contractive {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : ℝ) (L : List (Matrix n n ℝ × (n → ℝ))) (δ₀ : n → ℝ)
    (hα : ∀ p ∈ L, ‖p.1‖ ≤ 1) (hr : ∀ p ∈ L, ‖p.2‖ ≤ ρ) :
    ‖propagate L δ₀‖ ≤ ‖δ₀‖ + L.length * ρ := by
    have h := propagate_bound (1 : ℝ) ρ zero_le_one L δ₀ hα hr
    have h2 : ∑ i ∈ Finset.range L.length, (1 : ℝ) ^ i = L.length := by
      simp
    rw [one_pow, h2, one_mul] at h
    exact h

/-! ## Накопление второго момента (взвешенное) и бюджет бит -/

section SecondMoment

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Взвешенный бюджет квадратичных остатков прохода сжатия:
новый квадратичный остаток каждого слоя, умноженный на квадраты
контракций `α²` всех более поздних слоёв:
`weightedResidual α (p :: L) = α ^ (2 * L.length) * (p.2 ⬝ᵥ p.2) +
weightedResidual α L`. -/
def weightedResidual (α : ℝ) : List (Matrix n n ℝ × (n → ℝ)) → ℝ
  | [] => 0
  | p :: L => α ^ (2 * L.length) * (p.2 ⬝ᵥ p.2) + weightedResidual α L

/-- Если якобиан каждого слоя — квадратичная `α`-контракция
(`(J *ᵥ δ) ⬝ᵥ (J *ᵥ δ) ≤ α ^ 2 * (δ ⬝ᵥ δ)`), и каждый новый остаток
ортогонален распространяемой ошибке, то квадрат ошибки
удовлетворяет `(propagate L δ₀) ⬝ᵥ (propagate L δ₀) ≤ α ^ (2 * L.length) *
(δ₀ ⬝ᵥ δ₀) + weightedResidual α L`. -/
theorem propagate_sq_bound (α : ℝ) (hα : 0 ≤ α)
    (L : List (Matrix n n ℝ × (n → ℝ))) (δ₀ : n → ℝ)
    (hJ : ∀ p ∈ L, ∀ δ, (p.1 *ᵥ δ) ⬝ᵥ (p.1 *ᵥ δ) ≤ α ^ 2 * (δ ⬝ᵥ δ))
    (horth : ∀ p ∈ L, ∀ δ, (p.1 *ᵥ δ) ⬝ᵥ p.2 = 0) :
    (propagate L δ₀) ⬝ᵥ (propagate L δ₀)
      ≤ α ^ (2 * L.length) * (δ₀ ⬝ᵥ δ₀) + weightedResidual α L := by
  induction L generalizing δ₀ with
  | nil =>
    simp [propagate, weightedResidual]
  | cons p L ih =>
    have hJL : ∀ q ∈ L, ∀ δ, (q.1 *ᵥ δ) ⬝ᵥ (q.1 *ᵥ δ) ≤ α ^ 2 * (δ ⬝ᵥ δ) :=
      fun q hq => hJ q (List.Mem.tail p hq)
    have horthL : ∀ q ∈ L, ∀ δ, (q.1 *ᵥ δ) ⬝ᵥ q.2 = 0 :=
      fun q hq => horth q (List.Mem.tail p hq)
    have hpJ : ∀ δ, (p.1 *ᵥ δ) ⬝ᵥ (p.1 *ᵥ δ) ≤ α ^ 2 * (δ ⬝ᵥ δ) :=
      hJ p (List.Mem.head L)
    have hporth : ∀ δ, (p.1 *ᵥ δ) ⬝ᵥ p.2 = 0 := horth p (List.Mem.head L)
    have hstep : (p.1 *ᵥ δ₀ + p.2) ⬝ᵥ (p.1 *ᵥ δ₀ + p.2)
        ≤ α ^ 2 * (δ₀ ⬝ᵥ δ₀) + p.2 ⬝ᵥ p.2 := by
      have hexp : (p.1 *ᵥ δ₀ + p.2) ⬝ᵥ (p.1 *ᵥ δ₀ + p.2)
          = (p.1 *ᵥ δ₀) ⬝ᵥ (p.1 *ᵥ δ₀) + 2 * ((p.1 *ᵥ δ₀) ⬝ᵥ p.2)
            + p.2 ⬝ᵥ p.2 := by
        simp only [dotProduct, Pi.add_apply]
        have h1 : ∀ i : n,
            ((p.1 *ᵥ δ₀) i + p.2 i) * ((p.1 *ᵥ δ₀) i + p.2 i)
              = (p.1 *ᵥ δ₀) i * ((p.1 *ᵥ δ₀) i)
                + 2 * ((p.1 *ᵥ δ₀) i * p.2 i) + p.2 i * p.2 i := fun _ => by ring
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hporth δ₀, mul_zero, add_zero]
      exact add_le_add_left (hpJ δ₀) _
    rw [propagate_cons]
    have ih1 := ih (p.1 *ᵥ δ₀ + p.2) hJL horthL
    refine le_trans ih1 ?_
    rw [show weightedResidual α (p :: L)
        = α ^ (2 * L.length) * (p.2 ⬝ᵥ p.2) + weightedResidual α L from rfl]
    have hpow : α ^ (2 * (L.length + 1)) = α ^ (2 * L.length) * α ^ 2 := by
      rw [show 2 * (L.length + 1) = 2 * L.length + 2 by omega, pow_add]
    have hmul : α ^ (2 * L.length) * ((p.1 *ᵥ δ₀ + p.2) ⬝ᵥ (p.1 *ᵥ δ₀ + p.2))
        ≤ α ^ (2 * L.length) * (α ^ 2 * (δ₀ ⬝ᵥ δ₀) + p.2 ⬝ᵥ p.2) :=
      mul_le_mul_of_nonneg_left hstep (pow_nonneg hα _)
    simp only [List.length_cons]
    rw [hpow]
    nlinarith [hmul, sq_nonneg (α ^ (2 * L.length))]

end SecondMoment

/-! ## Механизм линейной каскадности: утечка проецируемого адаптера

Разность двух проходов по ОДНОМУ И ТОМУ ЖЕ стеку сокращает
остатки отдельных слоёв (они входят в обе оценки), поэтому
возмущение (`leak`) подчиняется чисто линейной рекурсии,
управляемой произведением операторных норм по слоям (используется в
`Hagi.Architecture.CascadeLeak`). -/

section LinearCascade

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Чисто линейная часть телескопического прохода: свёртка
`δ ↦ p.1 *ᵥ δ` по стеку, без остатков по слоям. -/
def propagateLin
    (L : List (Matrix n n ℝ × (n → ℝ))) (δ₀ : n → ℝ) : n → ℝ :=
  L.foldl (fun δ p => p.1 *ᵥ δ) δ₀

/-- Тождество аффинной разности: остатки двух проходов
сокращаются МЕЖДУ оценками, и разность — в точности линейная
свёртка разности входов. -/
theorem propagate_sub
    (L : List (Matrix n n ℝ × (n → ℝ))) (a b : n → ℝ) :
    propagate L a - propagate L b = propagateLin L (a - b) := by
  induction L generalizing a b with
  | nil => simp [propagate, propagateLin]
  | cons p L ih =>
    rw [propagate_cons, propagate_cons, ih]
    have hstep : p.1 *ᵥ a + p.2 - (p.1 *ᵥ b + p.2) = p.1 *ᵥ (a - b) := by
      funext i
      have hi : ∀ x : n, p.1 i x * (a x - b x)
          = p.1 i x * a x - p.1 i x * b x := fun _ => by ring
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply]
      rw [Finset.sum_congr rfl (fun x _ => hi x), Finset.sum_sub_distrib]
      ring
    rw [hstep]
    rfl

/-- Линейная свёртка в точности однородна по входному вектору. -/
theorem propagateLin_smul
    (L : List (Matrix n n ℝ × (n → ℝ))) (w : ℝ) (δ₀ : n → ℝ) :
    propagateLin L (w • δ₀) = w • propagateLin L δ₀ := by
  induction L generalizing δ₀ with
  | nil => simp [propagateLin]
  | cons p L ih =>
    have hstep : p.1 *ᵥ (w • δ₀) = w • (p.1 *ᵥ δ₀) := by
      funext i
      simp [Matrix.mulVec, dotProduct_smul]
    show propagateLin L (p.1 *ᵥ (w • δ₀)) = w • propagateLin L (p.1 *ᵥ δ₀)
    rw [hstep, ih]

/-- Усиление стека: произведение операторных норм по слоям.
Это честный `L_stack = ∏ L_m` оценки утечки каскада
(точнее, чем равномерное `α ^ L.length` из `propagate_bound`). -/
noncomputable def cascadeGain
    (L : List (Matrix n n ℝ × (n → ℝ))) : ℝ :=
  (L.map fun p => ‖p.1‖).prod

/-- Линейная свёртка сжимается на усиление стека:
`‖propagateLin L δ₀‖ ≤ cascadeGain L * ‖δ₀‖`. -/
theorem propagateLin_norm_le
    (L : List (Matrix n n ℝ × (n → ℝ))) (δ₀ : n → ℝ) :
    ‖propagateLin L δ₀‖ ≤ cascadeGain L * ‖δ₀‖ := by
  induction L generalizing δ₀ with
  | nil => simp [propagateLin, cascadeGain]
  | cons p L ih =>
    have key : ‖p.1 *ᵥ δ₀‖ ≤ ‖p.1‖ * ‖δ₀‖ :=
      (Matrix.linfty_opNorm_mulVec p.1 δ₀).trans
        (mul_le_mul_of_nonneg_right le_rfl (norm_nonneg δ₀))
    have hprod : 0 ≤ cascadeGain L :=
      List.prod_nonneg (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨q, _, rfl⟩ := hx
        exact norm_nonneg q.1)
    show ‖propagateLin L (p.1 *ᵥ δ₀)‖ ≤ cascadeGain (p :: L) * ‖δ₀‖
    simp only [cascadeGain, List.map_cons, List.prod_cons]
    calc ‖propagateLin L (p.1 *ᵥ δ₀)‖ ≤ cascadeGain L * ‖p.1 *ᵥ δ₀‖ := ih _
      _ ≤ cascadeGain L * (‖p.1‖ * ‖δ₀‖) :=
          mul_le_mul_of_nonneg_left key hprod
      _ = ‖p.1‖ * cascadeGain L * ‖δ₀‖ := by ring

/-- Если каждый слой нерасширяющий (`‖p.1‖ ≤ 1`, форма гипотезы
из `propagate_bound_contractive`), усиление стека не превосходит
единицы. -/
theorem cascadeGain_le_one
    (L : List (Matrix n n ℝ × (n → ℝ))) (hα : ∀ p ∈ L, ‖p.1‖ ≤ 1) :
    cascadeGain L ≤ 1 := by
  induction L with
  | nil => simp [cascadeGain]
  | cons p L ih =>
    have hL : ∀ q ∈ L, ‖q.1‖ ≤ 1 := fun q hq => hα q (List.Mem.tail p hq)
    have hp : ‖p.1‖ ≤ 1 := hα p (List.Mem.head L)
    have hnn : 0 ≤ cascadeGain L :=
      List.prod_nonneg (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨q, _, rfl⟩ := hx
        exact norm_nonneg q.1)
    have hnn' : 0 ≤ (List.map (fun q : Matrix n n ℝ × (n → ℝ) => ‖q.1‖) L).prod := hnn
    have hpp := mul_le_mul hp (ih hL) hnn' zero_le_one
    simp only [cascadeGain] at hpp
    simp only [cascadeGain, List.map_cons, List.prod_cons]
    linarith [hpp]

end LinearCascade

variable {n : Type*} [Fintype n]

/-- Евклидова норма из `dotProduct`: `dpNorm v = √(v ⬝ᵥ v)`. -/
noncomputable def dpNorm (v : n → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

theorem dotProduct_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

theorem dpNorm_nonneg (v : n → ℝ) : 0 ≤ dpNorm v := Real.sqrt_nonneg _

theorem dpNorm_sq (v : n → ℝ) : (dpNorm v) ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg v)

/-- Коши–Буняковская в `dotProduct`-форме. -/
theorem dotProduct_le_dpNorm_mul (v w : n → ℝ) : v ⬝ᵥ w ≤ dpNorm v * dpNorm w := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) v w
  have h' : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using h
  have hB : 0 ≤ dpNorm v * dpNorm w := mul_nonneg (dpNorm_nonneg v) (dpNorm_nonneg w)
  have hBsq : (dpNorm v * dpNorm w) ^ 2 = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    rw [mul_pow, dpNorm_sq, dpNorm_sq]
  exact le_of_sq_le_sq (by rw [hBsq]; exact h') hB

theorem dotProduct_add_expand (v w : n → ℝ) :
    (v + w) ⬝ᵥ (v + w) = v ⬝ᵥ v + 2 * (v ⬝ᵥ w) + w ⬝ᵥ w := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  have hc : w ⬝ᵥ v = v ⬝ᵥ w := dotProduct_comm w v
  linarith

/-- Треугольник для `dpNorm`. -/
theorem dpNorm_add_le (v w : n → ℝ) : dpNorm (v + w) ≤ dpNorm v + dpNorm w := by
  have hexp := dotProduct_add_expand v w
  have hcs := dotProduct_le_dpNorm_mul v w
  have hsq : (v + w) ⬝ᵥ (v + w) ≤ (dpNorm v + dpNorm w) ^ 2 := by
    rw [hexp]
    have h1 := dpNorm_sq v
    have h2 := dpNorm_sq w
    nlinarith [hcs, h1, h2, dpNorm_nonneg v, dpNorm_nonneg w]
  calc dpNorm (v + w) = Real.sqrt ((v + w) ⬝ᵥ (v + w)) := rfl
    _ ≤ Real.sqrt ((dpNorm v + dpNorm w) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = dpNorm v + dpNorm w := Real.sqrt_sq (by linarith [dpNorm_nonneg v, dpNorm_nonneg w])

/-- **Горизонт-граница TBPTT**: нерастягивающий ствол `T` (в `dotProduct`-норме) с
остатком `‖r_t‖ ≤ ρ` копит ошибку линейно: `‖e_t‖ ≤ ‖e_0‖ + t·ρ`. -/
theorem tbptt_horizon_bound (T : (n → ℝ) → (n → ℝ))
    (hT : ∀ v, T v ⬝ᵥ T v ≤ v ⬝ᵥ v) (e r : ℕ → (n → ℝ)) (ρ : ℝ)
    (hr : ∀ t, dpNorm (r t) ≤ ρ)
    (hstep : ∀ t, e (t + 1) = T (e t) + r t) :
    ∀ t, dpNorm (e t) ≤ dpNorm (e 0) + t * ρ := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    push_cast
    have hTle : dpNorm (T (e t)) ≤ dpNorm (e t) := Real.sqrt_le_sqrt (hT (e t))
    rw [hstep t]
    calc dpNorm (T (e t) + r t) ≤ dpNorm (T (e t)) + dpNorm (r t) :=
          dpNorm_add_le (T (e t)) (r t)
      _ ≤ dpNorm (e t) + ρ := add_le_add hTle (hr t)
      _ ≤ (dpNorm (e 0) + t * ρ) + ρ := by linarith
      _ = dpNorm (e 0) + (t + 1) * ρ := by ring

end Hagi.Core

