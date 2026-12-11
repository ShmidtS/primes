import Hagi.State.LyapunovBuffer

/-!
# STORM-потенциал на каноническом состоянии (векторная форма)

Скалярный `phi` из `LyapunovBuffer` предполагает неподвижный градиент. Здесь
разрыв считается к НОВОМУ градиенту `g'` после шага, и доказано ядро STORM:
шаг момента сжимает разрыв, если сдвиг градиента мал относительно разрыва.
Цель — заменить невыполнимый `fullObjective` (`fullObjective_not_descent_target`)
на `stormPhi` в модулях, которые сегодня берут спуск по `fullObjective` посылкой.
-/

open Hagi.State

namespace Hagi.State.StormPhi

/-- Сумма квадратов координат `x i - y i`. -/
def diffSq {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

theorem diffSq_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ diffSq x y := by
  unfold diffSq; positivity

/-- Треугольник в квадрате: `∑ (a + b)² ≤ (√∑a² + √∑b²)²` (Коши–Буняковский). -/
theorem sum_sq_add_le {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, (a i + b i) ^ 2) ≤ (√(∑ i, a i ^ 2) + √(∑ i, b i ^ 2)) ^ 2 := by
  have hA : 0 ≤ ∑ i, a i ^ 2 := by positivity
  have hB : 0 ≤ ∑ i, b i ^ 2 := by positivity
  have hCsq : (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hC : ∑ i, a i * b i ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) := by
    by_cases hS : 0 ≤ ∑ i, a i * b i
    · have := (Real.le_sqrt hS (by positivity)).2 hCsq
      rwa [Real.sqrt_mul hA] at this
    · exact le_trans (le_of_not_ge hS) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have e : ∀ i, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have sA := Real.sq_sqrt hA
  have sB := Real.sq_sqrt hB
  nlinarith

variable {n a e q r c k : ℕ}

/-- STORM-потенциал канонического состояния: энергия плюс `lam`·(разрыв момента и градиента `g`)². -/
def stormPhi (g : Fin n → ℝ) (lam : ℝ) (s : CanonicalTrainState n a e q r c k) : ℝ :=
  energy s.core + lam * diffSq s.core.opt.m g

theorem stormPhi_at_grad (g : Fin n → ℝ) (lam : ℝ) (s : CanonicalTrainState n a e q r c k)
    (h : s.core.opt.m = g) : stormPhi g lam s = energy s.core := by
  unfold stormPhi diffSq; rw [h]
  have h0 : (∑ i, (g i - g i) ^ 2) = 0 := Finset.sum_eq_zero (fun i _ => by ring)
  rw [h0]; ring

/-- **Сжатие разрыва шагом момента.** Для `m' = (1−β)·m + β·g'` разрыв к новому градиенту
`g'` не превосходит `((1−β)(1+κ))²·diffSq m g`, если сдвиг градиента ограничен
`diffSq g g' ≤ κ²·diffSq m g`. При `κ < β/(1−β)` разрыв строго сжимается. -/
theorem momentum_gap_contract (m g g' : Fin n → ℝ) (β κ : ℝ) (hβ1 : β ≤ 1) (hκ' : 0 ≤ κ)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq m g) :
    diffSq ((1 - β) • m + β • g') g'
      ≤ ((1 - β) * (1 + κ)) ^ 2 * diffSq m g := by
  have hA : 0 ≤ diffSq m g := diffSq_nonneg _ _
  have h0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have e : ∀ i, ((1 - β) • m + β • g') i - g' i = (1 - β) * ((m i - g i) + (g i - g' i)) := by
    intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]; ring
  have h1 : diffSq ((1 - β) • m + β • g') g'
      = (1 - β) ^ 2 * (∑ i, ((m i - g i) + (g i - g' i)) ^ 2) := by
    unfold diffSq
    rw [Finset.sum_congr rfl (fun i _ => by rw [e i, mul_pow]), ← Finset.mul_sum]
  have h2 := sum_sq_add_le (fun i => m i - g i) (fun i => g i - g' i)
  have hA' : (∑ i, (m i - g i) ^ 2) = diffSq m g := rfl
  have hB' : (∑ i, (g i - g' i) ^ 2) = diffSq g g' := rfl
  rw [hA', hB'] at h2
  have hk : √(diffSq g g') ≤ κ * √(diffSq m g) := by
    calc √(diffSq g g') ≤ √(κ ^ 2 * diffSq m g) := Real.sqrt_le_sqrt hκ
      _ = κ * √(diffSq m g) := by rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ']
  have hs : (√(diffSq m g) + √(diffSq g g')) ^ 2
      = diffSq m g + 2 * (√(diffSq m g) * √(diffSq g g')) + diffSq g g' := by
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt (diffSq_nonneg g g')]
  rw [hs] at h2
  have sA : 0 ≤ √(diffSq m g) := Real.sqrt_nonneg _
  have sK : 0 ≤ κ * √(diffSq m g) := mul_nonneg hκ' sA
  have hsq : (1 - β) ^ 2 * (∑ i, ((m i - g i) + (g i - g' i)) ^ 2)
      ≤ ((1 - β) * (1 + κ)) ^ 2 * diffSq m g := by
    have hstep : (1 - β) ^ 2 * (∑ i, ((m i - g i) + (g i - g' i)) ^ 2)
        ≤ (1 - β) ^ 2 * ((√(diffSq m g) + κ * √(diffSq m g)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hprod : √(diffSq m g) * √(diffSq g g') ≤ √(diffSq m g) * (κ * √(diffSq m g)) :=
        mul_le_mul_of_nonneg_left hk sA
      have hD2 : √(diffSq g g') ^ 2 ≤ (κ * √(diffSq m g)) ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) sK).2 hk
      nlinarith
    have hlast : (1 - β) ^ 2 * ((√(diffSq m g) + κ * √(diffSq m g)) ^ 2)
        = ((1 - β) * (1 + κ)) ^ 2 * diffSq m g := by
      have := Real.sq_sqrt hA
      nlinarith
    exact hstep.trans_eq hlast
  nlinarith

/-- **Убывание STORM-потенциала**: если сертификат шага даёт падение энергии не меньше
`σ·diffSq m g` (спуск вдоль момента) и разрыв сжат в `ρ² ≤ 1` раз, то потенциал
убывает не меньше чем на `σ·diffSq m g`. Условие на энергию — посылка сертификата шага. -/
theorem stormPhi_descent (g g' : Fin n → ℝ) (lam σ ρ : ℝ) (hlam : 0 ≤ lam)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (s s' : CanonicalTrainState n a e q r c k)
    (hgap : diffSq s'.core.opt.m g' ≤ ρ ^ 2 * diffSq s.core.opt.m g)
    (hE : energy s'.core + σ * diffSq s.core.opt.m g ≤ energy s.core) :
    stormPhi g' lam s' + σ * diffSq s.core.opt.m g ≤ stormPhi g lam s := by
  unfold stormPhi
  have h2 : ρ ^ 2 * diffSq s.core.opt.m g ≤ diffSq s.core.opt.m g := by
    have := pow_le_one₀ (n := 2) hρ hρ1
    nlinarith [diffSq_nonneg s.core.opt.m g]
  have h3 : lam * diffSq s'.core.opt.m g' ≤ lam * diffSq s.core.opt.m g :=
    (mul_le_mul_of_nonneg_left hgap hlam).trans (mul_le_mul_of_nonneg_left h2 hlam)
  linarith

end Hagi.State.StormPhi
