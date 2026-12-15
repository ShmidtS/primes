/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
/-!
# Равновесная петля с шумом: сходимость к шумовому аттрактору

Мост между `HAGI` и равновесной (deep-equilibrium) петлёй аналогового
оптического компьютера (Kalinin et al., Nature 645, 354, 2025, Eq. (2)):

  s_{t+1} = T(s_t) + ξ_t,   T — κ-сжатие,  ‖ξ_t‖ ≤ σ.

Доказано: `dist (s t) p ≤ κ^t·dist (s 0) p + σ·(1 − κ^t)/(1 − κ)`, где `p` —
неподвижная точка `T`. Следствия: равномерная граница `σ/(1−κ)` по всем `t`
(шум не накапливается) и попадание в `ε`-окрестность при `σ ≤ ε(1−κ)/2`.

Контраст с разомкнутым стеком: там ошибка переносится аддитивно и растёт
линейно по глубине; здесь она ограничена геометрической суммой при любой
глубине итераций.
-/

namespace Hagi.Dynamics.DEQContraction

/-- Чисто арифметическое ядро рекурсии `d (t+1) ≤ σ + κ·d t`. -/
theorem rec_bound (d : ℕ → ℝ) (σ κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1) (_hσ : 0 ≤ σ)
    (hd : ∀ t, d (t + 1) ≤ σ + κ * d t) (h0 : 0 ≤ d 0) :
    ∀ t, d t ≤ κ ^ t * d 0 + σ * (1 - κ ^ t) / (1 - κ) := by
  have h1k : (1 : ℝ) - κ ≠ 0 := ne_of_gt (by linarith)
  have eF : ∀ n, σ * (1 - κ ^ (n + 1)) / (1 - κ) = σ + κ * (σ * (1 - κ ^ n) / (1 - κ)) := by
    intro n
    rw [pow_succ]
    field_simp
    ring
  intro t
  induction t with
  | zero => simp
  | succ n ih =>
    calc d (n + 1) ≤ σ + κ * d n := hd n
      _ ≤ σ + κ * (κ ^ n * d 0 + σ * (1 - κ ^ n) / (1 - κ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hκ0)
      _ = κ ^ (n + 1) * d 0 + σ * (1 - κ ^ (n + 1)) / (1 - κ) := by
          rw [mul_add, eF n, add_comm, add_left_comm]
          have := pow_succ κ n
          nlinarith

/-- **Сходимость равновесной петли с шумом к аттрактору.** -/
theorem deq_noise_bound {X : Type*} [PseudoMetricSpace X] (T : X → X) (p : X) (σ κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hσ : 0 ≤ σ)
    (hfix : T p = p)
    (hcontr : ∀ x y, dist (T x) (T y) ≤ κ * dist x y)
    (s : ℕ → X) (hs : ∀ t, dist (s (t + 1)) (T (s t)) ≤ σ) :
    ∀ t, dist (s t) p ≤ κ ^ t * dist (s 0) p + σ * (1 - κ ^ t) / (1 - κ) := by
  have hstep : ∀ t, dist (s (t + 1)) p ≤ σ + κ * dist (s t) p := by
    intro t
    have hz : dist (T p) p = 0 := by rw [hfix]; exact dist_self _
    calc dist (s (t + 1)) p
        ≤ dist (s (t + 1)) (T (s t)) + dist (T (s t)) p :=
            dist_triangle (s (t + 1)) (T (s t)) p
      _ ≤ dist (s (t + 1)) (T (s t)) + (dist (T (s t)) (T p) + dist (T p) p) := by
          exact add_le_add le_rfl (dist_triangle (T (s t)) (T p) p)
      _ ≤ σ + (κ * dist (s t) p + 0) := add_le_add (hs t) (add_le_add (hcontr _ _) hz.le)
      _ = σ + κ * dist (s t) p := by ring
  exact rec_bound (fun t => dist (s t) p) σ κ hκ0 hκ hσ hstep dist_nonneg

/-- **Равномерная по времени граница: шум не накапливается.** -/
theorem deq_noise_bound_uniform {X : Type*} [PseudoMetricSpace X] (T : X → X) (p : X) (σ κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hσ : 0 ≤ σ)
    (hfix : T p = p)
    (hcontr : ∀ x y, dist (T x) (T y) ≤ κ * dist x y)
    (s : ℕ → X) (hs : ∀ t, dist (s (t + 1)) (T (s t)) ≤ σ) (t : ℕ) :
    dist (s t) p ≤ κ ^ t * dist (s 0) p + σ / (1 - κ) := by
  have h1k : (0 : ℝ) < 1 - κ := by linarith
  have hpow : κ ^ t ≥ (0 : ℝ) := pow_nonneg hκ0 t
  have hs' : σ * (1 - κ ^ t) / (1 - κ) ≤ σ / (1 - κ) := by
    apply (div_le_div_iff_of_pos_right h1k).2
    nlinarith
  exact (deq_noise_bound T p σ κ hκ0 hκ hσ hfix hcontr s hs t).trans (add_le_add_right hs' _)

/-- **Попадание в ε-окрестность аттрактора.** -/
theorem deq_within_eps {X : Type*} [PseudoMetricSpace X] (T : X → X) (p : X) (σ κ ε : ℝ)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hσ : 0 ≤ σ)
    (hfix : T p = p)
    (hcontr : ∀ x y, dist (T x) (T y) ≤ κ * dist x y)
    (s : ℕ → X) (hs : ∀ t, dist (s (t + 1)) (T (s t)) ≤ σ)
    (hσs : σ ≤ ε * (1 - κ) / 2) (t : ℕ) (ht : κ ^ t * dist (s 0) p ≤ ε / 2) :
    dist (s t) p ≤ ε := by
  have hs' : σ / (1 - κ) ≤ ε / 2 := by
    have h1k : (0 : ℝ) < 1 - κ := by linarith
    have := hσs
    apply (div_le_iff₀ h1k).2
    nlinarith
  linarith [deq_noise_bound_uniform T p σ κ hκ0 hκ hσ hfix hcontr s hs t, ht, hs']

end Hagi.Dynamics.DEQContraction

/-! ### Итерация не расширяет рецептивное поле

Утверждение внешнего синтеза: «равновесная петля с динамической глубиной остановки
`T(x)` преодолевает границу `SeesOnlyA` (`no_isOptimal_zero`) при неизменном объёме
параметров». Оно ложно в части *рецептивного поля*: если оператор петли `T` не
зависит от `b`, то и любая его итерация (любое число шагов, любая глубина
остановки) не зависит от `b`. Итерация увеличивает вычислительную глубину, но не
то, что модель видит на входе; граница `I(b;Y|a)` переносится на DEQ дословно.
-/

/-- Итерации `a`-только оператора остаются `a`-только: равновесная петля не
расширяет рецептивное поле. -/
theorem iter_seesOnlyA {A B Y : Type*} (T : A → B → Y → (Y → ℝ) → ℝ)
    (hT : ∀ a b b' y z, T a b y z = T a b' y z) (z : A → B → Y → ℝ)
    (hz : ∀ a b b' y, z a b y = z a b' y) (n : ℕ)
    (iter : ℕ → (A → B → Y → ℝ)) (h0 : iter 0 = z)
    (hs : ∀ k, iter (k + 1) = fun a b y => T a b y (iter k a b)) :
    ∀ a b b' y, iter n a b y = iter n a b' y := by
  induction n with
  | zero => intro a b b' y; rw [h0]; exact hz a b b' y
  | succ k ih =>
      intro a b b' y
      simp only [hs k]
      rw [hT a b b' y (iter k a b)]
      exact congrArg (T a b' y) (funext (ih a b b'))
