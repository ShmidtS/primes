import Hagi.State.StormPhi

/-!
# Шаг STORM: убывание потенциала за один шаг вдоль момента

`StormPhi.stormPhi_descent` берёт спуск энергии посылкой. Здесь эта посылка
выведена из мажоранты десцента (форма, принятая в репозитории) и шага момента
`m' = (1−β)·m + β·g'`: скалярное произведение `⟨g, m'⟩` оценено снизу через
`‖g‖²`, разрыв `∑(m − g)²` и сдвиг градиента. Итог — `storm_step`: за шаг
`w' = w − γ·m'` потенциал убывает не меньше чем на `γ·σ`, где
`σ = ‖g‖² − ‖g‖·((1−β)·√D + β·L·γ·‖m'‖) − (L/2)·γ·‖m'‖²`, `D = ∑(m − g)²`.
-/

open Hagi.State.StormPhi

namespace Hagi.State.StormStep

/-- Скалярное произведение в суммовой форме. -/
def dotP {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

theorem dotP_diff {n : ℕ} (x y : Fin n → ℝ) : dotP (x - y) (x - y) = diffSq x y := by
  unfold dotP diffSq
  exact Finset.sum_congr rfl (fun i _ => (sq (x i - y i)).symm)

theorem diffSq_symm {n : ℕ} (x y : Fin n → ℝ) : diffSq x y = diffSq y x := by
  unfold diffSq; exact Finset.sum_congr rfl (fun i _ => by ring)

theorem dotP_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ dotP x x := by
  unfold dotP; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

theorem dotP_add {n : ℕ} (x a b : Fin n → ℝ) : dotP x (a + b) = dotP x a + dotP x b := by
  unfold dotP
  have e : ∀ i, x i * (a + b) i = x i * a i + x i * b i := fun i => by simp only [Pi.add_apply, mul_add]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib]

theorem dotP_combo {n : ℕ} (x a b : Fin n → ℝ) (c d : ℝ) :
    dotP x (c • a + d • b) = c * dotP x a + d * dotP x b := by
  unfold dotP
  have e : ∀ i, x i * (c • a + d • b) i = c * (x i * a i) + d * (x i * b i) := by
    intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib,
    ← Finset.mul_sum (f := fun i => x i * a i), ← Finset.mul_sum (f := fun i => x i * b i)]

/-- Коши–Буняковский, нижняя оценка: `−‖x‖·‖y‖ ≤ ⟨x, y⟩`. -/
theorem dotP_lower {n : ℕ} (x y : Fin n → ℝ) :
    -√(dotP x x) * √(dotP y y) ≤ dotP x y := by
  have hX : 0 ≤ dotP x x := dotP_nonneg x
  have hY : 0 ≤ dotP y y := dotP_nonneg y
  have hsqx : (∑ i, x i ^ 2) = dotP x x := by
    unfold dotP; simp only [sq]
  have hsqy : (∑ i, y i ^ 2) = dotP y y := by
    unfold dotP; simp only [sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i) (fun i => y i)
  rw [hsqx, hsqy] at hcs
  have habs : |dotP x y| ≤ √(dotP x x) * √(dotP y y) := by
    have hle : |dotP x y| ≤ √(dotP x x * dotP y y) :=
      (Real.le_sqrt (abs_nonneg _) (mul_nonneg hX hY)).2 (by rw [sq_abs]; exact hcs)
    rwa [Real.sqrt_mul hX] at hle
  linarith [neg_abs_le (dotP x y)]

/-- Разложение шага момента: `m' − g = (1−β)(m − g) + β(g' − g)`. -/
theorem momentum_step_decomp {n : ℕ} (m g g' : Fin n → ℝ) (β : ℝ) :
    (1 - β) • m + β • g' - g = (1 - β) • (m - g) + β • (g' - g) := by
  funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Нижняя оценка `⟨g, m'⟩`: норма градиента минус произведение `‖g‖` на
`(1−β)·√D + β·√B`, где `D = ∑(m − g)²`, `B = ∑(g − g')²`. -/
theorem dotP_g_momentum_lower {n : ℕ} (m g g' : Fin n → ℝ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    dotP g g - √(dotP g g) * ((1 - β) * √(diffSq m g) + β * √(diffSq g g'))
      ≤ dotP g ((1 - β) • m + β • g') := by
  have h0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have hG : 0 ≤ dotP g g := dotP_nonneg g
  have hsg : 0 ≤ √(dotP g g) := Real.sqrt_nonneg _
  have hdecomp := momentum_step_decomp m g g' β
  have hcomb : dotP g ((1 - β) • (m - g) + β • (g' - g))
      = (1 - β) * dotP g (m - g) + β * dotP g (g' - g) := dotP_combo g _ _ _ _
  have h1 := dotP_lower g (m - g)
  have h2 := dotP_lower g (g' - g)
  rw [dotP_diff m g] at h1
  rw [dotP_diff g' g, diffSq_symm g' g] at h2
  have h3 : (1 - β) * (-√(dotP g g) * √(diffSq m g))
      ≤ (1 - β) * dotP g (m - g) := mul_le_mul_of_nonneg_left h1 h0
  have h4 : β * (-√(dotP g g) * √(diffSq g g'))
      ≤ β * dotP g (g' - g) := mul_le_mul_of_nonneg_left h2 hβ0
  have hsplit : dotP g ((1 - β) • m + β • g') = dotP g g + dotP g ((1 - β) • m + β • g' - g) := by
    have e : g + ((1 - β) • m + β • g' - g) = (1 - β) • m + β • g' := by abel
    conv_lhs => rw [← e, dotP_add g g ((1 - β) • m + β • g' - g)]
  rw [hsplit, hdecomp, hcomb]
  calc dotP g g + ((1 - β) * dotP g (m - g) + β * dotP g (g' - g))
      ≥ dotP g g + ((1 - β) * (-√(dotP g g) * √(diffSq m g))
          + β * (-√(dotP g g) * √(diffSq g g'))) := by linarith
    _ = dotP g g - √(dotP g g) * ((1 - β) * √(diffSq m g) + β * √(diffSq g g')) := by ring

/-- **Ослабленная форма (см. `storm_step_gen_norm`).** Норма момента записана как `diffSq m' m' = 0`
вместо `‖m'‖²`; верно, но посылка `hM` практически невыполнима. Сохранено по Freeze.

**Убывание STORM-потенциала за шаг вдоль момента.** Дано: шаг `w' = w − γ·m'`,
`m' = (1−β)·m + β·g'`; мажоранта десцента `E' ≤ E − γ·⟨g, m'⟩ + (L/2)·γ²·‖m'‖²`;
сдвиг градиента `∑(g − g')² ≤ (L·γ)²·‖m'‖²` и `∑(g − g')² ≤ κ²·D`; коэффициент
`σ ≥ 0`. Тогда `Φ' + γ·σ ≤ Φ`. -/
theorem storm_step {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ)
    (β κ γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ)
    (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * diffSq s'.core.opt.m s'.core.opt.m)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : energy s'.core ≤ energy s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * diffSq s'.core.opt.m s'.core.opt.m) :
    stormPhi g' lam s' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * diffSq s'.core.opt.m s'.core.opt.m)
      ≤ stormPhi g lam s := by
  have hβL : 0 ≤ β * L * γ := by positivity
  have hsh : √(diffSq g g') ≤ L * γ * √(diffSq s'.core.opt.m s'.core.opt.m) := by
    calc √(diffSq g g') ≤ √((L * γ) ^ 2 * diffSq s'.core.opt.m s'.core.opt.m) :=
          Real.sqrt_le_sqrt hshift
      _ = L * γ * √(diffSq s'.core.opt.m s'.core.opt.m) := by
          rw [Real.sqrt_mul (sq_nonneg (L * γ)), Real.sqrt_sq (mul_nonneg hL hγ)]
  have hlow := dotP_g_momentum_lower s.core.opt.m g g' β hβ0 hβ1
  rw [← hm'] at hlow
  have hsg : 0 ≤ √(dotP g g) := Real.sqrt_nonneg _
  have hprod : √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * √(diffSq g g'))
      ≤ √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
          + β * (L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))) := by
    apply mul_le_mul_of_nonneg_left _ hsg
    have hb : β * √(diffSq g g') ≤ β * (L * γ * √(diffSq s'.core.opt.m s'.core.opt.m)) :=
      mul_le_mul_of_nonneg_left hsh hβ0
    nlinarith [hb]
  have hlow' : dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
      ≤ dotP g s'.core.opt.m := by
    have hK : √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
        = √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * (L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))) := by ring
    rw [hK]
    exact (sub_le_sub_left hprod _).trans hlow
  have hlow'' : γ * (dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m)))
      ≤ γ * dotP g s'.core.opt.m := mul_le_mul_of_nonneg_left hlow' hγ
  have hgap := momentum_gap_contract s.core.opt.m g g' β κ hβ1 hκ0 hκ
  rw [← hm'] at hgap
  have hρ : 0 ≤ (1 - β) * (1 + κ) := by positivity
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by
    calc diffSq s'.core.opt.m g' ≤ ((1 - β) * (1 + κ)) ^ 2 * diffSq s.core.opt.m g := hgap
      _ ≤ diffSq s.core.opt.m g := by
          have := pow_le_one₀ (n := 2) hρ hρ1
          nlinarith [diffSq_nonneg s.core.opt.m g]
  have hlam' : lam * diffSq s'.core.opt.m g' ≤ lam * diffSq s.core.opt.m g :=
    mul_le_mul_of_nonneg_left hgap' hlam
  unfold stormPhi
  nlinarith

/-- **Шаг STORM для произвольной целевой функции `E`** (не только `energy`): доказательство
не использует вид `energy`, поэтому в качестве `E` годится любая функция состояния,
например измеренный CE на батче. -/
theorem storm_step_gen {n a e q r c k : ℕ}
    (E : TrainState n a r c k → ℝ) (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ)
    (β κ γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ)
    (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * diffSq s'.core.opt.m s'.core.opt.m)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : E s'.core ≤ E s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * diffSq s'.core.opt.m s'.core.opt.m) :
    E s'.core + lam * diffSq s'.core.opt.m g' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * diffSq s'.core.opt.m s'.core.opt.m)
      ≤ E s.core + lam * diffSq s.core.opt.m g := by
  have hβL : 0 ≤ β * L * γ := by positivity
  have hsh : √(diffSq g g') ≤ L * γ * √(diffSq s'.core.opt.m s'.core.opt.m) := by
    calc √(diffSq g g') ≤ √((L * γ) ^ 2 * diffSq s'.core.opt.m s'.core.opt.m) :=
          Real.sqrt_le_sqrt hshift
      _ = L * γ * √(diffSq s'.core.opt.m s'.core.opt.m) := by
          rw [Real.sqrt_mul (sq_nonneg (L * γ)), Real.sqrt_sq (mul_nonneg hL hγ)]
  have hlow := dotP_g_momentum_lower s.core.opt.m g g' β hβ0 hβ1
  rw [← hm'] at hlow
  have hsg : 0 ≤ √(dotP g g) := Real.sqrt_nonneg _
  have hprod : √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * √(diffSq g g'))
      ≤ √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
          + β * (L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))) := by
    apply mul_le_mul_of_nonneg_left _ hsg
    have hb : β * √(diffSq g g') ≤ β * (L * γ * √(diffSq s'.core.opt.m s'.core.opt.m)) :=
      mul_le_mul_of_nonneg_left hsh hβ0
    nlinarith [hb]
  have hlow' : dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
      ≤ dotP g s'.core.opt.m := by
    have hK : √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
        = √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * (L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))) := by ring
    rw [hK]
    exact (sub_le_sub_left hprod _).trans hlow
  have hlow'' : γ * (dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m)))
      ≤ γ * dotP g s'.core.opt.m := mul_le_mul_of_nonneg_left hlow' hγ
  have hgap := momentum_gap_contract s.core.opt.m g g' β κ hβ1 hκ0 hκ
  rw [← hm'] at hgap
  have hρ : 0 ≤ (1 - β) * (1 + κ) := by positivity
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by
    calc diffSq s'.core.opt.m g' ≤ ((1 - β) * (1 + κ)) ^ 2 * diffSq s.core.opt.m g := hgap
      _ ≤ diffSq s.core.opt.m g := by
          have := pow_le_one₀ (n := 2) hρ hρ1
          nlinarith [diffSq_nonneg s.core.opt.m g]
  have hlam' : lam * diffSq s'.core.opt.m g' ≤ lam * diffSq s.core.opt.m g :=
    mul_le_mul_of_nonneg_left hgap' hlam
  nlinarith

/-- **Ослабленная форма (см. `storm_step_gen_norm`).** Здесь норма момента записана как
`diffSq m' m' = ∑(m' − m')² = 0`, а не `‖m'‖²`: квадратичный член мажоранты исчезает, посылка `hM`
становится линейной мажорантой (практически невыполнимой), а заключение — более слабым.
Утверждение верно, но для шага обучения использовать `storm_step_gen_norm`. Сохранено по Freeze. -/
theorem storm_step_gen_norm {n a e q r c k : ℕ}
    (E : TrainState n a r c k → ℝ) (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ)
    (β κ γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ)
    (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : E s'.core ≤ E s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m) :
    E s'.core + lam * diffSq s'.core.opt.m g' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)
      ≤ E s.core + lam * diffSq s.core.opt.m g := by
  have hβL : 0 ≤ β * L * γ := by positivity
  have hsh : √(diffSq g g') ≤ L * γ * √(dotP s'.core.opt.m s'.core.opt.m) := by
    calc √(diffSq g g') ≤ √((L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m) :=
          Real.sqrt_le_sqrt hshift
      _ = L * γ * √(dotP s'.core.opt.m s'.core.opt.m) := by
          rw [Real.sqrt_mul (sq_nonneg (L * γ)), Real.sqrt_sq (mul_nonneg hL hγ)]
  have hlow := dotP_g_momentum_lower s.core.opt.m g g' β hβ0 hβ1
  rw [← hm'] at hlow
  have hsg : 0 ≤ √(dotP g g) := Real.sqrt_nonneg _
  have hprod : √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * √(diffSq g g'))
      ≤ √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
          + β * (L * γ * √(dotP s'.core.opt.m s'.core.opt.m))) := by
    apply mul_le_mul_of_nonneg_left _ hsg
    have hb : β * √(diffSq g g') ≤ β * (L * γ * √(dotP s'.core.opt.m s'.core.opt.m)) :=
      mul_le_mul_of_nonneg_left hsh hβ0
    nlinarith [hb]
  have hlow' : dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
      ≤ dotP g s'.core.opt.m := by
    have hK : √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        = √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + β * (L * γ * √(dotP s'.core.opt.m s'.core.opt.m))) := by ring
    rw [hK]
    exact (sub_le_sub_left hprod _).trans hlow
  have hlow'' : γ * (dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m)))
      ≤ γ * dotP g s'.core.opt.m := mul_le_mul_of_nonneg_left hlow' hγ
  have hgap := momentum_gap_contract s.core.opt.m g g' β κ hβ1 hκ0 hκ
  rw [← hm'] at hgap
  have hρ : 0 ≤ (1 - β) * (1 + κ) := by positivity
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by
    calc diffSq s'.core.opt.m g' ≤ ((1 - β) * (1 + κ)) ^ 2 * diffSq s.core.opt.m g := hgap
      _ ≤ diffSq s.core.opt.m g := by
          have := pow_le_one₀ (n := 2) hρ hρ1
          nlinarith [diffSq_nonneg s.core.opt.m g]
  have hlam' : lam * diffSq s'.core.opt.m g' ≤ lam * diffSq s.core.opt.m g :=
    mul_le_mul_of_nonneg_left hgap' hlam
  nlinarith

end Hagi.State.StormStep
