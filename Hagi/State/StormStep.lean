import Hagi.State.DotP

/-!
# Шаг STORM: убывание потенциала за один шаг вдоль момента

`StormPhi.stormPhi_descent` берёт спуск энергии посылкой. Здесь эта посылка
выведена из мажоранты десцента (форма, принятая в репозитории) и шага момента
`m' = (1−β)·m + β·g'`: скалярное произведение `⟨g, m'⟩` оценено снизу через
`‖g‖²`, разрыв `∑(m − g)²` и сдвиг градиента. Итог — `storm_step`: за шаг
`w' = w − γ·m'` потенциал убывает не меньше чем на `γ·σ`, где
`σ = ‖g‖² − ‖g‖·((1−β)·√D + β·L·γ·‖m'‖) − (L/2)·γ·‖m'‖²`, `D = ∑(m − g)²`.
* `storm_step_dir` — шаг вдоль произвольного направления `d` (например,
  ортогонализованного момента Muon `d = O(m′)`): буфер момента обновляется
  как прежде, посылки о направлении `hM` и `hd` — через `d`.
-/

open Hagi.State.StormPhi
open Hagi.State.DotP

namespace Hagi.State.StormStep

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

/-- **Убывание STORM-потенциала за шаг вдоль момента.** Дано: шаг `w' = w − γ·m'`,
`m' = (1−β)·m + β·g'`; мажоранта десцента `E' ≤ E − γ·⟨g, m'⟩ + (L/2)·γ²·‖m'‖²`;
сдвиг градиента `∑(g − g')² ≤ (L·γ)²·‖m'‖²` и `∑(g − g')² ≤ κ²·D`; коэффициент
`σ ≥ 0`. Тогда `Φ' + γ·σ ≤ Φ`. -/
theorem storm_step {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ)
    (β κ γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ)
    (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : energy s'.core ≤ energy s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m) :
    stormPhi g' lam s' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)
      ≤ stormPhi g lam s := by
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

/-- **Шаг STORM вдоль произвольного направления `d` (например, ортогонализованного
момента Muon: `d = O(m′)`).** Буфер момента обновляется как прежде
(`m′ = (1−β)·m + β·g′`, сжатие разрыва — по сырому буферу), а шаг идёт вдоль
`d`; посылки о направлении (`hM`, `hd`) — через `d`.
`hd` — нижняя оценка спуска `⟨g, d⟩` (для `d = m′` это `dotP_g_momentum_lower`;
для Muon её даёт полярная лемма `⟨g, O(m′)⟩ ≥ ⟨g, m′⟩/σ_max(m′)`). -/
theorem storm_step_dir {n a e q r c k : ℕ}
    (E : TrainState n a r c k → ℝ) (s s' : CanonicalTrainState n a e q r c k) (g g' d : Fin n → ℝ)
    (β κ γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ0 : 0 ≤ κ)
    (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g')
    (hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g)
    (hρ1 : (1 - β) * (1 + κ) ≤ 1)
    (hM : E s'.core ≤ E s.core - γ * dotP g d
      + (L / 2) * γ ^ 2 * dotP d d)
    (hd : dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(dotP d d)) ≤ dotP g d) :
    E s'.core + lam * diffSq s'.core.opt.m g' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + β * L * γ * √(dotP d d))
        - (L / 2) * γ * dotP d d)
      ≤ E s.core + lam * diffSq s.core.opt.m g := by
  have hβL : 0 ≤ β * L * γ := by positivity
  have hlow' : dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(dotP d d)) ≤ dotP g d := hd
  have hlow'' : γ * (dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + β * L * γ * √(dotP d d)))
      ≤ γ * dotP g d := mul_le_mul_of_nonneg_left hlow' hγ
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

 
/-- **Перенормировка направления.** Шаг `γ` вдоль `c•d` — это шаг `γ·c` вдоль `d`
(`c > 0`): посылки `storm_step_dir` для пары `(c•d, γ)` алгебраически равносильны
посылкам для пары `(d, γ·c)`. Нужно коду для согласования масштаба Muon
(`d = O(m′)` имеет `‖d‖² = rank`, а не `‖m′‖²`); выигрыш `γ·σ` при этом
масштабируется вместе с шагом. -/
theorem storm_step_dir_smul {n : ℕ} (g d : Fin n → ℝ) (β L γ c : ℝ)
    (hd : dotP g g - √(dotP g g) * (β * L * (γ * c) * √(dotP d d)) ≤ dotP g d) (hc : 1 ≤ c)
    (hgd : 0 ≤ dotP g d) :
    dotP g g - √(dotP g g) * (β * L * γ * √(dotP (c • d) (c • d))) ≤ dotP g (c • d) := by
  have hdd : dotP (c • d) (c • d) = c ^ 2 * dotP d d := by
    simp only [dotP, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsqr : √(dotP (c • d) (c • d)) = c * √(dotP d d) := by
    rw [hdd, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (zero_le_one.trans hc)]
  have hgd : dotP g (c • d) = c * dotP g d := by
    simp only [dotP, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsqr, hgd]
  have hd0 : dotP g g - √(dotP g g) * (β * L * (γ * c) * √(dotP d d)) ≤ dotP g d := by
    simpa using hd
  have hs : 0 ≤ √(dotP g g) := Real.sqrt_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hd0 (zero_le_one.trans hc)
  nlinarith

/-- **Recursive-STORM (Каткоски–Орабона): шаг момента `m' = g' + (1−β)(m − g)` даёт точное
сокращение зазора `‖m' − g'‖ = (1−β)‖m − g‖` без посылки `hκ` (`‖g − g'‖ ≤ κ‖m − g‖`),
которая в EMA-версии (`storm_step`) при `m = g` принуждает `g' = g`. -/
theorem momentum_gap_recursive (m g g' : Fin n → ℝ) (β : ℝ) :
    diffSq (g' + (1 - β) • (m - g)) g' = ((1 - β) ^ 2) * diffSq m g := by
  have hsub : (g' + (1 - β) • (m - g)) - g' = (1 - β) • (m - g) := by abel
  unfold diffSq
  have e : ∀ i, ((g' + (1 - β) • (m - g)) - g') i = ((1 - β) • (m - g)) i := fun i => by
    rw [hsub]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i, (g' i + (1 - β) * (m i - g i) - g' i) ^ 2
      = ∑ i, ((1 - β) * (m i - g i)) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    _ = (1 - β) ^ 2 * ∑ i, (m i - g i) ^ 2 := by simp [mul_pow, Finset.mul_sum]

/-- Нижняя граница тяги для рекурсивного момента: `⟨g, m'⟩ ≥ ‖g‖² − ‖g‖·((1−β)‖m−g‖ + ‖g'−g‖)`. -/
theorem dotP_g_recursive_lower {n : ℕ} (m g g' : Fin n → ℝ) (β : ℝ) (hβ1 : β ≤ 1) :
    dotP g g - √(dotP g g) * ((1 - β) * √(diffSq m g) + √(diffSq g g'))
      ≤ dotP g (g' + (1 - β) • (m - g)) := by
  have h0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have hdecomp : g' + (1 - β) • (m - g) = g + ((1 - β) • (m - g) + (g' - g)) := by abel
  have hcomb : dotP g ((1 - β) • (m - g) + (g' - g))
      = (1 - β) * dotP g (m - g) + dotP g (g' - g) := by
    rw [dotP_add g ((1 - β) • (m - g)) (g' - g), dotP_smul_right g (m - g) (1 - β)]
  have h1 := dotP_lower g (m - g)
  have h2 := dotP_lower g (g' - g)
  rw [dotP_diff m g] at h1
  rw [dotP_diff g' g, diffSq_symm g' g] at h2
  have h3 : (1 - β) * (-√(dotP g g) * √(diffSq m g)) ≤ (1 - β) * dotP g (m - g) :=
    mul_le_mul_of_nonneg_left h1 h0
  rw [hdecomp, dotP_add g g ((1 - β) • (m - g) + (g' - g)), hcomb]
  have hsg : 0 ≤ √(dotP g g) := Real.sqrt_nonneg _
  nlinarith

/-- **Убывание STORM-потенциала для рекурсивного момента — без `hκ` и `hρ1`.** Шаг
`w' = w − γ·m'`, `m' = g' + (1−β)(m − g)`; мажоранта десцента
`E' ≤ E − γ⟨g, m'⟩ + (L/2)γ²‖m'‖²`; сдвиг градиента `‖g − g'‖² ≤ (Lγ)²‖m'‖²`. Тогда
`Φ' + γ(‖g‖² − ‖g‖((1−β)‖m−g‖ + Lγ‖m'‖) − (L/2)γ‖m'‖²) ≤ Φ`. Никакого условия на `κ`. -/
theorem storm_step_recursive {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ)
    (β γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = g' + (1 - β) • (s.core.opt.m - g))
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hM : energy s'.core ≤ energy s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m) :
    stormPhi g' lam s' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)
      ≤ stormPhi g lam s := by
  have hsh : √(diffSq g g') ≤ L * γ * √(dotP s'.core.opt.m s'.core.opt.m) := by
    calc √(diffSq g g') ≤ √((L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m) :=
          Real.sqrt_le_sqrt hshift
      _ = L * γ * √(dotP s'.core.opt.m s'.core.opt.m) := by
          rw [Real.sqrt_mul (sq_nonneg (L * γ)), Real.sqrt_sq (mul_nonneg hL hγ)]
  have hlow := dotP_g_recursive_lower s.core.opt.m g g' β hβ1
  rw [← hm'] at hlow
  have hsg : 0 ≤ √(dotP g g) := Real.sqrt_nonneg _
  have hprod : √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + √(diffSq g g'))
      ≤ √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
          + L * γ * √(dotP s'.core.opt.m s'.core.opt.m)) := by
    apply mul_le_mul_of_nonneg_left _ hsg
    have hb : √(diffSq g g') ≤ L * γ * √(dotP s'.core.opt.m s'.core.opt.m) := hsh
    nlinarith
  have hlow' : dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
      ≤ dotP g s'.core.opt.m := (sub_le_sub_left hprod _).trans hlow
  have hgap := momentum_gap_recursive s.core.opt.m g g' β
  rw [← hm'] at hgap
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by
    rw [hgap]
    have hp : (1 - β) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - β), sub_nonneg.2 hβ1]
    have hs : 0 ≤ diffSq s.core.opt.m g := diffSq_nonneg _ _
    nlinarith [mul_nonneg hs (sq_nonneg (1 - β))]
  have hlam' : lam * diffSq s'.core.opt.m g' ≤ lam * diffSq s.core.opt.m g :=
    mul_le_mul_of_nonneg_left hgap' hlam
  unfold stormPhi
  nlinarith

/-- **Recursive-STORM вдоль произвольного направления `d` (аудит, P2) — без `hκ`.**
Момент `m' = g' + (1−β)(m − g)`; шаг `γ` вдоль `d`; посылка выравнивания `hd` — явная
проверка `⟨g, d⟩` снизу (для Muon `d = O(m')` она проверяется числом, сброс к `−g` при
нарушении). В старой `storm_step_dir` сжатие разрыва требовало вырожденных посылок
`hκ : ‖g−g'‖² ≤ κ²‖m−g‖²` (вынуждает `g' = g` при `m = g`) и `(1−β)(1+κ) ≤ 1`; здесь
разрыв сжимается точно: `‖m' − g'‖² = (1−β)²‖m − g‖²` (`momentum_gap_recursive`). -/
theorem storm_step_recursive_dir {n a e q r c k : ℕ}
    (E : TrainState n a r c k → ℝ) (s s' : CanonicalTrainState n a e q r c k) (g g' d : Fin n → ℝ)
    (β γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = g' + (1 - β) • (s.core.opt.m - g))
    (hM : E s'.core ≤ E s.core - γ * dotP g d + (L / 2) * γ ^ 2 * dotP d d)
    (hd : dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + L * γ * √(dotP d d)) ≤ dotP g d) :
    E s'.core + lam * diffSq s'.core.opt.m g' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g) + L * γ * √(dotP d d))
        - (L / 2) * γ * dotP d d)
      ≤ E s.core + lam * diffSq s.core.opt.m g := by
  have hlow' := hd
  have hlow'' : γ * (dotP g g - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
        + L * γ * √(dotP d d))) ≤ γ * dotP g d := mul_le_mul_of_nonneg_left hlow' hγ
  have hgap := momentum_gap_recursive s.core.opt.m g g' β
  rw [← hm'] at hgap
  have h1 : (1 - β) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hβ0 (show 0 ≤ 2 - β by linarith)]
  have hg0 := diffSq_nonneg s.core.opt.m g
  have hgap' : diffSq s'.core.opt.m g' ≤ diffSq s.core.opt.m g := by nlinarith
  have hlam' : lam * diffSq s'.core.opt.m g' ≤ lam * diffSq s.core.opt.m g :=
    mul_le_mul_of_nonneg_left hgap' hlam
  have hddn : 0 ≤ dotP d d := Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)
  have hdd : 0 ≤ (L / 2) * γ ^ 2 * dotP d d := by positivity
  nlinarith

/-- Рекурсивный момент как последовательность: `m (t+1) = g (t+1) + (1−β)(m t − g t)`. -/
def recursiveMomentum (g : ℕ → Fin n → ℝ) (β : ℝ) (m₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => m₀
  | t + 1 => g (t + 1) + (1 - β) • (recursiveMomentum g β m₀ t - g t)

/-- **Зазор рекурсивного момента затухает геометрически независимо от шума:**
`m t − g t = (1−β)^t • (m₀ − g 0)`. Поправка STORM живёт только за счёт начального
несовпадения `m₀ ≠ g 0` (обычно `m₀ = 0`). -/
theorem recursive_gap_decay (n : ℕ) (g : ℕ → Fin n → ℝ) (β : ℝ) (m₀ : Fin n → ℝ) :
    ∀ t, recursiveMomentum g β m₀ t - g t = ((1 - β) ^ t) • (m₀ - g 0) := by
  intro t
  induction t with
  | zero => simp [recursiveMomentum]
  | succ t ih =>
    rw [recursiveMomentum, ih]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- **Детерминированное вырождение (баг `delta_mg_f16 ≡ 0` в `hagi.c`).** Если буфер
стартует из текущего градиента (`m₀ = g 0`), то при ЛЮБОМ потоке градиентов —
в том числе стохастическом — `m t = g t` для всех `t`: рекурсивная поправка
`(1−β)(m − g)` тождественно равна нулю, и шаг вырождается в безынерционный
градиентный спуск. Инициализация `m₀ = g 0` и «мёртвый буфер» — одно и то же. -/
theorem recursive_det_degenerate (n : ℕ) (g : ℕ → Fin n → ℝ) (β : ℝ) :
    ∀ t, recursiveMomentum g β (g 0) t = g t := by
  intro t
  have h := recursive_gap_decay n g β (g 0) t
  simp only [sub_self, smul_zero, sub_eq_zero] at h
  exact h

/-- Обратное: ненулевой зазор означает ненулевой старт. Если `m t ≠ g t` для
какого-то `t`, то `m₀ ≠ g 0`. -/
theorem recursive_gap_ne_zero_imp_init (n : ℕ) (g : ℕ → Fin n → ℝ) (β : ℝ) (m₀ : Fin n → ℝ)
    (t : ℕ) (hne : recursiveMomentum g β m₀ t ≠ g t) : m₀ ≠ g 0 := by
  intro h0
  subst h0
  exact hne (recursive_det_degenerate n g β t)

/-- **Nesterov-антикогерентный шаг (векторно, `optimal_lm.py:338–343`).** Буфер
сбрасывается в `g`, если `μ·⟨buf, g⟩ < −‖g‖²`; иначе `v = g + μ·buf`. -/
noncomputable def nesterovDir (g buf : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  if μ * dotP buf g < -(dotP g g) then g else g + μ • buf

/-- Тяга антикогерентного направления неотрицательна в обеих ветвях: после сброса
она равна `‖g‖²`, без сброса `‖g‖² + μ·⟨buf, g⟩ ≥ 0` по условию несброса
(векторная форма `momentum_gain_nonneg`). -/
theorem dotP_g_nesterovDir_nonneg (g buf : Fin n → ℝ) (μ : ℝ) :
    0 ≤ dotP g (nesterovDir g buf μ) := by
  unfold nesterovDir
  by_cases hc : μ * dotP buf g < -(dotP g g)
  · rw [if_pos hc]; exact dotP_nonneg g
  · rw [if_neg hc]
    have hle : (-(dotP g g)) ≤ μ * dotP buf g := le_of_not_gt hc
    have e : dotP g (g + μ • buf) = dotP g g + μ * dotP buf g := by
      rw [dotP_add, dotP_smul_right g buf μ, dotP_comm g buf]
    rw [e]; linarith

/-- После сброса тяга равна `‖g‖²` — равномерная граница (порог `κ = 1`). -/
theorem dotP_g_nesterovDir_of_reset (g buf : Fin n → ℝ) (μ : ℝ)
    (hc : μ * dotP buf g < -(dotP g g)) : dotP g (nesterovDir g buf μ) = dotP g g := by
  unfold nesterovDir
  rw [if_pos hc]

/-- При строгой когерентности тяга строго больше `‖g‖²` (если `μ·⟨buf,g⟩ > 0`). -/
theorem dotP_g_nesterovDir_pos_of_coherent (g buf : Fin n → ℝ) (μ : ℝ)
    (hcoh : 0 < μ * dotP buf g) : dotP g g < dotP g (nesterovDir g buf μ) := by
  have hgg : 0 ≤ dotP g g := dotP_nonneg g
  unfold nesterovDir
  rw [if_neg (by linarith [dotP_nonneg g])]
  have e : dotP g (g + μ • buf) = dotP g g + μ * dotP buf g := by
    rw [dotP_add, dotP_smul_right g buf μ, dotP_comm g buf]
  rw [e]; linarith

end Hagi.State.StormStep
