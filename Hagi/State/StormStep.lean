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
для Muon полярная лемма `⟨g, O(m′)⟩ ≥ ⟨g, m′⟩/σ_max(m′)` ОПРОВЕРГНУТА
(`Hagi.Optimization.PolarLemmaCounterexample`); корректная нижняя оценка —
ядро фон Неймана `Hagi.External.MuonIsometry.nuclear_pullback_lower`:
`⟨g, O(m′)⟩ ≥ ‖m′‖_* − ‖g − m′‖_*`, т.е. `hd` нужно поставлять из `nuclear_pullback_pos`
(при `‖g − m′‖_* < ‖m′‖_*`), а не из полярной леммы). -/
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

/-- **Инвариант `m₀ = 0` исключает вырождение.** Если первый градиент ненулевой и
`β < 1`, то при старте из нуля момент отличим от градиента на каждом шаге:
зазор `m t − g t = −(1−β)^t • g 0 ≠ 0`. Инициализация `m₀ = 0` — достаточное условие
того, что рекурсивный STORM не превращается в `m t = g t` (ср. `recursive_det_degenerate`,
где вырождение — следствие `m₀ = g 0`, то есть `opt->initialized = false` с `m_0 = g_0`). -/
theorem recursive_gap_pos_of_zero_init (n : ℕ) (g : ℕ → Fin n → ℝ) (β : ℝ)
    (hβ : β < 1) (hg0 : g 0 ≠ 0) (t : ℕ) : recursiveMomentum g β 0 t - g t ≠ 0 := by
  have h : recursiveMomentum g β 0 t - g t = ((1 - β) ^ t) • (0 - g 0) :=
    recursive_gap_decay n g β 0 t
  intro h0
  have hp : (1 - β) ^ t ≠ 0 := pow_ne_zero t (sub_ne_zero.2 (ne_of_lt hβ).symm)
  have hz : ((1 - β) ^ t) • (0 - g 0) = 0 := by rw [← h]; exact h0
  have h2 : (0 - g 0 : Fin n → ℝ) = 0 := (smul_eq_zero.1 hz).resolve_left hp
  exact hg0 (by simpa using h2)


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
  · rw [ite_eq_left hc]; exact dotP_nonneg g
  · rw [ite_eq_right hc]
    have hle : (-(dotP g g)) ≤ μ * dotP buf g := le_of_not_gt hc
    have e : dotP g (g + μ • buf) = dotP g g + μ * dotP buf g := by
      rw [dotP_add, dotP_smul_right g buf μ, dotP_comm g buf]
    rw [e]; linarith

/-- После сброса тяга равна `‖g‖²` — равномерная граница (порог `κ = 1`). -/
theorem dotP_g_nesterovDir_of_reset (g buf : Fin n → ℝ) (μ : ℝ)
    (hc : μ * dotP buf g < -(dotP g g)) : dotP g (nesterovDir g buf μ) = dotP g g := by
  unfold nesterovDir
  rw [ite_eq_left hc]

/-- При строгой когерентности тяга строго больше `‖g‖²` (если `μ·⟨buf,g⟩ > 0`). -/
theorem dotP_g_nesterovDir_pos_of_coherent (g buf : Fin n → ℝ) (μ : ℝ)
    (hcoh : 0 < μ * dotP buf g) : dotP g g < dotP g (nesterovDir g buf μ) := by
  have hgg : 0 ≤ dotP g g := dotP_nonneg g
  unfold nesterovDir
  rw [ite_eq_right (by linarith [dotP_nonneg g])]
  have e : dotP g (g + μ • buf) = dotP g g + μ * dotP buf g := by
    rw [dotP_add, dotP_smul_right g buf μ, dotP_comm g buf]
  rw [e]; linarith

/-- **Форма `m' = g' + (1−β)(m − g')` — это EMA, а не рекурсивный STORM.** В
`optimal_lm.py` (`10c7792`, HAGI_MOMENT_RECURSIVE) буфер обновляется как
`buf ← g + (1−μ)(buf − g)` с **текущим** градиентом; это тождественно
`(1−β)·m + β·g'` — EMA с весом `(1−β)` на прошлое. Рекурсивный STORM требует
**прошлого** градиента: `m' = g' + (1−β)(m − g)`, `g ≠ g'`. -/
theorem recursive_form_is_ema (m g' : Fin n → ℝ) (β : ℝ) :
    g' + (1 - β) • (m - g') = (1 - β) • m + β • g' := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **При старте `m₀ = g₀` форма кода сохраняет инерцию, а STORM — нет.** Если буфер
равен прошлому градиенту (`m = g`), то форма кода даёт `(1−β)·g + β·g'` (зависит от
`g` при `β < 1`), тогда как рекурсивный STORM даёт ровно `g'` (`recursive_det_degenerate`). -/
theorem code_form_keeps_inertia (g g' : Fin n → ℝ) (β : ℝ) (hβ : β ≠ 1) (hg : g ≠ g') :
    g' + (1 - β) • (g - g') ≠ g' := by
  intro h
  have h : (1 - β) • g + β • g' = g' := (recursive_form_is_ema g g' β).symm.trans h
  have hkey : (1 - β) • (g - g') = 0 := by
    have hi : ∀ i, (1 - β) * (g i - g' i) = 0 := by
      intro i
      have hpi := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpi
      nlinarith
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply]
    exact hi i
  rcases smul_eq_zero.mp hkey with h2 | h2
  · exact absurd (show β = 1 by linarith) hβ
  · exact hg (sub_eq_zero.mp h2)



namespace MuonBlocks
/-- Блок с проверкой выравнивания: если приближённая поляра `o` антикогерентна
градиенту (`⟨g, o⟩ < 0`), блок откатывается на сырой градиент `−g`-направление
(шаг `g`); иначе — `sc·o` (`sc ≥ 0` — RMS-масштаб). -/
noncomputable def guardedBlock (g o : Fin r → ℝ) (sc : ℝ) : Fin r → ℝ :=
  if dotP g o < 0 then g else sc • o

/-- Выигрыш шага по всем блокам: `⟨g, d⟩` в координатах блоков. -/
noncomputable def blockGain (g d : Fin B → Fin r → ℝ) : ℝ := ∑ b, dotP (g b) (d b)

/-- Тяга блока с проверкой знака неотрицательна. -/
theorem dotP_g_guardedBlock_nonneg (g o : Fin r → ℝ) (sc : ℝ) (hsc : 0 ≤ sc) :
    0 ≤ dotP g (guardedBlock g o sc) := by
  unfold guardedBlock
  by_cases h : dotP g o < 0
  · rw [ite_eq_left h]; exact dotP_nonneg g
  · rw [ite_eq_right h, dotP_smul_right]; exact mul_nonneg hsc (le_of_not_gt h)

/-- **Проверка знака по блокам даёт глобальный спуск:** сумма тяги по блокам
  неотрицательна, каким бы ни был приближённый полярный оператор. -/
theorem blockGain_guarded_nonneg (g o : Fin B → Fin r → ℝ) (sc : Fin B → ℝ)
    (hsc : ∀ b, 0 ≤ sc b) : 0 ≤ blockGain g (fun b => guardedBlock (g b) (o b) (sc b)) := by
  unfold blockGain
  exact Finset.sum_nonneg fun b _ => dotP_g_guardedBlock_nonneg _ _ _ (hsc b)

/-- **Строгий спуск, если хотя бы один блок когерентен и ненулевой** (остальные
  могут быть антикогерентны — их тяга `‖g_b‖²` всё равно неотрицательна). -/
theorem blockGain_guarded_pos (g o : Fin B → Fin r → ℝ) (sc : Fin B → ℝ)
    (hsc : ∀ b, 0 ≤ sc b) (b₀ : Fin B) (hpos : 0 < dotP (g b₀) (o b₀)) (hsc0 : 0 < sc b₀) :
    0 < blockGain g (fun b => guardedBlock (g b) (o b) (sc b)) := by
  unfold blockGain
  have hnn : ∀ b ∈ Finset.univ, 0 ≤ dotP (g b) (guardedBlock (g b) (o b) (sc b)) :=
    fun b _ => dotP_g_guardedBlock_nonneg _ _ _ (hsc b)
  have h0 : 0 < dotP (g b₀) (guardedBlock (g b₀) (o b₀) (sc b₀)) := by
    unfold guardedBlock
    rw [ite_eq_right (by linarith), dotP_smul_right]
    exact mul_pos hsc0 hpos
  exact Finset.sum_pos' hnn ⟨b₀, Finset.mem_univ _, h0⟩

/-- RMS-масштаб: `√(max 1 (m/n))·√dotP g g / √dotP o o` (`m / n` — отношение
  размеров матрицы, `m = 0` даёт масштаб `1`). -/
noncomputable def rmsScale (m n : ℕ) (g o : Fin r → ℝ) : ℝ :=
  Real.sqrt (max 1 ((m : ℝ) / n)) * Real.sqrt (dotP g g) / Real.sqrt (dotP o o)

/-- RMS-масштаб неотрицателен. -/
theorem rmsScale_nonneg (m n : ℕ) (g o : Fin r → ℝ) : 0 ≤ rmsScale m n g o := by
  unfold rmsScale
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- Тяга когерентного блока с RMS-масштабом: `⟨g, sc·o⟩ = sc·⟨g, o⟩`; при `‖g‖ > 0`
  и `⟨g, o⟩ > 0` тяга строго положительна (строгий спуск). -/
theorem dotP_g_rms_o_pos (m n : ℕ) (g o : Fin r → ℝ) (hg : 0 < dotP g g)
    (ho : dotP o o ≠ 0) (hpos : 0 < dotP g o) : 0 < dotP g (rmsScale m n g o • o) := by
  have ho0 : 0 < dotP o o := lt_of_le_of_ne (dotP_nonneg o) (Ne.symm ho)
  have hm : (0:ℝ) < max 1 ((m : ℝ) / n) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [dotP_smul_right]
  have hsc : 0 < rmsScale m n g o := by
    unfold rmsScale
    exact div_pos (mul_pos (Real.sqrt_pos.2 hm) (Real.sqrt_pos.2 hg)) (Real.sqrt_pos.2 ho0)
  exact mul_pos hsc hpos

end MuonBlocks


/-! **Феноменологическая модель «выигрыш STORM растёт с размером шага»** (согласуется с книгой по знаку,
21zz add.48: выигрыш по худшему домену −21…−61 % при большом базовом вреде, ±5 % при малом). Это НЕ механизм кода:
модель — базовый шаг `s`, шаг STORM `s/(1 + λ·s)`, вред старым `h s = c·s²`, относительный выигрыш
`1 − (1 + λ·s)⁻²` растёт по `s`. Механизм кода (`m' = g' + (1−β)(m − g_prev)`) формализован ниже:
`storm_gap_gain_*`. -/

/-- Шаг STORM: базовый шаг, делённый на `1 + λ·s` (при `λ = 0` совпадает с базовым). -/
noncomputable def stormStepSize (s lam : ℝ) : ℝ := s / (1 + lam * s)

/-- Относительный выигрыш по вреду: `1 − (h_storm / h_base) = 1 − (1 + λ·s)⁻²`. -/
theorem storm_rel_gain_eq (s lam c : ℝ) (hs : 0 < s) (hlam : 0 ≤ lam) (hc : 0 < c) :
    1 - (c * stormStepSize s lam ^ 2) / (c * s ^ 2) = 1 - 1 / (1 + lam * s) ^ 2 := by
  have h1 : 0 < 1 + lam * s := by nlinarith
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [stormStepSize]
  field_simp

/-- **Относительный выигрыш возрастает по размеру базового шага** — строго при `λ > 0`. -/
theorem storm_rel_gain_mono (s₁ s₂ lam : ℝ) (h₁ : 0 < s₁) (h₂ : s₁ ≤ s₂) (hlam : 0 < lam) :
    1 - 1 / (1 + lam * s₁) ^ 2 ≤ 1 - 1 / (1 + lam * s₂) ^ 2 := by
  have hA : 0 < 1 + lam * s₁ := by nlinarith
  have hB : 0 < 1 + lam * s₂ := by nlinarith
  have hAB : 1 + lam * s₁ ≤ 1 + lam * s₂ := by nlinarith
  have hsq : (1 + lam * s₁) ^ 2 ≤ (1 + lam * s₂) ^ 2 := (sq_le_sq₀ hA.le hB.le).2 (by nlinarith)
  have hinv : 1 / (1 + lam * s₂) ^ 2 ≤ 1 / (1 + lam * s₁) ^ 2 := by
    apply one_div_le_one_div_of_le
    · exact pow_pos hA 2
    · exact hsq
  linarith

/-- **Строго при различных шагах.** -/
theorem storm_rel_gain_strict (s₁ s₂ lam : ℝ) (h₁ : 0 < s₁) (h₂ : s₁ < s₂) (hlam : 0 < lam) :
    1 - 1 / (1 + lam * s₁) ^ 2 < 1 - 1 / (1 + lam * s₂) ^ 2 := by
  have hA : 0 < 1 + lam * s₁ := by nlinarith
  have hB : 0 < 1 + lam * s₂ := by nlinarith
  have hAB : 1 + lam * s₁ < 1 + lam * s₂ := by nlinarith
  have hsq : (1 + lam * s₁) ^ 2 < (1 + lam * s₂) ^ 2 := (sq_lt_sq₀ hA.le hB.le).2 hAB
  have hinv : 1 / (1 + lam * s₂) ^ 2 < 1 / (1 + lam * s₁) ^ 2 := by
    apply one_div_lt_one_div_of_lt
    · exact pow_pos hA 2
    · exact hsq
  linarith


/-! **STORM короче EMA-момента тем больше, чем труднее домен** (книга `ab_journal.jsonl`, 21zz add.48:
выигрыш −21…−61 % при большом вреде, ±5 % при малом). Механизм — по коду (`optimal_lm.py` `MOMENT_RECURSIVE`,
`m' = g' + (1−β)(m − g_prev)`): квадрат зазора момента EMA равен `β²·‖m − g‖²` (`momentum_gap_contract`),
рекурсивного — `(1−β)²·‖m − g_prev‖²` (`momentum_gap_recursive`; ниже сравнение при одном опорном градиенте `g = g_prev` —
при изменчивом градиенте разница включает ещё `‖g − g_prev‖`, что на трудных доменах только усиливает эффект). Разность пропорциональна зазору `‖m − g‖²`:
на лёгком домене (момент совпал с градиентом) — нуль, на трудном — растёт с зазором. -/

/-- **DEPRECATED (аудит 1.1.2): верно как тождество, неверна модель.**
Коэффициент `β²` приписан EMA-зазору ошибочно: по
`Hagi.State.StormPhi.momentum_gap_contract` зазор EMA-момента `m' = (1−β)m + βg'`
равен `((1−β)(1+κ))²·‖m − g‖²`, а не `β²`. С корректным коэффициентом EMA-зазор
**не короче** рекурсивного: `((1+κ)² − 1)·(1−β)²·‖m − g‖² ≥ 0` (`storm_gap_gain_ema_correct`).
Теоремы `storm_gap_gain_*` ниже сохранены как алгебраические тождества и как контрпример
к рассуждению «меньший зазор ⇒ меньше вред» (см. TO-CODE 21zz add.51).
Исходная формулировка: разность `β² − (1−β)² = 2β − 1`:
при `β ≥ 1/2` рекурсивный момент не длиннее, и выигрыш пропорционален зазору. -/
theorem storm_gap_gain_eq (n : ℕ) (m g : Fin n → ℝ) (β : ℝ) :
    β ^ 2 * diffSq m g - (1 - β) ^ 2 * diffSq m g = (2 * β - 1) * diffSq m g := by
  rw [← sub_mul]
  ring

/-- **Рекурсивный момент короче при `β ≥ 1/2`**, причём тем сильнее, чем больше зазор. -/
theorem storm_gap_gain_nonneg (n : ℕ) (m g : Fin n → ℝ) (β : ℝ) (hβ : 1 / 2 ≤ β) :
    0 ≤ β ^ 2 * diffSq m g - (1 - β) ^ 2 * diffSq m g := by
  rw [storm_gap_gain_eq]
  exact mul_nonneg (by linarith) (diffSq_nonneg m g)

/-- **Абсолютный выигрыш монотонен по зазору** (по трудности домена): при `β ≥ 1/2` больший зазор даёт
не меньший выигрыш. -/
theorem storm_gap_gain_mono (n : ℕ) (m g m' g' : Fin n → ℝ) (β : ℝ) (hβ : 1 / 2 ≤ β)
    (h : diffSq m g ≤ diffSq m' g') :
    β ^ 2 * diffSq m g - (1 - β) ^ 2 * diffSq m g ≤ β ^ 2 * diffSq m' g' - (1 - β) ^ 2 * diffSq m' g' := by
  rw [storm_gap_gain_eq, storm_gap_gain_eq]
  exact mul_le_mul_of_nonneg_left h (by linarith)

/-- **На лёгком домене выигрыша нет:** если момент совпал с градиентом, зазоры равны (оба нуль). -/
theorem storm_gap_gain_zero (n : ℕ) (m : Fin n → ℝ) (β : ℝ) :
    β ^ 2 * diffSq m m - (1 - β) ^ 2 * diffSq m m = 0 := by
  rw [storm_gap_gain_eq]
  have : diffSq m m = 0 := by
    unfold diffSq
    simp
  rw [this]
  ring

/-- **Корректное сравнение зазоров (аудит 1.1.2).** Зазор EMA-момента ограничен
`((1−β)(1+κ))²·‖m − g‖²` (`momentum_gap_contract`), зазор рекурсивного равен
`(1−β)²·‖m − g‖²` (`momentum_gap_recursive`); разность upper-bound'ов —
`((1+κ)² − 1)·(1−β)²·‖m − g‖² ≥ 0` при `κ ≥ 0`, `β ≤ 1`: EMA-зазор **не короче**. -/
theorem storm_gap_gain_ema_correct (n : ℕ) (m g : Fin n → ℝ) (β κ : ℝ)
    (hβ : β ≤ 1) (hκ : 0 ≤ κ) :
    ((1 - β) * (1 + κ)) ^ 2 * diffSq m g - (1 - β) ^ 2 * diffSq m g
      = ((1 + κ) ^ 2 - 1) * ((1 - β) ^ 2 * diffSq m g) ∧
    0 ≤ ((1 - β) * (1 + κ)) ^ 2 * diffSq m g - (1 - β) ^ 2 * diffSq m g := by
  constructor
  · ring
  · have h1 : 0 ≤ (1 - β) ^ 2 * diffSq m g := mul_nonneg (sq_nonneg _) (diffSq_nonneg _ _)
    have h2 : 0 ≤ (1 + κ) ^ 2 - 1 := by nlinarith
    have := mul_nonneg h2 h1
    convert this using 1 <;> ring


/-- **Recursive-STORM для произвольной целевой `E`** (не только `energy`): доказательство не
использует вид `energy`, поэтому `E` может быть измеренной CE. -/
theorem storm_step_recursive_gen {n a e q r c k : ℕ}
    (E : TrainState n a r c k → ℝ) (s s' : CanonicalTrainState n a e q r c k)
    (g g' : Fin n → ℝ) (β γ L lam : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hm' : s'.core.opt.m = g' + (1 - β) • (s.core.opt.m - g))
    (hshift : diffSq g g' ≤ (L * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
    (hM : E s'.core ≤ E s.core - γ * dotP g s'.core.opt.m
      + (L / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m) :
    E s'.core + lam * diffSq s'.core.opt.m g' + γ * (dotP g g
        - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
            + L * γ * √(dotP s'.core.opt.m s'.core.opt.m))
        - (L / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)
      ≤ E s.core + lam * diffSq s.core.opt.m g := by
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
  nlinarith


/-! ### Стационарный масштаб буфера Нестерова–Muon (живой код: `buf ← μ•buf + g`, `_v = g + μ•buf`) -/

/-- Буфер момента Нестерова при постоянном градиенте `G`: `buf 0 = 0`,
`buf (t+1) = μ • buf t + G`. -/
def nesterovBuf {n : ℕ} (μ : ℝ) (G : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => μ • nesterovBuf μ G t + G

/-- **Замкнутая форма:** `buf t = ((1 − μ^t)/(1 − μ)) • G` при `μ ≠ 1`. -/
theorem nesterovBuf_eq {n : ℕ} (G : Fin n → ℝ) (μ : ℝ) (hμ : μ ≠ 1) (t : ℕ) :
    nesterovBuf μ G t = ((1 - μ ^ t) / (1 - μ)) • G := by
  induction t with
  | zero => simp [nesterovBuf]
  | succ t ih =>
    rw [nesterovBuf, ih]
    have h1 : (1:ℝ) - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
    have hcoef : μ * ((1 - μ ^ t) / (1 - μ)) + 1 = (1 - μ ^ (t + 1)) / (1 - μ) := by
      field_simp
      rw [pow_succ]
      ring
    rw [smul_smul]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hGi : G i = 1 * G i := (one_mul _).symm
    rw [hGi, ← hcoef]
    ring

/-- **Усиление направления Нестерова.** `_v = G + μ • buf t = c_t • G`,
`c_t = 1 + μ (1 − μ^t)/(1 − μ)`; при `t → ∞` (|μ| < 1) `c_t → 1/(1 − μ)`:
стационарно направление усилено в `1/(1−μ)` раз (μ = 0.9 — в 10 раз). Ортогонализация
Ортогонализация Muon убирает модуль, но сохраняет направление, поэтому быстрые (некогерентные)
компоненты градиента подавляются, а медленный систематический дрейф — в том числе
дрейф, затирающий хвосты старых доменов, — накапливается с весом `1/(1−μ)`. -/
theorem nesterov_dir_scale {n : ℕ} (G : Fin n → ℝ) (μ : ℝ) (hμ : μ ≠ 1) (t : ℕ) :
    G + μ • nesterovBuf μ G t = (1 + μ * (1 - μ ^ t) / (1 - μ)) • G := by
  rw [nesterovBuf_eq G μ hμ t, smul_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring


/-- **Компенсация стационарного усиления — только как тождество масштаба.** Шаг
`lr • muon_orth(_v)` при постоянном `G`: `(1 − μ) • c_∞ = 1`. **Оговорка (аудит code-agent):**
ортогонализация убирает скалярный множитель целиком, поэтому множитель `(1 − μ)` на шаге
замедляет сигнал и дрейф одинаково и НЕ является лечением вреда хвостов (O91). Истинный
механизм O91 — рост отношения сигнал/шум внутри буфера: когерентный медленный дрейф
усиливается относительно шума батча в `√((1+μ)/(1−μ))` раз (μ = 0.9 → 4.36×); лечение —
проекция буфера на свободное подпространство GPM и сброс по накопленному вреду хвостов. -/
theorem nesterov_lr_compensation (μ : ℝ) (hμ : μ ≠ 1) :
    (1 - μ) * (1 / (1 - μ)) = 1 := by
  field_simp

/-- **Коэффициент усиления после компенсации:** `(1 − μ) • c_t ≤ 1` при `0 ≤ μ < 1`
и `t ≥ 1` — компенсированный шаг никогда не превышает шаг без момента. -/
theorem nesterov_compensated_le_one (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (t : ℕ) (ht : 1 ≤ t) :
    (1 - μ) * (1 + μ * (1 - μ ^ t) / (1 - μ)) ≤ 1 := by
  have h1 : (0:ℝ) < 1 - μ := sub_pos.2 hμ1
  have : (1 - μ) * (1 + μ * (1 - μ ^ t) / (1 - μ)) = (1 - μ) + μ * (1 - μ ^ t) := by
    field_simp
  rw [this]
  have hsq : 0 ≤ μ * μ ^ t := mul_nonneg hμ0 (pow_nonneg hμ0 t)
  nlinarith


/-! ### Устойчивость двухмасштабного Adam: критерий согласования временных масштабов -/

/-- Двухмасштабный шаг после исчезновения градиента: `m_t = β₁^t • m₀`,
`v_t = β₂^t • v₀` (при `g = 0`), нормированный шаг `|m_t|/√v_t` отличается от
`t = 0` множителем `(β₁/√β₂)^t`. -/
theorem dual_adam_step_ratio (β₁ β₂ m₀ v₀ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hv₀ : 0 < v₀) (t : ℕ) :
    (β₁ ^ t * |m₀|) / Real.sqrt (β₂ ^ t * v₀)
      = (β₁ / Real.sqrt β₂) ^ t * (|m₀| / Real.sqrt v₀) := by
  have hs2 : Real.sqrt (β₂ ^ t) = (Real.sqrt β₂) ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hβ₂.le t), ih, ← pow_succ]
  have hs1 : Real.sqrt (β₂ ^ t * v₀) = Real.sqrt (β₂ ^ t) * Real.sqrt v₀ :=
    Real.sqrt_mul (pow_nonneg hβ₂.le t) v₀
  rw [hs1, hs2]
  have hsq : (Real.sqrt β₂ : ℝ) ^ t ≠ 0 := pow_ne_zero t (Real.sqrt_ne_zero'.2 hβ₂)
  have hv0n : Real.sqrt v₀ ≠ 0 := Real.sqrt_ne_zero'.2 hv₀
  rw [div_pow]
  field_simp

/-- **Критерий согласования временных масштабов (устойчивость двухмасштабного Adam).**
После исчезновения градиента нормированный шаг `|m_t|/√v_t` ограничен величиной
шага при `t = 0` тогда и только тогда, когда `β₁ ≤ √β₂` (то есть `β₁² ≤ β₂`).
Если `β₁ > √β₂` — шаг растёт экспоненциально: `(β₁/√β₂)^t → ∞`
(взрыв варианта `M2`: `β₁ = 0.995`, `β₂ = 0.92` даёт `39×` за 100 шагов).
Правило из отчёта `β₂,ₛ ≥ βₛ` достаточно, но не необходимо; точное условие — `β₁² ≤ β₂`. -/
theorem dual_adam_bounded_iff (β₁ β₂ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (∀ t : ℕ, (β₁ / Real.sqrt β₂) ^ t ≤ 1) ↔ β₁ ^ 2 ≤ β₂ := by
  have hsq : (Real.sqrt β₂ : ℝ) ^ 2 = β₂ := Real.sq_sqrt hβ₂.le
  have hspos : 0 < Real.sqrt β₂ := Real.sqrt_pos.2 hβ₂
  constructor
  · intro h
    by_contra hc
    have hgt : β₂ < β₁ ^ 2 := lt_of_not_ge hc
    have hs : Real.sqrt β₂ < β₁ := by nlinarith [sq_nonneg (β₁ - Real.sqrt β₂)]
    have hratio : 1 < β₁ / Real.sqrt β₂ := by rw [lt_div_iff₀ hspos, one_mul]; exact hs
    have h1 := h 1
    rw [pow_one] at h1
    linarith
  · intro h t
    have hle : β₁ / Real.sqrt β₂ ≤ 1 := by
      rw [div_le_iff₀ hspos]
      nlinarith [sq_nonneg (β₁ - Real.sqrt β₂), sq_nonneg (β₁ + Real.sqrt β₂)]
    exact pow_le_one₀ (by positivity : (0:ℝ) ≤ β₁ / Real.sqrt β₂) hle

end Hagi.State.StormStep
