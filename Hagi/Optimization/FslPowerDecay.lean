import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# FSL Power-Decay: свойства финальной фазы `(1−u)^p`

Расписание `5% warmup → stable → финальная фаза`, на которой
`η(u) = η_max (1−u)^p`, `u ∈ [0,1]`. Линейный отжиг — `p = 1`.

* Суммарный шаг фазы: `∫₀¹ (1−u)^p du = 1/(p+1)` — при `p = 2` это `1/3`
  против `1/2` у линейного.
* Сравнение расписаний: при `q ≤ p` `(1−u)^p ≤ (1−u)^q` всюду на `[0,1]`.

Причины выигрыша `p = 2` (code-agent: `p = 5.4e-5` против линейного) эта
формализация не объясняет — она фиксирует измеримые отличия расписания.
-/

namespace Hagi.Optimization.FslPowerDecay

/-- `∫₀¹ (1−u)^p du = 1/(p+1)`. -/
theorem integral_one_sub_pow (p : ℕ) :
    ∫ u in (0:ℝ)..1, (1 - u : ℝ) ^ p = 1 / (p + 1) := by
  have h : ∀ u : ℝ, HasDerivAt (fun u => -((1 - u : ℝ) ^ (p + 1)) / (p + 1))
      ((1 - u) ^ p) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
      convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first | rfl | (simp [sub_eq_add_neg]; rfl) | simp
    have h2 : HasDerivAt (fun u : ℝ => (1 - u : ℝ) ^ (p + 1)) (-((1 - u) ^ p) * (p + 1)) u := by
      convert h1.pow (p + 1) using 1 <;> simp [pow_succ] <;> field_simp <;> ring
    convert h2.neg.div_const (p + 1) using 1 <;> field_simp <;> ring
  have hint : IntervalIntegrable (fun u : ℝ => (1 - u) ^ p) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id).pow p |>.intervalIntegrable 0 1
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => -((1 - u : ℝ) ^ (p + 1)) / (p + 1)) (f' := fun u => (1 - u) ^ p)
    (a := (0:ℝ)) (b := 1) (fun u _ => h u) hint
  have e0 : ((1:ℝ) - 1) ^ (p + 1) = 0 := by simp
  have e1 : ((1:ℝ) - 0) ^ (p + 1) = 1 := by simp
  rw [e0, e1] at this
  rw [this]
  simp
  ring

/-- Сравнение расписаний: при `q ≤ p` — `(1−u)^p ≤ (1−u)^q` на `[0,1]`. -/
theorem pow_decay_le (p q : ℕ) (hq : q ≤ p) (u : ℝ) (hu0 : 0 ≤ 1 - u) (hu1 : 1 - u ≤ 1) :
    (1 - u) ^ p ≤ (1 - u) ^ q := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
  have h0 : 0 ≤ (1 - u) ^ k := pow_nonneg hu0 k
  calc (1 - u) ^ p = (1 - u) ^ q * (1 - u) ^ k := by rw [← pow_add, hk]
    _ ≤ (1 - u) ^ q * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (pow_nonneg hu0 q)
    _ = (1 - u) ^ q := mul_one _

end Hagi.Optimization.FslPowerDecay
