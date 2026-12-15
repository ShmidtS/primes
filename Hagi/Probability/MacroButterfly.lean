import Hagi.Probability.TotalCorrelationGap

/-!
# MacroButterfly — «эффект бабочки»: что теряет якорь уровня k при сжатии 0 → k

Макро-состояние уровня k — детерминированное отображение `T : V → W` (энкодер/компрессор).
Для `p ≥ 0` на `V`:
* `push_sum` — `Σ_w push p T w = Σ_v p v` (масса сохраняется);
* `push_self_le` — `p v ≤ push p T (T v)`: микро-продолжение не весит больше своего волокна;
* `macro_entropy_le` — `H(T X) ≤ H(X)`: `H(T X) = −Σ_v p_v·ln p_{T v}`, и каждый член
  разности `p_v·ln(p_{T v}/p_v) ≥ 0`;
* `fiber_collision_bound` — если `T v = T v'`, то любой предиктор уровня k, постоянный на
  волокне (`q v = q v'`), имеет на паре `(v, v')` ошибку `≥ |p v − p v'|`: противоположные
  микро-продолжения в одном волокне неразличимы для якоря уровня k (нижняя граница «бабочки»).
-/

set_option relaxedAutoImplicit false
set_option linter.style.header false

namespace Hagi.Probability.MacroButterfly

open Finset
open Hagi.Prelude

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]

/-- Энтропия `H(p) = −Σ p log p`. -/
noncomputable def ent (p : V → ℝ) : ℝ := ceDef p p

/-- Распределение макро-состояния `T(X)`. -/
noncomputable def push (p : V → ℝ) (T : V → W) : W → ℝ :=
  fun w => ∑ v ∈ Finset.univ.filter (fun v => T v = w), p v

theorem push_apply (p : V → ℝ) (T : V → W) (w : W) :
    push p T w = ∑ v ∈ Finset.univ.filter (fun v => T v = w), p v := rfl

/-- Обмен сумм по волокнам: `Σ_w Σ_{T v = w} g v w = Σ_v g v (T v)`. -/
theorem sum_fiber_eq (T : V → W) (g : V → W → ℝ) :
    ∑ w, (∑ v ∈ Finset.univ.filter (fun v => T v = w), g v w) = ∑ v, g v (T v) := by
  have h1 : ∀ w : W, (∑ v ∈ Finset.univ.filter (fun v => T v = w), g v w)
      = ∑ v ∈ Finset.univ, if T v = w then g v w else 0 := by
    intro w
    simp only [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (T v) (fun w => g v w)]
  simp

/-- `Σ_w push = Σ_v p`. -/
theorem push_sum (p : V → ℝ) (T : V → W) : ∑ w, push p T w = ∑ v, p v := by
  unfold push
  exact sum_fiber_eq T (fun v _ => p v)

theorem push_self_le (p : V → ℝ) (T : V → W) (hp : ∀ v, 0 ≤ p v) (v : V) :
    p v ≤ push p T (T v) := by
  unfold push
  refine Finset.single_le_sum (fun b _ => hp b) ?_
  simp

/-- `H(T X) = −Σ_v p_v·ln p_{T v}`. -/
theorem ent_push (p : V → ℝ) (T : V → W) :
    ent (push p T) = -∑ v, p v * Real.log (push p T (T v)) := by
  unfold ent ceDef
  rw [neg_inj, ← sum_fiber_eq T (fun v w => p v * Real.log (push p T w))]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold push
  rw [Finset.sum_mul]

theorem push_pos (p : V → ℝ) (T : V → W) (hp : ∀ v, 0 < p v) (v : V) : 0 < push p T (T v) :=
  lt_of_lt_of_le (hp v) (push_self_le p T (fun v => (hp v).le) v)

/-- **`H(T X) ≤ H(X)`**: разность — сумма неотрицательных членов `p_v·ln(p_{T v}/p_v)`. -/
theorem macro_entropy_le (p : V → ℝ) (T : V → W) (hp : ∀ v, 0 < p v) :
    ent (push p T) ≤ ent p := by
  have hterm : ∀ v, 0 ≤ p v * Real.log (push p T (T v) / p v) := by
    intro v
    have hle := push_self_le p T (fun v => (hp v).le) v
    have hpos := hp v
    have hdiv : 1 ≤ push p T (T v) / p v := (le_div_iff₀ hpos).2 (by linarith)
    exact mul_nonneg hpos.le (Real.log_nonneg hdiv)
  rw [ent_push, ent]
  unfold ceDef
  rw [neg_le_neg_iff]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := hterm v
  rw [Real.log_div (push_pos p T hp v).ne' (hp v).ne', mul_sub] at h1
  nlinarith

/-- **Граница столкновения в волокне**: если `T v = T v'` и `q` постоянна на волокне
(`q v = q v'`), то `|p v − q v| + |p v' − q v'| ≥ |p v − p v'|`. -/
theorem fiber_collision_bound (p q : V → ℝ) (T : V → W) (v v' : V)
    (_hT : T v = T v') (hq : q v = q v') :
    |p v - q v| + |p v' - q v'| ≥ |p v - p v'| := by
  calc |p v - p v'| = |(p v - q v) - (p v' - q v')| := by rw [hq]; ring
    _ ≤ |p v - q v| + |p v' - q v'| := abs_sub _ _

end Hagi.Probability.MacroButterfly
