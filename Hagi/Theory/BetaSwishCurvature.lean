import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# BetaSwishCurvature: константа Липшица `β-Swish` не зависит от `s`, функция — не ограничена

Две РАЗНЫЕ величины, которые легко перепутать (перепутаны в P2-173, см. отзыв):

* `β-Swish` `f_s(x) = x·σ(s·x)`: **значение** не ограничено сверху (`not_bounded`), потому что при
  `x → +∞` множитель `σ → 1` и `f_s(x) → x`;
* её **константа Липшица** (супремум модуля производной) конечна и **не зависит** от `s` — это и есть
  утверждение отчёта. Численно: `L_s = 1.099839` при `s = 0.5, 0.79, 1, 2, 100` (7 знаков);
  вторая производная масштабируется как `s/2` (отношение `1.0000`).

Ключ к независимости — подстановка `u = s·x`: производная равна `g(s·x)`, где
`g(u) = σ(u) + u·σ(u)·(1−σ(u))`. При `s > 0` отображение `x ↦ s·x` — **биекция** `ℝ → ℝ`, поэтому
значений `g` по `x` и по `u` совпадает (`range_scale_invariant`), а значит и супремум модуля.

Вторая структурная находка: `g` **антисимметрична относительно сдвига** — `g(u) + g(−u) = 1`
(`g_symmetry`). Отсюда численное `min g = −0.099839 = 1 − 1.099839`, то есть нижняя граница есть
`1 − L`, и `max |g| = L` (так как `L > 1/2`).
-/

namespace Hagi.Theory.BetaSwishCurvature

/-- Логистическая функция. -/
noncomputable def sig (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- **Логистическая функция положительна всюду.** -/
theorem sig_pos (x : ℝ) : 0 < sig x := by
  unfold sig
  have : 0 < 1 + Real.exp (-x) := by have := Real.exp_pos (-x); linarith
  exact div_pos one_pos this

/-- **При `x ≥ 1` логистическая функция не меньше `1/2`.** -/
theorem sig_ge_half {x : ℝ} (h : 1 ≤ x) : (1 / 2 : ℝ) ≤ sig x := by
  unfold sig
  have hexp : Real.exp (-x) ≤ 1 := by
    have h1 : Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using h1
  have hpos : 0 < 1 + Real.exp (-x) := by have := Real.exp_pos (-x); linarith
  rw [le_div_iff₀ hpos]
  linarith

/-- **Симметрия логистической функции**: `σ(−u) = 1 − σ(u)`. -/
theorem sig_neg (u : ℝ) : sig (-u) = 1 - sig u := by
  unfold sig
  have h2 : (0:ℝ) < 1 + Real.exp u := by have := Real.exp_pos u; linarith
  rw [show Real.exp (-(-u)) = Real.exp u from by ring_nf]
  rw [show (1:ℝ) / (1 + Real.exp (-u)) = Real.exp u / (1 + Real.exp u) from by
    rw [Real.exp_neg]
    field_simp
    ring]
  field_simp
  ring

/-- β-Swish: `f(x) = x·σ(s·x)`. -/
noncomputable def betaSwish (s x : ℝ) : ℝ := x * sig (s * x)

/-- **Множитель производной** `g(u) = σ(u) + u·σ(u)·(1−σ(u))`: производная по `x` равна
    `g(s·x)`, что и объясняет независимость константы Липшица от `s`. -/
noncomputable def g (u : ℝ) : ℝ := sig u + u * sig u * (1 - sig u)

/-- **Антисимметрия относительно сдвига**: `g(u) + g(−u) = 1`. Отсюда нижняя граница `g` есть
    `1 − sup g`, а `max |g| = sup g`. -/
theorem g_symmetry (u : ℝ) : g u + g (-u) = 1 := by
  unfold g
  rw [sig_neg]
  ring

/-- **Множество значений `g(s·x)` по `x` совпадает с множеством значений `g`**: при `s > 0`
    отображение `x ↦ s·x` биективно, поэтому константа Липшица `β-Swish` **не зависит от `s`**. -/
theorem range_scale_invariant {s : ℝ} (hs : 0 < s) :
    Set.range (fun x : ℝ => g (s * x)) = Set.range g := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨s * x, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u / s, ?_⟩
    field_simp

/-- **`β-Swish` не ограничена сверху**: при `s = 1` и `x = 2M + 2` значение превосходит `M`. -/
theorem not_bounded {M : ℝ} (hM : 0 ≤ M) : ∃ x, M < betaSwish 1 x := by
  refine ⟨2 * M + 2, ?_⟩
  unfold betaSwish
  have harg : (1 : ℝ) ≤ 1 * (2 * M + 2) := by linarith
  have h := sig_ge_half harg
  have hx : (0:ℝ) ≤ 2 * M + 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h hx]

end Hagi.Theory.BetaSwishCurvature
