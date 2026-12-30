import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Hagi.Math.Info.InfoCore

/-!
# TropicalHomotopy: log-sum-exp как гладкий верхний суррогат `max` с выведенным охлаждением

Тропический слой `max_k (⟨a_k, x⟩ + b_k)` не имеет градиента у проигравших ветвей: жёсткий `max`
убивает все ветви, кроме победителя. Стандартное лечение — гомотопия через log-sum-exp с
охлаждением `τ → 0`. Здесь фиксируется **точная** граница перехода и **выводится** расписание
охлаждения, вместо того чтобы подбирать его.

* `lse z = log (∑ v, exp (z v))` — сглаженный максимум.
* `le_lse` — `z v ≤ lse z` для любой координаты (то есть **`max ≤ lse`**): `lse` — верхний
  суррогат, не нижний, поэтому переход `lse → max` идёт сверху и ошибка не меняет знак.
* `lse_le_of_forall_le` — если `z v ≤ m` всюду, то `lse z ≤ m + log |ι|`: зазор не больше
  `log` числа ветвей.
* `tlse τ z = τ·lse (z/τ)` — температурная версия; `tlse_ge` и `tlse_le_sup_add` дают сэндвич
  `max z ≤ tlse τ z ≤ m + τ·log |ι|`.
* `cooling_schedule` — **выведенное правило**: чтобы суррогат отличался от максимума не больше
  чем на `ε`, достаточно `τ·log |ι| ≤ ε`, то есть `τ ≤ ε/log |ι|`. Температура — не
  гиперпараметр, а функция требуемой точности.

Практическое следствие (числа — `docs/THEORY-BOOK.md`): при `K = 8` ветвях `log K = 2.0794`, и
для `ε = 0.05` нужно `τ ≤ 0.02405`; для `ε = 0.01` — `τ ≤ 0.004809`. Ветви с градиентом
получают вес softmax, который при таком `τ` уже почти вырожден, но ещё не вырожден точно —
ровно то, что нужно, чтобы проигравшие ветви не умирали.
-/

namespace Hagi.Theory.TropicalHomotopy

open Finset
open Hagi.Core
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

-- `lse` (сглаженный максимум) взят из канона `Hagi.Core.lse` (`Math/Info/InfoCore:1499`,
-- реэкспорт `Hagi.lse`): прежде здесь лежала третья независимая копия того же определения.

/-- **`max ≤ lse` в поточечной форме**: любая координата не больше сглаженного максимума.
    Значит `lse` — верхний суррогат, и ошибка замены всегда одного знака. -/
theorem le_lse (z : ι → ℝ) (v : ι) : z v ≤ lse z := by
  have hterm : Real.exp (z v) ≤ ∑ w, Real.exp (z w) := by
    refine Finset.single_le_sum (f := fun w => Real.exp (z w)) ?_ (Finset.mem_univ v)
    intro w _
    exact (Real.exp_pos (z w)).le
  have hpos : 0 < ∑ v, Real.exp (z v) :=
    Finset.sum_pos (fun v _ => Real.exp_pos (z v)) Finset.univ_nonempty
  have hlog : Real.log (Real.exp (z v)) ≤ Real.log (∑ w, Real.exp (z w)) :=
    Real.log_le_log (Real.exp_pos (z v)) hterm
  rw [Real.log_exp] at hlog
  exact hlog

/-- **Верхняя граница зазора**: если `z v ≤ m` всюду, то `lse z ≤ m + log |ι|`. -/
theorem lse_le_of_forall_le {z : ι → ℝ} {m : ℝ} (hm : ∀ v, z v ≤ m) :
    lse z ≤ m + Real.log (Fintype.card ι) := by
  have hstep : ∑ v, Real.exp (z v) ≤ (Fintype.card ι : ℝ) * Real.exp m := by
    calc ∑ v, Real.exp (z v) ≤ ∑ _v : ι, Real.exp m := by
          refine Finset.sum_le_sum ?_
          intro v _
          exact Real.exp_le_exp.mpr (hm v)
      _ = (Fintype.card ι : ℝ) * Real.exp m := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < ∑ v, Real.exp (z v) :=
    Finset.sum_pos (fun v _ => Real.exp_pos (z v)) Finset.univ_nonempty
  have hlog : lse z ≤ Real.log ((Fintype.card ι : ℝ) * Real.exp m) :=
    Real.log_le_log hpos hstep
  rw [Real.log_mul (ne_of_gt hcard) (Real.exp_ne_zero m), Real.log_exp] at hlog
  linarith

/-- Температурная версия: `tlse τ z = τ·lse (z/τ)`, при `τ → 0` переходит в `max z`. -/
noncomputable def tlse (τ : ℝ) (z : ι → ℝ) : ℝ := τ * lse (fun v => z v / τ)

/-- Нижняя сторона сэндвича: `z v ≤ tlse τ z` при `τ > 0`. Значит суррогат нигде не занижает. -/
theorem tlse_ge {τ : ℝ} (hτ : 0 < τ) (z : ι → ℝ) (v : ι) : z v ≤ tlse τ z := by
  have h := le_lse (fun w => z w / τ) v
  have := mul_le_mul_of_nonneg_left h hτ.le
  calc z v = τ * (z v / τ) := by field_simp
    _ ≤ τ * lse (fun w => z w / τ) := this

/-- Верхняя сторона сэндвича: если `z v ≤ m` всюду, то `tlse τ z ≤ m + τ·log |ι|`. -/
theorem tlse_le_sup_add {τ : ℝ} {z : ι → ℝ} {m : ℝ} (hτ : 0 < τ) (hm : ∀ v, z v ≤ m) :
    tlse τ z ≤ m + τ * Real.log (Fintype.card ι) := by
  have hm' : ∀ v, z v / τ ≤ m / τ := fun v => by
    exact div_le_div_of_nonneg_right (hm v) hτ.le
  have h := lse_le_of_forall_le (z := fun v => z v / τ) hm'
  unfold tlse
  have : τ * lse (fun v => z v / τ) ≤ τ * (m / τ + Real.log (Fintype.card ι)) := by
    exact mul_le_mul_of_nonneg_left h hτ.le
  calc τ * lse (fun v => z v / τ) ≤ τ * (m / τ + Real.log (Fintype.card ι)) := this
    _ = m + τ * Real.log (Fintype.card ι) := by
        field_simp

/-- **Выведенное расписание охлаждения**: если `τ·log |ι| ≤ ε`, то суррогат отличается от
    максимума не больше чем на `ε`. Температура — функция требуемой точности, а не подбор. -/
theorem cooling_schedule {τ ε : ℝ} {z : ι → ℝ} {m : ℝ} (hτ : 0 < τ) (hm : ∀ v, z v ≤ m)
    (h : τ * Real.log (Fintype.card ι) ≤ ε) (v : ι) :
    z v ≤ tlse τ z ∧ tlse τ z ≤ m + ε := by
  refine ⟨tlse_ge hτ z v, ?_⟩
  have hle := tlse_le_sup_add (τ := τ) (z := z) (m := m) hτ hm
  linarith

end Hagi.Theory.TropicalHomotopy

