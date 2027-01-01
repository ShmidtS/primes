import Mathlib.Tactic

/-!
# BayesTrie — дирихле-предиктивное распределение счётчиков триа (v3.3)

Три-словарь контекстов держит счётчики продолжений `c(b | ctx)`; вместо жёсткого порога
(ContextDictionary.answer, «все продолжения равны, их ≥ k») — байесовское сглаженное
предсказание с симметричным приором `α` (Dirichlet-multinomial):

    p(b) = (c b + α) / (n + α·|V|),   n = Σ_b c b.

* `bayesPred_sum_one` — это распределение (сумма 1);
* `bayesPred_pos` / `bayesPred_floor` — всегда строго положительно и не ниже
  пола `α/(n + α|V|)`: невидимый символ не получает нулевой вероятности;
* `bayesPred_convex` — конвексивая смесь эмпирической частоты `c b/n` и равномерного
  приора `1/|V|` с весом `α|V|/(n + α|V|)`: сглаживание — буквально шаг к равномерному;
* `bayesPred_eq_zero_alpha` — при `α = 0` совпадает с эмпирической частотой (предел
  `ContextDictionary`-счётчика);
* `bayesPred_tendsto` — при масштабировании счётчиков (`t→∞`) → эмпирическая частота.
-/

namespace Hagi.Model.BayesTrie

variable {V : Type*} [Fintype V]

/-- Дирихле-предиктивное распределение триа (BayesTrie): по счётчикам `c` (сумма `n`)
    и симметричному приору `α`: `p(b) = (c b + α)/(n + α·|V|)`. -/
noncomputable def bayesPred (α : ℝ) (c : V → ℝ) (n : ℝ) : V → ℝ :=
  fun b => (c b + α) / (n + α * (Fintype.card V : ℝ))

/-- **Это распределение**: при `Σ c = n` сумма вероятностей равна 1. -/
theorem bayesPred_sum_one (α n : ℝ) (c : V → ℝ) (hc : ∑ b, c b = n)
    (hden : n + α * (Fintype.card V : ℝ) ≠ 0) :
    ∑ b, bayesPred α c n b = 1 := by
  unfold bayesPred
  rw [← Finset.sum_div]
  have hsum : ∑ b, (c b + α) = n + α * (Fintype.card V : ℝ) := by
    rw [Finset.sum_add_distrib, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  exact div_self hden

/-- **Строгая положительность**: при `α > 0`, `c ≥ 0`, положительном знаменателе. -/
theorem bayesPred_pos (α n : ℝ) (c : V → ℝ) (_hα : 0 < α) (hc : ∀ b, 0 ≤ c b)
    (hden : 0 < n + α * (Fintype.card V : ℝ)) (b : V) :
    0 < bayesPred α c n b := by
  unfold bayesPred
  exact div_pos (by linarith [hc b]) hden

/-- **Пол**: невидимый символ (`c b = 0`) получает не меньше `α/(n + α|V|)`. -/
theorem bayesPred_floor (α n : ℝ) (c : V → ℝ) (_hα : 0 < α) (hc : ∀ b, 0 ≤ c b)
    (hden : 0 < n + α * (Fintype.card V : ℝ)) (b : V) :
    α / (n + α * (Fintype.card V : ℝ)) ≤ bayesPred α c n b := by
  unfold bayesPred
  exact div_le_div_of_nonneg_right (by linarith [hc b]) hden.le

/-- **Сглаживание = шаг к равномерному**: `p(b)` — выпуклая смесь эмпирической частоты
    `c b/n` и равномерного `1/|V|` с весом приора `α|V|/(n+α|V|)`. -/
theorem bayesPred_convex (α n : ℝ) (c : V → ℝ) (hα : 0 < α) (hn : 0 < n)
    (hK : 0 < (Fintype.card V : ℝ)) (b : V) :
    bayesPred α c n b
      = (n / (n + α * (Fintype.card V : ℝ))) * (c b / n)
        + (α * (Fintype.card V : ℝ) / (n + α * (Fintype.card V : ℝ)))
          * (1 / (Fintype.card V : ℝ)) := by
  unfold bayesPred
  have hKne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hK
  have hden : n + α * (Fintype.card V : ℝ) ≠ 0 := by positivity
  field_simp

/-- **`α = 0` → эмпирическая частота** (предел ContextDictionary-счётчика). -/
theorem bayesPred_eq_zero_alpha (c : V → ℝ) (n : ℝ) :
    bayesPred 0 c n = fun b => c b / n := by
  funext b
  unfold bayesPred
  simp

/-- **Предел при масштабировании счётчиков**: `t·c, t·n` при `t → ∞` даёт эмпирическую
    частоту `c b / n` (приор исчезает). -/
theorem bayesPred_tendsto (α n : ℝ) (c : V → ℝ) (b : V) (hn : 0 < n) :
    Filter.Tendsto (fun t : ℝ => bayesPred α (fun b' => t * c b') (t * n) b)
      Filter.atTop (nhds (c b / n)) := by
  have heq : (fun t : ℝ => bayesPred α (fun b' => t * c b') (t * n) b)
      =ᶠ[Filter.atTop]
        fun t : ℝ => (c b + α / t) / (n + α * (Fintype.card V : ℝ) / t) := by
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with t ht
    unfold bayesPred
    field_simp
  refine Filter.Tendsto.congr' heq.symm ?_
  have hαt : Filter.Tendsto (fun t : ℝ => α / t) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop Filter.tendsto_id α
  have hnum : Filter.Tendsto (fun t : ℝ => c b + α / t) Filter.atTop (nhds (c b)) := by
    simpa using tendsto_const_nhds.add hαt
  have hKt : Filter.Tendsto (fun t : ℝ => α * (Fintype.card V : ℝ) / t) Filter.atTop
      (nhds 0) :=
    Filter.Tendsto.const_div_atTop Filter.tendsto_id _
  have hden : Filter.Tendsto (fun t : ℝ => n + α * (Fintype.card V : ℝ) / t) Filter.atTop
      (nhds n) := by
    simpa using tendsto_const_nhds.add hKt
  exact Filter.Tendsto.div hnum hden (ne_of_gt hn)

end Hagi.Model.BayesTrie
