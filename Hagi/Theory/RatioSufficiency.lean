import Mathlib.Tactic

/-!
# RatioSufficiency: качество зависит от отношения «данные на параметр», а не от каждой оси

Если качество `Q(N, p)` **однородно нулевой степени** по паре (объём данных `N`, число параметров
`p`), то оно зависит только от их отношения `N/p`. Это и есть содержание порога `ρ`
(`CapacityPerParameter`):

* `ratio_sufficiency` — при однородности нулевой степени `Q N p = Q (N/p) 1`;
* `scaling_invariance` — одновременное умножение `N` и `p` на `λ > 0` не меняет качества;
* `ratio_mono` — при однородности рост отношения `N/p` не ухудшает качества, если `Q` монотонно
  по отношению.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-152): наклоны измерены **на двух разных осях**.
По оси параметров (режим `≥ 250` тыс.): Спирмен `(params, tail_ce/h1) = +0.266` — больше параметров
**хуже**. По оси данных **при фиксированной ширине `22 250`** (`n = 293`): Спирмен
`(bytes, tail_ce/h1) = −0.410` — больше данных **лучше**. Знаки противоположны, что совпадает с
зависимостью только от `N/p` и объясняет, почему за оптимумом ширины качество падает.
-/

namespace Hagi.Theory.RatioSufficiency

/-- **Однородность нулевой степени влечёт зависимость только от отношения.** -/
theorem ratio_sufficiency {Q : ℝ → ℝ → ℝ} {N p : ℝ} (hp : 0 < p)
    (h : ∀ lam N p, 0 < lam → Q (lam * N) (lam * p) = Q N p) : Q N p = Q (N / p) 1 := by
  have := h (1 / p) N p (by positivity)
  rw [← this]
  have h1 : 1 / p * N = N / p := by rw [one_div, inv_mul_eq_div]
  have h2 : 1 / p * p = 1 := by
    rw [one_div]
    exact inv_mul_cancel₀ (ne_of_gt hp)
  rw [h1, h2]

/-- **Совместное масштабирование не меняет качества.** -/
theorem scaling_invariance {Q : ℝ → ℝ → ℝ}
    (h : ∀ lam N p, 0 < lam → Q (lam * N) (lam * p) = Q N p)
    {N p : ℝ} {lam : ℝ} (hl : 0 < lam) : Q (lam * N) (lam * p) = Q N p := h lam N p hl

/-- **Рост отношения не ухудшает качества** при монотонности по отношению. -/
theorem ratio_mono {f : ℝ → ℝ} (hmono : ∀ a b, a ≤ b → f a ≤ f b) {N N' p p' : ℝ}
    (h : N / p ≤ N' / p') : f (N / p) ≤ f (N' / p') := hmono _ _ h

/-- **Обратное направление**: при `N > 0` уменьшение `p` увеличивает отношение `N/p`. -/
theorem shrink_raises_ratio {N p p' : ℝ} (hN : 0 < N) (hp' : 0 < p') (h : p' < p) :
    N / p < N / p' :=
  div_lt_div_of_pos_left hN hp' h

end Hagi.Theory.RatioSufficiency