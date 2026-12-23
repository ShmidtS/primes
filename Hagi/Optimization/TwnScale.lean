import Hagi.Optimization.EF21Quantizer
namespace Hagi.Optimization.TwnScale
open Finset

variable {n : Type} [Fintype n] [DecidableEq n]

/-- На ненулевом весе ошибка тернарного квантования со знаком равна ошибке модуля. -/
theorem sq_sub_sign_eq (w c : ℝ) (hw : w ≠ 0) :
    (w - (if 0 < w then c else -c)) ^ 2 = (|w| - c) ^ 2 := by
  by_cases h : 0 < w
  · rw [if_pos h, abs_of_pos h]
  · rw [if_neg h, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hw)]
    ring

/-- **Оптимальный масштаб тернарной сети TWN.** При фиксированном активном сете `S`
(`w i ≠ 0` на `S`) ошибка `∑_S (w_i − sign(w_i)·γ)²` минимальна при
`γ = mean_S |w_i|`: на `S` ошибка равна `(|w_i| − γ)²` (`sq_sub_sign_eq`), а масштаб
среднего модуля минимизирует сумму квадратов (`msTop_optimal_scale`). Утверждение
C-движка (compute_twn_stats_avx2, twn_opt): `γ*` строго лучше `mean(|W|)`. -/
theorem twn_optimal_scale (w : n → ℝ) (S : Finset n) (hS : ∀ i ∈ S, w i ≠ 0) (γ : ℝ) :
    let m : ℝ := (∑ i ∈ S, |w i|) / (S.card : ℝ)
    ∑ i ∈ S, (w i - (if 0 < w i then m else -m)) ^ 2
      ≤ ∑ i ∈ S, (w i - (if 0 < w i then γ else -γ)) ^ 2 := by
  intro m
  have hconv : ∀ c : ℝ, ∑ i ∈ S, (w i - (if 0 < w i then c else -c)) ^ 2
      = ∑ i ∈ S, (|w i| - c) ^ 2 := fun c =>
    Finset.sum_congr rfl (fun i hi => sq_sub_sign_eq (w i) c (hS i hi))
  rw [hconv m, hconv γ]
  exact Hagi.Optimization.EF21Quantizer.msTop_optimal_scale w S γ

end Hagi.Optimization.TwnScale
