/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic


/-!
# TokenWeightBias — закон смещения при взвешивании по токенам
(источник arXiv:2610.02179v1, ур. (5))

Loss мультитеачера с весами по числу токенов Tᵢ и
градиентами доменов gᵢ имеет точное разложение:

  (∑ Tᵢ gᵢ) / (∑ Tᵢ) = ḡ + Cov(T, g) / T̄

— направление, взвешенное по токенам, равно обычному среднему по доменам
плюс ковариационное смещение: когда длинные ответы коррелируют со
своими градиентами, эффективная смесь доменов дрейфует (их
измерение: math получила ~44% эффективного веса при
усреднении по глобальным токенам против 25% при балансе доменов).

* `token_weight_decomposition`: точное тождество (конечные
  суммы, без асимптотик) — содержание, релевантное контроллеру:
  равные числа промптов не означают равных весов доменов;
  член смещения — в точности Cov(T,g)/T̄;
* `zero_bias_iff_uncorrelated`: смещение исчезает В ТОЧНОСТИ
  когда числа токенов некоррелированы с градиентами
  по семейству — условие сертификации для
  взвешивания «domain-balanced».

Это питает линию ControllerPolicy: веса wᵢ,ₜ — часть
состояния контроллера, и этот закон — измеримая
причина того, что фиксированное усреднение не является нейтральным переносом.
-/

namespace Hagi.Budget

open Finset

variable {n : ℕ}

/-- **Закон смещения при взвешивании по токенам (ур. 5)**:
взвешенный по токенам средний градиент равен обычному среднему плюс
ковариационное смещение Cov(T,g)/T̄ — точное конечное тождество. -/
theorem token_weight_decomposition (T g : Fin n → ℝ)
    (hTpos : 0 < ∑ i, T i) :
    (∑ i, T i * g i) / (∑ i, T i)
      = (∑ i, g i) / n
        + ((∑ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n)) / n)
          / ((∑ j, T j) / n) := by
  have hn : (n : ℝ) ≠ 0 := by
    cases n with
    | zero => exact absurd hTpos (by simp)
    | succ m => exact_mod_cast (Nat.succ_ne_zero m)
  have hTne : (∑ i, T i) ≠ 0 := ne_of_gt hTpos
  -- ковариационное разложение: C = X - S*G/n
  have hexp : ∑ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n)
      = (∑ i, T i * g i) - (∑ i, T i) * (∑ i, g i) / n := by
    have h1 : ∀ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n)
        = T i * g i - (T i * ((∑ j, g j) / n)
          + g i * ((∑ j, T j) / n)
          - ((∑ j, T j) / n) * ((∑ j, g j) / n)) := by
      intro i
      ring
    have hA : ∑ i, T i * ((∑ j, g j) / (n : ℝ))
        = (∑ i, T i) * ((∑ j, g j) / (n : ℝ)) :=
      (Finset.sum_mul Finset.univ (fun i => T i) ((∑ j, g j) / (n : ℝ))).symm
    have hB : ∑ i, g i * ((∑ j, T j) / (n : ℝ))
        = ((∑ j, T j) / (n : ℝ)) * (∑ i, g i) :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        |>.trans (Finset.mul_sum Finset.univ (fun i => g i)
          ((∑ j, T j) / (n : ℝ))).symm
    have hC : (∑ j, T j) / (n : ℝ) * ((∑ j, g j) / (n : ℝ))
        * (Fintype.card (Fin n) : ℝ)
        = n * (((∑ j, T j) / (n : ℝ)) * ((∑ j, g j) / (n : ℝ))) := by
      norm_num
      ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hA, hB]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
    field_simp
    ring
  -- сокращение двух делителей: (C/n)/(S/n) = C/S
  have hdiv : ((∑ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n)) / n)
      / ((∑ j, T j) / n)
      = (∑ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n))
        / (∑ j, T j) := by
    rw [div_div, mul_comm]
    rw [show ((∑ j, T j) / n) * n = ∑ j, T j from div_mul_cancel₀ _ hn]
  rw [hdiv, hexp]
  field_simp
  ring

/-- **Нулевое смещение ⟺ некоррелированность**: смещение при
взвешивании по токенам исчезает В ТОЧНОСТИ когда счётчики и градиенты
некоррелированы по семейству — условие сертификации
для действительно сбалансированного по доменам взвешивания (равные промпты
его не сертифицируют; нулевая ковариация — да). -/
theorem zero_bias_iff_uncorrelated (T g : Fin n → ℝ)
    (hTpos : 0 < ∑ i, T i) :
    ((∑ i, T i * g i) / (∑ i, T i)) = (∑ i, g i) / n
      ↔ ∑ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n) = 0 := by
  have hdec := token_weight_decomposition T g hTpos
  constructor
  · intro h
    rw [h] at hdec
    have hn : (n : ℝ) ≠ 0 := by
      cases n with
      | zero => exact absurd hTpos (by simp)
      | succ m => exact_mod_cast (Nat.succ_ne_zero m)
    have hTbar : (∑ j, T j) / n ≠ 0 := by
      intro h0
      have hc : ((∑ j : Fin n, T j) / n) * n = 0 := by rw [h0, zero_mul]
      have hcancel : ((∑ j : Fin n, T j) / n) * n = ∑ j, T j :=
        div_mul_cancel₀ _ hn
      exact absurd (by linarith) (ne_of_gt hTpos)
    have hz : ((∑ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n)) / n)
        / ((∑ j, T j) / n) = 0 := by linarith
    have hne : ((∑ j, T j) / n) ≠ 0 := hTbar
    have h1 : (∑ i, (T i - (∑ j, T j) / n) * (g i - (∑ j, g j) / n)) / n = 0 := by
      rcases div_eq_zero_iff.mp hz with h | h
      · exact h
      · exact absurd h hne
    have hn2 : (n : ℝ) ≠ 0 := hn
    exact (div_eq_zero_iff.mp h1).resolve_right hn2
  · intro h
    rw [hdec, h, zero_div, zero_div, add_zero]


end Hagi.Budget

