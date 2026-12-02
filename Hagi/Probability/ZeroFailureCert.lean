import Mathlib.Tactic
import Hagi.Probability.FannesPinsker

set_option linter.style.header false

/-!
# Правило нуля отказов (сертификат счётчика словаря)

Словарь (точный обход) принимается кодом после `MIN` одинаковых наблюдений без
отказа. Если истинная вероятность отказа `q`, то вероятность увидеть `n` успехов
и ноль отказов равна `(1 − q)^n`. Правило «`n` успехов ⇒ `q ≤ τ` с уверенностью
`1 − δ`» состоятельно только при `(1 − τ)^n ≤ δ`, что гарантировано при
`n ≥ ln(1/δ)/τ`. Для `ε = 10⁻³` и `δ = 0.05` это `n ≥ ln 20 / 10⁻³ ≈ 3000`,
а не 3–6: пороги 3/6 не согласованы с целевой уверенностью.
-/


open Finset Real

namespace Hagi.Probability

/-- Вероятность нуля отказов при `n` независимых испытаниях с отказом `q`. -/
theorem zero_failure_prob (q : ℝ) (n : ℕ) :
    (1 - q) ^ n = ∏ _i ∈ Finset.range n, (1 - q) := by
  rw [Finset.prod_const, Finset.card_range]

/-- **Экспоненциальная верхняя граница**: `(1 − τ)^n ≤ exp(−τ n)` для `τ ≤ 1`. -/
theorem one_sub_pow_le_exp (τ : ℝ) (n : ℕ) (hτ : τ ≤ 1) :
    (1 - τ) ^ n ≤ Real.exp (-τ * n) := by
  have h1 : (1 - τ) ≤ Real.exp (-τ) := by
    have := Real.add_one_le_exp (-τ)
    linarith [this]
  have h2 : (1 - τ) ^ n ≤ (Real.exp (-τ)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
  rw [← Real.exp_nat_mul] at h2
  simpa [nsmul_eq_mul, mul_comm] using h2

/-- **Порог счётчика из цели**: если `ln(1/δ)/τ ≤ n`, то `P(ноль отказов | q ≥ τ) ≤ δ`:
`n` успехов без отказа опровергают `q ≥ τ` с уверенностью `1 − δ`. -/
theorem zero_failure_count (τ δ : ℝ) (n : ℕ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hn : Real.log (1 / δ) / τ ≤ n) :
    (1 - τ) ^ n ≤ δ := by
  have hexp := one_sub_pow_le_exp τ n hτ1
  have hln : Real.log (1 / δ) = -Real.log δ := by
    rw [one_div, Real.log_inv]
  have hcast : (-τ * (n : ℝ)) ≤ -Real.log (1 / δ) := by
    have h1 : Real.log (1 / δ) / τ ≤ (n : ℝ) := hn
    have := (div_le_iff₀ hτ0).mp h1
    nlinarith
  calc (1 - τ) ^ n ≤ Real.exp (-τ * n) := hexp
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr hcast
    _ = δ := by rw [hln, neg_neg, Real.exp_log hδ]

/-- Числовое следствие: при `τ = 1/1000`, `δ = 1/20` порог равен `1000·ln 20 ≈ 2996`. -/
theorem zero_failure_count_thousand (n : ℕ) (hn : 1000 * Real.log 20 ≤ (n : ℝ)) :
    ((1 : ℝ) - 1/1000) ^ n ≤ 1/20 := by
  have hτ0 : (0 : ℝ) < 1/1000 := by norm_num
  have hτ1 : (1/1000 : ℝ) ≤ 1 := by norm_num
  have hδ0 : (0 : ℝ) < 1/20 := by norm_num
  have hδ1 : (1/20 : ℝ) < 1 := by norm_num
  have h1 : Real.log (1 / (1/20 : ℝ)) / (1/1000) = 1000 * Real.log 20 := by
    have h2 : Real.log (1 / (20 : ℝ)) = -Real.log 20 := by
      simpa [one_div] using Real.log_inv (20 : ℝ)
    rw [Real.log_div one_ne_zero (by norm_num : (1:ℝ) / 20 ≠ 0)]
    simp only [Real.log_one, zero_div]
    rw [h2]; ring
  have hn' : Real.log (1 / (1/20 : ℝ)) / (1/1000) ≤ n := by
    rw [h1]; exact_mod_cast hn
  exact zero_failure_count (1/1000) (1/20) n hτ0 hτ1 hδ0 hδ1 hn'

/-- **Объём выборки для двустороннего Hoeffding-хвоста**: если `n ≥ ln(2/δ)/(2τ²)`,
то `2·exp(−2τ²n) ≤ δ`: оценка среднего по `n` наблюдениям в `[0,1]` точна до `τ`
с уверенностью `1 − δ`. Для `δ = 1/20`, `τ = 10⁻²`: `n ≥ 10⁴·ln 20 / 2 ≈ 15 000`. -/
theorem hoeffding_tail_size (τ δ : ℝ) (n : ℕ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hn : Real.log (2 / δ) / (2 * τ ^ 2) ≤ n) :
    2 * Real.exp (-2 * τ ^ 2 * n) ≤ δ := by
  have hτ2 : (0 : ℝ) < 2 * τ ^ 2 := by positivity
  have h1 := (div_le_iff₀ hτ2).mp hn
  have hexp : Real.exp (-2 * τ ^ 2 * n) ≤ Real.exp (-Real.log (2 / δ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hval : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
    rw [Real.log_div _ (ne_of_gt hδ), Real.exp_neg,
      Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), Real.exp_log hδ]
    field_simp
    norm_num
  rw [hval] at hexp
  linarith

/-- **Разрешение плато-стопа**: если контрольная CE — несмещённая оценка с шумом
`|ν| ≤ σ`, а истинное улучшение за интервал между проверками `Δ > ε + σ`, то наблюдаемое
улучшение `> ε` гарантированно (нет ложного плато); наоборот, при `Δ ≤ ε − σ`
улучшение никогда не зарегистрируется. Значит плато-стоп с порогом `ε` различает лишь
`Δ ≥ ε + σ`: порог `ε` обязан превышать шум контроля `σ`, иначе счётчик плато считает шум.
Для holdout из `n` байт `σ ≈ (b − a)·√(ln(2/δ)/(2n))` (`hoeffding_tail_size`, `b − a = ln 256`). -/
theorem plateau_resolution (best hv Δ ε σ ν : ℝ) (hσ : 0 ≤ σ) (hν : |ν| ≤ σ)
    (hΔ : ε + σ < Δ) (hunb : best - hv = Δ + ν) : best - hv > ε := by
  obtain ⟨h1, h2⟩ := abs_le.mp hν
  linarith

/-- При `Δ ≤ ε − σ` улучшение не регистрируется: плато-стоп с порогом `ε` слеп к
улучшениям меньше `ε − σ`. -/
theorem plateau_blind (best hv Δ ε σ ν : ℝ) (hσ : 0 ≤ σ) (hν : |ν| ≤ σ)
    (hΔ : Δ ≤ ε - σ) (hunb : best - hv = Δ + ν) : best - hv ≤ ε := by
  obtain ⟨h1, h2⟩ := abs_le.mp hν
  linarith

/-- **Плато-стоп на разности двух зашумлённых оценок**: если прежний и новый контроль
каждый имеют шум `|ν_i| ≤ σ` (без предположения независимости), наблюдаемое улучшение
есть `Δ + (ν_old − ν_new)` с `|ν_old − ν_new| ≤ 2σ`; порог `ε` различает только
`Δ > ε + 2σ`. При независимых оценках дисперсия складывается (`√2·σ`), но
безраспределённая гарантия — `2σ`. -/
theorem plateau_resolution_diff (Δ ε σ νo νn : ℝ)
    (hνo : |νo| ≤ σ) (hνn : |νn| ≤ σ) (hΔ : ε + 2 * σ < Δ) :
    ε < Δ + (νo - νn) := by
  obtain ⟨a, b⟩ := abs_le.mp hνo
  obtain ⟨c, d⟩ := abs_le.mp hνn
  linarith

end Hagi.Probability
