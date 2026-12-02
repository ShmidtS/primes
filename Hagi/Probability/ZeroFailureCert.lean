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

/-- **Энергия профиля потерь расщепляется на DC и AC**: для профиля `ℓ_t` с средним `μ`
`Σ_t ℓ_t² = N·μ² + Σ_t (ℓ_t − μ)²` — нулевая гармоника (Парсевль для `k = 0`) есть
`N·μ²`, остаточная энергия `Σ (ℓ_t − μ)²` — сумма энергий всех гармоник `k ≥ 1`.
Периодический пик в AC-спектре потерь на периоде `P` — сигнал условной взаимной
информации `I(X_t; X_{t−P} | …)` (по `cond_entropy_chain`): лаговый контекст
уменьшает энтропию ровно на неё. -/
theorem loss_energy_split (N : ℕ) (ℓ : ℕ → ℝ) :
    ∑ t ∈ Finset.range N, ℓ t ^ 2
      = N * (∑ t ∈ Finset.range N, ℓ t / N) ^ 2
        + ∑ t ∈ Finset.range N, (ℓ t - (∑ s ∈ Finset.range N, ℓ s) / N) ^ 2 := by
  by_cases hN : N = 0
  · simp [hN]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  set μ : ℝ := (∑ s ∈ Finset.range N, ℓ s) / N with hμdef
  have hsumμ : ∑ t ∈ Finset.range N, ℓ t = N * μ := by
    rw [hμdef]
    field_simp [hN0]
  have hterm : ∀ t ∈ Finset.range N, (ℓ t - μ) ^ 2
      = ℓ t ^ 2 - ℓ t * (2 * μ) + μ ^ 2 := by
    intro t _; ring
  have hsum2 : ∑ t ∈ Finset.range N, (ℓ t - μ) ^ 2
      = (∑ t ∈ Finset.range N, ℓ t ^ 2) - N * μ ^ 2 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsumμ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hμ : μ = (∑ t ∈ Finset.range N, ℓ t) / N := hμdef
  rw [hsum2, ← Finset.sum_div, ← hμ]
  have : ((∑ t ∈ Finset.range N, ℓ t : ℝ) / N) ^ 2 * N = (∑ t ∈ Finset.range N, ℓ t) ^ 2 / N := by
    field_simp [hN0]
  rw [mul_comm (N : ℝ) _, this]; ring

section PriorInit

open Hagi.Prelude

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Аналитическая инициализация выхода**: `b_out = ln P_train` даёт на шаге 0
предиктор `softmax(b_out) = P_train`, поэтому стартовая CE на train равна `H(P_train)`,
а на любом другом `p` — `H(p) + KL(p ‖ P_train)`: вся избыточность между доменами
остаётся нейросети, но униграммная структура train достаётся бесплатно. -/
theorem prior_init_shift_ce (p q : V → ℝ) (hq : ∀ x, 0 < q x) :
    ceDef p q = ceDef p p + klDef p q := by
  rw [klDef_eq_ceDef_sub p q (fun x => (hq x).ne')]
  ring

/-- **Цена пола**: сглаживание `q = (1 − α)·p + α/|V|` (α — доля равномерного фона)
увеличивает CE не более чем на `−ln(1 − α)`: для `α = 0.02` это `≈ 0.020 nat` за позицию.
Байты, отсутствующие в train, получают массу `α/|V|`, что защищает дообучение на новых
доменах (кириллица после английского). -/
theorem prior_floor_cost (p : V → ℝ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) :
    ceDef p (fun x => (1 - α) * p x + α / Fintype.card V)
      ≤ ceDef p p - Real.log (1 - α) := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have h2 : (0 : ℝ) < 1 - α := by linarith
  have hterm : ∀ x, p x * Real.log ((1 - α) * p x)
      ≤ p x * Real.log ((1 - α) * p x + α / Fintype.card V) := by
    intro x
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos h2 (hp x)) (by
        have : 0 ≤ α / Fintype.card V := by positivity
        linarith)) (hp x).le
  have hterm' : ∀ x, p x * Real.log ((1 - α) * p x) = p x * Real.log (p x) + p x * Real.log (1 - α) := by
    intro x; rw [Real.log_mul h2.ne' (hp x).ne']; ring
  unfold ceDef
  calc -(∑ x, p x * Real.log ((1 - α) * p x + α / Fintype.card V))
      ≤ -(∑ x, p x * Real.log ((1 - α) * p x)) := neg_le_neg (Finset.sum_le_sum (fun x _ => hterm x))
    _ = -(∑ x, (p x * Real.log (p x) + p x * Real.log (1 - α))) := by
        rw [Finset.sum_congr rfl (fun x _ => hterm' x)]
    _ = -(∑ x, p x * Real.log (p x)) - Real.log (1 - α) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
        ring

end PriorInit

open Hagi.Prelude in
/-- **Волну дефицита нельзя вычесть сдвигом логита**: сдвиг `z + g(c)`, зависящий только
от контекста, не меняет распределение — softmax инвариантен к константе. Поэтому
периодическая компонента дефицита `d_t = ln(p/q)` снимается только изменением формы
`q(·|c)` по контексту (лаговые/периодические признаки), а не калибровкой. -/
theorem softDef_shift_invariant {V : Type*} [Fintype V] [Nonempty V] (z : V → ℝ) (c : ℝ) :
    softDef (fun v => z v + c) = softDef z := by
  funext v
  have hpos : 0 < ∑ b, Real.exp (z b) := Finset.sum_pos (fun b _ => Real.exp_pos (z b)) Finset.univ_nonempty
  show Real.exp (z v + c) / ∑ b, Real.exp (z b + c) = Real.exp (z v) / ∑ b, Real.exp (z b)
  have hsum : ∑ b, Real.exp (z b + c) = Real.exp c * ∑ b, Real.exp (z b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.exp_add (z b) c]; ring
  rw [Real.exp_add (z v) c, hsum]
  field_simp [hpos.ne']

/-- **Успехи на train — не сертификат**: для любого конечного `D` и `x ∉ D` существует
прогнозатор безошибочный на `D` и ошибающийся на `x`; тогда `n = |D|` успехов без отказа
на `D` совместим с любой истинной частотой отказа на новых данных. Правило нуля отказов
(`zero_failure_count`) требует независимых испытаний (holdout), а не повторов обучающей
выборки. -/
theorem zero_failure_memorized_counterex {V : Type*} [DecidableEq V] (D : Finset V) (x : V)
    (hx : x ∉ D) :
    ∃ f : V → Bool, (∀ y ∈ D, f y = true) ∧ f x = false :=
  ⟨fun y => decide (y ∈ D), fun y hy => by simp [hy], by simp [hx]⟩

end Hagi.Probability
