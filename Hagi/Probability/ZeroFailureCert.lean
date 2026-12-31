import Mathlib.Tactic
import Hagi.Probability.FiniteLogScore
import Hagi.Probability.FannesPinsker
import Hagi.Probability.EntropyConvexity


/-!
# Правило нуля отказов (сертификат счётчика словаря)

Словарь (точный обход) принимается кодом после `MIN` одинаковых наблюдений без
отказа. Если истинная вероятность отказа `q`, то вероятность увидеть `n` успехов
и ноль отказов равна `(1 − q)^n`. Правило «`n` успехов ⇒ `q ≤ τ` с уверенностью
`1 − δ`» состоятельно только при `(1 − τ)^n ≤ δ`, что гарантировано при
`n ≥ ln(1/δ)/τ`. Для `ε = 10⁻³` и `δ = 0.05` это `n ≥ ln 20 / 10⁻³ ≈ 3000`,
а не 3–6: пороги 3/6 не согласованы с целевой уверенностью.
Обобщение при `k > 0` отказах (`fewFailures`, `fewFailures_le`, `sum_choose_le`,
`few_failures_count`, `few_failures_cert`): порог становится
`ln((k+1)·n^k/δ)/τ ≤ n − k`; это верхняя граница, не точный Clopper–Pearson.
-/


open Finset Real Topology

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
    (hδ : 0 < δ) (_hδ1 : δ < 1) (hn : Real.log (1 / δ) / τ ≤ n) :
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
theorem plateau_resolution (best hv Δ ε σ ν : ℝ) (_hσ : 0 ≤ σ) (hν : |ν| ≤ σ)
    (hΔ : ε + σ < Δ) (hunb : best - hv = Δ + ν) : best - hv > ε := by
  obtain ⟨h1, h2⟩ := abs_le.mp hν
  linarith

/-- При `Δ ≤ ε − σ` улучшение не регистрируется: плато-стоп с порогом `ε` слеп к
улучшениям меньше `ε − σ`. -/
theorem plateau_blind (best hv Δ ε σ ν : ℝ) (_hσ : 0 ≤ σ) (hν : |ν| ≤ σ)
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

section LowerBound

open Hagi.Prelude

/-- Расстояние между кастами различных элементов `Fin (n+1)` не меньше 1. -/
theorem cast_dist {n : ℕ} (j j' : Fin (n+1)) (h : j ≠ j') : (1:ℝ) ≤ |((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)| := by
  have hne : (j : ℕ) ≠ (j' : ℕ) := fun h' => h (Fin.ext h')
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hl.le)), neg_sub, ← Nat.cast_sub hl.le]
    exact Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hl)
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl.le)), ← Nat.cast_sub hl.le]
    exact Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hl)

/-- Бернуллиевское распределение с параметром `c`. -/
noncomputable def bern (c : ℝ) : Bool → ℝ := fun b => if b then c else 1 - c

theorem bern_pos {c : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) : ∀ b, 0 < bern c b := by
  intro b; cases b <;> simp [bern, (Set.mem_Ioo.mp hc).1, (Set.mem_Ioo.mp hc).2] <;> linarith

theorem bern_sum (c : ℝ) : ∑ b, bern c b = 1 := by rw [Fintype.sum_bool]; simp [bern]

/-- TV между бернуллиевскими распределениями — `|c − d|`. -/
theorem tv_bern (c d : ℝ) : tvDef (bern c) (bern d) = |c - d| := by
  unfold tvDef bern
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (1 - c) - (1 - d) = -(c - d) by ring, abs_neg]
  ring

/-- **Нижняя граница по числу предикторов (no-free-lunch)**: для любого семейства из
`M` внутренних бернуллиевских предикторов `q i` существует источник `c ∈ (0, 1)`, на
котором **каждый** из них проигрывает `KL(bern c ‖ bern (q i)) ≥ 1/(4(M+1)²)`. Чтобы
быть `ε`-калиброванным на всех источниках класса, семейство обязано иметь не менее
`M ≥ 1/(2√ε) − 1` различных предикторов на контекст: ёмкость — DERIVED из целевой
калибровки, а не FREE. Доказательство: `M+1` кандидатов `c_j = (2j+1)/(2(M+1))` с
шагом `1/(M+1)`; каждый предиктор накрывает радиусом `r = 1/(2(M+1))` не более одного
кандидата, значит один кандидат не накрыт; Пинскер даёт `KL ≥ TV² = (c − q)² ≥ r²`. -/
theorem nfl_bernoulli_count {M : ℕ} (q : Fin M → ℝ) (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c ∈ Set.Ioo (0:ℝ) 1, ∀ i, 1 / (4 * ((M : ℝ) + 1) ^ 2)
      ≤ klDef (bern c) (bern (q i)) := by
  classical
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨1/2, by norm_num, fun i => i.elim0⟩
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let r : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hrpos : 0 < r := by unfold r; positivity
  let cand : Fin (M + 1) → ℝ := fun j => (2 * (j : ℝ) + 1) / (2 * ((M : ℝ) + 1))
  have hcand_mem : ∀ j, cand j ∈ Set.Ioo (0:ℝ) 1 := by
    intro j
    unfold cand
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      have hj : 2 * (j : ℕ) + 1 < 2 * (M + 1) := by omega
      have hj' : ((2 * (j : ℕ) + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
      have hM' : (((M + 1 : ℕ) : ℝ)) = (M : ℝ) + 1 := by push_cast; ring
      rw [one_mul]
      rw [← hj', ← hM']
      exact_mod_cast hj
  have hcand_sub : ∀ j j' : Fin (M+1), cand j - cand j' = ((j : ℝ) - (j' : ℝ)) / ((M : ℝ) + 1) := by
    intro j j'
    unfold cand
    field_simp [hM.ne']
    ring
  have hspace : ∀ j j' : Fin (M+1), j ≠ j' → 2 * r ≤ |cand j - cand j'| := by
    intro j j' h
    rw [hcand_sub, abs_div, abs_of_nonneg (le_of_lt hM)]
    unfold r
    rw [show (2 * (1 / (2 * ((M:ℝ)+1))) : ℝ) = 1 / ((M:ℝ)+1) by field_simp [hM.ne'],
      div_le_div_iff₀ hM hM]
    exact mul_le_mul_of_nonneg_right (cast_dist j j' h) (by positivity)
  let hit : Finset (Fin (M+1)) := Finset.univ.filter (fun j => ∃ i : Fin M, |cand j - q i| < r)
  have hrep : ∀ j ∈ hit, ∃ i : Fin M, |cand j - q i| < r := by
    intro j hj
    simp only [hit, Finset.mem_filter] at hj
    exact hj.2
  let f : Fin (M+1) → Fin M := fun j => if h : ∃ i : Fin M, |cand j - q i| < r then h.choose else ⟨0, hMpos⟩
  have hfspec : ∀ j ∈ hit, |cand j - q (f j)| < r := by
    intro j hj
    have h : ∃ i : Fin M, |cand j - q i| < r := hrep j hj
    have : f j = h.choose := by unfold f; simp [h]
    rw [this]; exact h.choose_spec
  have hfinj : ∀ j ∈ hit, ∀ j' ∈ hit, f j = f j' → j = j' := by
    intro j hj j' hj' heq
    by_contra hne
    have h1 := hspace j j' hne
    have htri : |cand j - cand j'| ≤ |cand j - q (f j)| + |cand j' - q (f j)| := by
      have := abs_sub_le (cand j) (q (f j)) (cand j')
      rw [abs_sub_comm (q (f j)) (cand j')] at this
      exact this
    have h2 := hfspec j hj
    have h3 : |cand j' - q (f j)| < r := by rw [heq]; exact hfspec j' hj'
    obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
    obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
    have h1' : (cand j - cand j' ≤ -(2 * r) ∨ 2 * r ≤ cand j - cand j') := by
      by_cases hd : cand j - cand j' < 0
      · left; rw [abs_of_neg hd] at h1; linarith
      · right; rw [abs_of_nonneg (not_lt.mp hd)] at h1; exact h1
    have ha1 : cand j - cand j' ≤ |cand j - cand j'| := le_abs_self _
    have hb1 : cand j - q (f j) ≤ |cand j - q (f j)| := le_abs_self _
    have hb2 : -(cand j - q (f j)) ≤ |cand j - q (f j)| := neg_le_abs _
    have hc1 : cand j' - q (f j) ≤ |cand j' - q (f j)| := le_abs_self _
    have hc2 : -(cand j' - q (f j)) ≤ |cand j' - q (f j)| := neg_le_abs _
    have ha2 : -(cand j - cand j') ≤ |cand j - cand j'| := neg_le_abs _
    rcases h1' with h | h <;> linarith
  have hmaps : Set.MapsTo f (↑hit : Set (Fin (M+1))) (↑(Finset.univ : Finset (Fin M))) :=
    fun j _ => Finset.mem_univ _
  have hcard : hit.card ≤ M := by
    have := Finset.card_le_card_of_injOn f hmaps (fun j hj j' hj' => hfinj j (by simpa using hj) j' (by simpa using hj'))
    simpa using this
  have hunhit : ∃ j : Fin (M+1), j ∉ hit := by
    by_contra hall
    have hsub : Finset.univ ⊆ hit := fun j _ => by
      by_contra h
      exact (hall ⟨j, h⟩).elim
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨j, hj⟩ := hunhit
  refine ⟨cand j, hcand_mem j, fun i => ?_⟩
  have hnot : ∀ i, ¬ |cand j - q i| < r := by
    simpa only [hit, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] using hj
  have hfar : r ≤ |cand j - q i| := not_lt.mp (hnot i)
  have hk : tvDef (bern (cand j)) (bern (q i)) ≤ Real.sqrt (klDef (bern (cand j)) (bern (q i))) := by
    unfold tvDef klDef
    simpa [one_div, div_eq_mul_inv, mul_comm] using
      pinsker_sqrt_kl (bern (cand j)) (bern (q i)) (bern_pos (hcand_mem j)) (bern_sum _)
        (bern_pos (hq i)) (bern_sum _)
  have hknn : 0 ≤ klDef (bern (cand j)) (bern (q i)) :=
    kl_nonneg (bern (cand j)) (bern (q i)) (bern_pos (hcand_mem j)) (bern_pos (hq i))
      (bern_sum _) (bern_sum _)
  rw [tv_bern] at hk
  have hsq : |cand j - q i| ^ 2 ≤ klDef (bern (cand j)) (bern (q i)) := by
    nlinarith [Real.sq_sqrt hknn, sq_nonneg (Real.sqrt (klDef (bern (cand j)) (bern (q i))))]
  have hfar2 : r ^ 2 ≤ |cand j - q i| ^ 2 := (sq_le_sq₀ (le_of_lt hrpos) (abs_nonneg _)).mpr hfar
  have hdiv : r ^ 2 = 1 / (4 * ((M:ℝ)+1) ^ 2) := by unfold r; field_simp [hM.ne']; ring
  rw [hdiv] at hfar2
  linarith

/-- **Ёмкость растёт линейно по числу независимых контекстов**: если для каждого
контекста `ctx` модель располагает `M` бернуллиевскими предикторами `q ctx`, то
найдётся источник `c : Ctx → (0,1)`, дающий в каждом контексте проигрыш
`≥ 1/(4(M+1)²)` **любому** выбираемому по контексту предиктору; суммарный дефицит
по `N` контекстам — `≥ N/(4(M+1)²)`. При общем бюджете `B` (`N · M ≤ B`) дефицит
`≥ N/(4(B/N + 1)²)`: `ε`-калибровка на всех контекстах стоит `≥ N·(1/(2√ε) − 1)`. -/
theorem nfl_context_count {Ctx : Type*} [Fintype Ctx] {M : ℕ}
    (q : Ctx → Fin M → ℝ) (hq : ∀ ctx i, q ctx i ∈ Set.Ioo (0:ℝ) 1) (pick : Ctx → Fin M) :
    ∃ c : Ctx → ℝ, (∀ ctx, c ctx ∈ Set.Ioo (0:ℝ) 1) ∧
      (Fintype.card Ctx : ℝ) / (4 * ((M : ℝ) + 1) ^ 2)
        ≤ ∑ ctx, klDef (bern (c ctx)) (bern (q ctx (pick ctx))) := by
  classical
  choose c hc using fun ctx => nfl_bernoulli_count (q ctx) (hq ctx)
  refine ⟨c, fun ctx => (hc ctx).1, ?_⟩
  have hterm : ∀ ctx, 1 / (4 * ((M : ℝ) + 1) ^ 2)
      ≤ klDef (bern (c ctx)) (bern (q ctx (pick ctx))) := fun ctx => (hc ctx).2 (pick ctx)
  calc (Fintype.card Ctx : ℝ) / (4 * ((M : ℝ) + 1) ^ 2)
      = ∑ _ctx : Ctx, 1 / (4 * ((M : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (0 : ℝ) < 4 * ((M : ℝ) + 1) ^ 2 := by positivity
        field_simp [hpos.ne']
    _ ≤ ∑ ctx, klDef (bern (c ctx)) (bern (q ctx (pick ctx))) := Finset.sum_le_sum (fun ctx _ => hterm ctx)

/-- **Разрез сохраняет KL-проигрыш**: для `A ⊆ V` pushforward по индикатору `A` даёт
`KL(Bern(p(A)) ‖ Bern(q(A))) ≤ KL(p ‖ q)` (data processing). Поэтому нижняя граница
по Бернулли переносится на любой алфавит: `M` распределений на `V` проигрывают
≥ `1/(4(M+1)²)` на некотором источнике — константа не зависит от `|V|`. -/
theorem kl_push_bool {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Finset V) (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1) (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1)
    (_hpA : 0 < ∑ v ∈ A, p v) (_hpA1 : ∑ v ∈ A, p v < 1)
    (_hqA : 0 < ∑ v ∈ A, q v) (_hqA1 : ∑ v ∈ A, q v < 1) :
    klDef (bern (∑ v ∈ A, p v)) (bern (∑ v ∈ A, q v)) ≤ klDef p q := by
  let T : V → Bool := fun v => decide (v ∈ A)
  have h := kl_data_processing T p q hp hp1 hq hq1
  have hfilter : Finset.filter (fun v => T v = true) Finset.univ = A := by
    ext v
    simp [T]
  have htrue : ∀ f : V → ℝ, ∑ v ∈ Finset.filter (fun v => T v = true) Finset.univ, f v = ∑ v ∈ A, f v := by
    intro f; rw [hfilter]
  have hfalse : ∀ f : V → ℝ, ∑ v ∈ Finset.filter (fun v => T v = false) Finset.univ, f v
      = (∑ v, f v) - ∑ v ∈ A, f v := by
    intro f
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => T v = true) f
    have hneg : Finset.filter (fun v => ¬ T v = true) Finset.univ
        = Finset.filter (fun v => T v = false) Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    rw [hneg, hfilter] at hsum
    linarith
  unfold klDef
  rw [Fintype.sum_bool]
  simp only [bern, Bool.false_eq_true, ↓reduceIte]
  have hpt : (∑ v ∈ Finset.filter (fun v => T v = true) Finset.univ, p v) = ∑ v ∈ A, p v := htrue p
  have hqt : (∑ v ∈ Finset.filter (fun v => T v = true) Finset.univ, q v) = ∑ v ∈ A, q v := htrue q
  have hpf : (∑ v ∈ Finset.filter (fun v => T v = false) Finset.univ, p v) = 1 - ∑ v ∈ A, p v := by
    rw [hfalse p, hp1]
  have hqf : (∑ v ∈ Finset.filter (fun v => T v = false) Finset.univ, q v) = 1 - ∑ v ∈ A, q v := by
    rw [hfalse q, hq1]
  rw [Fintype.sum_bool] at h
  simp only [hpt, hqt, hpf, hqf] at h
  convert h using 1 <;> congr 1 <;> ring

/-- **Нижняя граница на любом алфавите**: для любых `V` с `|V| ≥ 2` и семейства из `M`
строго положительных распределений `q i` на `V` существует строго положительное
распределение `p` с `KL(p ‖ q i) ≥ 1/(4(M+1)²)` для всех `i`. Константа та же, что в
бернуллиевском случае, и не зависит от `|V|`: `ε`-калибровка на всём симплексе требует
`≥ 1/(2√ε) − 1` различных распределений на контекст — независимо от размера алфавита.
Источник `p` берётся двухмассовым на разрезе `{v₀}` и его дополнении. -/
theorem nfl_alphabet_count {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hv2 : 2 ≤ Fintype.card V) {M : ℕ} (q : Fin M → V → ℝ)
    (hq : ∀ i v, 0 < q i v) (hq1 : ∀ i, ∑ v, q i v = 1) :
    ∃ p : V → ℝ, (∀ v, 0 < p v) ∧ (∑ v, p v = 1) ∧
      ∀ i, 1 / (4 * ((M : ℝ) + 1) ^ 2) ≤ klDef p (q i) := by
  classical
  have hpos : 0 < Fintype.card V := by omega
  set v0 : V := Classical.choice (Fintype.card_pos_iff.mp hpos) with hv0
  have hcardc0 : ((Finset.univ \ ({v0} : Finset V)).card : ℕ) = Fintype.card V - 1 := by
    rw [Finset.card_sdiff]
    simp
  obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v0 := by
    by_contra hall
    have : Fintype.card V ≤ 1 := by
      have : ∀ v : V, v = v0 := fun v => Classical.byContradiction (fun h => hall ⟨v, h⟩)
      have : (Finset.univ : Finset V) ⊆ {v0} := fun v _ => Finset.mem_singleton.mpr (this v)
      have := Finset.card_le_card this
      simpa using this
    omega
  have hqiA : ∀ i, q i v0 ∈ Set.Ioo (0:ℝ) 1 := by
    intro i
    rw [Set.mem_Ioo]
    refine ⟨hq i v0, ?_⟩
    have hwq := hq i w
    have hwsum : q i w ≤ ∑ v ∈ (Finset.univ \ ({v0} : Finset V)), q i v :=
      Finset.single_le_sum (fun v _ => (hq i v).le) (by simp [hw])
    have h := Finset.sum_sdiff (show ({v0} : Finset V) ⊆ Finset.univ by simp) (f := q i)
    simp only [Finset.sum_singleton] at h
    rw [hq1 i] at h
    linarith
  obtain ⟨c, hc, hcb⟩ := nfl_bernoulli_count (fun i => q i v0) hqiA
  set p : V → ℝ := fun v => if v = v0 then c else (1 - c) / ((Fintype.card V : ℝ) - 1) with hpdef
  have hcard : (Fintype.card V : ℝ) - 1 > 0 := by
    have hc1 : (1 : ℕ) < Fintype.card V := hv2
    have : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hc1
    linarith
  have hp : ∀ v, 0 < p v := by
    intro v
    have hc2 := (Set.mem_Ioo.mp hc).2
    unfold p
    split
    · exact (Set.mem_Ioo.mp hc).1
    · positivity
  have hp0 : p v0 = c := by simp [p]
  have hp1 : ∑ v, p v = 1 := by
    have h := Finset.sum_sdiff (show ({v0} : Finset V) ⊆ Finset.univ by simp) (f := p)
    simp only [Finset.sum_singleton] at h
    have hsum : ∑ v ∈ (Finset.univ \ ({v0} : Finset V)), p v = 1 - c := by
      have hall : ∀ v ∈ (Finset.univ \ ({v0} : Finset V)),
          p v = (1 - c) / ((Fintype.card V : ℝ) - 1) := by
        intro v hv
        have hv2' : v ≠ v0 := by simpa using hv
        simp only [p, ite_eq_right hv2']
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, hcardc0]
      have hc1 : (1 : ℕ) ≤ Fintype.card V := by omega
      rw [Nat.cast_sub hc1, Nat.cast_one]
      field_simp [hcard.ne']
    rw [hp0, hsum] at h
    ring_nf at h
    linarith
  refine ⟨p, hp, hp1, fun i => ?_⟩
  have hpA : ∑ v ∈ ({v0} : Finset V), p v = c := by simp [hp0]
  have hqA : ∀ i, ∑ v ∈ ({v0} : Finset V), q i v = q i v0 := fun i => by simp
  have hpush := kl_push_bool ({v0} : Finset V) p (q i) hp hp1 (hq i) (hq1 i)
    (by rw [hpA]; exact (Set.mem_Ioo.mp hc).1)
    (by rw [hpA]; exact (Set.mem_Ioo.mp hc).2)
    (by rw [hqA i]; exact (Set.mem_Ioo.mp (hqiA i)).1)
    (by rw [hqA i]; exact (Set.mem_Ioo.mp (hqiA i)).2)
  rw [hpA, hqA i] at hpush
  exact (hcb i).trans hpush

/-- **Бюджетная нижняя граница**: при общем бюджете `B` распределений на `N` контекстов
(в k-марковском классе `N = |V|^k` растёт экспоненциально по `k`) равномерная доля
`M = B/N` на контекст даёт источник с суммарным дефицитом `≥ N²/(4(B + N)²)` —
квадратичный рост по `N` при фиксированном `B`: без памяти длины `k` (то есть без
параметров, растущих как `|V|^k`) `ε`-калибровка на всём k-марковском классе
невозможна. Это нижняя граница на **объём** модели; вычислительная — следующий шаг. -/
theorem nfl_budget {Ctx : Type*} [Fintype Ctx] {B M : ℕ}
    (hB : Fintype.card Ctx * M ≤ B) (hN : 0 < Fintype.card Ctx)
    (q : Ctx → Fin M → ℝ) (hq : ∀ ctx i, q ctx i ∈ Set.Ioo (0:ℝ) 1) (pick : Ctx → Fin M) :
    ∃ c : Ctx → ℝ, (∀ ctx, c ctx ∈ Set.Ioo (0:ℝ) 1) ∧
      (Fintype.card Ctx : ℝ) ^ 2 / (4 * ((B : ℝ) + Fintype.card Ctx) ^ 2)
        ≤ ∑ ctx, klDef (bern (c ctx)) (bern (q ctx (pick ctx))) := by
  obtain ⟨c, hc, hsum⟩ := nfl_context_count q hq pick
  refine ⟨c, hc, ?_⟩
  have hcast : ((Fintype.card Ctx * M : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hN' : (0 : ℝ) < (Fintype.card Ctx : ℝ) := by exact_mod_cast hN
  rw [show ((Fintype.card Ctx * M : ℕ) : ℝ) = (Fintype.card Ctx : ℝ) * (M : ℝ) by push_cast; rfl] at hcast
  have hdiv : (Fintype.card Ctx : ℝ) ^ 2 / (4 * ((B : ℝ) + Fintype.card Ctx) ^ 2)
      ≤ (Fintype.card Ctx : ℝ) / (4 * ((M : ℝ) + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((Fintype.card Ctx : ℝ) * ((M : ℝ) + 1)) ^ 2
        ≤ ((B : ℝ) + (Fintype.card Ctx : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (mul_nonneg (le_of_lt hN') (show 0 ≤ (M : ℝ) + 1 by positivity))
      linarith
    have h2 : (Fintype.card Ctx : ℝ) ^ 2 * ((M : ℝ) + 1) ^ 2
        = ((Fintype.card Ctx : ℝ) * ((M : ℝ) + 1)) ^ 2 := by ring
    have h3 : (Fintype.card Ctx : ℝ) ≤ (Fintype.card Ctx : ℝ) ^ 2 := by
      have h1' : (1 : ℝ) ≤ (Fintype.card Ctx : ℝ) := by exact_mod_cast hN
      nlinarith
    have h4 : (Fintype.card Ctx : ℝ) * ((M : ℝ) + 1) ^ 2
        ≤ ((Fintype.card Ctx : ℝ) * ((M : ℝ) + 1)) ^ 2 :=
      (mul_le_mul_of_nonneg_right h3 (show 0 ≤ ((M : ℝ) + 1) ^ 2 by positivity)).trans_eq (by ring)
    have hkey := mul_le_mul_of_nonneg_left (h4.trans h1) hN'.le
    calc (Fintype.card Ctx : ℝ) ^ 2 * (4 * ((M : ℝ) + 1) ^ 2)
        = 4 * ((Fintype.card Ctx : ℝ) * ((Fintype.card Ctx : ℝ) * ((M : ℝ) + 1) ^ 2)) := by ring
      _ ≤ 4 * ((Fintype.card Ctx : ℝ) * (((B : ℝ) + (Fintype.card Ctx : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hkey (by norm_num)
      _ = (Fintype.card Ctx : ℝ) * (4 * (((B : ℝ) + (Fintype.card Ctx : ℝ)) ^ 2)) := by ring
  exact hdiv.trans hsum

/-- **Нижняя граница по числу шагов**: если за один шаг обучения дефицит
`KL(p ‖ q_t)` убывает не более чем на `δ > 0` (липшицева динамика по шагу), то, чтобы
уменьшить дефицит на `G`, нужно не менее `G/δ` шагов. Это вычислительная нижняя граница
на **время**: никакой оптимизатор с ограниченным шагом не догоняет более быстрый класс
источников за меньше, чем `G/δ` шагов; `δ` ограничен сверху устойчивостью (шаг больше —
расходимость), поэтому `T ≥ G/δ_max` — DERIVED, не FREE. -/
theorem steps_lower_bound (δ G : ℝ) (p : ℕ → ℝ) (T : ℕ)
    (hδ : 0 < δ) (hstep : ∀ t, t < T → p t - δ ≤ p (t + 1)) (hG : G ≤ p 0 - p T) :
    G / δ ≤ T := by
  have hsum : ∀ t, t ≤ T → p 0 - p t ≤ ((t : ℝ)) * δ := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 : p t - δ ≤ p (t + 1) := hstep t ht
      have h2 := ih (Nat.le_of_succ_le ht)
      have : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by norm_num
      rw [this]
      push_cast at h2 ⊢
      linarith
  have hsum' := hsum T (Nat.le_refl T)
  rw [div_le_iff₀ hδ]
  by_cases hT0 : T = 0
  · subst hT0
    have : p 0 - p 0 = 0 := sub_self _
    rw [this] at hG
    simp only [Nat.cast_zero, zero_mul]
    linarith
  · have hT : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT0
    linarith [hsum', hG]

/-- **Minimax для одного предиктора — точное совпадение U = L**: (нижняя) для любого
строго положительного `q` найдётся `v₀` с `q v₀ ≤ 1/|V|`, и вырожденный источник
`δ_{v₀}` даёт `KL(δ_{v₀} ‖ q) = −ln q v₀ ≥ ln|V|`; (верхняя) равномерный предиктор `u`
даёт `KL(p ‖ u) = ln|V| − H(p) ≤ ln|V|` для любого `p`. Значит minimax по одному
предиктору равен `ln|V|` — это точная нижняя граница для `M = 1`, сильнее общей `1/16`,
и показывает порядок: `M` предикторов должны делить `ln|V|` между собой. -/
theorem minimax_single_lower {V : Type*} [Fintype V] [Nonempty V]
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1) :
    ∃ v₀ : V, Real.log (Fintype.card V : ℝ) ≤ -Real.log (q v₀) := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  obtain ⟨v₀, _, hmin⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  have hle : (Fintype.card V : ℝ) * q v₀ ≤ 1 := by
    calc (Fintype.card V : ℝ) * q v₀ = ∑ _v : V, q v₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v, q v := Finset.sum_le_sum fun v _ => hmin v (Finset.mem_univ v)
      _ = 1 := hq1
  refine ⟨v₀, ?_⟩
  have hqpos : (0 : ℝ) < q v₀ := hq v₀
  have hcard' : (0 : ℝ) < (Fintype.card V : ℝ) := hcard
  have hlog : Real.log ((Fintype.card V : ℝ) * q v₀) ≤ 0 := Real.log_nonpos (mul_nonneg hcard'.le hqpos.le) hle
  rw [Real.log_mul (ne_of_gt hcard') (ne_of_gt hqpos)] at hlog
  linarith

/-- Энтропия неотрицательна для строго положительного `p` (сумма в форме `-∑ p log p`). -/
theorem ent_nonneg' {V : Type*} [Fintype V] (p : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1) :
    0 ≤ -∑ v, p v * Real.log (p v) := by
  have hle : ∀ v, p v ≤ 1 := by
    intro v
    have : p v ≤ ∑ w, p w := Finset.single_le_sum (fun w _ => (hp w).le) (Finset.mem_univ v)
    rw [hp1] at this; exact this
  have hterm : ∀ v, p v * Real.log (p v) = -(p v * (-Real.log (p v))) := fun v => by ring
  rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_neg_distrib, neg_neg]
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (hp v).le (neg_nonneg.mpr (Real.log_nonpos (hp v).le (hle v)))

/-- **Верхняя половина minimax для одного предиктора**: равномерный `u(v) = 1/|V|`
даёт `KL(p ‖ u) = ln|V| − H(p) ≤ ln|V|` для любого `p` — вместе с `minimax_single_lower`
minimax по одному предиктору равен ровно `ln|V|`. -/
theorem minimax_single_upper {V : Type*} [Fintype V] [Nonempty V]
    (p : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1) :
    klDef p (fun _ => 1 / (Fintype.card V : ℝ)) ≤ Real.log (Fintype.card V : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  let u : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)
  have hu : ∀ v, 0 < u v := fun _ => by unfold u; positivity
  have hu1 : ∑ v : V, u v = 1 := by
    unfold u
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne']
  have hk : klDef p u = ceDef p u - ceDef p p := klDef_eq_ceDef_sub p u (fun v => (hu v).ne')
  have hce : ceDef p u = Real.log (Fintype.card V : ℝ) := by
    unfold ceDef u
    have hlog : ∀ v : V, Real.log (1 / (Fintype.card V : ℝ)) = -Real.log (Fintype.card V : ℝ) := by
      intro v
      simp only [one_div, Real.log_inv, neg_neg]
    simp only [hlog, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hp1, one_mul, neg_neg]
    rw [one_div, Real.log_inv]; ring
  have hself : ceDef p p = -∑ v, p v * Real.log (p v) := rfl
  rw [hk, hce, hself]
  linarith [ent_nonneg' p hp hp1]

/-- **Дженсен для равномерного на части**: `KL(U_A ‖ q) ≥ −ln q(A)` — информационное
содержание выбора части `A` не меньше логарифма её `q`-массы. -/
theorem kl_uniform_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Finset V) (hA : A.Nonempty) (q : V → ℝ) (hq : ∀ v, 0 < q v) :
    -Real.log (∑ v ∈ A, q v)
      ≤ klDef (fun v => if v ∈ A then 1 / ((A.card : ℝ)) else 0) q := by
  have hcard : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hsum : ∑ v ∈ A, (1 / ((A.card : ℝ)) : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard.ne']
  have hj := log_sum_ineq_on A hA (fun _ => (1 / ((A.card : ℝ)) : ℝ)) q
    (fun v _ => by positivity) (fun v _ => hq v)
  rw [hsum, one_mul] at hj
  unfold klDef
  calc -Real.log (∑ v ∈ A, q v) = Real.log (1 / ∑ v ∈ A, q v) := by
        rw [one_div, Real.log_inv]
    _ ≤ ∑ v ∈ A, (1 / ((A.card : ℝ)) : ℝ) * Real.log ((1 / ((A.card : ℝ)) : ℝ) / q v) := hj
    _ = ∑ v : V, (if v ∈ A then (1 / ((A.card : ℝ)) : ℝ) else 0)
          * Real.log ((if v ∈ A then (1 / ((A.card : ℝ)) : ℝ) else 0) / q v) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ A)]
        have h0 : ∑ x ∈ (Finset.univ : Finset V) \ A,
            (if x ∈ A then (1 / ((A.card : ℝ)) : ℝ) else 0)
              * Real.log ((if x ∈ A then (1 / ((A.card : ℝ)) : ℝ) else 0) / q x) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx' : x ∉ A := by simpa using hx
          rw [ite_eq_right hx']
          simp
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvA : v ∈ A := by simpa using hv
        rw [ite_eq_left hvA]

/-- **Массы разбиения в сумме — единица**: для дизъюнктного покрытия `A j` и
распределения `q` сумма `q(A_j)` по частям равна 1 (перестановка сумм и разбиение
носителя). -/
theorem sum_mass_partition {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (A : Fin M → Finset V) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcover : Finset.univ = Finset.biUnion Finset.univ A) (q : V → ℝ) (hq1 : ∑ v, q v = 1) :
    ∑ j, ∑ v ∈ A j, q v = 1 := by
  classical
  have h : ∑ j, ∑ v ∈ A j, q v = ∑ v ∈ Finset.biUnion Finset.univ A, q v := by
    rw [Finset.sum_biUnion]
    have hd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M)) A :=
      fun i _ j _ hij => hdisj i j hij
    exact hd
  rw [h, ← hcover, hq1]

theorem jensen_avg_mass {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ) (hx : ∀ i, 0 < x i) :
    -Real.log ((∑ i, x i) / M) ≤ (∑ i, -Real.log (x i)) / M := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  haveI := this
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin M)), (1 / (M : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hMR.ne']
  have hj := log_sum_ineq_on (Finset.univ : Finset (Fin M)) Finset.univ_nonempty
    (fun _ => (1 / (M : ℝ))) x (fun i _ => by positivity) (fun i _ => hx i)
  rw [hsum, one_mul] at hj
  have hterm : ∀ i : Fin M, (1 / (M : ℝ)) * Real.log ((1 / (M : ℝ)) / x i)
      = (1 / (M : ℝ)) * (-Real.log (x i)) - Real.log (M : ℝ) / M := by
    intro i
    rw [Real.log_div (one_div_ne_zero hMR.ne') (hx i).ne']
    have h1 : Real.log (1 / (M : ℝ)) = -Real.log (M : ℝ) := by rw [one_div, Real.log_inv]
    rw [h1]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hj
  have hM1 : (M : ℝ) * (Real.log (M : ℝ) / M) = Real.log (M : ℝ) := by field_simp
  rw [hM1] at hj
  have hS : (0:ℝ) < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hA : ∑ i, (1 / (M : ℝ)) * (-Real.log (x i)) = (∑ i, -Real.log (x i)) / M := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp [div_eq_mul_inv, mul_comm]
  have hL : Real.log (1 / ∑ i, x i) = -Real.log (∑ i, x i) := by rw [one_div, Real.log_inv]
  have hD : Real.log (∑ i, x i) = Real.log ((∑ i, x i) / M) + Real.log (M : ℝ) := by
    rw [Real.log_div hS.ne' hMR.ne']; ring
  linarith

/-- **Minimax по `M` предикторам — средний дефицит `≥ ln M`**: для разбиения `A j` на `M`
непустых частей найдётся часть, на которой средний по предикторам дефицит `≥ ln M`.
(Дженсен `kl_uniform_ge` + `jensen_avg_mass` + `sum_mass_partition`.) -/
theorem minimax_partition_avg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Finset V)
    (hA : ∀ j, (A j).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcover : Finset.univ = Finset.biUnion Finset.univ A)
    (q : Fin M → V → ℝ) (hq : ∀ i v, 0 < q i v) (hq1 : ∀ i, ∑ v, q i v = 1) :
    ∃ j, Real.log (M : ℝ)
      ≤ (∑ i, klDef (fun v => if v ∈ A j then 1 / ((A j).card : ℝ) else 0) (q i)) / M := by
  have hJ : ∀ j : Fin M, -Real.log ((∑ i, ∑ v ∈ A j, q i v) / M)
      ≤ (∑ i, klDef (fun v => if v ∈ A j then 1 / ((A j).card : ℝ) else 0) (q i)) / M := by
    intro j
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 := jensen_avg_mass hM (fun i => ∑ v ∈ A j, q i v)
      (fun i => Finset.sum_pos (fun v _ => hq i v) (hA j))
    have h2 : (∑ i, -Real.log (∑ v ∈ A j, q i v)) / M
        ≤ (∑ i, klDef (fun v => if v ∈ A j then 1 / ((A j).card : ℝ) else 0) (q i)) / M := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => kl_uniform_ge (A j) (hA j) (q i) (hq i)) hMR.le
    linarith
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsumM : ∑ j : Fin M, ∑ i, ∑ v ∈ A j, q i v = M := by
    rw [Finset.sum_comm]
    have : ∀ i : Fin M, ∑ j, ∑ v ∈ A j, q i v = 1 := fun i =>
      sum_mass_partition A hdisj hcover (q i) (hq1 i)
    simp only [this, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hMR2 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun j => ∑ i, ∑ v ∈ A j, q i v)
    (g := fun _ => 1) Finset.univ_nonempty (by rw [hsumM]; simp)
  refine ⟨j, ?_⟩
  have hlog : Real.log (M : ℝ) = -Real.log (1 / (M : ℝ)) := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlog]
  have hS : (0 : ℝ) < ∑ i, ∑ v ∈ A j, q i v :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun v _ => hq i v) (hA j)) Finset.univ_nonempty
  have hR : (∑ i, ∑ v ∈ A j, q i v) ≤ (1 : ℝ) := by exact_mod_cast hj
  have hle : (∑ i, ∑ v ∈ A j, q i v) / M ≤ (1 : ℝ) / M :=
    div_le_div_of_nonneg_right hR hMR2.le
  exact le_trans (neg_le_neg (Real.log_le_log (div_pos hS hMR2) hle)) (hJ j)

/-- **Совместная `ε`-калибровка ограничивает число частей**: если `M` предикторов на каждой
равномерной части разбиения имеют дефицит `≤ ε` (каждый предиктор), то `ln M ≤ ε`. -/
theorem calib_partition_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Finset V)
    (hA : ∀ j, (A j).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcover : Finset.univ = Finset.biUnion Finset.univ A)
    (q : Fin M → V → ℝ) (hq : ∀ i v, 0 < q i v) (hq1 : ∀ i, ∑ v, q i v = 1)
    (ε : ℝ) (hε : ∀ i j, klDef (fun v => if v ∈ A j then 1 / ((A j).card : ℝ) else 0) (q i) ≤ ε) :
    Real.log (M : ℝ) ≤ ε := by
  obtain ⟨j, hj⟩ := minimax_partition_avg hM A hA hdisj hcover q hq hq1
  have havg : (∑ i, klDef (fun v => if v ∈ A j then 1 / ((A j).card : ℝ) else 0) (q i)) / M
      ≤ ε := by
    have : (∑ i, klDef (fun v => if v ∈ A j then 1 / ((A j).card : ℝ) else 0) (q i))
        ≤ ∑ i, ε := Finset.sum_le_sum fun i _ => hε i j
    have hc : ∑ i : Fin M, (ε : ℝ) = (M : ℝ) * ε := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [hc] at this
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    exact (div_le_iff₀ hMR).mpr (this.trans_eq (mul_comm _ _))
  exact le_trans hj havg

/-- **Верхняя граница для квази-вырожденных предикторов**: если `M` строго
положительных предикторов дают каждой точке `v_j` массу `≥ c/M` (`c ≤ 1`), то
на вырожденном источнике `δ_{v_j}` средний дефицит `(1/M) Σ_i KL(δ_{v_j} ‖ q_i) ≤ ln(M/c)`.
Вместе с `calib_partition_bound` (нижняя `ln M`): minimax по `M` предикторам на
вырожденных источниках лежит в `[ln M, ln(M/c)]`; при `c → 1` границы совпадают —
**U = L для вырожденного класса при `M` квази-вырожденных предикторах**. -/
theorem degenerate_avg_upper {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : ℕ} (hM : 0 < M) (v : Fin M → V) (q : Fin M → V → ℝ)
    (_hq : ∀ i x, 0 < q i x) (c : ℝ) (hc : 0 < c)
    (hmass : ∀ i j, c / M ≤ q i (v j)) (j : Fin M) :
    (∑ i, klDef (fun x => if x = v j then 1 else 0) (q i)) / M ≤ Real.log (M / c) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hkl : ∀ i, klDef (fun x => if x = v j then 1 else 0) (q i) = -Real.log (q i (v j)) := by
    intro i
    unfold klDef
    rw [Finset.sum_eq_single (v j)
      (fun x _ hx => by simp only [ite_eq_right hx, zero_mul])
      (fun (h : v j ∉ Finset.univ) => absurd (Finset.mem_univ (v j)) h)]
    simp only [↓reduceIte, ite_eq_left rfl, one_mul, one_div, Real.log_inv]
  have hterm : ∀ i, -Real.log (q i (v j)) ≤ Real.log (M / c) := by
    intro i
    have hm : c / M ≤ q i (v j) := hmass i j
    have hcM : (0 : ℝ) < c / M := div_pos hc (by exact_mod_cast hM)
    have h1 : Real.log (c / M) ≤ Real.log (q i (v j)) := Real.log_le_log hcM hm
    have hdiv : (M : ℝ) / c = (c / M)⁻¹ := by rw [inv_div]
    rw [hdiv, Real.log_inv]
    linarith
  rw [Finset.sum_congr rfl (fun i _ => hkl i)]
  calc (∑ i, -Real.log (q i (v j))) / M
      ≤ (∑ i, Real.log (M / c)) / M := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hMR.le
    _ = Real.log (M / c) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; field_simp


/-! ### Клип логитов замораживает хвост (теория к HAGI_v2 4657eab) -/

/-- Клип `min (max y (−c)) c` справа от `c` — константа, производная `0`. -/
theorem clip_deriv_zero_right (c x : ℝ) (_hc : 0 ≤ c) (hx : c < x) :
    HasDerivAt (fun y => min (max y (-c)) c) 0 x := by
  have h1 : ∀ᶠ y in 𝓝 x, min (max y (-c)) c = (c:ℝ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact min_eq_right (le_trans (le_of_lt hy) (le_max_left y (-c)))
  exact (hasDerivAt_const x c).congr_of_eventuallyEq (by filter_upwards [h1] with y hy; exact hy)

/-- Клип `min (max y (−c)) c` слева от `−c` — константа, производная `0`. -/
theorem clip_deriv_zero_left (c x : ℝ) (hc : 0 ≤ c) (hx : x < -c) :
    HasDerivAt (fun y => min (max y (-c)) c) 0 x := by
  have h1 : ∀ᶠ y in 𝓝 x, min (max y (-c)) c = (-c:ℝ) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [max_eq_right (le_of_lt hy), min_eq_left (by linarith : (-c:ℝ) ≤ c)]
  exact (hasDerivAt_const x (-c)).congr_of_eventuallyEq (by filter_upwards [h1] with y hy; exact hy)

/-- **Клип замораживает хвост**: если шаг обучения пропускает логит через клип
(производная клипа `0` вне `[−c, c]`), то на позициях с `|logit| > c` эффективный
спуск `δ` по логиту равен `0`; по `steps_lower_bound` (`T ≥ G/δ`) любое `G > 0`
на таких позициях требует `T = ∞` — они не исправляются обучением. Отсюда: клип
только на инференсе. -/
theorem clip_freezes_tail (c x g : ℝ) (hc : 0 ≤ c) (hx : c < |x|) :
    HasDerivAt (fun z => (min (max z (-c)) c) * g) 0 x := by
  have hd : HasDerivAt (fun z => min (max z (-c)) c) 0 x := by
    by_cases hxc : x < -c
    · exact clip_deriv_zero_left c x hc hxc
    · have : c < x := by
        have h1 : -c ≤ x := le_of_not_gt hxc
        by_contra hcon
        have h2 : x ≤ c := le_of_not_gt hcon
        have : |x| ≤ c := abs_le.mpr ⟨h1, h2⟩
        linarith
      exact clip_deriv_zero_right c x hc this
  convert hd.mul (hasDerivAt_const x g) using 1 <;> simp


/-! ### Верхняя граница KL через лог-отношение и мост к Eckart–Young -/

/-- **KL ≤ max лог-отношения**: если `∀ v, ln(p v / q v) ≤ ε`, то `KL(p‖q) ≤ ε`
(безусловно, достаточно односторонней границы). -/
theorem kl_le_of_log_ratio {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1) (_hq : ∀ v, 0 < q v)
    {ε : ℝ} (hε : ∀ v, Real.log (p v / q v) ≤ ε) :
    klDef p q ≤ ε := by
  unfold klDef
  have hterm : ∀ v, p v * Real.log (p v / q v) ≤ p v * ε :=
    fun v => mul_le_mul_of_nonneg_left (hε v) (hp v).le
  calc ∑ v, p v * Real.log (p v / q v) ≤ ∑ v, p v * ε := Finset.sum_le_sum fun v _ => hterm v
    _ = ε := by rw [← Finset.sum_mul, hp1, one_mul]

/-- **Квадрат элемента ≤ квадрата нормы Фробениуса** (для вещественной матрицы). -/
theorem entry_sq_le_frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (A i j) ^ 2 ≤ ∑ i', ∑ j', (A i' j') ^ 2 := by
  have h1 : (A i j) ^ 2 ≤ ∑ j' ∈ (Finset.univ : Finset (Fin n)), (A i j') ^ 2 :=
    Finset.single_le_sum (fun j' _ => sq_nonneg (A i j')) (Finset.mem_univ j)
  have h2 : (∑ j' ∈ (Finset.univ : Finset (Fin n)), (A i j') ^ 2)
      ≤ ∑ i' ∈ (Finset.univ : Finset (Fin m)), ∑ j' ∈ (Finset.univ : Finset (Fin n)), (A i' j') ^ 2 :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')) (Finset.mem_univ i)
  exact h1.trans h2

/-- **Мост к Eckart–Young**: если невязка логитов `Δ = log p − log q` построчно имеет
`|Δ v| ≤ δ` (где `δ² ≤ Σ Δ²` — норма Фробениуса), то `KL(p‖q) ≤ δ`. Для PMI-скипа
ранга `r` невязка аппроксимации даёт `δ = ‖ΔPMI‖` — верхняя граница дефицита через
`eckart_young_frobenius` (хвост сингулярных чисел). -/
theorem kl_le_of_logit_frob {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1) (hq : ∀ v, 0 < q v)
    (Δ : V → ℝ) (hΔ : ∀ v, Real.log (p v / q v) ≤ |Δ v|)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ v, (Δ v) ^ 2 ≤ δ ^ 2) :
    klDef p q ≤ δ := by
  apply kl_le_of_log_ratio p q hp hp1 hq
  intro v
  have h1 : (|Δ v|) ^ 2 ≤ |δ| ^ 2 := by simpa [sq_abs, abs_of_nonneg hδ0] using hδ v
  have h2 : |Δ v| ≤ δ := by
    have := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg δ) |>.mp h1)
    rwa [abs_of_nonneg hδ0] at this
  exact (hΔ v).trans h2


/-! ### DPI для неотрицательных распределений (закрывает парковку indep_gap_push_le (parked)) -/

/-- Волокно: неравенство лог-суммы на носителе `ρ` внутри одного волокна `T⁻¹(w)`. -/
theorem fiber_le {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (T : V → W) (ρ γ : V → ℝ) (hρ : ∀ v, 0 ≤ ρ v) (hγ : ∀ v, 0 ≤ γ v)
    (hsupp : ∀ v, 0 < ρ v → 0 < γ v) (w : W) :
    (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
      * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
        / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v))
      ≤ ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v * Real.log (ρ v / γ v) := by
  by_cases hne : (Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v))).Nonempty
  · have hposγ : (0 : ℝ) < ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v :=
      Finset.sum_pos (fun v hv => hsupp v (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2) hne
    have hposρ : (0 : ℝ) < ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v :=
      Finset.sum_pos (fun v hv => (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2) hne
    have hls := log_sum_ineq_on (Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v))) hne ρ γ
      (fun v hv => (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2) (fun v hv => hsupp v (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2)
    have hsub : Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)) ⊆ Finset.filter (fun v => T v = w) Finset.univ :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hγle : (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v)
        ≤ ∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v := by
      rw [← Finset.sum_sdiff hsub]
      have := Finset.sum_nonneg (s := Finset.filter (fun v => T v = w) Finset.univ \ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v))) (fun v _ => hγ v)
      linarith
    have hB' : (0 : ℝ) < ∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v := lt_of_lt_of_le hposγ hγle
    -- слева суммы ρ по волокнам по univ = по s (ρ = 0 вне s)
    have hLρ : (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
        = ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v := by
      rw [← Finset.sum_sdiff hsub]
      have h0 : ∀ v ∈ Finset.filter (fun v => T v = w) Finset.univ \ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v = 0 := by
        intro v hv
        have h1 := (Finset.mem_sdiff.mp hv).1
        have h2 := (Finset.mem_sdiff.mp hv).2
        have h3 : ¬ (0 < ρ v) := fun hpos =>
          h2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hpos⟩, (Finset.mem_filter.mp h1).2⟩)
        rw [le_antisymm (not_lt.mp h3) (hρ v)]
      rw [Finset.sum_eq_zero h0, zero_add]
    rw [hLρ]
    have hlog : Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v))
        ≤ Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          / (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v)) :=
      Real.log_le_log (div_pos hposρ hB') (by
        rw [div_le_div_iff₀ hB' hposγ]
        exact mul_le_mul_of_nonneg_left hγle hposρ.le)
    calc (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
            / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v))
        ≤ (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
            / (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v)) :=
          mul_le_mul_of_nonneg_left hlog hposρ.le
      _ ≤ _ := hls
  · have he : Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he, Finset.sum_empty]
    have hzero : (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v) = 0 := by
      have hsub : Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)) ⊆ Finset.filter (fun v => T v = w) Finset.univ :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub (fun v hv hv' => by
        have h3 : ¬ (0 < ρ v) := fun hpos =>
          hv' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hpos⟩, (Finset.mem_filter.mp hv).2⟩)
        rw [le_antisymm (not_lt.mp h3) (hρ v)]), he, Finset.sum_empty]

    rw [hzero]
    simp



/-- **DPI без строгой положительности**: для `0 ≤ ρ, γ` с равными суммами и
`support ρ ⊆ support γ` pushforward вдоль `T` не увеличивает KL (равенство сумм не требуется). Строго
положительный случай — `kl_data_processing`; здесь нули `ρ` дают вклад `0` с обеих
сторон, а `γ = 0` вне носителя `ρ` не входит в отношение. Это снимает препятствие (1)
парковки indep_gap_push_le (parked) (строгая положительность `JointPMF` мешала pushFst). -/
theorem kl_push_le_nonneg {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nonempty V]
    (T : V → W) (ρ γ : V → ℝ)
    (hρ : ∀ v, 0 ≤ ρ v) (hγ : ∀ v, 0 ≤ γ v)
    (hsupp : ∀ v, 0 < ρ v → 0 < γ v) :
    (∑ w : W, (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
        * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
          / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v)))
    ≤ ∑ v : V, ρ v * Real.log (ρ v / γ v) := by
  have hR : (∑ v : V, ρ v * Real.log (ρ v / γ v))
      = ∑ w : W, ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v * Real.log (ρ v / γ v) := by
    rw [(Finset.sum_fiberwise Finset.univ T (fun v => ρ v * Real.log (ρ v / γ v))).symm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (by
      intro v hv hv'
      have h3 : ¬ (0 < ρ v) := fun hpos =>
        hv' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hpos⟩, (Finset.mem_filter.mp hv).2⟩)
      rw [le_antisymm (not_lt.mp h3) (hρ v), zero_mul])]
  rw [hR]
  exact Finset.sum_le_sum (fun w _ => fiber_le T ρ γ hρ hγ hsupp w)


/-! ### Зазор независимого предиктора и DPI для него (закрывает парковку indep_gap_push_le) -/

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty X] [Nonempty Y]
  [DecidableEq X] [DecidableEq Y] [DecidableEq W]

noncomputable def marg1 (p : X × Y → ℝ) : X → ℝ := fun x => ∑ y, p (x, y)
noncomputable def marg2 (p : X × Y → ℝ) : Y → ℝ := fun y => ∑ x, p (x, y)
noncomputable def pushSnd (T : Y → W) (p : X × Y → ℝ) : X × W → ℝ :=
  fun z => ∑ y ∈ Finset.filter (fun y => T y = z.2) Finset.univ, p (z.1, y)

theorem marg1_pushSnd (T : Y → W) (p : X × Y → ℝ) : marg1 (pushSnd T p) = marg1 p := by
  funext x
  have h : (∑ y, p (x, y)) = ∑ w : W, ∑ y ∈ Finset.filter (fun y => T y = w) Finset.univ, p (x, y) :=
    (Finset.sum_fiberwise Finset.univ T (fun y => p (x, y))).symm
  unfold marg1 pushSnd
  simp only []
  exact h.symm

theorem marg2_pushSnd (T : Y → W) (p : X × Y → ℝ) : marg2 (pushSnd T p) = fun w => ∑ y ∈ Finset.filter (fun y => T y = w) Finset.univ, marg2 p y := by
  funext w
  unfold marg2 pushSnd
  simp only []
  rw [Finset.sum_comm]

theorem fiber_pushSnd (T : Y → W) (p : X × Y → ℝ) (x : X) (w : W) :
    (∑ z ∈ Finset.filter (fun z : X × Y => (z.1, T z.2) = (x, w)) Finset.univ, p z)
      = pushSnd T p (x, w) := by
  have hfib : Finset.filter (fun z : X × Y => (z.1, T z.2) = (x, w)) Finset.univ
      = (Finset.univ.filter (fun z : X × Y => z.1 = x)).filter (fun z => T z.2 = w) := by
    ext z
    simp [Prod.mk.injEq]
  rw [hfib]
  unfold pushSnd
  simp only []
  rw [Finset.sum_nbij (fun z : X × Y => z.2)]
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  · intro z1 hz1 z2 hz2 h
    have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp hz1)
    have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp hz2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    have e1 := h1'.1
    have e2 := h2'.1
    exact Prod.ext (e1.trans e2.symm) h
  · intro y hy
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ((Finset.mem_filter.mp hy).2)⟩, rfl⟩
  · intro z hz
    have h' := Finset.mem_filter.mp hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
    have e1 : z.1 = x := h'.1
    exact congrArg p (Prod.ext e1 rfl)

noncomputable def mutualGap (p : X × Y → ℝ) : ℝ :=
  klDef p (fun z => marg1 p z.1 * marg2 p z.2)

theorem indepProd_pushSnd (T : Y → W) (p : X × Y → ℝ) :
    (fun z : X × W => marg1 (pushSnd T p) z.1 * marg2 (pushSnd T p) z.2)
      = fun z : X × W => ∑ y ∈ Finset.filter (fun y => T y = z.2) Finset.univ, marg1 p z.1 * marg2 p y := by
  funext z
  rw [marg1_pushSnd, marg2_pushSnd]
  simp only []
  rw [← Finset.mul_sum]

theorem mutual_gap_pushSnd_le (T : Y → W) (p : X × Y → ℝ)
    (hp : ∀ z, 0 ≤ p z) :
    mutualGap (pushSnd T p) ≤ mutualGap p := by
  unfold mutualGap
  rw [indepProd_pushSnd]
  have hγ : ∀ z : X × Y, 0 ≤ marg1 p z.1 * marg2 p z.2 :=
    fun z => mul_nonneg (Finset.sum_nonneg fun y _ => hp _) (Finset.sum_nonneg fun x _ => hp _)
  have hsupp : ∀ z : X × Y, 0 < p z → 0 < marg1 p z.1 * marg2 p z.2 := by
    intro z hz
    have h1 : p (z.1, z.2) ≤ ∑ y, p (z.1, y) := Finset.single_le_sum (fun y _ => hp (z.1, y)) (Finset.mem_univ z.2)
    have h2 : p (z.1, z.2) ≤ ∑ x, p (x, z.2) := Finset.single_le_sum (fun x _ => hp (x, z.2)) (Finset.mem_univ z.1)
    exact mul_pos (lt_of_lt_of_le hz h1) (lt_of_lt_of_le hz h2)
  have key := Hagi.Probability.kl_push_le_nonneg (V := X × Y) (W := X × W) (fun z => (z.1, T z.2)) p
    (fun z => marg1 p z.1 * marg2 p z.2) hp hγ hsupp
  have hR : ∀ z : X × W, (∑ v ∈ Finset.filter (fun v : X × Y => (v.1, T v.2) = z) Finset.univ, marg1 p v.1 * marg2 p v.2)
      = ∑ y ∈ Finset.filter (fun y => T y = z.2) Finset.univ, marg1 p z.1 * marg2 p y := by
    intro z
    rw [Finset.sum_nbij (fun v : X × Y => v.2)]
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.ext_iff.mp (Finset.mem_filter.mp hv).2).2⟩
    · intro v1 hv1 v2 hv2 h
      have h1' := (Prod.ext_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv1)).2).1
      have h2' := (Prod.ext_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv2)).2).1
      exact Prod.ext (h1'.trans h2'.symm) h
    · intro y hy
      exact ⟨(z.1, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext_iff.mpr ⟨rfl, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩
    · intro v hv
      have h' := (Prod.ext_iff.mp (Finset.mem_filter.mp hv).2)
      exact congrArg (fun w => marg1 p w.1 * marg2 p v.2) (Prod.ext h'.1 h'.2)
  simp only [fiber_pushSnd, hR] at key
  exact key

/-- **Хвост нормы монотонен по рангу**: `tail r = sqrt(Σ_{r ≤ i ≤ R} σ i²)` не возрастает
по `r` — верхняя граница дефицита SVD_r по `kl_le_of_logit_frob`. -/
theorem tail_sqrt_mono (σ : ℕ → ℝ) (R r r' : ℕ) (h : r ≤ r') (_hR : r' ≤ R) :
    Real.sqrt (∑ i ∈ Finset.Icc r' R, (σ i) ^ 2) ≤ Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) := by
  apply Real.sqrt_le_sqrt
  have hsub : Finset.Icc r' R ⊆ Finset.Icc r R := Finset.Icc_subset_Icc h (le_refl _)
  have : (∑ i ∈ Finset.Icc r' R, (σ i) ^ 2) ≤ (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) := by
    rw [← Finset.sum_sdiff hsub]
    have := Finset.sum_nonneg (s := Finset.Icc r R \ Finset.Icc r' R) (fun i _ => sq_nonneg (σ i))
    linarith
  exact this

/-- **Выбор ранга — DERIVED, не FREE**: если `tail rmax ≤ ε`, существует минимальный
`r ≤ rmax` с `tail r ≤ ε` (и для всех `r' < r` — `tail r' > ε`). Ранг скипа — функция
`ε_target` и спектра PMI (pmi_sigma_tail в HAGI_v2), а не константа 8. -/
theorem rank_select_exists (σ : ℕ → ℝ) (ε : ℝ) (R rmax : ℕ)
    (hmax : Real.sqrt (∑ i ∈ Finset.Icc rmax R, (σ i) ^ 2) ≤ ε) :
    ∃ r ≤ rmax, Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) ≤ ε ∧
      ∀ r' < r, ε < Real.sqrt (∑ i ∈ Finset.Icc r' R, (σ i) ^ 2) := by
  classical
  set S : Finset ℕ := (Finset.Icc 0 rmax).filter (fun r => Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) ≤ ε) with hS
  have hne : S.Nonempty := by
    refine ⟨rmax, ?_⟩
    rw [hS]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_refl _⟩, hmax⟩
  set r := S.min' hne with hr
  have hrS : r ∈ S := S.min'_mem hne
  have hrle : Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) ≤ ε := (Finset.mem_filter.mp hrS).2
  have hrmax : r ≤ rmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).2
  refine ⟨r, hrmax, hrle, fun r' hr' => ?_⟩
  by_contra hcon
  push Not at hcon
  have hr'S : r' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans (le_of_lt hr') hrmax⟩, hcon⟩
  have := S.min'_le r' hr'S
  linarith


/-- **Обратная оценка**: для матрицы `A` найдётся элемент с `A i j² ≥ ‖A‖_F²/(m·n)`.
(Среднее по строкам, затем по столбцам; `exists_le_of_sum_le` с константой.) Это
нижняя граница max-невязки через норму Фробениса — кирпич для нижней KL-границы
низкоранговых аппроксимантов (Eckart–Young: `‖Δ‖_F ≥ σ_{r+1}`). -/
theorem entry_sq_ge_frob_div {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n) :
    ∃ i j, (∑ i, ∑ j, (A i j) ^ 2) / (m * n) ≤ (A i j) ^ 2 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S : ℝ := ∑ i, ∑ j, (A i j) ^ 2 with hS
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- средняя строка: ∃ i, S/m ≤ Σ_j A i j²
  have hrow : m * (S / m) ≤ ∑ i, ∑ j, (A i j) ^ 2 := by
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm0]
    exact le_rfl
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Fin m => S / m)
    (g := fun i => ∑ j, (A i j) ^ 2) Finset.univ_nonempty (by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hrow)
  -- средний элемент строки: ∃ j, (S/m)/n ≤ A i j²
  have hcol : n * ((S / m) / n) ≤ ∑ j, (A i j) ^ 2 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have heq : (n : ℝ) * ((S / m) / n) = S / m := by
      have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      field_simp
    rw [heq]
    exact hi

  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Fin n => (S / m) / n)
    (g := fun j => (A i j) ^ 2) Finset.univ_nonempty (by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hcol)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact ⟨i, j, by convert hj using 1 <;> field_simp [hm0, hn0]⟩


/-- **Точечный источник на плохой ячейке**: если невязка логитов `ln p − ln q` в
ячейке `(x₀, y₀)` не меньше `δ`, то вырожденный источник `δ_{(x₀,y₀)}` имеет
дефицит `KL(δ‖q) = −ln q(y₀|x₀) ≥ δ − ln p(y₀|x₀)` (и `≥ δ`, если `p ≤ 1`).
Это нижняя KL-граница для низкорангового аппроксиманта: `entry_sq_ge_frob_div`
даёт ячейку с `|Δ| ≥ ‖Δ‖_F/√(mn)`, Eckart–Young — `‖Δ‖_F ≥ σ_{r+1}`. -/
theorem kl_point_ge_of_residual {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (p q : X → Y → ℝ) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (x₀ : X) (y₀ : Y) (δ : ℝ) (hδ : δ ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀)) :
    δ - Real.log (p x₀ y₀) ≤ klDef (fun z : X × Y => if z = (x₀, y₀) then 1 else 0)
      (fun z => q z.1 z.2) := by
  have hkl : klDef (fun z : X × Y => if z = (x₀, y₀) then 1 else 0) (fun z => q z.1 z.2)
      = -Real.log (q x₀ y₀) := by
    unfold klDef
    rw [Finset.sum_eq_single (x₀, y₀)
      (fun z _ hz => by simp only [ite_eq_right hz, zero_mul])
      (fun h => absurd (Finset.mem_univ (x₀, y₀)) h)]
    simp only [↓reduceIte, one_mul, one_div, Real.log_inv]
  rw [hkl]
  have hlog : Real.log (p x₀ y₀) - Real.log (q x₀ y₀) = Real.log (p x₀ y₀ / q x₀ y₀) :=
    (Real.log_div (hp x₀ y₀).ne' (hq x₀ y₀).ne').symm
  linarith


/-- Обратная оценка на произвольных конечных типах: для `A : X → Y → ℝ` найдётся
`(x, y)` с `A x y² ≥ (Σ A²)/(card X · card Y)`. -/
theorem entry_sq_ge_frob_div' {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → ℝ) (hm : 0 < Fintype.card X) (hn : 0 < Fintype.card Y) :
    ∃ x y, (∑ x, ∑ y, (A x y) ^ 2) / (Fintype.card X * Fintype.card Y) ≤ (A x y) ^ 2 := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp hm
  haveI : Nonempty Y := Fintype.card_pos_iff.mp hn
  set S : ℝ := ∑ x, ∑ y, (A x y) ^ 2 with hS
  have hmR : (0 : ℝ) < Fintype.card X := by exact_mod_cast hm
  have hnR : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hn
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : X => S / Fintype.card X)
    (g := fun x => ∑ y, (A x y) ^ 2) Finset.univ_nonempty (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card X : ℝ) ≠ 0 := hmR.ne'
    field_simp [this]
    exact le_rfl)
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Y => (S / Fintype.card X) / Fintype.card Y)
    (g := fun y => (A x y) ^ 2) Finset.univ_nonempty (by
    have heq : (Fintype.card Y : ℝ) * ((S / Fintype.card X) / Fintype.card Y) = S / Fintype.card X := by
      have hn0 : (Fintype.card Y : ℝ) ≠ 0 := hnR.ne'
      field_simp
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, heq]
    exact hx)
  have hm0 : (Fintype.card X : ℝ) ≠ 0 := hmR.ne'
  have hn0 : (Fintype.card Y : ℝ) ≠ 0 := hnR.ne'
  exact ⟨x, y, by convert hy using 1 <;> field_simp [hm0, hn0]⟩


/-- **Структурная нижняя граница недооценивающего аппроксиманта**: если невязка
`Δ = ln p − ln q` неотрицательна всюду и `‖Δ‖_F ≥ σ`, то найдётся ячейка с
`Δ ≥ σ/√(mn)` (в ней `Δ² ≥ ‖Δ‖_F²/(mn)` и `Δ ≥ 0`), и точечный источник на ней
имеет дефицит `≥ σ/√(mn) − ln p`. Для `SVD_r(PMI)` в роли `σ` — хвост `σ_{r+1}`
(Eckart–Young). Ограничение: верно для аппроксимантов с `q ≤ p` (недооценка);
переоценивающие ячейки точечный тест не ловят. -/
theorem kl_lower_of_frob_residual' {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p q : X → Y → ℝ) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hnn : ∀ x y, 0 ≤ Real.log (p x y) - Real.log (q x y))
    (hm : 0 < Fintype.card X) (hn : 0 < Fintype.card Y)
    (σ : ℝ) (hσ : σ ≤ Real.sqrt (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2)) :
    ∃ x₀ y₀, σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ)) - Real.log (p x₀ y₀)
      ≤ klDef (fun z : X × Y => if z = (x₀, y₀) then 1 else 0) (fun z => q z.1 z.2) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp hm
  haveI : Nonempty Y := Fintype.card_pos_iff.mp hn
  obtain ⟨x₀, y₀, h⟩ := entry_sq_ge_frob_div'
    (fun x y => Real.log (p x y) - Real.log (q x y)) hm hn
  have hΔ : Real.log (p x₀ y₀) - Real.log (q x₀ y₀) ≥ 0 := hnn x₀ y₀
  have hsq : (Real.log (p x₀ y₀) - Real.log (q x₀ y₀)) ^ 2
      ≥ (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y) := h
  have hmn : (0 : ℝ) < Fintype.card X * Fintype.card Y := by positivity
  have hsqrt : Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y))
      ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := by
    calc Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y))
        ≤ Real.sqrt ((Real.log (p x₀ y₀) - Real.log (q x₀ y₀)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := Real.sqrt_sq hΔ
  have hsd : Real.sqrt (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2)
      / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))
      = Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y)) :=
    (Real.sqrt_div (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) (Fintype.card X * Fintype.card Y : ℝ)).symm
  refine ⟨x₀, y₀, ?_⟩
  have h1 : σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))
      ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := by
    calc σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))
        ≤ Real.sqrt (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ)) :=
          div_le_div_of_nonneg_right hσ (Real.sqrt_nonneg _)
      _ = Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y)) := hsd
      _ ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := hsqrt
  exact kl_point_ge_of_residual p q hp hq x₀ y₀
    (σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))) h1

/-- **Пинскер в квадрате**: для распределений `p q` (`KL(p‖q) ≥ ¼·‖p−q‖₁²`).
Прямое возведение `pinsker_sqrt_kl` в квадрат. -/
theorem kl_ge_quarter_l1_sq {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v : V, p v = 1) (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1) :
    (1 / 4) * (∑ v : V, |p v - q v|) ^ 2 ≤ klDef p q := by
  have h := pinsker_sqrt_kl p q hp hp1 hq hq1
  have hL : (0 : ℝ) ≤ (1/2) * ∑ v : V, |p v - q v| := by positivity
  have hsq : (Real.sqrt (klDef p q)) ^ 2 = klDef p q := Real.sq_sqrt (kl_nonneg p q hp hq hp1 hq1)
  have hsquare : ((1/2) * ∑ v : V, |p v - q v|) ^ 2 ≤ (Real.sqrt (klDef p q)) ^ 2 :=
    (sq_le_sq₀ hL (Real.sqrt_nonneg _)).mpr h
  rw [hsq] at hsquare
  nlinarith [hsquare]

/-- **Хорда экспоненты на `[0,1]`**: `1 − e^{−Δ} ≥ Δ·(1 − e^{−1}) ≥ Δ/2`
(выпуклость `e^{−x}`, `2 < e`). -/
theorem one_sub_exp_neg_ge_half (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : d / 2 ≤ 1 - Real.exp (-d) := by
  have hc : Real.exp ((1 - d) * 0 + d * (-1)) ≤ (1 - d) * Real.exp 0 + d * Real.exp (-1) :=
    convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ)) (by linarith) h0 (by ring)
  have hl : (1 - d) * (0:ℝ) + d * (-1) = -d := by ring
  rw [hl, Real.exp_zero, mul_one] at hc
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_two]
  have hd := mul_le_mul_of_nonneg_left hhalf h0
  linarith

/-- **Невязка масс через невязку логитов (при `|Δ| ≤ 1`)**:
`|p − q| ≥ p·|ln p − ln q|/2`. -/
theorem abs_sub_ge_half_log_ratio {V : Type*} [Fintype V] (p q : V → ℝ) (hp : ∀ v, 0 < p v)
    (hq : ∀ v, 0 < q v) (v : V) (hβ : |Real.log (p v) - Real.log (q v)| ≤ 1) :
    p v * |Real.log (p v) - Real.log (q v)| / 2 ≤ |p v - q v| := by
  have hq' : q v = p v * Real.exp (-(Real.log (p v) - Real.log (q v))) := by
    calc q v = Real.exp (Real.log (q v)) := (Real.exp_log (hq v)).symm
      _ = Real.exp (Real.log (p v) - (Real.log (p v) - Real.log (q v))) := by congr 1; ring
      _ = p v * Real.exp (-(Real.log (p v) - Real.log (q v))) := by
          rw [Real.exp_sub, Real.exp_log (hp v), Real.exp_neg]; ring
  have hp' : p v = q v * Real.exp (-(Real.log (q v) - Real.log (p v))) := by
    calc p v = Real.exp (Real.log (p v)) := (Real.exp_log (hp v)).symm
      _ = Real.exp (Real.log (q v) - (Real.log (q v) - Real.log (p v))) := by congr 1; ring
      _ = q v * Real.exp (-(Real.log (q v) - Real.log (p v))) := by
          rw [Real.exp_sub, Real.exp_log (hq v), Real.exp_neg]; ring
  obtain ⟨h1, h2⟩ := abs_le.mp hβ
  rcases le_total 0 (Real.log (p v) - Real.log (q v)) with h | h
  · have hd : (Real.log (p v) - Real.log (q v)) / 2 ≤ 1 - Real.exp (-(Real.log (p v) - Real.log (q v))) :=
      one_sub_exp_neg_ge_half _ h h2
    have hpq' : 0 ≤ p v - q v := by
      have : 0 ≤ p v * (1 - Real.exp (-(Real.log (p v) - Real.log (q v)))) := mul_nonneg (hp v).le (by linarith)
      linarith [hq', this]
    rw [abs_of_nonneg h, abs_of_nonneg hpq']
    have hm : p v * ((Real.log (p v) - Real.log (q v)) / 2)
        ≤ p v * (1 - Real.exp (-(Real.log (p v) - Real.log (q v)))) :=
      mul_le_mul_of_nonneg_left hd (hp v).le
    nlinarith [hq']
  · have hd := one_sub_exp_neg_ge_half (Real.log (q v) - Real.log (p v)) (by linarith) (by linarith)
    have hpq' : 0 ≤ q v - p v := by
      have : 0 ≤ q v * (1 - Real.exp (-(Real.log (q v) - Real.log (p v)))) := mul_nonneg (hq v).le (by linarith)
      linarith [hp', this]
    have hle : p v ≤ q v := by
      have := Real.exp_le_exp.mpr (neg_nonpos.mpr (show 0 ≤ Real.log (q v) - Real.log (p v) by linarith))
      rw [Real.exp_zero] at this
      nlinarith [hp']
    rw [abs_of_nonpos h, abs_sub_comm, abs_of_nonneg hpq']
    have hd' : Real.log (q v) - Real.log (p v) = -(Real.log (p v) - Real.log (q v)) := by ring
    have hm : q v * ((Real.log (q v) - Real.log (p v)) / 2)
        ≤ q v * (1 - Real.exp (-(Real.log (q v) - Real.log (p v)))) :=
      mul_le_mul_of_nonneg_left hd (hq v).le
    have hm' := mul_le_mul_of_nonneg_left hd (hp v).le
    rw [hd'] at hm'
    have hq'' : q v - p v = q v * (1 - Real.exp (-(Real.log (q v) - Real.log (p v)))) := by linarith [hp']
    rw [hq'']
    nlinarith [hle, hm']



/-! ### Взвешенная нижняя KL-граница условного скипа -/

/-- **Строчная нижняя граница**: в строке `x` с условными `p(·|x)`, `q(·|x)` и
невязкой логитов `Δ_y = ln p(y|x) − ln q(y|x)`, `|Δ_y| ≤ 1`:
`KL(p(·|x)‖q(·|x)) ≥ ¼·(Σ_y p(y|x)·|Δ_y|/2)²` — `p`-взвешенная невязка
(Пинскер в квадрате + `abs_sub_ge_half_log_ratio`). -/
theorem kl_row_lower_weighted {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v : V, p v = 1) (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1)
    (hβ : ∀ v, |Real.log (p v) - Real.log (q v)| ≤ 1) :
    (1 / 4) * (∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2) ^ 2 ≤ klDef p q := by
  have hrow : (∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2) ≤ ∑ v : V, |p v - q v| :=
    Finset.sum_le_sum fun v _ => abs_sub_ge_half_log_ratio p q hp hq v (hβ v)
  have hL : (0 : ℝ) ≤ ∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2 :=
    Finset.sum_nonneg fun v _ => div_nonneg (mul_nonneg (hp v).le (abs_nonneg _)) (by norm_num)
  have hL' : (0 : ℝ) ≤ ∑ v : V, |p v - q v| := Finset.sum_nonneg fun v _ => abs_nonneg _
  have hsq : (∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2) ^ 2 ≤ (∑ v : V, |p v - q v|) ^ 2 :=
    (sq_le_sq₀ hL hL').mpr hrow
  have hk := kl_ge_quarter_l1_sq p q hp hp1 hq hq1
  nlinarith [hsq, hk]


/-- **Условный скип с сохранением маргинала — взвешенная нижняя граница**: если
левый маргинал не меняется, `KL(совм) = Σ_x p(x)·KL(строка)` (`klDef_chain`), и
каждая строка с `|Δ| ≤ 1` даёт `KL(совм) ≥ ¼·Σ_x p(x)·(Σ_y p(y|x)·|Δ_{xy}|/2)²`.
Это структурная нижняя граница для `SVD_r(PMI)`-скипа, взвешенная по массе
контекста: ловит редкие контексты с большим `p`-взвешенным хвостом, где
равномерная `kl_lower_of_frob_residual'` даёт `σ/√(mn)` ≈ 0. -/
theorem kl_cond_skip_lower_weighted {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hmarg : Hagi.Probability.FiniteJointLogScore.leftMarginal p = Hagi.Probability.FiniteJointLogScore.leftMarginal q)
    (hβ : ∀ x y, |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| ≤ 1) :
    (1 / 4) * ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x *
        (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2
      ≤ klDef p q := by
  have hlpos : ∀ x, 0 < Hagi.Probability.FiniteJointLogScore.leftMarginal p x := fun x => Finset.sum_pos (fun y _ => hp (x, y)) Finset.univ_nonempty
  have hchain := Hagi.Probability.FiniteJointLogScore.klDef_chain p q (fun z => (hp z).le) (fun z _ => hq z) (fun x h => hmarg ▸ hlpos x)
  have hlm : Hagi.Probability.FiniteJointLogScore.leftMarginal q = Hagi.Probability.FiniteJointLogScore.leftMarginal p := hmarg.symm
  rw [hlm] at hchain
  have hself : klDef (Hagi.Probability.FiniteJointLogScore.leftMarginal p) (Hagi.Probability.FiniteJointLogScore.leftMarginal p) = 0 := by
    unfold klDef
    simp [Finset.sum_eq_zero]
  rw [hself, zero_add] at hchain
  rw [hchain]
  have hrow : ∀ x, (1 / 4) * (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2
      ≤ klDef (Hagi.Probability.FiniteJointLogScore.conditionalRow p x) (Hagi.Probability.FiniteJointLogScore.conditionalRow q x) := by
    intro x
    have hpx : 0 < Hagi.Probability.FiniteJointLogScore.leftMarginal p x := hlpos x
    have hpx' : 0 < Hagi.Probability.FiniteJointLogScore.leftMarginal q x := by rw [← hmarg]; exact hpx
    have hp1 : ∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y = 1 := by
      unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx]
      rw [← Finset.sum_div]
      unfold Hagi.Probability.FiniteJointLogScore.leftMarginal
      exact div_self (ne_of_gt hpx)
    have hq1 : ∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow q x y = 1 := by
      unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx']
      rw [← Finset.sum_div]
      unfold Hagi.Probability.FiniteJointLogScore.leftMarginal
      exact div_self (ne_of_gt hpx')
    have hppos : ∀ y, 0 < Hagi.Probability.FiniteJointLogScore.conditionalRow p x y := by
      intro y; unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx]; exact div_pos (hp (x, y)) hpx
    have hqpos : ∀ y, 0 < Hagi.Probability.FiniteJointLogScore.conditionalRow q x y := by
      intro y; unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx']; exact div_pos (hq (x, y)) hpx'
    exact Hagi.Probability.kl_row_lower_weighted (Hagi.Probability.FiniteJointLogScore.conditionalRow p x) (Hagi.Probability.FiniteJointLogScore.conditionalRow q x)
      hppos hp1 hqpos hq1 (hβ x)
  have hlmnn : ∀ x, 0 ≤ Hagi.Probability.FiniteJointLogScore.leftMarginal p x := fun x => (Finset.sum_nonneg fun y _ => (hp (x, y)).le)
  calc (1 / 4) * ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x * (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2
      = ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x * ((1 / 4) * (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2) := by
        rw [Finset.mul_sum]; congr 1; ext x; ring
    _ ≤ ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x * klDef (Hagi.Probability.FiniteJointLogScore.conditionalRow p x) (Hagi.Probability.FiniteJointLogScore.conditionalRow q x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hlmnn x)

end LowerBound




section StreamSplit

variable {V : Type*} [Fintype V]

open Hagi.Prelude Hagi.Probability.FiniteLogScore

/-! ### Разложение кросс-энтропии на потоке: фон − корреляция + дивергенция

Для потока `p`, фона `p₀` (маргинал/униграмма) и модели `q`:
`ceDef p q = (ceDef p p₀ − I_stream) + KL(p‖q)`, где `I_stream := ceDef p p₀ − ceDef p p`
— доступная корреляция потока (выигрыш идеальной предсказателя над фоном). Выигрыш модели
над фоном `ΔCE = I_stream − KL(p‖q)` зажат: `I_stream − χ² ≤ ΔCE ≤ I_stream`, а избыточная
CE над собственным пределом — `¼‖p−q‖₁² ≤ KL ≤ χ²`. Константа потока `ceDef p p` сокращается
в любых разностях — информационно-теоретический аналог «удаления `c_d`». -/

/-- χ²-дивергенция `∑ p (p/q − 1)`. -/
noncomputable def chiSqDef (p q : V → ℝ) : ℝ := ∑ v, p v * (p v / q v - 1)

/-- **Верхняя граница KL через χ²** (`log x ≤ x − 1`). -/
theorem kl_le_chiSq (p q : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (_hq1 : ∑ v, q v = 1) : klDef p q ≤ chiSqDef p q := by
  unfold klDef chiSqDef
  apply Finset.sum_le_sum
  intro v _
  have hpos : 0 < p v / q v := div_pos (hp v) (hq v)
  have h := Real.log_le_sub_one_of_pos hpos
  exact mul_le_mul_of_nonneg_left h (hp v).le

/-- **Двусторонний сэндвич для избыточной CE над собственным пределом потока**. -/
theorem ce_stream_sandwich (p q : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1) :
    (1 / 4) * (∑ v, |p v - q v|) ^ 2 ≤ ceDef p q - ceDef p p ∧
      ceDef p q - ceDef p p ≤ chiSqDef p q := by
  have hkl : ceDef p q - ceDef p p = klDef p q := (klDef_eq_ceDef_sub_of_support p q (fun v => (hp v).le) (fun v _ => hq v)).symm
  rw [hkl]
  exact ⟨kl_ge_quarter_l1_sq p q hp hp1 hq hq1, kl_le_chiSq p q hp hp1 hq hq1⟩

/-- Доступная корреляция потока: выигрыш идеального предсказателя над фоном `p₀`. -/
noncomputable def IStream (p p₀ : V → ℝ) : ℝ := ceDef p p₀ - ceDef p p

/-- **Точное разложение**: `CE(p,q) = фон − I_stream + KL(p‖q)`. -/
theorem ce_stream_split (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) :
    ceDef p q = (ceDef p p₀ - IStream p p₀) + klDef p q := by
  have hkl : ceDef p q - ceDef p p = klDef p q := (klDef_eq_ceDef_sub_of_support p q (fun v => (hp v).le) (fun v _ => hq v)).symm
  unfold IStream
  linarith

/-- **Выигрыш модели над фоном**: `ΔCE = I_stream − KL(p‖q) ≤ I_stream` — корреляция
  потока есть потолок, дивергенция модели — потерянная часть. -/
theorem delta_ce_eq_IStream_sub_kl (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v)
    (_hp0 : ∀ v, 0 < p₀ v) :
    ceDef p p₀ - ceDef p q = IStream p p₀ - klDef p q := by
  have h := ce_stream_split p p₀ q hp hq
  unfold IStream at h ⊢
  linarith

theorem delta_ce_le_IStream (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v) :
    ceDef p p₀ - ceDef p q ≤ IStream p p₀ := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0]
  have := klDef_nonneg_of_support p q (fun v => (hp v).le) (fun v => (hq v).le) hp1 hq1 (fun v _ => hq v)
  linarith

theorem delta_ce_ge_IStream_sub_chiSq (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v) :
    IStream p p₀ - chiSqDef p q ≤ ceDef p p₀ - ceDef p q := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0]
  have := kl_le_chiSq p q hp hp1 hq hq1
  linarith

/-- **Константа потока сокращается в разности**: сравнение двух моделей `q, q'` на одном
  потоке не зависит от `ceDef p p` (ни от `p₀`). -/
theorem ce_diff_cancel_stream (p q q' : V → ℝ) (hp : ∀ v, 0 < p v)
    (hq : ∀ v, 0 < q v) (hq' : ∀ v, 0 < q' v) :
    ceDef p q - ceDef p q' = klDef p q - klDef p q' := by
  have h1 := klDef_eq_ceDef_sub_of_support p q (fun v => (hp v).le) (fun v _ => hq v)
  have h2 := klDef_eq_ceDef_sub_of_support p q' (fun v => (hp v).le) (fun v _ => hq' v)
  linarith

/-- Содержательная форма: любая модель `q` с `KL(p‖q) ≥ I_stream` (включая `q = p₀`,
  где `KL = CE(p,p₀) − CE(p,p) = I_stream`) не проходит гейт `ΔCE ≥ τ` при `τ > 0`. -/
theorem gate_rejects_of_kl_ge_IStream (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (_hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v) (_hp01 : ∑ v, p₀ v = 1)
    (τ : ℝ) (hτ : 0 < τ) (hkl : IStream p p₀ ≤ klDef p q) :
    ¬ (τ ≤ ceDef p p₀ - ceDef p q) := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0]
  linarith

/-- Модель-фон `q = p₀` имеет `KL(p‖p₀) = I_stream` — предельный случай: не проходит гейт. -/
theorem kl_background_eq_IStream (p p₀ : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hp0 : ∀ v, 0 < p₀ v) (_hp01 : ∑ v, p₀ v = 1) : klDef p p₀ = IStream p p₀ := by
  unfold IStream
  exact klDef_eq_ceDef_sub_of_support p p₀ (fun v => (hp v).le) (fun v _ => hp0 v)


/-- **Аудит выбеливания**: если остаток модели бел (`KL(p‖q) = 0`, т.е. `q = p`), модель
  извлекла из потока всю доступную корреляцию: `ΔCE = I_stream`. -/
theorem whitened_residual_full_extraction (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (_hq : ∀ v, 0 < q v)
    (_hp0 : ∀ v, 0 < p₀ v) (_hq : ∀ v, 0 < q v) (hq' : q = p) : ceDef p p₀ - ceDef p q = IStream p p₀ := by
  subst hq'
  unfold IStream
  ring

/-- Обратное: `ΔCE ≤ 0` на потоке со структурой (`I_stream > 0`) ⇒ `KL ≥ I_stream > 0` —
  модель не извлекла ничего; провал CE ниже фона **на дизъюнктном потоке** есть точный индикатор
  извлечённой корреляции (равен `I_stream − KL`). -/
theorem no_gain_implies_kl_ge_IStream (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (_hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v)
    (h : ceDef p p₀ - ceDef p q ≤ 0) : IStream p p₀ ≤ klDef p q := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0] at h
  linarith


/-- **Построчечный (условный) сэндвич**: для контекста `a` с фоном `p₀` и модели `q a`:
  `∑ w a · ΔCE_a ≤ ∑ w a · I_stream(p_a, p₀)` при неотрицательных весах. Это лаговая версия
  аудита: корреляция, доступная по контексту `a` (лагу `k`), — потолок выигрыша модели,
  видящей только `a`; остаток ниже фона на дизъюнктном потоке равен извлечённой части корреляции по лагу. -/
theorem cond_delta_ce_le {A : Type*} [Fintype A] (w : A → ℝ) (r q : A → V → ℝ) (p₀ : V → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hr : ∀ a v, 0 < r a v) (hr1 : ∀ a, ∑ v, r a v = 1)
    (hq : ∀ a v, 0 < q a v) (hq1 : ∀ a, ∑ v, q a v = 1) (hp0 : ∀ v, 0 < p₀ v) (_hp01 : ∑ v, p₀ v = 1) :
    (∑ a, w a * (ceDef (r a) p₀ - ceDef (r a) (q a)))
      ≤ ∑ a, w a * IStream (r a) p₀ := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (delta_ce_le_IStream (r a) p₀ (q a) (hr a) (hr1 a) (hq a) (hq1 a) hp0) (hw a)


end StreamSplit

section TrunkCacheSplit

open Hagi.Prelude Hagi.Probability.FiniteLogScore

variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X] [Nonempty A] [Nonempty B] [Nonempty X]

omit [Fintype A] [Nonempty A] in
theorem ceDef_linear (r : B → X → ℝ) (w : B → ℝ) (q : X → ℝ) :
    ceDef (fun x => ∑ b, w b * r b x) q = ∑ b, w b * ceDef (r b) q := by
  unfold ceDef
  have h1 : ∀ x : X, (∑ b, w b * r b x) * Real.log (q x) = ∑ b, w b * (r b x * Real.log (q x)) := by
    intro x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h2 : ∀ b : B, w b * (-(∑ x, r b x * Real.log (q x))) = -∑ x, w b * (r b x * Real.log (q x)) := by
    intro b
    rw [show w b * -(∑ x, r b x * Real.log (q x)) = -(w b * ∑ x, r b x * Real.log (q x)) by ring,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl (fun x _ => h1 x),
    Finset.sum_comm,
    Finset.sum_congr rfl (fun b _ => h2 b), ← Finset.sum_neg_distrib]

/-! ### Trunk vs cache: цепное правило корреляции

`I((a,b);X) = I(a;X) + I(b;X|a)`, `I(b;X|a) = H(X|a) − H(X|a,b) ≥ 0`: CE-гейт без отключённого
кэша `b` переоценивает качество ствола на величину условной корреляции кэша. -/

/-- Условная корреляция контекста `(a,b)` с символом `x`: разность условных энтропий. -/
noncomputable def condHAB (p : A × B × X → ℝ) : ℝ :=
  ∑ a, ∑ b, (∑ x, p (a, b, x)) * ceDef (fun x => p (a, b, x) / ∑ x, p (a, b, x)) (fun x => p (a, b, x) / ∑ x, p (a, b, x))
noncomputable def condHA (p : A × B × X → ℝ) : ℝ :=
  ∑ a, (∑ b, ∑ x, p (a, b, x)) * ceDef (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))

/-- **Условие уменьшает энтропию**: `H(X|a,b) ≤ H(X|a)`. -/
theorem condHAB_le_condHA (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) : condHAB p ≤ condHA p := by
  have hsum : ∀ a, (∑ b, ∑ x, p (a, b, x)) = (∑ b, ∑ x, p (a, b, x)) := fun a => rfl
  unfold condHA condHAB
  have hlin : ∀ a, (∑ b, ∑ x, p (a, b, x)) * ceDef (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))
      = ∑ b, (∑ x, p (a, b, x)) * ceDef (fun x => p (a, b, x) / ∑ x, p (a, b, x)) (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) := by
    intro a
    have hA : (0:ℝ) < ∑ b, ∑ x, p (a, b, x) := Finset.sum_pos (fun b _ => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty) Finset.univ_nonempty
    have hw : (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))
        = fun x => ∑ b, ((∑ x, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) * (p (a, b, x) / ∑ x, p (a, b, x)) := by
      funext x
      have hb : ∀ b, (0:ℝ) < ∑ x, p (a, b, x) := fun b => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      field_simp
      exact (mul_div_cancel_right₀ _ (hb b).ne').symm
    rw [hw, ceDef_linear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hb : (0:ℝ) < ∑ x, p (a, b, x) := Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
    field_simp
  rw [Finset.sum_congr rfl (fun a _ => hlin a)]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have hA : (0:ℝ) < ∑ b, ∑ x, p (a, b, x) := Finset.sum_pos (fun b _ => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty) Finset.univ_nonempty
  have hb : (0:ℝ) < ∑ x, p (a, b, x) := Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
  have hr : ∀ x, 0 < p (a, b, x) / ∑ x, p (a, b, x) := fun x => div_pos (hp _) hb
  have hrA : ∀ x, 0 < (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x) := fun x => div_pos (Finset.sum_pos (fun b _ => hp _) Finset.univ_nonempty) hA
  have hs1 : ∑ x, p (a, b, x) / ∑ x, p (a, b, x) = 1 := by rw [← Finset.sum_div]; exact div_self hb.ne'
  have hs2 : (∑ x, ((∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))) = 1 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_self hA.ne'
  exact mul_le_mul_of_nonneg_left (ceDef_self_le_of_support _ _ (fun x => (hr x).le) (fun x => (hrA x).le) hs1 hs2 (fun x _ => hrA x)) (Finset.sum_nonneg fun _ _ => (hp _).le)

noncomputable def Ifull (p : A × B × X → ℝ) : ℝ := ceDef (fun x => ∑ a, ∑ b, p (a, b, x)) (fun x => ∑ a, ∑ b, p (a, b, x)) - condHAB p
noncomputable def IA (p : A × B × X → ℝ) : ℝ := ceDef (fun x => ∑ a, ∑ b, p (a, b, x)) (fun x => ∑ a, ∑ b, p (a, b, x)) - condHA p

theorem IA_le_Ifull (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) : IA p ≤ Ifull p := by
  unfold IA Ifull
  have := condHAB_le_condHA p hp
  linarith

omit [Nonempty A] [Nonempty B] [Nonempty X] in
/-- **Цепное правило**: `I((a,b);X) = I(a;X) + I(b;X|a)`, `I(b;X|a) := H(X|a) − H(X|a,b) ≥ 0`. -/
theorem mi_chain_rule (p : A × B × X → ℝ) : Ifull p = IA p + (condHA p - condHAB p) := by
  unfold Ifull IA; ring

theorem cond_mi_nonneg (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) : 0 ≤ condHA p - condHAB p := by
  have := condHAB_le_condHA p hp
  linarith

theorem condHA_eq_split (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) :
    condHA p = ∑ a, ∑ b, (∑ x, p (a, b, x)) * ceDef (fun x => p (a, b, x) / ∑ x, p (a, b, x))
      (fun x => (∑ b', p (a, b', x)) / ∑ b', ∑ x', p (a, b', x')) := by
  unfold condHA
  apply Finset.sum_congr rfl
  intro a _
  have hA : (0:ℝ) < ∑ b, ∑ x, p (a, b, x) := Finset.sum_pos (fun b _ => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty) Finset.univ_nonempty
  have hb : ∀ b, (0:ℝ) < ∑ x, p (a, b, x) := fun b => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
  have hw : (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))
      = fun x => ∑ b, ((∑ x, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) * (p (a, b, x) / ∑ x, p (a, b, x)) := by
    funext x
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    field_simp
    exact (mul_div_cancel_right₀ _ (hb b).ne').symm
  rw [hw, ceDef_linear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  field_simp

/-- **Дизъюнктный контекст**: `p_{X|a,b} = p_{X|a}` ⇒ `I(b;X|a) = 0`, `Ifull = IA`. -/
theorem disjoint_cache_Ifull_eq_IA (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z)
    (hdisj : ∀ a b x, p (a, b, x) / ∑ x, p (a, b, x)
      = (∑ b', p (a, b', x)) / ∑ b', ∑ x', p (a, b', x')) : Ifull p = IA p := by
  have h : condHAB p = condHA p := by
    rw [condHA_eq_split p hp]
    unfold condHAB
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [funext (fun x => hdisj a b x)]
  rw [mi_chain_rule p, h]; ring

open Hagi.Prelude Hagi.Probability.FiniteLogScore in
theorem ceDef_uniform (V : Type*) [Fintype V] [Nonempty V] :
    ceDef (fun _ : V => (1 : ℝ) / Fintype.card V) (fun _ => (1 : ℝ) / Fintype.card V)
      = Real.log (Fintype.card V) := by
  unfold ceDef
  have hc : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hin : (1 : ℝ) / Fintype.card V = (Fintype.card V : ℝ)⁻¹ := one_div _
  have hin2 : (-(1 : ℝ) / Fintype.card V) = -(Fintype.card V : ℝ)⁻¹ := by rw [neg_div, hin]
  have h1 : ∀ _ : V, (1 : ℝ) / Fintype.card V * Real.log ((1 : ℝ) / Fintype.card V)
      = -(1 : ℝ) / Fintype.card V * Real.log (Fintype.card V) := by
    intro v
    rw [hin, Real.log_inv]
    rw [hin2, neg_mul, mul_neg]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, hin2, mul_neg, mul_inv_cancel₀ hc.ne', neg_mul, one_mul, neg_neg]

end TrunkCacheSplit
/-- Произведение двух степеней чисел из `[0, 1]` не превосходит `1`. -/
theorem pow_mul_pow_le_one' {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (m n : ℕ) : a ^ m * b ^ n ≤ 1 := by
  have h1 : a ^ m ≤ 1 := by
    have := pow_le_pow_left₀ ha ha1 m
    simpa using this
  have h2 : b ^ n ≤ 1 := by
    have := pow_le_pow_left₀ hb hb1 n
    simpa using this
  calc a ^ m * b ^ n ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg hb _) zero_le_one
    _ = 1 := one_mul _

/-- Вероятность не более `k` отказов в `n` независимых испытаниях с вероятностью
отказа `q` — хвост биномиального распределения. -/
noncomputable def fewFailures (q : ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j)

/-- **Хвост не больше `(1 − q)^{n − k}`, умноженного на сумму биномиальных
коэффициентов.** Каждый член `q^j(1 − q)^{n − j}` не превосходит `(1 − q)^{n − k}`
при `j ≤ k ≤ n`: оставшиеся `k − j` степеней вместе с `q^j` не превышают 1. -/
theorem fewFailures_le (q : ℝ) (n k : ℕ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hk : k ≤ n) :
    fewFailures q n k ≤ (1 - q) ^ (n - k) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by
  classical
  unfold fewFailures
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hsplit : n - j = (n - k) + (k - j) := by omega
  rw [hsplit, pow_add]
  have key : (n.choose j : ℝ) * (q ^ j * (1 - q) ^ (k - j)) ≤ (n.choose j : ℝ) := by
    have hkj : q ^ j * (1 - q) ^ (k - j) ≤ 1 :=
      pow_mul_pow_le_one' hq hq1 (sub_nonneg.mpr hq1) (sub_le_self (1 : ℝ) hq) _ _
    calc (n.choose j : ℝ) * (q ^ j * (1 - q) ^ (k - j))
        ≤ (n.choose j : ℝ) * 1 := mul_le_mul_of_nonneg_left hkj (Nat.cast_nonneg _)
      _ = (n.choose j : ℝ) := mul_one _
  calc (n.choose j : ℝ) * q ^ j * ((1 - q) ^ (n - k) * (1 - q) ^ (k - j))
      = ((n.choose j : ℝ) * (q ^ j * (1 - q) ^ (k - j))) * (1 - q) ^ (n - k) := by ring
    _ ≤ ((n.choose j : ℝ) * 1) * (1 - q) ^ (n - k) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sub_nonneg.mpr hq1) _)
    _ = (1 - q) ^ (n - k) * (n.choose j : ℝ) := by ring

/-- **Сумма биномиальных коэффициентов не больше `(k + 1)·n^k`.** Каждый коэффициент
не превосходит `n^j ≤ n^k`, слагаемых `k + 1`. -/
theorem sum_choose_le (n k : ℕ) (hn1 : 1 ≤ n) :
    ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by
  have h1 : ∀ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤ (n : ℝ) ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    calc ((n.choose j : ℕ) : ℝ) ≤ ((n ^ j : ℕ) : ℝ) := Nat.cast_le.2 (Nat.choose_le_pow n j)
      _ = (n : ℝ) ^ j := Nat.cast_pow n j
      _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hn1) hjk
  calc ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)
      ≤ ∑ _j ∈ Finset.range (k + 1), (n : ℝ) ^ k := Finset.sum_le_sum h1
    _ = ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Правило счётчика при `k > 0`.** Если `ln((k+1)·n^k/δ)/τ ≤ n − k`, то
` (1 − τ)^{n − k}·(k+1)·n^k ≤ δ`: при истинной вероятности отказа `q ≥ τ` увидеть
не более `k` отказов можно с вероятностью не выше `δ`. Обобщение
`zero_failure_count` (там `k = 0`). -/
theorem few_failures_count (τ δ : ℝ) (n k : ℕ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hk : k < n)
    (hn : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ) / τ ≤ ((n : ℝ) - (k : ℝ))) :
    (1 - τ) ^ (n - k) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) ≤ δ := by
  have hkn : k ≤ n := Nat.le_of_lt hk
  have hexp : (1 - τ) ^ (n - k) ≤ Real.exp (-τ * ((n : ℝ) - (k : ℝ))) := by
    have h := one_sub_pow_le_exp τ (n - k) hτ1
    rw [Nat.cast_sub hkn] at h
    exact h
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn0)
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by
    exact mul_pos (by exact_mod_cast (Nat.succ_pos k)) (pow_pos (by exact_mod_cast hn0) k)
  have h1 : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ) ≤ ((n : ℝ) - (k : ℝ)) * τ :=
    (div_le_iff₀ hτ0).mp hn
  have hlog : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ)
      = Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) - Real.log δ :=
    Real.log_div hpos.ne' hδ.ne'
  have h2 : -τ * ((n : ℝ) - (k : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k)
      ≤ Real.log δ := by
    rw [hlog] at h1
    nlinarith
  calc (1 - τ) ^ (n - k) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k)
      ≤ Real.exp (-τ * (n - k)) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hexp hpos.le
    _ = Real.exp (-τ * (n - k) + Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k)) := by
        conv_lhs => rw [← Real.exp_log hpos]
        rw [← Real.exp_add]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr h2
    _ = δ := Real.exp_log hδ

/-- **Сертификат при `k > 0`.** Если истинная вероятность отказа не меньше `τ`,
то увидеть не более `k` отказов можно с вероятностью не выше `δ` — при том же
пороге `ln((k+1)·n^k/δ)/τ ≤ n − k`. `k` отказов не опровергают `q ≥ τ`. -/
theorem few_failures_cert (τ δ q : ℝ) (n k : ℕ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hq : τ ≤ q) (hq1 : q ≤ 1) (hk : k < n)
    (hn : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ) / τ ≤ ((n : ℝ) - (k : ℝ))) :
    fewFailures q n k ≤ δ := by
  have hq0 : 0 ≤ q := hτ0.le.trans hq
  have hkn : k ≤ n := Nat.le_of_lt hk
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))
  calc fewFailures q n k
      ≤ (1 - q) ^ (n - k) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) :=
        fewFailures_le q n k hq0 hq1 hkn
    _ ≤ (1 - τ) ^ (n - k) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) :=
        mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith) _)
          (sum_choose_le n k hn1) (by positivity) (pow_nonneg (show (0 : ℝ) ≤ 1 - τ by linarith) _)
    _ ≤ δ := few_failures_count τ δ n k hτ0 hτ1 hδ hk hn


open Hagi.Prelude in
/-- Разложение взаимного зазора: `I = Σ p log p − Σ m1 log m1 − Σ m2 log m2`. -/
theorem mutualGap_decomp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) :
    mutualGap p
      = (∑ z, p z * Real.log (p z))
        - (∑ x, marg1 p x * Real.log (marg1 p x))
        - (∑ y, marg2 p y * Real.log (marg2 p y)) := by
  have hm1pos : ∀ x, 0 < marg1 p x := fun x =>
    Finset.sum_pos (fun y _ => hp (x, y)) ⟨Classical.arbitrary Y, Finset.mem_univ _⟩
  have hm2pos : ∀ y, 0 < marg2 p y := fun y =>
    Finset.sum_pos (fun x _ => hp (x, y)) ⟨Classical.arbitrary X, Finset.mem_univ _⟩
  have hterm : ∀ z : X × Y, p z * Real.log (p z / (marg1 p z.1 * marg2 p z.2))
      = p z * Real.log (p z) - p z * Real.log (marg1 p z.1) - p z * Real.log (marg2 p z.2) := by
    intro z
    have h1 : 0 < marg1 p z.1 * marg2 p z.2 := mul_pos (hm1pos z.1) (hm2pos z.2)
    rw [Real.log_div (hp z).ne' h1.ne', Real.log_mul (hm1pos z.1).ne' (hm2pos z.2).ne']
    ring
  have hA : (∑ z : X × Y, p z * Real.log (marg1 p z.1))
      = ∑ x, marg1 p x * Real.log (marg1 p x) := by
    rw [Fintype.sum_prod_type]
    simp only [marg1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  have hB : (∑ z : X × Y, p z * Real.log (marg2 p z.2))
      = ∑ y, marg2 p y * Real.log (marg2 p y) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [marg2]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
  unfold mutualGap
  simp only [klDef]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hA, hB]

/-- **Потолок выигрыша от контекста: `I(X;Y) ≤ H(Y) ≤ log card Y`.**
    Взаимный зазор (выигрыш над независимым предиктором) не превосходит энтропии
    цели и потому — логарифма числа значений. Мост между «сколько даёт контекст»
    и «сколько различимых ответов»: никакой предиктор не выигрывает больше `log|Y|`. -/
theorem mutualGap_le_log_card {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (p : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    mutualGap p ≤ Real.log (Fintype.card Y) := by
  classical
  have hdec := mutualGap_decomp p hp
  have hj := joint_entropy_ge_marginal p hp hsum
  have hm2pos : ∀ y, 0 ≤ marg2 p y := fun y =>
    Finset.sum_nonneg fun x _ => (hp (x, y)).le
  have hm2sum : ∑ y, marg2 p y = 1 := by
    simp only [marg2]
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using hsum
  have hH := Hagi.Prelude.sum_negMulLog_le_log_card (marg2 p) hm2pos hm2sum
  have hneg : (∑ y, Real.negMulLog (marg2 p y)) = -∑ y, marg2 p y * Real.log (marg2 p y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Real.negMulLog
    ring
  have hj' : (∑ z : X × Y, p z * Real.log (p z))
      ≤ ∑ x, marg1 p x * Real.log (marg1 p x) := by
    simpa [marg1] using hj
  have h1 : mutualGap p ≤ -∑ y, marg2 p y * Real.log (marg2 p y) := by
    rw [hdec]; linarith
  rw [hneg] at hH
  linarith

/-- Симметрия: зазор не меняется при перестановке координат. -/
theorem mutualGap_swap {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) :
    mutualGap (fun z : Y × X => p (z.2, z.1)) = mutualGap p := by
  have hp' : ∀ z : Y × X, 0 < (fun z : Y × X => p (z.2, z.1)) z := fun z => hp (z.2, z.1)
  rw [mutualGap_decomp _ hp', mutualGap_decomp p hp]
  have e1 : marg1 (fun z : Y × X => p (z.2, z.1)) = marg2 p := by
    funext y; rfl
  have e2 : marg2 (fun z : Y × X => p (z.2, z.1)) = marg1 p := by
    funext x; rfl
  have e3 : (∑ z : Y × X, (fun z : Y × X => p (z.2, z.1)) z
        * Real.log ((fun z : Y × X => p (z.2, z.1)) z))
      = ∑ z : X × Y, p z * Real.log (p z) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  rw [e1, e2, e3]
  ring

/-- **Тот же потолок с другой стороны: `I ≤ log|X|`.** -/
theorem mutualGap_le_log_card_left {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (p : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    mutualGap p ≤ Real.log (Fintype.card X) := by
  classical
  have hsum' : ∑ z : Y × X, p (z.2, z.1) = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hsum
  have h := mutualGap_le_log_card (fun z : Y × X => p (z.2, z.1))
    (fun z => hp (z.2, z.1)) hsum'
  rwa [mutualGap_swap p hp] at h

end Hagi.Probability
