/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.EnergyReasoning.Pseudolikelihood
import Hagi.Contracts.ComputeToQuality
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Эффективность данных: от образцов к качеству

Дополнение дуги «вычисления → качество» со стороны ДАННЫХ (
`Hagi.Contracts.ComputeToQuality`): сколько ОБРАЗЦОВ сертифицируют, что
выбранная энергетическая модель почти оптимальна в PL-риске по генеральной совокупности.

Все носители привлечены и ЦИТИРОВАНЫ, а не доказаны заново:

* носитель концентрации —
  (`Hagi.Probability.Concentration`): каноническая односторонняя [0,1]
  доверительная вероятность `concConfidence ε n = exp(−2nε²)` и радиус
  `concRadius δ n = sqrt(log(1/δ)/(2n))` (`concRadius_valid`);
* носитель конечного класса —
  (`finite_class_pl_margin_argmax`): эмпирический отрыв ≥ 2η у победителя
  ⟹ лучший в совокупности с доверительной вероятностью
  `1 − 2|ι|·exp(−2nη²)`;
* шаблон журнала вычислений —
  (`steps_to_quality`, `total_compute_to_quality`): интерфейс честности
  минимального свидетеля.

Единственная НОВАЯ математика — ОБРАЩЕНИЕ радиуса: решение
`concConfidence η n ≤ δ/m` относительно n (радиус, прогнанный назад):

* `sampleComplexity m δ η = log(m/δ)/(2η²)`;
* `concConfidence_le_of_sample_bound`: `sampleComplexity m δ η ≤ n`
  ⟹ `concConfidence η n ≤ δ/m` (точная алгебра: монотонность `exp` плюс
  `exp(−log(m/δ)) = δ/m`; никакой новой концентрации).

Композиции сверху:

* MAIN 1 `samples_to_quality`: конечный класс + посылка отрыва +
  `n ≥ sampleComplexity (2|ι|) δ η` ⟹ с вероятностью ≥ 1 − δ эмпирический
  победитель есть ЛУЧШАЯ В СОВОКУПНОСТИ гипотеза; константа объединения 2
  двустороннего события объясняет m = 2|ι|). `samples_to_quality_subopt` — прочтение
  с γ-зазором («в пределах γ от лучшей»): η играет роль эмпирической
  точности ниже отрыва (γ−ε фронтира).
* MAIN 2 `data_compute_budget`: СОСТАВНОЙ сертификат ресурсов — книга
  данных (событие отбора, вероятностная) И книга вычислений
  (спуск к качеству, детерминированная) И общий журнал
  `n·w + Σ spends ≤ (sampleComplexity+1)·w + (Δ₀+d)/d·W`. Две книги
  НЕЗАВИСИМЫ: не утверждается, что обученная модель улучшает спуск.
  descent.

Честная область действия: только конечные классы (`Fintype ι`); отрыв —
ПОСЫЛКА на образце (интерфейс, без утверждений о модели отрыва);
БЕЗ активного обучения, БЕЗ учебной программы, БЕЗ адаптивного сэмплинга
(отдельные кандидаты фронтира, не утверждается); минимальность числа
образцов — посылка (форма честности потолка шагов); без асимптотики;
числа живут только в числовой лемме `Anchor`.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.DataToQuality

open Hagi.Probability Hagi.Probability.FiniteFamilyConfidence
open Hagi.Model.EnergyReasoning

/-! ## Обращение радиуса -/

/-- **Функционал сложности по образцам** — радиус, прогнанный назад:
минимальное число образцов, при котором каноническая односторонняя
доверительная вероятность `concConfidence η n = exp(−2nη²)` влезает в бюджет
на класс `δ/m` (лемма обращения ниже доказывает достаточность; m — кратность
объединения, `2·|class|` в MAIN 1). -/
noncomputable def sampleComplexity (m delta eta : ℝ) : ℝ :=
  Real.log (m / delta) / (2 * eta ^ 2)

/-- **Обращение радиуса** (новый клей): если число образцов `n`
достигает `sampleComplexity m δ η = log(m/δ)/(2η²)`,
то каноническая доверительная вероятность влезает в бюджет на класс:
`concConfidence η n ≤ δ/m`. Точная алгебра — канонический [0,1] показатель
`exp(−2nε²)` из `hoeffding_mean_tail` обращён; никакой новой математики
концентрации (монотонность `exp` + `exp(−log x) = 1/x`). -/
theorem concConfidence_le_of_sample_bound {delta m : ℝ}
    (hdelta : 0 < delta) (hm : 0 < m) {eta : ℝ} (heta : 0 < eta)
    {n : ℕ} (hn : sampleComplexity m delta eta ≤ (n : ℝ)) :
    concConfidence eta n ≤ delta / m := by
  have hmd : 0 < m / delta := div_pos hm hdelta
  have hsq : eta ^ 2 * (2 * sampleComplexity m delta eta)
      = Real.log (m / delta) := by
    unfold sampleComplexity
    field_simp
  have h2e : (0:ℝ) ≤ 2 * eta ^ 2 := by nlinarith [sq_nonneg eta]
  have hkey : Real.log (m / delta) ≤ 2 * (n : ℝ) * eta ^ 2 := by
    rw [← hsq]
    calc eta ^ 2 * (2 * sampleComplexity m delta eta)
        = sampleComplexity m delta eta * (2 * eta ^ 2) := by ring
      _ ≤ (n : ℝ) * (2 * eta ^ 2) := mul_le_mul_of_nonneg_right hn h2e
      _ = 2 * (n : ℝ) * eta ^ 2 := by ring
  calc concConfidence eta n = Real.exp (-2 * (n : ℝ) * eta ^ 2) := rfl
    _ ≤ Real.exp (-Real.log (m / delta)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = delta / m := by
        rw [Real.exp_neg, Real.exp_log hmd, inv_div]

/-! ## MAIN 1: от образцов к качеству -/

variable {V : Type} [Fintype V] [Nonempty V]

/-- **MAIN 1 — от образцов к качеству** (конечный класс, форма отрыва): при
посылке отрыва (эмпирический победитель `best` обгоняет каждый `k`
на ≥ 2η по эмпирическому среднему PL-loss) и ЯВНОМ числе образцов
`n ≥ sampleComplexity (2|ι|) δ η = log(2|ι|/δ)/(2η²)` выбранная
гипотеза есть ЛУЧШАЯ В СОВОКУПНОСТИ с вероятностью ≥ 1 − δ.
Композиция `finite_class_pl_margin_argmax` даёт доверительную вероятность
`1 − 2|ι|·exp(−2nη²)`; обращение при кратности объединения
m = 2|ι| (двусторонняя константа
`finite_family_abs_error_confidence`) влезает в бюджет, закрывая
оставшуюся массу на δ. -/
theorem samples_to_quality {n : ℕ} {ι : Type} [Fintype ι]
    (hcard : 0 < Fintype.card ι)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : ι → Fin n → V → ℝ) (hX : ∀ k i v, 0 ≤ X k i v ∧ X k i v ≤ 1)
    (hn : 0 < n) (eta : ℝ) (heta : 0 < eta) (best : ι)
    (hmargin : ∀ ω k,
      2 * eta ≤ empiricalMean (X k) ω - empiricalMean (X best) ω)
    {delta : ℝ} (hdelta : 0 < delta)
    (hdcard : delta < 2 * (Fintype.card ι : ℝ))
    (hnsamp : sampleComplexity (2 * (Fintype.card ι : ℝ)) delta eta
      ≤ (n : ℝ)) :
    1 - delta ≤ prodPq p (fun ω => ∀ k,
      populationMean p (X best) ≤ populationMean p (X k)) := by
  have hc1 : (0:ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hcard2 : (0:ℝ) < 2 * (Fintype.card ι : ℝ) := by nlinarith
  have hinv := concConfidence_le_of_sample_bound hdelta hcard2 heta hnsamp
  have hmain := finite_class_pl_margin_argmax p hp X hX hn eta heta best hmargin
  have hmul : 2 * (Fintype.card ι : ℝ) * concConfidence eta n
      ≤ 2 * (Fintype.card ι : ℝ) * (delta / (2 * (Fintype.card ι : ℝ))) :=
    mul_le_mul_of_nonneg_left hinv (le_of_lt hcard2)
  have hsimp : 2 * (Fintype.card ι : ℝ) * (delta / (2 * (Fintype.card ι : ℝ)))
      = delta := by field_simp
  unfold concConfidence at hmul
  linarith

/-- **MAIN 1, форма с γ-зазором** — прочтение фронтира «в пределах γ от
лучшей»: при тех же посылках (η — эмпирическая точность ниже отрыва,
γ−ε из фольклора о сложности по образцам) выбранная гипотеза γ-оптимальна
в PL-риске по совокупности: её loss в совокупности отличается
не более чем на γ от loss любой гипотезы, в частности лучшей. Строгое
ослабление `samples_to_quality` (γ = 0 восстанавливает идентификацию);
новой бухгалтерии нет. -/
theorem samples_to_quality_subopt {n : ℕ} {ι : Type} [Fintype ι]
    (hcard : 0 < Fintype.card ι)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : ι → Fin n → V → ℝ) (hX : ∀ k i v, 0 ≤ X k i v ∧ X k i v ≤ 1)
    (hn : 0 < n) (eta : ℝ) (heta : 0 < eta) (best : ι)
    (hmargin : ∀ ω k,
      2 * eta ≤ empiricalMean (X k) ω - empiricalMean (X best) ω)
    {delta : ℝ} (hdelta : 0 < delta)
    (hdcard : delta < 2 * (Fintype.card ι : ℝ))
    (hnsamp : sampleComplexity (2 * (Fintype.card ι : ℝ)) delta eta
      ≤ (n : ℝ)) (gamma : ℝ) (hgamma : 0 ≤ gamma) :
    1 - delta ≤ prodPq p (fun ω => ∀ k,
      populationMean p (X best) ≤ populationMean p (X k) + gamma) := by
  have h := samples_to_quality hcard p hp X hX hn eta heta best hmargin
    hdelta hdcard hnsamp
  refine le_trans h ?_
  apply prodPq_mono p hp
  intro ω hω k
  have hk := hω k
  linarith

/-! ## MAIN 2: совместный журнал данных и вычислений -/

variable {S TaskId : Type*}
variable (M : Hagi.Cert.SystemMetrics S TaskId) (obl : Hagi.Cert.StepObligations TaskId)

/-- **MAIN 2 — совместный сертификат бюджета данных и вычислений** (единый
учёт ресурсов ЦЕЛИ: качество при минимальных вычислениях И данных):
конъюнкция трёх НЕЗАВИСИМЫХ книг — ни одна посылка не связывает обученную
модель с константами спуска, и это не утверждается:

* книга ДАННЫХ (вероятностная): при `n` образцах, где
  `sampleComplexity (2|ι|) δ η ≤ n`, выбранная энергетическая модель есть
  лучшая в совокупности с вероятностью ≥ 1 − δ (`samples_to_quality`);
* книга ВЫЧИСЛЕНИЙ (детерминированная): после `k` сертифицированных шагов
  равномерного спуска `d` с зазором `Δ₀ ≤ k·d` качество ε достигнуто
  (`steps_to_quality`);
* журнал РЕСУРСОВ: общий счёт
  `n·w + Σ spends ≤ (sampleComplexity+1)·w + (Δ₀+d)/d·W`, где w — работа
  на образец (константа, несомая посылкой), W — лимит расходов на шаг.
  Минимальность ОБЕИХ свидетелей — в форме честных посылок
  (`hnsamp_min`: n < sC+1; `hceil`: k·d ≤ Δ₀+d — потолок):
  ничто не мешает большей лаборатории или более долгой траектории
  потратить больше; оценки — оценки ДОСТАТОЧНОСТИ для минимальных свидетелей.
-/
theorem data_compute_budget (deltaLevel : S → ℝ)
    {n : ℕ} {ι : Type} [Fintype ι]
    (hcard : 0 < Fintype.card ι)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : ι → Fin n → V → ℝ) (hX : ∀ k i v, 0 ≤ X k i v ∧ X k i v ≤ 1)
    (hn : 0 < n) (eta : ℝ) (heta : 0 < eta) (best : ι)
    (hmargin : ∀ ω k,
      2 * eta ≤ empiricalMean (X k) ω - empiricalMean (X best) ω)
    {delta : ℝ} (hdelta : 0 < delta)
    (hdcard : delta < 2 * (Fintype.card ι : ℝ))
    (hnsamp : sampleComplexity (2 * (Fintype.card ι : ℝ)) delta eta
      ≤ (n : ℝ))
    (hnsamp_min : (n : ℝ) < sampleComplexity (2 * (Fintype.card ι : ℝ)) delta eta + 1)
    (w : ℝ) (hw0 : 0 ≤ w)
    (ε d W : ℝ) (k : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hdrop : ∀ j ∈ Finset.range k, d ≤ (steps j).drop)
    (hgap : M.objective (t 0) - ε ≤ k * d)
    (hceil : k * d ≤ M.objective (t 0) - ε + d)
    (hW : ∀ j ∈ Finset.range k, (steps j).budgetSpend ≤ W)
    (hd0 : 0 < d) (hW0 : 0 ≤ W) :
    (1 - delta ≤ prodPq p (fun ω => ∀ k',
        populationMean p (X best) ≤ populationMean p (X k')))
      ∧ M.objective (t k) ≤ ε
      ∧ (n : ℝ) * w + ∑ j ∈ Finset.range k, (steps j).budgetSpend
        ≤ (sampleComplexity (2 * (Fintype.card ι : ℝ)) delta eta + 1) * w
          + (M.objective (t 0) - ε + d) / d * W := by
  refine ⟨samples_to_quality hcard p hp X hX hn eta heta best hmargin
    hdelta hdcard hnsamp, ?_, ?_⟩
  · exact Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
      ε d k t steps hdrop hgap
  · have hnw : (n : ℝ) * w ≤ (sampleComplexity (2 * (Fintype.card ι : ℝ)) delta eta + 1) * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0
    have hcomp := Hagi.Contracts.ComputeToQuality.total_compute_to_quality
      M obl deltaLevel ε d W k t steps hceil hW hd0 hW0
    linarith

/-! ## Числовой якорь -/

/-- числовой якорь: при размере класса `|ι| = 10`, `δ = 0.05`,
точности `η = 0.1` (γ−ε фронтира) функционал сложности по образцам равен
`sampleComplexity 20 0.05 0.1 = log 400 / 0.02 ≈ 299.6`
(вещественное число, только для ориентации; log 400, а не 200 — кратность
объединения m = 2|ι| = 20) — достаточно 300 образцов. ДОКАЗАННАЯ оценка —
честная свободная форма `≤ 450` через `log 400 ≤ 9` (так как `400 ≤ 2^9 ≤
e^9`, используя `2 = 1 + 1 ≤ exp 1`) в стиле
`concRadius_anchor_315` (запас 9 против истинных 5.99). -/
theorem sample_complexity_anchor_334 :
    sampleComplexity (2 * 10) 0.05 0.1 ≤ 450 := by
  have h91 : (9:ℝ) / (2 * (0.1:ℝ) ^ 2) = 450 := by norm_num
  have hlog : Real.log ((2 * 10 : ℝ) / 0.05) ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < (2 * 10 : ℝ) / 0.05)]
    calc (2 * 10 : ℝ) / 0.05 ≤ (2:ℝ) ^ 9 := by norm_num
      _ ≤ (Real.exp 1) ^ 9 :=
          pow_le_pow_left₀ (by norm_num)
            (le_trans (by rw [add_comm]; norm_num) (Real.add_one_le_exp 1)) 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  unfold sampleComplexity
  calc Real.log ((2 * 10 : ℝ) / 0.05) / (2 * (0.1:ℝ) ^ 2)
      ≤ 9 / (2 * (0.1:ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hlog (by norm_num)
    _ = 450 := h91

end Hagi.Contracts.DataToQuality
