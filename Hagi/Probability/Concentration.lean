import Hagi.Probability.CertifiedEstimator
import Hagi.Probability.Freedman
import Hagi.Probability.FreedmanHistory
import Hagi.Probability.FreedmanMarkov
import Hagi.Probability.StochasticSafeStep
open Hagi.Math

/-!
# Единый API радиуса/доверия концентрации

Одна параметризованная пара `radius`/`confidence` для семейства хвостов среднего
по Хёфдингу, с канонической цепочкой теорем, проведённой через неё, и леммами
сравнения, фиксирующими сильнейший–слабейший хребет утверждений о концентрации
дерева:

* `concConfidence ε n = exp(−2nε²)` — КАНОНИЧЕСКОЕ одностороннее доверие [0,1]
  для хвоста среднего (`hoeffding_mean_tail`, экспонента, стоящая за гейтом Python);
* `concConfidenceTwoSided ε n = 2·exp(−2nε²)` — каноническое двустороннее;
* `concRadius δ n = sqrt(log(1/δ)/(2n))` — соответствующий радиус с
  двойственностью `concRadius_valid`;
* `concConfidence_pm1_rescale` — форма гейта [−1,1]:
  `exp(−nη²/2)` ЕСТЬ `concConfidence (η/2) n` (радиус удваивается на
  шкале [−1,1]);
* `hoeffdingBridge_weaker` — удалённый (b9fba226) более слабый лист
  `exp(−t²/(2n²))` следовал из канонического `exp(−2t²/n)`; сохранён
  как свидетельство сравнения.
-/

namespace Hagi.Probability

variable {V : Type} [Fintype V] [Nonempty V]

/-- Одностороннее доверие Хёфдинга [0,1] для хвоста среднего: `concConfidence ε n
= exp(−2nε²)`, каноническая экспонента `hoeffding_mean_tail`. -/
noncomputable def concConfidence (eps : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-2 * (n : ℝ) * eps ^ 2)

/-- Двустороннее доверие Хёфдинга [0,1]: `2·exp(−2nε²)` (объединение обоих
хвостов, `hoeffding_two_sided`). -/
noncomputable def concConfidenceTwoSided (eps : ℝ) (n : ℕ) : ℝ :=
  2 * concConfidence eps n

/-- Радиус канонического одностороннего доверия: наименьшее ε, при
котором `concConfidence ε n ≤ δ`; `concRadius δ n =
sqrt(log(1/δ)/(2n))`. -/
noncomputable def concRadius (delta : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.log (1 / delta) / (2 * (n : ℝ)))

theorem concConfidence_nonneg (eps : ℝ) (n : ℕ) : 0 ≤ concConfidence eps n :=
  Real.exp_nonneg _

theorem concConfidenceTwoSided_nonneg (eps : ℝ) (n : ℕ) :
    0 ≤ concConfidenceTwoSided eps n :=
  mul_nonneg (by norm_num) (concConfidence_nonneg eps n)

/-- Неотрицательность радиуса (квадратный корень всегда неотрицателен). -/
theorem concRadius_nonneg (delta : ℝ) (n : ℕ) : 0 ≤ concRadius delta n := by
  unfold concRadius
  exact Real.sqrt_nonneg _

/-- Двойственность: на радиусе каноническое доверие помещается в бюджет
(`concConfidence (concRadius δ n) n ≤ δ` при `0 < δ < 1`, `n > 0`). -/
theorem concRadius_valid {delta : ℝ} {n : ℕ} (hdelta : 0 < delta)
    (hdelta1 : delta < 1) (hn : 0 < n) :
    concConfidence (concRadius delta n) n ≤ delta := by
  have hlog : 0 ≤ Real.log (1 / delta) :=
    Real.log_nonneg (le_of_lt ((one_lt_div hdelta).2 hdelta1))
  have hsq : (Real.sqrt (Real.log (1 / delta) / (2 * (n : ℝ)))) ^ 2
      = Real.log (1 / delta) / (2 * (n : ℝ)) :=
    Real.sq_sqrt (by positivity)
  unfold concConfidence concRadius
  rw [hsq]
  have hkey : (-2 * (n : ℝ)) * (Real.log (1 / delta) / (2 * (n : ℝ)))
      = -Real.log (1 / delta) := by
    field_simp
  rw [hkey]
  have hed : Real.exp (-Real.log (1 / delta)) = delta := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hdelta)]
    field_simp
  rw [hed]

/-- Каноническое доверие есть доверие: строго ниже 1 для любого
положительного радиуса и размера выборки. -/
theorem concConfidence_lt_one {eps : ℝ} {n : ℕ} (heps : 0 < eps)
    (hn : 0 < n) : concConfidence eps n < 1 := by
  unfold concConfidence
  apply Real.exp_lt_one_iff.mpr
  have hpos : (0:ℝ) < 2 * (n : ℝ) * eps ^ 2 := by positivity
  linarith

/-! ## Каноническая цепочка теорем через единый API -/

/-- `hoeffding_mean_tail` через единый API: канонический хвост среднего
`P(μ̂ − μ ≥ ε) ≤ concConfidence ε n`. -/
theorem hoeffding_mean_tail_api {n : ℕ} (p : Fin n → V → ℝ)
    (hp : IsProbSys p) (X : Fin n → V → ℝ)
    (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1) (hn : 0 < n)
    (eps : ℝ) (heps : 0 < eps) :
    prodPq p (fun ω => (n : ℝ) * eps ≤ centeredSum p X ω)
      ≤ concConfidence eps n :=
  hoeffding_mean_tail p hp X hX hn eps heps

/-- `hoeffding_two_sided` через единый API:
`P(|μ̂ − μ| ≥ ε) ≤ concConfidenceTwoSided ε n`. -/
theorem hoeffding_two_sided_api {n : ℕ} (p : Fin n → V → ℝ)
    (hp : IsProbSys p) (X : Fin n → V → ℝ)
    (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1) (hn : 0 < n)
    (eps : ℝ) (heps : 0 < eps) :
    prodPq p (fun ω => (n : ℝ) * eps ≤ centeredSum p X ω
        ∨ centeredSum p X ω ≤ - (n : ℝ) * eps)
      ≤ concConfidenceTwoSided eps n := by
  unfold concConfidenceTwoSided
  exact hoeffding_two_sided p hp X hX hn eps heps

/-- `cert_upper` через единый API: сертифицированная верхняя граница доверия
`1 − concConfidence ε n ≤ P(ΣX − Σμ ≤ nε)`. -/
theorem cert_upper_api {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - concConfidence eps n
      ≤ prodPq p (fun ω => centeredSum p X ω ≤ (n : ℝ) * eps) :=
  cert_upper p hp X hX hn eps heps

/-! ## Леммы-тождества в форме потребителя -/

/-- форма гейта с рескейлом [−1,1]: `exp(−nη²/2) = concConfidence (η/2)
n` — радиус η на [−1,1] соответствует радиусу η/2 на [0,1] (радиус
удваивается на удвоенной шкале).  Стоит за
`Contracts.GatePipeline.hoeffding_pm1_two_sided`. -/
theorem concConfidence_pm1_rescale {n : ℕ} (hn : 0 < n) (eta : ℝ) :
    Real.exp (- (n : ℝ) * eta ^ 2 / 2) = concConfidence (eta / 2) n := by
  unfold concConfidence
  congr 1
  have : ((eta / 2) ^ 2) = eta ^ 2 / 4 := by ring
  rw [this]
  field_simp
  ring

/-! ## Сравнение с более слабым мостом -/

/-- Каноническая оценка `hoeffding_tail`/`hoeffding_mean_tail` `exp(−2t²/n)`
МЕНЬШЕ для каждого `n ≥ 1`, чем `exp(−t²/(2n²))` удалённого более слабого листа
(зазор экспонент в n/4 раз): каноническая оценка ВЛЕЧЁТ
оценку листа — свидетельство сравнения, стоящее за его удалением. -/
theorem hoeffdingBridge_weaker {n : ℕ} (hn : 0 < n) {t : ℝ} (_ht : 0 ≤ t) :
    Real.exp (-2 * t ^ 2 / (n : ℝ))
      ≤ Real.exp (-t ^ 2 / (2 * ((n : ℝ)) ^ 2)) := by
  have hnn : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ 4 * (n : ℝ) := by
    have hle : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_of_lt hn
    nlinarith
  apply Real.exp_le_exp.mpr
  have h4 : (0:ℝ) < 2 * ((n : ℝ)) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hnn h4]
  have h5 : (0:ℝ) ≤ t ^ 2 * (n : ℝ) * (4 * (n : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (sq_nonneg t) hnn.le) (by nlinarith)
  nlinarith [h5]

/-! ## Единый API посылок для семейства Фридмана

ОДНА форма посылки для семейства концентрации, чтобы
потребители брали радиус из ОДНОГО места.  Запись ниже
упаковывает кортеж посылки; следствия о радиусе —
МОСТЫ (прямые ссылки на замороженные носители в
каноне Фридмана (`Hagi.Probability.Freedman`)), а не перепроверки. Разбиение
режимов остаётся честным: оценка в дисперсионном режиме
(`concRadiusVar`, `exp(−r²/(4V))` при `c·r ≤ 2·V`) и оценка
для всех режимов (`concRadiusMixed`, `exp(−r²/(4(V+c·r)))`)
— ОТДЕЛЬНЫЕ теоремы с явной посылкой режима; специализация
к постоянной σ — лемма (`concPremise_comp_const`),
а не слитое поле посылки. -/

/-- Единая посылка концентрации: кортеж посылки шума Маркова
семейства Фридмана — начальный закон, ядро состояния,
приращения шума `g`, скорость компенсатора `v` (условная по состоянию
оценка дисперсии), горизонт `T`, оценка величины `c` и три
закона посылки (ограниченность / центрированность / доминирование дисперсии).  ОДНА форма,
покрывающая (const `v = σ`) (фактический компенсатор). -/
structure ConcPremise (α : Type*) [Fintype α] where
  /-- начальный закон цепи состояний -/
  initial : PMF α
  /-- ядро состояний (адаптивное: зависит от шага и состояния) -/
  K : ℕ → α → PMF α
  /-- приращения шума (мартингальные разности) -/
  g : ℕ → α → α → ℝ
  /-- скорость компенсатора: оценка условной дисперсии на состояние -/
  v : ℕ → α → ℝ
  /-- horizon -/
  T : ℕ
  /-- оценка величины шума -/
  c : ℝ
  /-- положительность оценки величины -/
  hc : 0 < c
  /-- условная ограниченность шума -/
  hbounded : ∀ k < T, ∀ a ∈ (markovLaw initial K k).support,
    ∀ b ∈ (K k a).support, |g k a b| ≤ c
  /-- условная центрированность шума -/
  hmean : ∀ k < T, ∀ a ∈ (markovLaw initial K k).support,
    pmfMean (K k a) (g k a) = 0
  /-- доминирование условной дисперсии -/
  hvar : ∀ k < T, ∀ a ∈ (markovLaw initial K k).support,
    pmfMean (K k a) (fun b => (g k a b) ^ 2) ≤ v k a

/-- Главный хвост с фиксированным λ на записи: для λ ∈ [0, 1/c]
и детерминированного ограничения компенсатора `V` хвост Фридмана
`P[S_k ≥ r ∧ C_k ≤ V] ≤ exp(−λr + λ²V)`.  Прямая ссылка на
 `history_variance_freedman_lam` на полях записи. -/
theorem concPremise_tail_lam {α : Type*} [Fintype α] (P : ConcPremise α)
    (lam : ℝ) (hlam : 0 ≤ lam) (hclam : lam * P.c ≤ 1)
    (k : ℕ) (r V : ℝ) (hr : 0 < r) (hV : 0 ≤ V) :
    pmfMean (historyLaw P.initial P.K P.T k)
      (fun ω => if r ≤ historyAdditive P.g P.T k ω ∧
        historyCounter P.v P.T k ω ≤ V then 1 else 0)
      ≤ Real.exp (-lam * r + lam ^ 2 * V) :=
  history_variance_freedman_lam P.initial P.K P.g P.v P.T P.c lam
    hlam hclam P.hbounded P.hmean P.hvar k r V hr hV

/-- Радиус в дисперсионном режиме: в режиме `c·r ≤ 2·V`
оптимизация λ = r/(2V) даёт `exp(−r²/(4V))` — БЕЗ линейного
члена, строго сильнее смешанного радиуса в этом режиме.
Прямая ссылка `freedman_variance_radius`.  Посылка режима
явна: эта оценка НЕ доступна вне его. -/
theorem concRadiusVar {α : Type*} [Fintype α] (P : ConcPremise α)
    (k : ℕ) (r V : ℝ) (hr : 0 < r) (hV : 0 < V) (hrc : P.c * r ≤ 2 * V) :
    pmfMean (historyLaw P.initial P.K P.T k)
      (fun ω => if r ≤ historyAdditive P.g P.T k ω ∧
        historyCounter P.v P.T k ω ≤ V then 1 else 0)
      ≤ Real.exp (-r ^ 2 / (4 * V)) :=
  freedman_variance_radius P.initial P.K P.g P.v P.T P.c P.hc
    P.hbounded P.hmean P.hvar k r V hr hV hrc

/-- Смешанный радиус для всех режимов: БЕЗ посылки режима,
`exp(−r²/(4·(V + c·r)))`.  Прямая ссылка
`history_additive_freedman`. -/
theorem concRadiusMixed {α : Type*} [Fintype α] (P : ConcPremise α)
    (k : ℕ) (r V : ℝ) (hr : 0 < r) (hV : 0 ≤ V) :
    pmfMean (historyLaw P.initial P.K P.T k)
      (fun ω => if r ≤ historyAdditive P.g P.T k ω ∧
        historyCounter P.v P.T k ω ≤ V then 1 else 0)
      ≤ Real.exp (-r ^ 2 / (4 * (V + P.c * r))) :=
  history_additive_freedman P.initial P.K P.g P.v P.T P.c P.hc
    P.hbounded P.hmean P.hvar k r V hr hV

/-- Отождествление режима постоянной σ (честность режимов):
если скорость компенсатора — константа `σ`, фактический
компенсатор `historyCounter` в любом `k` не более `T·σ` (детерминированное
 ограничение).  Эта лемма — ЕДИНСТВЕННЫЙ мост между
формами постоянной σ и компенсатора — сама запись посылки
никогда их не смешивает. -/
theorem concPremise_comp_const {α : Type*} [Fintype α] (P : ConcPremise α)
    {σ : ℝ} (hσ : 0 ≤ σ) (hv : ∀ k a, P.v k a = σ) (k : ℕ)
    (ω : History α P.T) :
    historyCounter P.v P.T k ω ≤ (P.T : ℝ) * σ := by
  have heq : P.v = fun _ _ => σ := funext fun k => funext fun a => hv k a
  rw [heq, historyCounter_const]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_right k P.T)) hσ

/-- Экспонента, восстановленная через единый API:
при `V := T·σ` смешанный радиус — в точности оценка неудачи
`stochastic_safe_step_whp`
`exp(−r²/(4·(T·σ + c·r)))`.  Потребители формы берут
радиус ОТСЮДА; собственные мосты канона Фридмана (`Hagi.Probability.Freedman`) остаются замороженными
(закрепление: они несут семантику дрейфа, а не вывод радиуса). -/
theorem concRadiusMixed_const {α : Type*} [Fintype α] (P : ConcPremise α)
    {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) (r : ℝ)
    (hr : 0 < r) :
    pmfMean (historyLaw P.initial P.K P.T k)
      (fun ω => if r ≤ historyAdditive P.g P.T k ω ∧
        historyCounter P.v P.T k ω ≤ (P.T : ℝ) * σ then 1 else 0)
      ≤ Real.exp (-r ^ 2 / (4 * ((P.T : ℝ) * σ + P.c * r))) :=
  concRadiusMixed P k r ((P.T : ℝ) * σ) hr
    (mul_nonneg (Nat.cast_nonneg _) hσ)

/-- Одновыборочное доверие в дисперсионной форме: радиус
одного ограниченного центрированного измерения с дисперсией не более `σ` —
`exp(−r²/(4σ))` в режиме `c·r ≤ 2σ`.  Выставлено как def, чтобы
потребители (`noise_tail_le` и преемники) брали
одновыборочный радиус из единого слоя. -/
noncomputable def concOneDrawConfidence (σ r : ℝ) : ℝ :=
  Real.exp (-r ^ 2 / (4 * σ))

/-- Одновыборочный хвост в дисперсионной форме: для ограниченного центрированного
`g` с дисперсией не более `σ` в режиме `c·r ≤ 2σ` односторонний
хвост подчиняется `P[r ≤ g] ≤ concOneDrawConfidence σ r`.
Это экземпляр с одним измерением радиуса в дисперсионном режиме
(`freedman_variance_radius` при `V := σ`); оптимизация λ = r/(2σ)
идёт на той же паре носителей
(`pmfMean_exp_le` + `pmfMean_compensated_tail`). -/
theorem concOneDrawRadius {Ω : Type} [Fintype Ω] (law : PMF Ω)
    (g : Ω → ℝ) (c σ r : ℝ)
    (hσ : 0 < σ) (hr : 0 < r) (hrc : c * r ≤ 2 * σ)
    (hbounded : ∀ ω ∈ law.support, |g ω| ≤ c)
    (hmean : pmfMean law g = 0)
    (hvar : pmfMean law (fun ω => g ω ^ 2) ≤ σ) :
    pmfMean law (fun ω => if r ≤ g ω then 1 else 0)
      ≤ concOneDrawConfidence σ r := by
  unfold concOneDrawConfidence
  have hlam : 0 ≤ r / (2 * σ) := by positivity
  have hclam : r / (2 * σ) * c ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * σ)).mpr (by linarith)
  have hmgf := pmfMean_exp_le law g c σ (r / (2 * σ)) hlam hclam
    hbounded hmean.le hvar
  have hcomp : pmfMean law
      (fun ω => Real.exp (r / (2 * σ) * g ω - (r / (2 * σ)) ^ 2 * σ)) ≤ 1 := by
    have hmul : pmfMean law
        (fun ω => Real.exp (r / (2 * σ) * g ω - (r / (2 * σ)) ^ 2 * σ))
        = pmfMean law (fun ω => Real.exp (r / (2 * σ) * g ω))
          * Real.exp (-(r / (2 * σ)) ^ 2 * σ) := by
      rw [← pmfMean_mul_const]
      apply pmfMean_congr
      intro ω _
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmul]
    calc pmfMean law (fun ω => Real.exp (r / (2 * σ) * g ω))
          * Real.exp (-(r / (2 * σ)) ^ 2 * σ)
        ≤ Real.exp ((r / (2 * σ)) ^ 2 * σ)
          * Real.exp (-(r / (2 * σ)) ^ 2 * σ) :=
          mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have htail := pmfMean_compensated_tail law g (fun _ => σ)
    (r / (2 * σ)) r σ hlam hcomp
  have hex : -(r / (2 * σ)) * r + (r / (2 * σ)) ^ 2 * σ
      = -r ^ 2 / (4 * σ) := by
    field_simp
    ring
  rw [hex] at htail
  convert htail using 1
  apply pmfMean_congr
  intro ω _
  simp

/-- Полный радиус Фридмана: форма хорды Беннетта
`exp(−r²/(2(V + c·r/3)))` через единую запись посылки
БЕЗ посылки режима (оптимизация λ = r/(V+cr/3)
допустима всякий раз, когда V > 0).  Прямая ссылка
`freedman_full`.  Строго доминирует `concRadiusMixed` (константы
4 → 2, c·r → c·r/3; равенство только при c·r = 0) и
несравним с `concRadiusVar` в дисперсионном режиме: разбиение
режимов явно в леммах сравнения
(`freedman_full_exp_le_variance_exp` при c·r/3 ≤ V,
`freedman_variance_exp_le_full_exp` при V ≤ c·r/3). -/
theorem concRadiusFull {α : Type*} [Fintype α] (P : ConcPremise α)
    (k : ℕ) (r V : ℝ) (hr : 0 < r) (hV : 0 < V) :
    pmfMean (historyLaw P.initial P.K P.T k)
      (fun ω => if r ≤ historyAdditive P.g P.T k ω ∧
        historyCounter P.v P.T k ω ≤ V then 1 else 0)
      ≤ Real.exp (-r ^ 2 / (2 * (V + P.c * r / 3))) :=
  freedman_full P.initial P.K P.g P.v P.T P.c P.hc.le
    P.hbounded P.hmean P.hvar k r V hr hV

/-- Полный радиус доминирует смешанный: через
запись exp(−r²/(2(V+cr/3))) ≤ exp(−r²/(4(V+cr))) БЕЗ
посылки режима — единый API теперь обслуживает сильнейшую
оценку для всех режимов. -/
theorem concRadiusFull_le_mixed {α : Type*} [Fintype α]
    (P : ConcPremise α) (r V : ℝ) (hr : 0 < r) (hV : 0 ≤ V) :
    Real.exp (-r ^ 2 / (2 * (V + P.c * r / 3)))
      ≤ Real.exp (-r ^ 2 / (4 * (V + P.c * r))) :=
  freedman_full_exp_le_mixed_exp r V P.c hr hV P.hc

section VilleChannel

open MeasureTheory ProbabilityTheory

/-- Запись посылки канала Вилля: сторона
anytime-valid единого API.  Уровень значимости `level` (α), фильтрация,
e-процесс `L` с посылками супермартингал / неотрицательность /
единичный бюджет — форма посылки `Hagi.Contracts.VilleMonitor.EProcMonitor`.
ТОЛЬКО ДАННЫЕ: движок (`ville_anytime_false_alarm`, `Hagi.Unified.AnytimeMartingale`)
живёт выше слоя 2;
главная теорема `Hagi.Contracts.VilleMonitor.concVilleAnytime`
ссылается на него один раз против этой записи.  ТОЛЬКО ДАННЫЕ: посылки —
в форме посылок — здесь ничего не утверждает корректность на адаптивно
переиспользуемых данных. -/
structure ConcVilleChannel {Ω : Type*} {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- significance level -/
  level : ℝ
  /-- положительность уровня -/
  hlevel : 0 < level
  /-- фильтрация, к которой адаптирован e-процесс -/
  filt : Filtration ℕ m0
  /-- the e-process -/
  L : ℕ → Ω → ℝ
  /-- supermartingale premise -/
  hsuper : Supermartingale L filt μ
  /-- nonnegativity premise -/
  hnn : 0 ≤ L
  /-- посылка единичного бюджета -/
  hL0 : μ[L 0] ≤ 1

end VilleChannel

end Hagi.Probability
