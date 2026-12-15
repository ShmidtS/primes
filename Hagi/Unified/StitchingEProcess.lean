/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Unified.AnytimeMartingale

/-!
# Сшивка e-процессов в мастер e-процесс

Сшивка конечного семейства для гейта коммита медленного контура 3b: для
конечного семейства неотрицательных супермартингалов `E i` (произвольных
e-процессов) и неотрицательных априорных весов `w i` взвешенный мастер-процесс
`M := ∑ i, w i • E i` снова неотрицательный супермартингал,
а при априорной массе `∑ i, w i ≤ 1` мастер наследует
равномерный по времени контроль ложных срабатываний Вилля
`μ.real {∃ t ≤ n, δ⁻¹ ≤ M t} ≤ δ` сразу для каждого горизонта `n`.

* `stitching_master_supermartingale` — замкнутость неотрицательных
  супермартингалов относительно конечных неотрицательных взвешенных сумм (канон
  Mathlib: `Supermartingale.add` / `Supermartingale.smul_nonneg`, индукция по
  Finset; случай пустого семейства ограждён `[Nonempty k]`, так как сертификату
  нулевого процесса нужен экземпляр нормы, недоступный на простом Pi-типе
  `ℕ → Ω → ℝ` — общее соглашение репозитория).
* `stitching_master_nonneg` — мастер неотрицателен.
* `stitching_master_initial_mass` — `μ[M 0] = ∑ i, w i * μ[E i 0]`.
* `stitching_eprocess_anytime` — ГЛАВНОЕ: при `∑ i, w i ≤ 1` и
  `0 < δ`: `μ.real {ω | ∃ t ≤ n, δ⁻¹ ≤ M t ω} ≤ δ` равномерно по `n`,
  по уже существующему `ville_anytime_false_alarm` (цитируется точным именем;
  аргумент Вилля о времени остановки здесь НЕ дублируется).

Границы честности (задокументированные отложения):

* Сшивка счётного семейства находится в `Hagi.Unified.CountableStitching`
  (сведение к конечному префиксу; замкнутости супермартингалов для tsum нет).
* Каждый `E i` — гипотеза (форма посылки): этот файл доказывает
  замкнутость сшивки и перенос бюджета, а не построение e-процессов по экспертам (они
  идут из результатов о произвольном времени семейства Фридмана, напр.
  `Hagi/Probability/Freedman*.lean`); нормировка начальной массы
  `μ[E i 0] ≤ 1` каждого эксперта — посылка (`hE0`): именно она делает
  каждый `E i` e-процессом с единичным бюджетом, корректным
  в любое время.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Hagi.Unified

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
  {k : Type} [Fintype k] [DecidableEq k] [Nonempty k]

/-- Сшитый мастер-процесс конечного семейства e-процессов:
`M = ∑ i, w i • E i`. -/
def stitchedMaster (w : k → ℝ) (E : k → ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  ∑ i, w i • E i

/-- **Замкнутость сшивки**: конечная сумма супермартингалов с неотрицательными
весами — супермартингал (индукция по Finset по семейству; одиночные шаги —
`Supermartingale.smul_nonneg`, объединения —
`Supermartingale.add`). -/
theorem stitching_master_supermartingale (w : k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E : k → ℕ → Ω → ℝ) (hE : ∀ i, Supermartingale (E i) 𝒢 μ) :
    Supermartingale (stitchedMaster w E) 𝒢 μ := by
  have key : ∀ s : Finset k, s.Nonempty →
      Supermartingale (∑ i ∈ s, w i • E i) 𝒢 μ := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro hne
      exact absurd rfl hne.ne_empty.symm
    · intro a s ha hs hne
      rw [Finset.sum_insert ha]
      rcases s.eq_empty_or_nonempty with hse | hsne
      · rw [hse, Finset.sum_empty, add_zero]
        exact (hE a).smul_nonneg (hw a)
      · rw [add_comm]
        exact (hs hsne).add ((hE a).smul_nonneg (hw a))
  exact key Finset.univ Finset.univ_nonempty

/-- Сшитый мастер неотрицательных e-процессов неотрицателен. -/
theorem stitching_master_nonneg (w : k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E : k → ℕ → Ω → ℝ) (hEnn : ∀ i, 0 ≤ E i) :
    0 ≤ stitchedMaster w E := by
  unfold stitchedMaster
  intro t ω
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hEnn i t ω)

/-- Начальная масса мастера: `μ[M 0] = ∑ i, w i * μ[E i 0]`
(интегрируемость из `Supermartingale.integrable`). -/
theorem stitching_master_initial_mass (w : k → ℝ) (E : k → ℕ → Ω → ℝ)
    (hE : ∀ i, Supermartingale (E i) 𝒢 μ) :
    μ[stitchedMaster w E 0] = ∑ i, w i * μ[E i 0] := by
  have hint : ∀ i, Integrable (E i 0) μ := fun i => (hE i).integrable 0
  have happ : stitchedMaster w E 0 = fun ω => ∑ i, w i * E i 0 ω := by
    funext ω
    simp [stitchedMaster, Finset.sum_apply, Pi.smul_apply]
  show ∫ x, stitchedMaster w E 0 x ∂μ = ∑ i, w i * ∫ x, E i 0 x ∂μ
  rw [happ]
  change ∫ x, ∑ i, w i * E i 0 x ∂μ = ∑ i, w i * ∫ x, E i 0 x ∂μ
  calc ∫ x, ∑ i, w i * E i 0 x ∂μ
      = ∑ i, ∫ x, w i * E i 0 x ∂μ :=
        integral_finsetSum Finset.univ (fun i _ => (hint i).const_mul (w i))
    _ = ∑ i, w i * ∫ x, E i 0 x ∂μ :=
        Finset.sum_congr rfl fun i _ => integral_const_mul (w i) (fun ω => E i 0 ω)

/-- **Сшитая корректность в любое время (ГЛАВНОЕ)**: конечное семейство
неотрицательных супермартингалов с априорными весами, сумма которых не больше 1,
сшивается в мастер e-процесс с равномерной по времени оценкой Вилля
`μ.real {∃ t ≤ n, δ⁻¹ ≤ M t} ≤ δ` сразу для каждого горизонта `n`.
Прямое следствие `ville_anytime_false_alarm` — сам аргумент Вилля о времени
остановки не повторяется. -/
theorem stitching_eprocess_anytime (w : k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i, w i ≤ 1) (E : k → ℕ → Ω → ℝ)
    (hE : ∀ i, Supermartingale (E i) 𝒢 μ) (hEnn : ∀ i, 0 ≤ E i)
    (hE0 : ∀ i, μ[E i 0] ≤ 1)
    {delta : ℝ} (hdelta : 0 < delta) (n : ℕ) :
    μ.real {ω | ∃ t ∈ Finset.range (n + 1), delta⁻¹ ≤ stitchedMaster w E t ω}
      ≤ delta := by
  have hM := stitching_master_supermartingale w hw E hE
  have hMnn : 0 ≤ stitchedMaster w E :=
    stitching_master_nonneg w hw E hEnn
  have hmass : μ[stitchedMaster w E 0] ≤ 1 := by
    rw [stitching_master_initial_mass w E hE]
    calc ∑ i, w i * μ[E i 0] ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hE0 i) (hw i)
      _ = ∑ i, w i := Finset.sum_congr rfl fun i _ => mul_one _
      _ ≤ 1 := hwsum
  exact ville_anytime_false_alarm hM hMnn hmass n hdelta


/-! ## Freedman empirical predictable variance

Расширение гейта сшивки сравнением эмпирической дисперсии: когда
накопленная предсказуемая дисперсия удовлетворяет бюджету `V ≤ c²`,
эмпирическая экспонента Фридмана `exp (-r² / (4 * (V + B * r)))` (форма оценки
из `raw_bank_freedman_maximal_confidence`, где `V` — эмпирическая предсказуемая
дисперсия, `B` — потолок диапазона приращений) не превосходит экспоненту с
фиксированным `c²` — меньшая дисперсия ⇒ более точная концентрация ⇒
большая уверенность. Сшитый эмпирический мастер затем срабатывает на каждое
срабатывание в любое время, на которое срабатывает фиксированный
мастер, при том же пороге (`stitching_alarm_superset`) — утверждение о мощности
детекции дрейфа (мотивация: измерено 6% → 63% детекции при ≤ 5% FPR).
Положительность знаменателя — явная посылка (при `c = 0`, `B = 0` оба знаменателя
исчезают — вырожденный случай честно исключён,
а не выведен). -/

section FreedmanEmpirical

/-- Сравнение экспонент: при бюджете предсказуемой дисперсии `V ≤ c²`
и невырожденных знаменателях эмпирическая экспонента Фридмана не превосходит
экспоненту с фиксированным c². -/
theorem freedman_exp_empirical_le_fixed {r V c B : ℝ} (_hr : 0 < r)
    (_hV : 0 ≤ V) (_hB : 0 ≤ B) (hVc : V ≤ c ^ 2)
    (hd1 : 0 < V + B * r) (_hd2 : 0 < c ^ 2 + B * r) :
    Real.exp (-r ^ 2 / (4 * (V + B * r))) ≤
      Real.exp (-r ^ 2 / (4 * (c ^ 2 + B * r))) := by
  have h1 : (0:ℝ) < 4 * (V + B * r) := by nlinarith
  have h2 : (0:ℝ) < 4 * (c ^ 2 + B * r) := by nlinarith
  rw [Real.exp_le_exp, div_le_div_iff₀ h1 h2]
  have key : (0:ℝ) ≤ 4 * r ^ 2 * (c ^ 2 - V) := by
    apply mul_nonneg <;> nlinarith
  nlinarith [key]

/-- Аддитивная форма уверенности: уверенность эмпирической дисперсии не меньше
уверенности с фиксированным c² (та же мультипликативная рамка `2 * m * (T+1)`
как в `raw_bank_freedman_maximal_confidence`). -/
theorem freedman_empirical_confidence_ge_fixed {r V c B m T : ℝ}
    (hr : 0 < r) (hV : 0 ≤ V) (hB : 0 ≤ B) (hVc : V ≤ c ^ 2)
    (hd1 : 0 < V + B * r) (hd2 : 0 < c ^ 2 + B * r)
    (hm : 0 ≤ m) (hT : 0 ≤ T) :
    1 - 2 * m * (T + 1) * Real.exp (-r ^ 2 / (4 * (c ^ 2 + B * r))) ≤
      1 - 2 * m * (T + 1) * Real.exp (-r ^ 2 / (4 * (V + B * r))) := by
  have hexp := freedman_exp_empirical_le_fixed hr hV hB hVc hd1 hd2
  have hmul : 2 * m * (T + 1) *
      Real.exp (-r ^ 2 / (4 * (V + B * r))) ≤
      2 * m * (T + 1) * Real.exp (-r ^ 2 / (4 * (c ^ 2 + B * r))) :=
    mul_le_mul_of_nonneg_left hexp (by nlinarith)
  linarith

/-- Поточечная монотонность сшитого мастера (неотрицательные веса,
как и во всём этом файле). -/
theorem stitching_master_mono (w : k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E F : k → ℕ → Ω → ℝ)
    (hEF : ∀ i t ω, E i t ω ≤ F i t ω) (t : ℕ) (ω : Ω) :
    stitchedMaster w E t ω ≤ stitchedMaster w F t ω := by
  unfold stitchedMaster
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hEF i t ω) (hw i)

/-- Утверждение о мощности (надмножество срабатываний): если мастер с
фиксированным c² поточечно мажорируется мастером эмпирической дисперсии, то
каждое срабатывание в любое время фиксированного мастера срабатывает и у
эмпирического мастера при ТОМ ЖЕ пороге — эмпирический гейт детектирует
не меньше. -/
theorem stitching_alarm_superset (w : k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E F : k → ℕ → Ω → ℝ) (hEF : ∀ i t ω, F i t ω ≤ E i t ω)
    {delta : ℝ} (n : ℕ) :
    {ω | ∃ t ∈ Finset.range (n + 1), delta⁻¹ ≤ stitchedMaster w F t ω} ⊆
      {ω | ∃ t ∈ Finset.range (n + 1), delta⁻¹ ≤ stitchedMaster w E t ω} := by
  intro ω hω
  obtain ⟨t, ht, hle⟩ := hω
  exact ⟨t, ht, le_trans hle (stitching_master_mono w hw F E
    (fun i t ω => hEF i t ω) t ω)⟩

end FreedmanEmpirical

/-- **Риск остановленного по gate шага — union bound по времени**: если для каждого
шага `t < T` ложный проход EB-гейта имеет вероятность `≤ α t` (детерминированная
`composed_never_increases` верна лишь условно — на проходах гейта), то вероятность того,
что хотя бы один шаг до `T` прошёл гейт с плохим исходом, не превосходит `∑_{t<T} α t`.
Вместе с δ-ledger (`ledger_spend_le_total`, `Σ α t ≤ δ`) это даёт anytime-гарантию
`P(∃ t ≤ T: gate ∧ bad) ≤ δ` — вероятностный аналог `composed_never_increases`. -/
theorem gate_risk_union (T : ℕ) (gate bad : ℕ → Ω → Prop)
    (_hg : ∀ t, MeasurableSet {ω | gate t ω ∧ bad t ω})
    (α : ℕ → ENNReal)
    (hrisk : ∀ t, μ {ω | gate t ω ∧ bad t ω} ≤ α t) :
    μ {ω | ∃ t < T, gate t ω ∧ bad t ω} ≤ ∑ t ∈ Finset.range T, α t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hsplit : {ω | ∃ t < T + 1, gate t ω ∧ bad t ω}
        = {ω | ∃ t < T, gate t ω ∧ bad t ω} ∪ {ω | gate T ω ∧ bad T ω} := by
      ext ω
      constructor
      · rintro ⟨t, ht, hg', hb'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
        · exact Or.inl ⟨t, h, hg', hb'⟩
        · subst h; exact Or.inr ⟨hg', hb'⟩
      · rintro (⟨t, ht, hg', hb'⟩ | ⟨hg', hb'⟩)
        · exact ⟨t, Nat.lt_succ_of_lt ht, hg', hb'⟩
        · exact ⟨T, Nat.lt_succ_self T, hg', hb'⟩
    rw [hsplit]
    calc μ ({ω | ∃ t < T, gate t ω ∧ bad t ω} ∪ {ω | gate T ω ∧ bad T ω})
        ≤ μ {ω | ∃ t < T, gate t ω ∧ bad t ω} + μ {ω | gate T ω ∧ bad T ω} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ ∑ t ∈ Finset.range T, α t + α T := add_le_add ih (hrisk T)
      _ = ∑ t ∈ Finset.range (T + 1), α t := (Finset.sum_range_succ α T).symm

theorem gate_risk_union_le_delta (T : ℕ) (gate bad : ℕ → Ω → Prop)
    (hg : ∀ t, MeasurableSet {ω | gate t ω ∧ bad t ω})
    (α : ℕ → ENNReal)
    (hrisk : ∀ t, μ {ω | gate t ω ∧ bad t ω} ≤ α t)
    (δ : ENNReal) (hδ : ∑ t ∈ Finset.range T, α t ≤ δ) :
    μ {ω | ∃ t < T, gate t ω ∧ bad t ω} ≤ δ :=
  (gate_risk_union T gate bad hg α hrisk).trans hδ

end Hagi.Unified
