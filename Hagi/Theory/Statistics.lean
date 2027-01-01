/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.CertifiedEstimator
import Hagi.Probability.Concentration
import Hagi.Probability.Freedman
import Hagi.Probability.Azuma
import Hagi.Probability.FiniteFamilyConfidence
import Hagi.Unified.ParetoExecution
import Hagi.Unified.AnytimeMartingale
import Mathlib.Tactic
import Hagi.Probability.FreedmanAdaptive

/-!
# Statistics — свод holdout / anytime

Одна линия разработки, один канонический модуль. Каждое статистическое
понятие описано здесь РОВНО один раз; пять разделов сохраняют
исторические пространства имён, поэтому каждое полное имя стабильно.

* Честный риск holdout на конечной популяции: модель,
  зафиксированная ДО розыгрыша, есть таблица loss; закон holdout —
  равномерный закон произведения — несмещённость, концентрация Хёфдинга,
  контрпример смещения отбора и равномерная гарантия на конечной
  кодовой книге (`Hagi.Theory.HoldoutRisk`).
* Слой anytime e-process (источник #71, направление FormalSLT):
  композиция Catoni × Ville даёт равномерные по времени оценки —
  момент проверки может быть адаптивным (`Hagi.Unified.AnytimePACBayes`).
* Условный перенос доверия между двумя доменами для защищённого
  отбора (`Hagi.Unified.TwoDomainConfidence`).
* Holdout БЕЗ возвращения: последовательное ядро без возвращения,
  тождество мартингала Дуба и концентрация, адаптированная к Freedman
  с частичным зачётом fpc — строго лучше суррогата с возвращением при
  строго лучше суррогата с возвращением при явном
  проверяемом условии на дисперсию
  (`Hagi.Theory.HoldoutWithoutReplacement`).
* Anytime-останов допуска holdout (мост «статистика → рост») живёт в
`Hagi.Theory.AnytimeHoldoutStop`: он потребляет
`Hagi.Theory.BlockAdmission`, который находится НИЖЕ этого канона
(`BlockAdmission → CertCEHoldout → Statistics`), поэтому слияние его
здесь создало бы цикл импортов — держим отдельно, имена стабильны.

Ограничения указаны в каждом разделе.
Слой: Theory — потребляет башню `Hagi.Probability`
(CertifiedEstimator / Concentration / Azuma / FreedmanAdaptive),
`Hagi.Unified.AnytimeMartingale` (Ville) и
`Hagi.Unified.ParetoExecution`; режим бенча `wrbound` скрипта
`scripts/bench_bridge.py` потребляет этот модуль напрямую и
`grow-stop` через `Hagi.Theory.AnytimeHoldoutStop`.
-/


/-! ## Честный holdout на конечной популяции — `Hagi.Theory.HoldoutRisk` -/

namespace Hagi.Theory.HoldoutRisk

open Hagi.Probability

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-! ## Постановка на конечной популяции -/

/-- Равномерная плотность на конечной популяции. -/
noncomputable def popDens (_ω : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

theorem popDens_sum : ∑ ω : Ω, popDens (Ω := Ω) ω = 1 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 :=
    mod_cast Fintype.card_ne_zero (α := Ω)
  simp only [popDens, Finset.sum_const, Finset.card_univ]
  simp [hn]

/-- `k`-кратный закон holdout (равномерное произведение) — вероятностная
система в смысле `CertifiedEstimator`. -/
theorem popIsProb {k : ℕ} :
    IsProbSys (fun _ : Fin k => popDens (Ω := Ω)) := by
  intro _
  exact ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), popDens_sum⟩

/-- Популяционный (истинный) риск фиксированной модели: равномерное среднее. -/
noncomputable def popMean (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / (Fintype.card Ω : ℝ)

/-- Holdout-оценка: средний loss по `k` выбранным точкам. -/
noncomputable def holdoutMean {k : ℕ} (f : Ω → ℝ) (ωs : Fin k → Ω) : ℝ :=
  (∑ i, f (ωs i)) / (k : ℝ)

omit [Nonempty Ω] in
/-- Каждое координатное среднее системы равномерного произведения равно
среднему по популяции. -/
theorem coordMean_eq_popMean {k : ℕ} (f : Ω → ℝ) (i : Fin k) :
    coordMean (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) i
      = popMean f := by
  simp only [coordMean, popMean, popDens]
  rw [div_eq_inv_mul, Finset.mul_sum]

omit [Nonempty Ω] in
theorem coordSum_eq_popMean {k : ℕ} (f : Ω → ℝ) :
    ∑ i : Fin k, coordMean (fun _ : Fin k => popDens (Ω := Ω))
        (fun _ => f) i = ((k : ℕ) : ℝ) * popMean f := by
  rw [Finset.sum_congr rfl (fun i _ => coordMean_eq_popMean f i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

/-! ## (a) Несмещённость для фиксированной модели -/

/-- **Несмещённость holdout** (фиксированная модель): при равномерном
законе holdout ожидание holdout-оценки равно популяционному риску. -/
theorem holdout_unbiased {k : ℕ} (hk : 0 < k) (f : Ω → ℝ) :
    prodE (fun _ : Fin k => popDens (Ω := Ω))
        (fun ωs => holdoutMean f ωs) = popMean f := by
  have hkr : ((k : ℕ) : ℝ) ≠ 0 := mod_cast ne_of_gt hk
  have hmarg : ∑ ωs : Fin k → Ω,
      prodDens (fun _ : Fin k => popDens (Ω := Ω)) ωs * ∑ i, f (ωs i)
      = ∑ i : Fin k, coordMean
        (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) i := by
    have hexpand : ∀ ωs : Fin k → Ω,
        prodDens (fun _ : Fin k => popDens (Ω := Ω)) ωs * ∑ i, f (ωs i)
          = ∑ i, prodDens (fun _ : Fin k => popDens (Ω := Ω)) ωs
              * f (ωs i) := fun ωs => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl (fun ωs _ => hexpand ωs), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact marginal_prodE (fun _ : Fin k => popDens (Ω := Ω)) popIsProb i f
  calc prodE (fun _ : Fin k => popDens (Ω := Ω))
          (fun ωs => holdoutMean f ωs)
      = ∑ ωs : Fin k → Ω,
          prodDens (fun _ : Fin k => popDens (Ω := Ω)) ωs
            * ((∑ i, f (ωs i)) / (k : ℝ)) := rfl
    _ = (∑ ωs : Fin k → Ω,
          prodDens (fun _ : Fin k => popDens (Ω := Ω)) ωs
            * ∑ i, f (ωs i)) / (k : ℝ) := by
        rw [Finset.sum_congr rfl (fun ωs _ => (mul_div_assoc
          (prodDens (fun _ : Fin k => popDens (Ω := Ω)) ωs)
          (∑ i, f (ωs i)) ((k : ℝ))).symm)]
        exact (Finset.sum_div (Finset.univ)
          (fun ωs => prodDens (fun _ : Fin k => popDens (Ω := Ω)) ωs
            * ∑ i, f (ωs i)) ((k : ℝ))).symm
    _ = (((k : ℕ) : ℝ) * popMean f) / (k : ℝ) := by
        rw [hmarg, coordSum_eq_popMean]
    _ = popMean f := by simp [hkr]

/-! ## (b) Концентрация для фиксированной модели -/

omit [Nonempty Ω] in
/-- Событие отклонения влечёт двустороннее центрированное событие из
`hoeffding_two_sided`: `|holdout − pop| ≥ ε` выталкивает центрированную сумму
за `[−kε, kε]` (для оценки нужна только эта сторона). -/
theorem holdout_dev_imp {k : ℕ} (hk : 0 < k) (f : Ω → ℝ) (eps : ℝ)
    (ωs : Fin k → Ω) (hdev : eps ≤ |holdoutMean f ωs - popMean f|) :
    ((k : ℝ) * eps ≤ centeredSum (fun _ : Fin k => popDens (Ω := Ω))
            (fun _ => f) ωs
        ∨ centeredSum (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs
            ≤ -((k : ℝ) * eps)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkey : holdoutMean f ωs - popMean f
      = centeredSum (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs
          / (k : ℝ) := by
    unfold holdoutMean centeredSum
    rw [coordSum_eq_popMean]
    field_simp
  have habs : eps * (k : ℝ) ≤ |centeredSum
      (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs| := by
    rw [hkey, abs_div, abs_of_pos hkpos, le_div_iff₀ hkpos] at hdev
    exact hdev
  by_cases hcs : 0 ≤ centeredSum
        (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs
  · exact Or.inl (by
      rw [abs_of_nonneg hcs] at habs
      linarith)
  · exact Or.inr (by
      have hn : centeredSum (fun _ : Fin k => popDens (Ω := Ω))
          (fun _ => f) ωs < 0 := lt_of_not_ge hcs
      rw [abs_of_neg hn] at habs
      linarith)

/-- **Концентрация holdout** (фиксированная модель, loss в [0,1]):
двусторонняя гарантия Хёфдинга с канонической экспонентой. -/
theorem holdout_concentration {k : ℕ} (hk : 0 < k) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (eps : ℝ) (heps : 0 < eps) :
    prodPq (fun _ : Fin k => popDens (Ω := Ω))
        (fun ωs => eps ≤ |holdoutMean f ωs - popMean f|)
      ≤ concConfidenceTwoSided eps k := by
  have hmono := prodPq_mono (fun _ : Fin k => popDens (Ω := Ω)) popIsProb
    (fun ωs => eps ≤ |holdoutMean f ωs - popMean f|)
    (fun ωs => ((k : ℝ) * eps ≤ centeredSum
        (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs
      ∨ centeredSum (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs
        ≤ -((k : ℝ) * eps)))
    (fun ωs hdev => holdout_dev_imp hk f eps ωs hdev)
  unfold concConfidenceTwoSided concConfidence
  have hconv : prodPq (fun _ : Fin k => popDens (Ω := Ω))
      (fun ωs => ((k : ℝ) * eps ≤ centeredSum
          (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs
        ∨ centeredSum (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ωs
          ≤ -((k : ℝ) * eps)))
    = prodPq (fun _ : Fin k => popDens (Ω := Ω))
      (fun ω => ((k : ℝ) * eps ≤ centeredSum
          (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ω
        ∨ centeredSum (fun _ : Fin k => popDens (Ω := Ω)) (fun _ => f) ω
          ≤ -((k : ℝ)) * eps)) := by
    refine prodPq_iff _ _ _ fun ωs => ?_
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  exact hmono.trans ((le_of_eq hconv).trans
    (hoeffding_two_sided (fun _ : Fin k => popDens (Ω := Ω)) popIsProb
      (fun _ => f) (fun _ _ => hf _) hk eps heps))

/-! ## (c) Смещение отбора: предупреждение о честности (негативная теорема) -/

/-- Loss двухточечного контрпримера: модель `j` (из `Fin 2`) имеет нулевой
loss в точке `j` и единичный loss в другой точке. -/
def twoPointLoss (j ω : Fin 2) : ℝ := if ω = j then 0 else 1

/-- **Популяционный риск каждой модели контрпримера равен 1/2** — ни одна
модель двухточечной кодовой книги не бьет случай на популяции. -/
theorem selection_bias_pop_eq_half (j : Fin 2) :
    popMean (twoPointLoss j) = 1 / 2 := by
  unfold popMean twoPointLoss
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [hcard]
  fin_cases j
  all_goals simp [Fin.sum_univ_two]

/-- **Смещение отбора ломает несмещённость**: при `k = 1` выбор
модели ПОСЛЕ просмотра holdout-точки (`sel ωs = ωs 0`, что
минимизирует holdout-loss — у выбранной модели нулевой loss в
наблюдаемой точке) делает holdout-риск выбранной модели
тождественным НУЛЮ, тогда как её популяционный риск равен 1/2
(`selection_bias_pop_eq_half`).  Ожидание зависящей от данных
holdout-оценки есть `E[holdoutRisk θ*] = 0 ≠ 1/2 = E[popRisk θ*]` —
максимальное смещение; посылка фиксированного `f` в `holdout_unbiased`
существенна. -/
theorem selection_bias_holdout_eq_zero (ωs : Fin 1 → Fin 2) :
    holdoutMean (twoPointLoss (ωs 0)) ωs = 0 := by
  unfold holdoutMean twoPointLoss
  simp

/-- Полная негативная формулировка: ожидаемый holdout-риск выбранной
по holdout модели равен НУЛЮ, тогда как популяционный риск каждой модели —
ПОЛОВИНА — несмещённость нарушается с максимальным запасом 1/2. -/
theorem selection_bias_expected_gap :
    prodE (fun _ : Fin 1 => popDens (Ω := Fin 2))
        (fun ωs => holdoutMean (twoPointLoss (ωs 0)) ωs) = 0
      ∧ ∀ j : Fin 2, popMean (twoPointLoss j) = 1 / 2 :=
  ⟨by
    unfold prodE
    refine Finset.sum_eq_zero fun ωs _ => ?_
    show prodDens (fun _ : Fin 1 => popDens (Ω := Fin 2)) ωs
      * holdoutMean (twoPointLoss (ωs 0)) ωs = 0
    rw [selection_bias_holdout_eq_zero, mul_zero],
  fun j => selection_bias_pop_eq_half j⟩

/-! ## (d) Равномерная гарантия на конечной кодовой книге -/

omit [Nonempty Ω] in
/-- И holdout, и среднее по популяции масштабируются линейно, поэтому
событие отклонения для `g` радиуса `eps` ЕСТЬ событие отклонения для
`g / B` радиуса `eps / B`. -/
theorem holdout_dev_rescale {k : ℕ} {B : ℝ} (hB : 0 < B) (g : Ω → ℝ)
    (ωs : Fin k → Ω) (eps : ℝ) :
    (eps ≤ |holdoutMean g ωs - popMean g|
      ↔ eps / B ≤ |holdoutMean (fun ω => g ω / B) ωs
          - popMean (fun ω => g ω / B)|) := by
  have h1 : holdoutMean (fun ω => g ω / B) ωs
      = holdoutMean g ωs / B := by
    rw [holdoutMean, holdoutMean, ← Finset.sum_div, div_div, div_div,
      mul_comm B ((k : ℝ))]
  have h2 : popMean (fun ω => g ω / B) = popMean g / B := by
    rw [popMean, popMean, ← Finset.sum_div, div_div, div_div,
      mul_comm B ((Fintype.card Ω : ℝ))]
  have hsub : holdoutMean g ωs / B - popMean g / B
      = (holdoutMean g ωs - popMean g) / B :=
    div_sub_div_same (holdoutMean g ωs) (popMean g) B
  rw [h1, h2, hsub, abs_div, abs_of_pos hB]
  constructor
  · intro h
    rw [le_div_iff₀ hB, mul_comm, mul_div_cancel₀ _ hB.ne']
    exact h
  · intro h
    have h' := (le_div_iff₀ hB).mp h
    rwa [mul_comm, mul_div_cancel₀ _ hB.ne'] at h'

/-- **Равномерная гарантия holdout для конечной кодовой книги**: loss,
ограниченный `B > 0`, кодовая книга `Θ` зафиксирована до сэмплирования.
Паттерн CEHeldout для конечной кодовой книги, теперь со связкой
популяционного риска: каждая модель кодовой книги одновременно в `eps` от
своего популяционного риска, кроме вероятности не более `|Θ| · 2·exp(−2k(eps/B)²)`. -/
theorem holdout_uniform_codebook {Θ : Type} [Fintype Θ] {k : ℕ} (hk : 0 < k)
    (ℓ : Θ → Ω → ℝ) {B : ℝ} (hB : 0 < B)
    (hℓ : ∀ θ ω, 0 ≤ ℓ θ ω ∧ ℓ θ ω ≤ B) (eps : ℝ) (heps : 0 < eps) :
    prodPq (fun _ : Fin k => popDens (Ω := Ω))
        (fun ωs => ∃ θ : Θ,
          eps ≤ |holdoutMean (ℓ θ) ωs - popMean (ℓ θ)|)
      ≤ (Fintype.card Θ : ℝ) * concConfidenceTwoSided (eps / B) k := by
  -- монотонность: исходное событие существования влечёт масштабированное
  have himp : ∀ ωs : Fin k → Ω,
      (∃ θ : Θ, eps ≤ |holdoutMean (ℓ θ) ωs - popMean (ℓ θ)|)
        → ∃ θ : Θ, eps / B ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
            - popMean (fun ω => ℓ θ ω / B)| :=
    fun ωs ⟨θ, hθ⟩ => ⟨θ, (holdout_dev_rescale hB (ℓ θ) ωs eps).mp hθ⟩
  have hmono := prodPq_mono (fun _ : Fin k => popDens (Ω := Ω)) popIsProb
    (fun ωs => ∃ θ : Θ, eps ≤ |holdoutMean (ℓ θ) ωs - popMean (ℓ θ)|)
    (fun ωs => ∃ θ : Θ, eps / B ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
        - popMean (fun ω => ℓ θ ω / B)|)
    himp
  -- мост к форме ∃ ∈ univ для оценки объединения
  have hmono2 := prodPq_mono (fun _ : Fin k => popDens (Ω := Ω)) popIsProb
    (fun ωs => ∃ θ : Θ, eps / B ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
        - popMean (fun ω => ℓ θ ω / B)|)
    (fun ωs => ∃ θ ∈ (Finset.univ : Finset Θ), eps / B
        ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
            - popMean (fun ω => ℓ θ ω / B)|)
    (fun ωs ⟨θ, hθ⟩ => ⟨θ, Finset.mem_univ θ, hθ⟩)
  have hunion := prodPq_union_finset
    (fun _ : Fin k => popDens (Ω := Ω)) popIsProb (Finset.univ : Finset Θ)
    (fun θ ωs => eps / B
      ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
          - popMean (fun ω => ℓ θ ω / B)|)
  -- концентрация по каждой модели на масштабированном радиусе
  have hbound : ∀ θ : Θ,
      prodPq (fun _ : Fin k => popDens (Ω := Ω))
          (fun ωs => eps / B
            ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
                - popMean (fun ω => ℓ θ ω / B)|)
        ≤ concConfidenceTwoSided (eps / B) k := by
    intro θ
    have hunit : ∀ ω : Ω, 0 ≤ ℓ θ ω / B ∧ ℓ θ ω / B ≤ 1 := by
      intro ω
      constructor
      · exact div_nonneg (hℓ θ ω).1 hB.le
      · exact (div_le_one hB).2 (hℓ θ ω).2
    exact holdout_concentration (f := fun ω => ℓ θ ω / B) hk hunit
      (eps / B) (div_pos heps hB)
  calc prodPq (fun _ : Fin k => popDens (Ω := Ω))
        (fun ωs => ∃ θ : Θ,
          eps ≤ |holdoutMean (ℓ θ) ωs - popMean (ℓ θ)|)
      ≤ prodPq (fun _ : Fin k => popDens (Ω := Ω))
          (fun ωs => ∃ θ : Θ, eps / B
            ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
                - popMean (fun ω => ℓ θ ω / B)|) := hmono
    _ ≤ prodPq (fun _ : Fin k => popDens (Ω := Ω))
          (fun ωs => ∃ θ ∈ (Finset.univ : Finset Θ), eps / B
            ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
                - popMean (fun ω => ℓ θ ω / B)|) := hmono2
    _ ≤ ∑ θ : Θ, prodPq (fun _ : Fin k => popDens (Ω := Ω))
          (fun ωs => eps / B
            ≤ |holdoutMean (fun ω => ℓ θ ω / B) ωs
                - popMean (fun ω => ℓ θ ω / B)|) := hunion
    _ ≤ ∑ θ : Θ, concConfidenceTwoSided (eps / B) k :=
          Finset.sum_le_sum fun θ _ => hbound θ
    _ = (Fintype.card Θ : ℝ) * concConfidenceTwoSided (eps / B) k := by
          rw [Finset.sum_const, Finset.card_univ]
          simp

end Hagi.Theory.HoldoutRisk

/-! ## PAC-Bayes в любой момент / e-процесс Вилля (источник #71) — `Hagi.Unified.AnytimePACBayes` -/

namespace Hagi.Unified.AnytimePACBayes

open MeasureTheory Hagi.Unified

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}


/-- Монотонность реальной меры для вероятностных мер. -/
theorem real_mono_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s t : Set Ω} (h : s ⊆ t) :
    μ.real s ≤ μ.real t := by
  have h1 : μ s ≤ μ t := MeasureTheory.measure_mono h
  have h2 : μ t ≤ (1 : ENNReal) := by
    have hu : μ Set.univ = 1 := measure_univ
    calc μ t ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ t)
      _ = (1 : ENNReal) := hu
  have hu : μ Set.univ = 1 := measure_univ
  have h4 : μ t ≠ ⊤ := by
    have h : μ t < ⊤ :=
      lt_of_le_of_lt (le_trans (MeasureTheory.measure_mono (Set.subset_univ t)) hu.le)
        ENNReal.one_lt_top
    exact ne_of_lt h
  exact ENNReal.toReal_mono h4 h1

/-- ANYTIME CATONI: если L_t = exp(λ·S_t − ψ·t) —
неотрицательный супермартингал с E[L_0] ≤ 1, то с
вероятностью ≥ 1−δ при ВСЕХ t ≤ n одновременно
S_t ≤ (ψ·t + log(1/δ))/λ. Time-uniform гарантия: момент
проверки можно выбирать адаптивно (в т.ч. по данным),
неравенство держится равномерно. -/
theorem anytime_catoni {S : ℕ → Ω → ℝ} {lam ψ : ℝ}
    (hlam : 0 < lam)
    (L : ℕ → Ω → ℝ)
    (hL : Supermartingale L 𝒢 μ) (hLnn : 0 ≤ L)
    (hL0 : (∫ x, L 0 x ∂μ) ≤ 1)
    (hexp : ∀ t ω, L t ω = Real.exp (lam * S t ω - ψ * t))
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    μ.real {ω | ∃ t ∈ Finset.range (n + 1),
      (ψ * t + Real.log (1/δ)) / lam < S t ω} ≤ δ := by
  have hcpos : 0 < 1 / δ := by positivity
  have hcross := ville_supermartingale hL hLnn n hcpos
  -- Марков/Вилль: Pr[cross] ≤ E[L₀]/(1/δ) ≤ δ
  have hbound : (∫ x, L 0 x ∂μ) / (1 / δ) ≤ δ := by
    rw [div_le_iff₀ hcpos]
    have hdd : δ * (1 / δ) = 1 := by field_simp
    linarith [hL0, hdd]
  -- {S_t > threshold} ⊆ {L_t ≥ 1/δ} через строгую монотонность exp
  have hsub : {ω | ∃ t ∈ Finset.range (n + 1),
      (ψ * ↑t + Real.log (1/δ)) / lam < S t ω}
      ⊆ {ω | ∃ t ∈ Finset.range (n + 1), 1 / δ ≤ L t ω} := by
    rintro ω ⟨t, ht, hSt⟩
    refine ⟨t, ht, ?_⟩
    rw [hexp t ω]
    rw [div_lt_iff₀ hlam] at hSt
    have h2 : Real.log (1/δ) < lam * S t ω - ψ * ↑t := by linarith
    have h3 : 1 / δ < Real.exp (lam * S t ω - ψ * ↑t) := by
      have h4 : Real.exp (Real.log (1/δ))
          < Real.exp (lam * S t ω - ψ * ↑t) :=
        Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log hcpos] at h4
    exact le_of_lt h3
  calc μ.real {ω | ∃ t ∈ Finset.range (n + 1),
        (ψ * ↑t + Real.log (1/δ)) / lam < S t ω}
      ≤ μ.real {ω | ∃ t ∈ Finset.range (n + 1), 1 / δ ≤ L t ω} :=
        real_mono_prob hsub
    _ ≤ (∫ x, L 0 x ∂μ) / (1 / δ) := hcross
    _ ≤ δ := hbound

end Hagi.Unified.AnytimePACBayes

/-! ## Перенос доверия между двумя доменами — `Hagi.Unified.TwoDomainConfidence` -/

namespace Hagi.Unified.TwoDomainConfidence

open Hagi.Probability
open Hagi.Probability.FiniteFamilyConfidence
open Hagi.Unified.ParetoExecution
open Hagi.Unified.GuardedRobustSelection

open scoped Classical in
/-- Общий допуск на union bound переносит старую нерегрессию под guard и
наблюдённый запас целевого семейства в строгий зазор популяционного loss. -/
theorem finite_family_two_domain_guarded_improvement
    {V A : Type} {S : Type*} [Fintype V] [Nonempty V] [Fintype A]
    {n : ℕ} (law : Fin n → V → ℝ) (hp : IsProbSys law)
    (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : (Fin n → V) → S → ℝ)
    (target : A → Fin n → V → ℝ)
    (h_target : ∀ a i v, 0 ≤ target a i v ∧ target a i v ≤ 1)
    (s : S) (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (eps_old eps_target delta : ℝ)
    (hn : 0 < n) (h_eps_old : 0 < eps_old) (h_eps_target : 0 < eps_target)
    (h_old : 1 - delta ≤ prodPq law (fun ω => ∀ a,
      |p.value (p.step a s) - estimate ω (p.step a s)| ≤ eps_old))
    (h_delta : 2 * (Fintype.card A : ℝ) *
      Real.exp (-2 * (n : ℝ) * eps_target ^ 2) ≤ delta)
    (h_observed : ∀ ω a, a ∈ feasible p M C →
      guardedRobustNext p (estimate ω) eps_old s M C stay h0 = p.step a s →
      2 * eps_target < empiricalMean (target stay) ω -
        empiricalMean (target a) ω) :
    1 - 2 * delta ≤ prodPq law (fun ω =>
      p.value (p.step stay s) ≤
        p.value (guardedRobustNext p (estimate ω) eps_old s M C stay h0) ∧
      ∃ a ∈ feasible p M C,
        guardedRobustNext p (estimate ω) eps_old s M C stay h0 = p.step a s ∧
        0 < populationMean law (target stay) - populationMean law (target a)) := by
  classical
  let OldGood : (Fin n → V) → Prop := fun ω => ∀ a,
    |p.value (p.step a s) - estimate ω (p.step a s)| ≤ eps_old
  let TargetGood : (Fin n → V) → Prop := fun ω => ∀ a,
    |populationMean law (target a) - empiricalMean (target a) ω| ≤ eps_target
  let Branches : Bool → (Fin n → V) → Prop := fun b ω =>
    if b then TargetGood ω else OldGood ω
  have hTargetConfidence : 1 - delta ≤ prodPq law TargetGood := by
    have ht := finite_family_abs_error_confidence law hp target h_target hn
      eps_target h_eps_target
    dsimp only [TargetGood]
    calc
      1 - delta ≤ 1 - 2 * (Fintype.card A : ℝ) *
          Real.exp (-2 * (n : ℝ) * eps_target ^ 2) := by linarith
      _ ≤ prodPq law TargetGood := ht
  have hBranches : ∀ b ∈ (Finset.univ : Finset Bool),
      1 - delta ≤ prodPq law (Branches b) := by
    intro b _hb
    cases b
    · simpa only [Branches, Bool.false_eq_true, ↓reduceIte] using h_old
    · simpa only [Branches, ↓reduceIte] using hTargetConfidence
  have hmain := probable_conclusion law hp (Finset.univ : Finset Bool) Branches
    (fun ω =>
      p.value (p.step stay s) ≤
        p.value (guardedRobustNext p (estimate ω) eps_old s M C stay h0) ∧
      ∃ a ∈ feasible p M C,
        guardedRobustNext p (estimate ω) eps_old s M C stay h0 = p.step a s ∧
        0 < populationMean law (target stay) - populationMean law (target a))
    delta hBranches (by
      intro ω hω
      have hOldGood : OldGood ω := by
        simpa only [Branches, Bool.false_eq_true, ↓reduceIte] using
          hω false (Finset.mem_univ false)
      have hTargetGood : TargetGood ω := by
        simpa only [Branches, ↓reduceIte] using
          hω true (Finset.mem_univ true)
      have hold := guardedRobustNext_quality_ge_stay p (estimate ω) eps_old
        s M C stay h0 (fun a _ha => hOldGood a)
      obtain ⟨a, ha, hnext⟩ := guardedRobustNext_exists p (estimate ω) eps_old
        s M C stay h0
      refine ⟨hold, a, ha, hnext, ?_⟩
      have hobs := h_observed ω a ha hnext
      have hb := abs_le.mp (hTargetGood stay)
      have haError := abs_le.mp (hTargetGood a)
      dsimp only [TargetGood] at hTargetGood
      linarith)
  simpa only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat] using hmain

end Hagi.Unified.TwoDomainConfidence
