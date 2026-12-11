/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.CEGroupedScale
import Hagi.Probability.FiniteFamilyConfidence

/-!
# CEHeldout — канон holdout-уверенности

Включает раздел сырой уверенности кросс-энтропии и бюджетов выборки
(пространство имён `Hagi.Model.CEConfidenceScale`).
-/

/-!
# Holdout-уверенность для декодированного конечного кодбука CE

Кодбук содержит декодированные конечные коды масштаба/тритов,
а не произвольные вещественные сырые веса, и фиксируется до
сэмплирования независимых категориальных меток. Следовательно, каждый
реальный `CEGroupedScale.jointParameters`, включая выбранный сокращением,
покрыт без оценки объединения по неограниченному вещественному семейству.

Нормализатор — `1 + log |V| + 4 * featureMass X`, где `featureMass` —
существующее определение `Hagi.Model.CEGroupedScale.featureAbsSum` из
`Hagi/Model/CEGroupedScale.lean`. Элементарная оценка CE использует
неотрицательность из целевого слагаемого в log-sum-exp и, при `|z v| ≤ r`,
`CE(t,z) ≤ 2r + log |V|`. В `[0,1]` заявляется только CE, делённая на
положительный нормализатор; сырая CE не обязана. Утверждение об
уверенности — условное вероятностное вычисление при фиксированных
признаках и конечных категориальных метках, а не утверждение о
представительности внешних IID-данных или точности развёртывания.
Утверждений о битовой ширине, энтропии или физическом хранении нет. -/

set_option relaxedAutoImplicit false

open Finset Real

namespace Hagi.Model.CEHeldout

open scoped Matrix
open Hagi.Model Hagi.Runtime
open Hagi.Probability
open Hagi.Probability.FiniteFamilyConfidence

/-- Кросс-энтропия неотрицательна, потому что экспонента цели — одно
слагаемое нормализатора log-sum-exp. -/
theorem ceOneHot_nonneg {V : Type} [Fintype V] [Nonempty V]
    (t : V) (z : V → ℝ) : 0 ≤ Hagi.ceOneHot t z := by
  have hterm : Real.exp (z t) ≤ ∑ v, Real.exp (z v) :=
    Finset.single_le_sum (fun v _hv => (Real.exp_pos (z v)).le)
      (Finset.mem_univ t)
  have hlog := Real.log_le_log (Real.exp_pos (z t)) hterm
  rw [Real.log_exp] at hlog
  unfold Hagi.ceOneHot Hagi.Core.lse
  linarith

/-- Равномерная абсолютная оценка логитов даёт оценку CE на конечном словаре. -/
theorem ceOneHot_le_two_add_log_card {V : Type} [Fintype V] [Nonempty V]
    (t : V) (z : V → ℝ) (r : ℝ) (hz : ∀ v, |z v| ≤ r) :
    Hagi.ceOneHot t z ≤ 2 * r + Real.log (Fintype.card V : ℝ) := by
  have hsum : (∑ v, Real.exp (z v)) ≤
      (Fintype.card V : ℝ) * Real.exp r := by
    calc
      (∑ v, Real.exp (z v)) ≤ ∑ _v : V, Real.exp r :=
        Finset.sum_le_sum (fun v _hv => Real.exp_le_exp.mpr
          ((le_abs_self (z v)).trans (hz v)))
      _ = (Fintype.card V : ℝ) * Real.exp r := by simp
  have hlog := Real.log_le_log (Hagi.Core.exp_sum_pos z) hsum
  rw [Real.log_mul (by exact_mod_cast (Fintype.card_ne_zero (α := V)))
    (Real.exp_ne_zero r), Real.log_exp] at hlog
  have ht : -r ≤ z t := by
    have h := hz t
    rw [abs_le] at h
    exact h.1
  unfold Hagi.ceOneHot Hagi.Core.lse
  linarith

/-- Конечный логический индекс кодбука для независимо масштабируемых блоков из пяти тритов. -/
abbrev JointCode (G : ℕ) := Fin G → (DyadicScaleCode × (Fin 5 → Fin 3))

/-- Декодировать полный конечный индекс кодбука в реальный носитель параметров. -/
noncomputable def decodeJoint {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (c : JointCode G) :
    EuclideanSpace ℝ (Fin (5 * G)) :=
  WithLp.toLp 2 (fun j =>
    ternaryValueDecode
      (dyadicLevel (c (e.symm j).1).1)
      ((c (e.symm j).1).2 (e.symm j).2))

/-- Точный конечный код любого реального совместно квантованного вектора параметров. -/
noncomputable def encodeJoint {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → DyadicScaleCode) : JointCode G :=
  fun g => (scales g, fun i => ternaryValueEncode
    (dyadicLevel (scales g)) (w.ofLp (e (g, i))))

/-- Кодирование реального совместного обновления и его декодирование — тождества. -/
theorem decodeJoint_encodeJoint {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → DyadicScaleCode) :
    decodeJoint e (encodeJoint e w scales) =
      CEGroupedScale.jointParameters e w scales := by
  ext j
  obtain ⟨⟨g, i⟩, rfl⟩ := e.surjective j
  simp [decodeJoint, encodeJoint, CEGroupedScale.jointParameters,
    ternaryValueDecode_encode]

/-- Каждое реальное совместное обновление, включая любое сокращение через его
масштабы, принадлежит заранее объявленному декодированному конечному кодбуку. -/
theorem jointParameters_mem_codebook {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → DyadicScaleCode) :
    CEGroupedScale.jointParameters e w scales ∈ Set.range (decodeJoint e) :=
  ⟨encodeJoint e w scales, decodeJoint_encodeJoint e w scales⟩

/-- Точная мощность декодированного логического словаря. -/
theorem card_jointCode (G : ℕ) : Fintype.card (JointCode G) = 61965 ^ G := by
  simp [JointCode]

/-- Каждый конечный масштаб меньше двух; неограниченного вещественного масштаба нет. -/
theorem dyadicLevel_lt_two (k : DyadicScaleCode) : dyadicLevel k < 2 := by
  have hk : k.val + 1 ≤ 255 := by omega
  have hkR : (k.val : ℝ) + 1 ≤ 255 := by exact_mod_cast hk
  unfold dyadicLevel
  linarith

/-- Каждый декодированный параметр по модулю меньше двух. -/
theorem abs_decodeJoint_lt_two {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (c : JointCode G)
    (j : Fin (5 * G)) : |(decodeJoint e c).ofLp j| < 2 := by
  let k := (c (e.symm j).1).1
  let trit := (c (e.symm j).1).2 (e.symm j).2
  change |ternaryValueDecode (dyadicLevel k) trit| < 2
  have ht : |((trit.val : ℝ) - 1)| ≤ 1 := by
    clear_value trit
    fin_cases trit <;> norm_num
  calc
    |ternaryValueDecode (dyadicLevel k) trit| =
        |dyadicLevel k| * |((trit.val : ℝ) - 1)| := by
      rw [ternaryValueDecode, abs_mul]
    _ ≤ |dyadicLevel k| * 1 :=
      mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    _ = dyadicLevel k := by
      rw [mul_one, abs_of_pos (dyadicLevel_pos k)]
    _ < 2 := dyadicLevel_lt_two k

/-- Существующая полная абсолютная масса признаков неотрицательна. -/
theorem featureAbsSum_nonneg {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) : 0 ≤ CEGroupedScale.featureAbsSum X := by
  exact Finset.sum_nonneg (fun _v _hv =>
    Finset.sum_nonneg (fun _j _hj => abs_nonneg _))

/-- Реальные декодированные логиты имеют равномерную оценку, определяемую признаками. -/
theorem abs_ceLogits_decodeJoint_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (c : JointCode G) (v : V) :
    |ceLogits X (decodeJoint e c) v| ≤ 2 * CEGroupedScale.featureAbsSum X := by
  change |∑ j, X v j * (decodeJoint e c).ofLp j| ≤ _
  calc
    |∑ j, X v j * (decodeJoint e c).ofLp j| ≤
        ∑ j, |X v j * (decodeJoint e c).ofLp j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |X v j| * |(decodeJoint e c).ofLp j| := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [abs_mul]
    _ ≤ ∑ j : Fin (5 * G), |X v j| * 2 := by
      apply Finset.sum_le_sum
      intro j _hj
      exact mul_le_mul_of_nonneg_left (abs_decodeJoint_lt_two e c j).le
        (abs_nonneg _)
    _ = 2 * ∑ j, |X v j| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ ≤ 2 * CEGroupedScale.featureAbsSum X := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact Finset.single_le_sum
        (fun u _hu => Finset.sum_nonneg (fun j _hj => abs_nonneg (X u j)))
        (Finset.mem_univ v)

/-- Сырая декодированная CE имеет заявленную оценку «логарифм плюс масса признаков». -/
theorem ceOneHot_decodeJoint_le_log_card_add {G : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V) (c : JointCode G) :
    Hagi.ceOneHot t (ceLogits X (decodeJoint e c)) ≤
      Real.log (Fintype.card V : ℝ) + 4 * CEGroupedScale.featureAbsSum X := by
  have h := ceOneHot_le_two_add_log_card t
    (ceLogits X (decodeJoint e c)) (2 * CEGroupedScale.featureAbsSum X)
    (fun v => abs_ceLogits_decodeJoint_le e X c v)
  linarith

/-- Положительный конечный безопасный нормализатор CE. Добавочная единица
покрывает насыщение, одиночный словарь и нулевые признаки без деления на ноль. -/
noncomputable def ceBound {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) : ℝ :=
  1 + Real.log (Fintype.card V : ℝ) + 4 * CEGroupedScale.featureAbsSum X

/-- Явный нормализатор CE строго положителен. -/
theorem ceBound_pos {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) : 0 < ceBound X := by
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hlog : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg hcard
  have hmass := featureAbsSum_nonneg X
  unfold ceBound
  linarith

/-- Декодированная сырая CE не превосходит положительного нормализатора, а не единицы. -/
theorem ceOneHot_decodeJoint_le_ceBound {G : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V) (c : JointCode G) :
    Hagi.ceOneHot t (ceLogits X (decodeJoint e c)) ≤ ceBound X := by
  have h := ceOneHot_decodeJoint_le_log_card_add e X t c
  have hmass := featureAbsSum_nonneg X
  unfold ceBound
  linarith

/-- Нормализованная декодированная CE как координатный loss для Хёфдинга. -/
noncomputable def normalizedCE {G : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (c : JointCode G) (t : V) : ℝ :=
  Hagi.ceOneHot t (ceLogits X (decodeJoint e c)) / ceBound X

/-- Нормализованная декодированная CE лежит в `[0,1]`, включая случаи насыщения и
нулевых признаков, по доказанным сырым оценкам и положительности `ceBound`. -/
theorem normalizedCE_mem_unit {G : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (c : JointCode G) (t : V) :
    0 ≤ normalizedCE e X c t ∧ normalizedCE e X c t ≤ 1 := by
  have hpos := ceBound_pos X
  constructor
  · exact div_nonneg (ceOneHot_nonneg _ _) hpos.le
  · exact (div_le_one hpos).mpr (ceOneHot_decodeJoint_le_ceBound e X t c)

/-- Уверенность по свежим меткам при фиксированном кодбуке сразу для каждого
декодированного параметра. Конечный класс фиксируется `e` до сэмплирования;
по семейству сырых весов квантификации нет, обучающая CE не гарантируется. -/
theorem codebook_upper_confidence {G n : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - (61965 ^ G : ℕ) * Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤
      prodPq p (fun ω => ∀ c : JointCode G,
        populationMean p (fun _i t => normalizedCE e X c t) ≤
          empiricalMean (fun _i t => normalizedCE e X c t) ω + eps) := by
  simpa [card_jointCode] using
    (finite_family_upper_confidence p hp
      (fun (c : JointCode G) (_i : Fin n) (t : V) => normalizedCE e X c t)
      (fun c _i t => normalizedCE_mem_unit e X c t) hn eps heps)

/-- Та же уверенность при фиксированном кодбуке, увиденная через каждое реальное
сопоставление совместных масштабов для одного фиксированного сырого `w`. В частности,
функция сокращённого масштаба покрыта конкретизацией `scales`; сырые вещественные веса
не дополнительный элемент конечного класса, и словарь не растёт после меток. -/
theorem joint_upper_confidence {G n : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - (61965 ^ G : ℕ) * Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤
      prodPq p (fun ω => ∀ scales : Fin G → DyadicScaleCode,
        populationMean p (fun _i t =>
          Hagi.ceOneHot t (ceLogits X (CEGroupedScale.jointParameters e w scales)) /
            ceBound X) ≤
          empiricalMean (fun _i t =>
            Hagi.ceOneHot t (ceLogits X (CEGroupedScale.jointParameters e w scales)) /
              ceBound X) ω + eps) := by
  refine le_trans (codebook_upper_confidence e X p hp hn eps heps) ?_
  apply prodPq_mono p hp
  intro ω hω scales
  have h := hω (encodeJoint e w scales)
  unfold normalizedCE at h
  rw [decodeJoint_encodeJoint e w scales] at h
  exact h

/-- Нижняя уверенность по свежим меткам при фиксированном кодбуке для разности средних
по популяции. Обе нормализованные loss используют один конечный словарь,
фиксированный до сэмплирования; коды выбираются из него, а не по меткам. -/
theorem codebook_population_mean_gap_lower_confidence {G n : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps)
    (baseline candidate : JointCode G) :
    1 - 2 * (61965 ^ G : ℕ) * Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤
      prodPq p (fun ω => empiricalMean (fun _i t => normalizedCE e X baseline t) ω -
        empiricalMean (fun _i t => normalizedCE e X candidate t) ω - 2 * eps ≤
          populationMean p (fun _i t => normalizedCE e X baseline t) -
            populationMean p (fun _i t => normalizedCE e X candidate t)) := by
  simpa [card_jointCode] using
    (finite_family_population_mean_gap_lower_confidence p hp
      (fun (c : JointCode G) (_i : Fin n) (t : V) => normalizedCE e X c t)
      (fun c _i t => normalizedCE_mem_unit e X c t) hn eps heps baseline candidate)

/-- Нижняя уверенность сырой CE после выборочно-адаптивного выбора внутри
фиксированного декодированного кодбука. От наблюдавшейся выборки произведения могут
зависеть только два индекса кода; кодбук, признаки, декодер, координатные законы
и семейство нормализованных loss остаются фиксированными. Доказательство переносит
общую теорему о выбранном конечном семействе с радиусом `eps / ceBound X`. -/
theorem codebook_raw_selected_population_mean_gap_lower_confidence {G n : ℕ}
    {V : Type} [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps)
    (baseline candidate : (Fin n → V) → JointCode G) :
    1 - 2 * (61965 ^ G : ℕ) * Real.exp (-2 * (n : ℝ) * (eps / ceBound X) ^ 2) ≤
      prodPq p (fun ω =>
        empiricalMean (fun _i t =>
          Hagi.ceOneHot t (ceLogits X (decodeJoint e (baseline ω)))) ω -
        empiricalMean (fun _i t =>
          Hagi.ceOneHot t (ceLogits X (decodeJoint e (candidate ω)))) ω - 2 * eps ≤
          populationMean p (fun _i t =>
            Hagi.ceOneHot t (ceLogits X (decodeJoint e (baseline ω)))) -
          populationMean p (fun _i t =>
            Hagi.ceOneHot t (ceLogits X (decodeJoint e (candidate ω))))) := by
  classical
  have hB : 0 < ceBound X := ceBound_pos X
  have hnormalized :
      1 - 2 * (61965 ^ G : ℕ) *
          Real.exp (-2 * (n : ℝ) * (eps / ceBound X) ^ 2) ≤
        prodPq p (fun ω =>
          empiricalMean (fun _i t => normalizedCE e X (baseline ω) t) ω -
            empiricalMean (fun _i t => normalizedCE e X (candidate ω) t) ω -
              2 * (eps / ceBound X) ≤
            populationMean p (fun _i t => normalizedCE e X (baseline ω) t) -
              populationMean p (fun _i t => normalizedCE e X (candidate ω) t)) := by
    simpa [card_jointCode] using
      (finite_family_selected_population_mean_gap_lower_confidence p hp
        (fun (c : JointCode G) (_i : Fin n) (t : V) => normalizedCE e X c t)
        (fun c _i t => normalizedCE_mem_unit e X c t) hn
        (eps / ceBound X) (div_pos heps hB) baseline candidate)
  refine le_trans hnormalized ?_
  apply prodPq_mono p hp
  intro ω hω
  let RawBase : Fin n → V → ℝ := fun _i t =>
    Hagi.ceOneHot t (ceLogits X (decodeJoint e (baseline ω)))
  let RawCandidate : Fin n → V → ℝ := fun _i t =>
    Hagi.ceOneHot t (ceLogits X (decodeJoint e (candidate ω)))
  let NormBase : Fin n → V → ℝ := fun _i t => normalizedCE e X (baseline ω) t
  let NormCandidate : Fin n → V → ℝ := fun _i t =>
    normalizedCE e X (candidate ω) t
  change empiricalMean NormBase ω - empiricalMean NormCandidate ω -
    2 * (eps / ceBound X) ≤
      populationMean p NormBase - populationMean p NormCandidate at hω
  change empiricalMean RawBase ω - empiricalMean RawCandidate ω - 2 * eps ≤
    populationMean p RawBase - populationMean p RawCandidate
  have hRawBase : (fun i t => ceBound X * NormBase i t) = RawBase := by
    funext i t
    dsimp [NormBase, RawBase, normalizedCE]
    exact mul_div_cancel₀ _ (ne_of_gt hB)
  have hRawCandidate : (fun i t => ceBound X * NormCandidate i t) = RawCandidate := by
    funext i t
    dsimp [NormCandidate, RawCandidate, normalizedCE]
    exact mul_div_cancel₀ _ (ne_of_gt hB)
  have hEB := Hagi.Probability.FiniteFamilyConfidence.empiricalMean_const_mul
    NormBase ω (ceBound X)
  have hEC := Hagi.Probability.FiniteFamilyConfidence.empiricalMean_const_mul
    NormCandidate ω (ceBound X)
  have hPB := Hagi.Probability.FiniteFamilyConfidence.populationMean_const_mul
    p NormBase (ceBound X)
  have hPC := Hagi.Probability.FiniteFamilyConfidence.populationMean_const_mul
    p NormCandidate (ceBound X)
  rw [← hRawBase, ← hRawCandidate, hEB, hEC, hPB, hPC]
  calc
    ceBound X * empiricalMean NormBase ω -
        ceBound X * empiricalMean NormCandidate ω - 2 * eps =
      ceBound X * (empiricalMean NormBase ω - empiricalMean NormCandidate ω -
        2 * (eps / ceBound X)) := by
      field_simp [ne_of_gt hB]
    _ ≤ ceBound X *
        (populationMean p NormBase - populationMean p NormCandidate) :=
      mul_le_mul_of_nonneg_left hω hB.le
    _ = ceBound X * populationMean p NormBase -
        ceBound X * populationMean p NormCandidate := by ring

/-- Для одной фиксированной линейной головы кросс-энтропия в середине отрезка
между двумя векторами параметров не превосходит среднего их кросс-энтропий на
концах. Запись с обратным скаляром — операция середины в EuclideanSpace.
Это нестрогая поточечная оценка лишь для указанных признаков. -/
theorem ceOneHot_mean_ceLogits_le {V : Type} [Fintype V] [Nonempty V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ)
    (w1 w2 : EuclideanSpace ℝ (Fin d)) (t : V) :
    Hagi.ceOneHot t (ceLogits X ((2 : ℝ)⁻¹ • (w1 + w2))) ≤
      (Hagi.ceOneHot t (ceLogits X w1) +
        Hagi.ceOneHot t (ceLogits X w2)) / 2 := by
  have hlogits : ceLogits X ((2 : ℝ)⁻¹ • (w1 + w2)) =
      (ceLogits X w1 + ceLogits X w2) / 2 := by
    change X *ᵥ ((2 : ℝ)⁻¹ • (w1.ofLp + w2.ofLp)) =
      (X *ᵥ w1.ofLp + X *ᵥ w2.ofLp) / 2
    rw [Matrix.mulVec_smul, Matrix.mulVec_add]
    ext v
    change (2 : ℝ)⁻¹ * ((X *ᵥ w1.ofLp) v + (X *ᵥ w2.ofLp) v) =
      ((X *ᵥ w1.ofLp) v + (X *ᵥ w2.ofLp) v) / 2
    ring
  rw [hlogits]
  exact Hagi.Core.ensemble_ce_le_mean t (ceLogits X w1) (ceLogits X w2)

/-- Равномерный конечный код, применённый к середине с обратным скаляром `2`,
имеет сырую CE, ограниченную средним на концах плюс явный штраф за
квантизацию. Оценка детерминированная и нестрогая. -/
theorem ceOneHot_decodeJoint_encodeJoint_mean_le_ceQuantPenalty
    {G : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w1 w2 : EuclideanSpace ℝ (Fin (5 * G))) (t : V)
    (k : DyadicScaleCode) :
    Hagi.ceOneHot t (ceLogits X
      (decodeJoint e (encodeJoint e ((2 : ℝ)⁻¹ • (w1 + w2)) (fun _ => k)))) ≤
      (Hagi.ceOneHot t (ceLogits X w1) +
        Hagi.ceOneHot t (ceLogits X w2)) / 2 +
      CEQuantized.ceQuantPenalty X ((2 : ℝ)⁻¹ • (w1 + w2)) (dyadicLevel k) := by
  have hparams :
      decodeJoint e (encodeJoint e ((2 : ℝ)⁻¹ • (w1 + w2)) (fun _ => k)) =
        CEQuantized.ternaryCEParameters (dyadicLevel k)
          ((2 : ℝ)⁻¹ • (w1 + w2)) := by
    rw [decodeJoint_encodeJoint]
    rfl
  rw [hparams]
  have hquant := CEQuantized.ceOneHot_ternary_le_ceQuantPenalty X t
    (dyadicLevel k) ((2 : ℝ)⁻¹ • (w1 + w2)) (dyadicLevel_pos k)
  have hmean := ceOneHot_mean_ceLogits_le X w1 w2 t
  exact hquant.trans (add_le_add hmean (le_refl _))

/-! ### Anytime-замена вакуозного юнион-баунда

Юнион-фактор `61965^G · exp(−2 n ε²)` растёт по G и делает
нижнюю доверительную границу отрицательной (вакуозной)
уже при умеренных G: юнион-баунд по всему декодированному
словарю непомерно платит за его мощность. Замена —
существующая time-uniform машина без юниона по словарю:
`Hagi.Unified.AnytimePACBayes.anytime_catoni` и
`Hagi.Unified.StitchingEProcess.stitching_eprocess_anytime`
(конфиденс 1−δ, НЕ зависит от G). Здесь формализована
честная часть: вакуозность юнион-баунда в его вакуозном
режиме и доминирование любой anytime-конфиденс 1−δ ∈ [0,1)
над ним. Эмпирические числа (0.1465 против n ≥ 1.13M) —
эмпирическая мотивация, не посылки и не утверждения. -/

/-- Именованный юнион-фактор фиксированного словаря:
мощность словаря × Hoeffding-затухание. -/
noncomputable def unionConfFactor (G n : ℕ) (eps : ℝ) : ℝ :=
  (61965 ^ G : ℕ) * Real.exp (-2 * (n : ℝ) * eps ^ 2)

/-- Вакуозный режим: юнион-фактор ≥ 1 делает нижнюю
доверительную границу `1 − фактор` неположительной —
юнион-баунд по словарю ничего не гарантирует. -/
theorem union_confidence_vacuous {G n : ℕ} {eps : ℝ}
    (hvac : (1 : ℝ) ≤ unionConfFactor G n eps) :
    1 - unionConfFactor G n eps ≤ 0 := by
  unfold unionConfFactor at hvac ⊢
  linarith

/-- В вакуозном режиме любая anytime-конфиденс
1 − δ ∈ [0, 1) доминирует юнион-баунд: time-uniform
граница (anytime_catoni / stitching_eprocess_anytime,
без юниона по словарю) строго лучше вакуозной. -/
theorem anytime_confidence_dominates_vacuous {G n : ℕ}
    {eps delta : ℝ} (_hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hvac : (1 : ℝ) ≤ unionConfFactor G n eps) :
    1 - unionConfFactor G n eps ≤ 1 - delta := by
  unfold unionConfFactor at hvac ⊢
  linarith

end Hagi.Model.CEHeldout

/-!
# Сырая уверенность кросс-энтропии и бюджеты выборки

Этот модуль лишь пересчитывает масштаб теоремы holdout при фиксированном
кодбуке из `Hagi.Model.CEHeldout`. Нормализованная loss — сырая `Hagi.ceOneHot`,
делённая на строго положительный `ceBound X`; каждый сырой вывод ниже
действительно содержит саму эту кросс-энтропию. Расчёт экспоненциального
бюджета идёт по сложившемуся шаблону `sample_size_adequate`, используя
тождества `Finset.mul_sum`, `Real.exp_le_exp`, `Real.exp_neg` и
`Real.exp_log` вместо ещё одного доказательства концентрации.

Вероятность — для свежих независимых конечных категориальных меток при
фиксированных признаках и фиксированном декодированном семействе. Достаточное
условие на выборку — не утверждение об оптимальности, развёртывании, обучении
или представительности внешних данных.
-/

set_option relaxedAutoImplicit false
set_option linter.style.openClassical false

open Finset Real

namespace Hagi.Model.CEConfidenceScale

open scoped Matrix
open Hagi.Model Hagi.Runtime
open Hagi.Probability Hagi.Probability.FiniteFamilyConfidence
open Hagi.Model.CEHeldout

/-- Средние по популяции перестановочны с умножением на произвольную
вещественную константу. Для этого алгебраического тождества не нужны
ни вероятностная посылка, ни предположение о ненулевой выборке. -/
alias populationMean_const_mul :=
  _root_.Hagi.Probability.FiniteFamilyConfidence.populationMean_const_mul

/-- Эмпирические средние перестановочны с умножением на произвольную
вещественную константу, в том числе при пустой конечной выборке. -/
alias empiricalMean_const_mul :=
  _root_.Hagi.Probability.FiniteFamilyConfidence.empiricalMean_const_mul

/-- Сравнение нормализованных средних влечёт соответствующее сравнение при
любом настоящем поточечно положительном пересчёте масштаба. Сырая loss —
явный аргумент, поэтому посылка не может молча подставить другую loss. -/
alias populationMean_le_empiricalMean_of_scale :=
  _root_.Hagi.Probability.FiniteFamilyConfidence.populationMean_le_empiricalMean_of_scale

/-- Нормализатор CE ненулевой в силу доказанной строгой положительности. -/
theorem ceBound_ne {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) : ceBound X ≠ 0 :=
  ne_of_gt (ceBound_pos X)

/-- Умножение реальной нормализованной совместной CE на её положительную
оценку в точности восстанавливает исходную loss `Hagi.ceOneHot`. -/
theorem ceBound_mul_joint_normalizedCE {G : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → DyadicScaleCode) (t : V) :
    ceBound X *
        (Hagi.ceOneHot t
          (ceLogits X (CEGroupedScale.jointParameters e w scales)) / ceBound X) =
      Hagi.ceOneHot t
        (ceLogits X (CEGroupedScale.jointParameters e w scales)) :=
  mul_div_cancel₀ _ (ceBound_ne X)

/-- Уверенность сырой совместной CE при заданном нормализованном отступе.
Событие `∀ scales` получается из `joint_upper_confidence` положительным
пересчётом масштаба и `prodPq_mono`; штраф юниона `61965 ^ G` не меняется. -/
theorem joint_raw_upper_confidence {G n : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - (61965 ^ G : ℕ) * Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤
      prodPq p (fun ω => ∀ scales : Fin G → DyadicScaleCode,
        populationMean p (fun _i t =>
          Hagi.ceOneHot t
            (ceLogits X (CEGroupedScale.jointParameters e w scales))) ≤
          empiricalMean (fun _i t =>
            Hagi.ceOneHot t
              (ceLogits X (CEGroupedScale.jointParameters e w scales))) ω +
            ceBound X * eps) := by
  classical
  refine le_trans (CEHeldout.joint_upper_confidence e X w p hp hn eps heps) ?_
  apply prodPq_mono p hp
  intro ω hω scales
  exact populationMean_le_empiricalMean_of_scale p
    (fun _i t =>
      Hagi.ceOneHot t
        (ceLogits X (CEGroupedScale.jointParameters e w scales)) / ceBound X)
    (fun _i t =>
      Hagi.ceOneHot t
        (ceLogits X (CEGroupedScale.jointParameters e w scales)))
    ω (ceBound X) eps (ceBound_pos X)
    (fun _i t => ceBound_mul_joint_normalizedCE e X w scales t) (hω scales)

/-- Точное преобразование между нормализованным и сырым бюджетами выборки.
Здесь `N` сохраняется внутри логарифма; юнион-фактор единицей не заменяется. -/
theorem sample_budget_normalized_eq_raw (N delta B eps : ℝ)
    (hB : B ≠ 0) (heps : eps ≠ 0) :
    Real.log (N / delta) / (2 * (eps / B) ^ 2) =
      B ^ 2 * Real.log (N / delta) / (2 * eps ^ 2) := by
  field_simp

/-- Достаточный нормализованный бюджет выборки влечёт полную экспоненциальную
оценку с юнион-фактором. Это аргумент `sample_size_adequate` с
произвольным положительным `N`, включая реальный `61965 ^ G`. -/
theorem mul_exp_neg_sq_le_of_sample_budget {n : ℕ} (N delta eps : ℝ)
    (hN : 0 < N) (hdelta : 0 < delta) (heps : 0 < eps)
    (hbudget : Real.log (N / delta) / (2 * eps ^ 2) ≤ (n : ℝ)) :
    N * Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤ delta := by
  have hratio : 0 < N / delta := div_pos hN hdelta
  have hden : 0 < (2 : ℝ) * eps ^ 2 := by positivity
  have hlog : Real.log (N / delta) ≤ 2 * (n : ℝ) * eps ^ 2 := by
    have h := (div_le_iff₀ hden).mp hbudget
    calc
      Real.log (N / delta) ≤ (n : ℝ) * (2 * eps ^ 2) := h
      _ = 2 * (n : ℝ) * eps ^ 2 := by ring
  have hanti : Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤
      Real.exp (-Real.log (N / delta)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp (-Real.log (N / delta)) = delta / N := by
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp
  rw [hexp] at hanti
  have hmul := mul_le_mul_of_nonneg_left hanti hN.le
  have hcancel : N * (delta / N) = delta := by field_simp
  rw [hcancel] at hmul
  exact hmul

/-- Ориентированная на дельту уверенность сырой совместной CE. Сырое отступ
`eps` ровно соответствует нормализованному отступу `eps / ceBound X`,
и заявленный сырой бюджет — ровно нормализованный бюджет при нём. -/
theorem joint_raw_upper_confidence_delta {G n : ℕ} {V : Type}
    [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hbudget : (ceBound X) ^ 2 *
        Real.log ((61965 ^ G : ℕ) / delta) / (2 * eps ^ 2) ≤ (n : ℝ)) :
    1 - delta ≤
      prodPq p (fun ω => ∀ scales : Fin G → DyadicScaleCode,
        populationMean p (fun _i t =>
          Hagi.ceOneHot t
            (ceLogits X (CEGroupedScale.jointParameters e w scales))) ≤
          empiricalMean (fun _i t =>
            Hagi.ceOneHot t
              (ceLogits X (CEGroupedScale.jointParameters e w scales))) ω + eps) := by
  classical
  have hB : 0 < ceBound X := ceBound_pos X
  have hN : 0 < ((61965 ^ G : ℕ) : ℝ) := by positivity
  have hN1Nat : 1 ≤ 61965 ^ G := by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hN1 : (1 : ℝ) ≤ ((61965 ^ G : ℕ) : ℝ) := by exact_mod_cast hN1Nat
  have _hlog_nonneg : 0 ≤ Real.log (((61965 ^ G : ℕ) : ℝ) / delta) :=
    Real.log_nonneg ((le_div_iff₀ hdelta).mpr (by nlinarith))
  have hnormalizedBudget :
      Real.log (((61965 ^ G : ℕ) : ℝ) / delta) /
          (2 * (eps / ceBound X) ^ 2) ≤ (n : ℝ) := by
    rw [sample_budget_normalized_eq_raw _ _ _ _
      (ceBound_ne X) (ne_of_gt heps)]
    exact hbudget
  have hexp : ((61965 ^ G : ℕ) : ℝ) *
      Real.exp (-2 * (n : ℝ) * (eps / ceBound X) ^ 2) ≤ delta :=
    mul_exp_neg_sq_le_of_sample_budget _ _ _ hN hdelta
      (div_pos heps hB) hnormalizedBudget
  have hconfidence := CEHeldout.joint_upper_confidence e X w p hp hn
    (eps / ceBound X) (div_pos heps hB)
  refine le_trans (le_trans (sub_le_sub_left hexp 1) hconfidence) ?_
  apply prodPq_mono p hp
  intro ω hω scales
  have h := populationMean_le_empiricalMean_of_scale p
    (fun _i t =>
      Hagi.ceOneHot t
        (ceLogits X (CEGroupedScale.jointParameters e w scales)) / ceBound X)
    (fun _i t =>
      Hagi.ceOneHot t
        (ceLogits X (CEGroupedScale.jointParameters e w scales)))
    ω (ceBound X) (eps / ceBound X) hB
    (fun _i t => ceBound_mul_joint_normalizedCE e X w scales t) (hω scales)
  simpa only [mul_div_cancel₀ eps (ceBound_ne X)] using h

/-! ## Численная проверка на существующем невырожденном конечном произведении

`twoModelLoss` — сложившийся loss на единичном интервале по двум
неконстантным меткам. Умножение на два и сырой отступ `2 * (1 / 2)`
не меняют нормализованное сравнение. Точная масса хорошего события —
`15 / 16`; это не доказательство, приписывающее нулевую массу плохой
всенулевой выборке. -/

/-- Точная невырожденная вероятность после численной нормализации масштаба
и отступа по `B = 2`. -/
theorem twoModel_scaled_probability :
    prodPq twoModelP (fun ω => ∀ m,
      populationMean twoModelP (fun i v => 2 * twoModelLoss m i v) ≤
        empiricalMean (fun i v => 2 * twoModelLoss m i v) ω + 2 * (1 / 2)) =
      15 / 16 := by
  classical
  calc
    prodPq twoModelP (fun ω => ∀ m,
        populationMean twoModelP (fun i v => 2 * twoModelLoss m i v) ≤
          empiricalMean (fun i v => 2 * twoModelLoss m i v) ω + 2 * (1 / 2)) =
        prodPq twoModelP twoModelGood := by
      apply prodPq_iff
      intro ω
      unfold twoModelGood
      constructor
      · intro h m
        have hm := h m
        rw [populationMean_const_mul, empiricalMean_const_mul] at hm
        linarith
      · intro h m
        exact populationMean_le_empiricalMean_of_scale twoModelP
          (twoModelLoss m) (fun i v => 2 * twoModelLoss m i v) ω 2 (1 / 2)
          (by norm_num) (fun _i _v => rfl) (h m)
    _ = 15 / 16 := twoModelGood_probability

/-- Численная уверенность юнион-баунда строго положительна и одновременно
сертифицирована точной вероятностью масштабированного события. -/
theorem twoModel_scaled_confidence :
    0 < 1 - 2 * Real.exp (-1) ∧
      1 - 2 * Real.exp (-1) ≤
        prodPq twoModelP (fun ω => ∀ m,
          populationMean twoModelP (fun i v => 2 * twoModelLoss m i v) ≤
            empiricalMean (fun i v => 2 * twoModelLoss m i v) ω + 2 * (1 / 2)) := by
  constructor
  · exact twoModel_confidence_pos
  · rw [twoModel_scaled_probability]
    exact twoModel_confidence.trans_eq twoModelGood_probability

/-- Ориентированная на дельту нижняя уверенность сырой CE после
выборочно-адаптивного выбора внутри фиксированного декодированного кодбука.
Сырой бюджет выборки учитывает полный фактор `2 * 61965 ^ G`; хорошее событие —
ровно родительское событие сырого выбора, без пересчёта масштаба и доп. юнион-баунда. -/
theorem codebook_raw_selected_population_mean_gap_lower_confidence_delta {G n : ℕ}
    {V : Type} [Fintype V] [Nonempty V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps)
    (delta : ℝ) (hdelta : 0 < delta)
    (hbudget : ceBound X ^ 2 *
        Real.log ((2 * (61965 ^ G : ℕ) : ℝ) / delta) /
          (2 * eps ^ 2) ≤ (n : ℝ))
    (baseline candidate : (Fin n → V) → JointCode G) :
    1 - delta ≤
      prodPq p (fun ω =>
        empiricalMean (fun _i t =>
          Hagi.ceOneHot t (ceLogits X (decodeJoint e (baseline ω)))) ω -
        empiricalMean (fun _i t =>
          Hagi.ceOneHot t (ceLogits X (decodeJoint e (candidate ω)))) ω - 2 * eps ≤
          populationMean p (fun _i t =>
            Hagi.ceOneHot t (ceLogits X (decodeJoint e (baseline ω)))) -
          populationMean p (fun _i t =>
            Hagi.ceOneHot t (ceLogits X (decodeJoint e (candidate ω))))) := by
  have hB : 0 < ceBound X := ceBound_pos X
  have hN : 0 < (2 * (61965 ^ G : ℕ) : ℝ) := by positivity
  have hnormalizedBudget :
      Real.log ((2 * (61965 ^ G : ℕ) : ℝ) / delta) /
          (2 * (eps / ceBound X) ^ 2) ≤ (n : ℝ) := by
    rw [sample_budget_normalized_eq_raw _ _ _ _
      (ceBound_ne X) (ne_of_gt heps)]
    exact hbudget
  have hexp : (2 * (61965 ^ G : ℕ) : ℝ) *
      Real.exp (-2 * (n : ℝ) * (eps / ceBound X) ^ 2) ≤ delta :=
    mul_exp_neg_sq_le_of_sample_budget _ _ _ hN hdelta
      (div_pos heps hB) hnormalizedBudget
  exact le_trans (sub_le_sub_left hexp 1)
    (CEHeldout.codebook_raw_selected_population_mean_gap_lower_confidence
      e X p hp hn eps heps baseline candidate)

end Hagi.Model.CEConfidenceScale
