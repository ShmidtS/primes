/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# IdealModel — оси бюджета и доминирование

«Идеальная модель при бюджете» формулируется как недоминируемость по осям
(качество, риск, байты; в `IdealModel4` — ещё FLOPs). Здесь только определения:
`Axes`, `Dominates`, `Pareto`. Раньше здесь стояли три леммы и `GuaranteeClass`,
которые лишь повторяли определение `Pareto` в посылке; они удалены — содержательное
утверждение о существовании Парето-точки доказано один раз, в
`IdealModel4.designopt_rank_is_pareto4`; общие случаи — `exists_pareto_finite` (конечный
класс, `P2-373`) и `exists_pareto_compact`/`exists_pareto_of_compactSpace` (компактный класс,
Вейерштрасс, `P2-374`).
-/

namespace Hagi.Unified.IdealModel

variable {S : Type*}

/-- Три оси бюджета: целевая функция, затраченный риск, байты экспорта. -/
structure Axes (S : Type*) where
  obj : S → ℝ
  risk : S → ℝ
  bytes : S → ℝ

/-- `Q` доминирует `P`: не хуже по всем осям и строго лучше хотя бы по одной. -/
def Dominates (ax : Axes S) (P Q : S) : Prop :=
  ax.obj Q ≤ ax.obj P ∧ ax.risk Q ≤ ax.risk P ∧ ax.bytes Q ≤ ax.bytes P
    ∧ (ax.obj Q < ax.obj P ∨ ax.risk Q < ax.risk P ∨ ax.bytes Q < ax.bytes P)

/-- Парето-точка относительно осей: никто не доминирует. -/
def Pareto (ax : Axes S) (P : S) : Prop := ∀ Q : S, ¬ Dominates ax P Q


/-! ## Свойства доминирования
/-- **Бесплатное усечение доминирует**: если качество и риск равны, а объём строго меньше, то
Доминирование **иррефлексивно** (`not_dominates_self`) и **транзитивно** (`dominates_trans`), но
**не является полным порядком** (`not_total_order`): существуют несравнимые точки. Последнее и есть
причина, по которой выбор между качеством и объёмом есть **решение**, а не следствие — на этом
стоит P2-174.
-/

    вариант `Q` Парето-доминирует `P`. Это формальная запись измеренного факта: усечение защищённых
    базисов (`docs/THEORY-BOOK.md` P2-213, P2-218) не меняет CE на инференсе, но уменьшает объём
    (`0.65 → 0.25` даёт `−1.478` МБ), то есть является **строгим улучшением**, а не компромиссом. -/
theorem dominates_of_free_truncation (ax : Axes S) {P Q : S}
    (hobj : ax.obj Q = ax.obj P) (hrisk : ax.risk Q = ax.risk P) (hb : ax.bytes Q < ax.bytes P) :
    Dominates ax P Q := by
  refine ⟨by rw [hobj], by rw [hrisk], le_of_lt hb, ?_⟩
  exact Or.inr (Or.inr hb)


/-- **Доминирование иррефлексивно**: точка не доминирует сама себя. -/
theorem not_dominates_self (ax : Axes S) (P : S) : ¬ Dominates ax P P := by
  unfold Dominates
  intro h
  obtain ⟨_, _, _, h | h | h⟩ := h <;> linarith

/-- **Доминирование транзитивно.** -/
theorem dominates_trans (ax : Axes S) {P Q R : S}
    (h1 : Dominates ax P Q) (h2 : Dominates ax Q R) : Dominates ax P R := by
  unfold Dominates at *
  obtain ⟨a1, b1, c1, _⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  refine ⟨le_trans a2 a1, le_trans b2 b1, le_trans c2 c1, ?_⟩
  rcases d2 with d2 | d2 | d2
  · exact Or.inl (lt_of_lt_of_le d2 a1)
  · exact Or.inr (Or.inl (lt_of_lt_of_le d2 b1))
  · exact Or.inr (Or.inr (lt_of_lt_of_le d2 c1))

/-- **Доминирование не является полным порядком**: есть несравнимые точки, поэтому выбор между
    осями (качество / риск / объём) — решение, а не следствие. -/
theorem not_total_order :
    ∃ (ax : Axes (Fin 2)), ¬ Dominates ax 0 1 ∧ ¬ Dominates ax 1 0 := by
  refine ⟨⟨fun i => if i = 0 then (0:ℝ) else 1,
           fun _ => 0, fun i => if i = 0 then (1:ℝ) else 0⟩, ?_, ?_⟩
  · unfold Dominates; simp
  · unfold Dominates; simp


/-- **Минимизатор положительно-взвешенной суммы осей — Парето-точка.**
    Если `P` минимизирует `w1·obj + w2·risk + w3·bytes` с `w_i > 0`, то `P` не доминируем:
    доминирование `Q` строго уменьшает взвешенную сумму (одна ось строго лучше, веса > 0).
    Форма потерь произвольна — это выход за модель `a/m + b/n` (`P2-370`).
    Внимание: теорема верна для КОНЕЧНОГО либо компактного класса (см. `exists_pareto_finite`). -/
theorem weighted_sum_min_is_pareto {S : Type*} (ax : Axes S)
    (w1 w2 w3 : ℝ) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (P : S)
    (hmin : ∀ Q : S, w1 * ax.obj P + w2 * ax.risk P + w3 * ax.bytes P
      ≤ w1 * ax.obj Q + w2 * ax.risk Q + w3 * ax.bytes Q) : Pareto ax P := by
  intro Q hdom
  rcases hdom with ⟨h1, h2, h3, hlt⟩
  have ha : w1 * ax.obj Q ≤ w1 * ax.obj P := mul_le_mul_of_nonneg_left h1 hw1.le
  have hb : w2 * ax.risk Q ≤ w2 * ax.risk P := mul_le_mul_of_nonneg_left h2 hw2.le
  have hc : w3 * ax.bytes Q ≤ w3 * ax.bytes P := mul_le_mul_of_nonneg_left h3 hw3.le
  have hw : w1 * ax.obj Q + w2 * ax.risk Q + w3 * ax.bytes Q
      < w1 * ax.obj P + w2 * ax.risk P + w3 * ax.bytes P := by
    rcases hlt with h | h | h
    · have hs : w1 * ax.obj Q < w1 * ax.obj P := mul_lt_mul_of_pos_left h hw1
      exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hs hb) hc
    · have hs : w2 * ax.risk Q < w2 * ax.risk P := mul_lt_mul_of_pos_left h hw2
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt ha hs) hc
    · have hs : w3 * ax.bytes Q < w3 * ax.bytes P := mul_lt_mul_of_pos_left h hw3
      exact add_lt_add_of_le_of_lt (add_le_add ha hb) hs
  exact not_lt.2 (hmin Q) hw

/-- **В конечном непустом классе гарантий Парето-точка существует** — для любых осей
    (`obj`, `risk`, `bytes`) и любой формы потерь. Доказательство: минимум суммы
    `obj + risk + bytes` по конечному `S` (это `weighted_sum_min_is_pareto` с `w = 1`).
    Это закрывает «существование Парето-точки вне модели `a/m + b/n`» для КОНЕЧНЫХ
    классов (P2-370); для бесконечных классов нужна компактность/непрерывность — открыто. -/
theorem exists_pareto_finite {S : Type*} [Fintype S] [Nonempty S] (ax : Axes S) :
    ∃ P : S, Pareto ax P := by
  obtain ⟨P, _, hP⟩ := Finset.exists_min_image Finset.univ
    (fun x => ax.obj x + ax.risk x + ax.bytes x) Finset.univ_nonempty
  refine ⟨P, weighted_sum_min_is_pareto ax 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) P ?_⟩
  intro Q
  have := hP Q (Finset.mem_univ Q)
  linarith



/-- **Существование Парето-точки для КОМПАКТНОГО класса (Вейерштрасс).**
    Если класс `K` в топологическом пространстве компактен и непуст, а оси непрерывны,
    то в `K` есть Парето-точка: непрерывная сумма `obj + risk + bytes` достигает минимума
    на `K` (`IsCompact.exists_isMinOn`), и минимум не доминируем. Конечность не требуется —
    это закрывает бесконечную половину пункта P2-370. -/
theorem exists_pareto_compact {X : Type*} [TopologicalSpace X] (K : Set X) (hK : IsCompact K)
    (hne : K.Nonempty) (ax : Axes X) (hobj : Continuous ax.obj) (hrisk : Continuous ax.risk)
    (hbytes : Continuous ax.bytes) :
    ∃ P ∈ K, ∀ Q ∈ K, ¬ Dominates ax P Q := by
  have hF : Continuous (fun x : X => ax.obj x + ax.risk x + ax.bytes x) :=
    (hobj.add hrisk).add hbytes
  obtain ⟨P, hPK, hPmin⟩ := hK.exists_isMinOn hne hF.continuousOn
  refine ⟨P, hPK, ?_⟩
  intro Q hQK hdom
  rcases hdom with ⟨h1, h2, h3, hlt⟩
  have hle : ax.obj P + ax.risk P + ax.bytes P
      ≤ ax.obj Q + ax.risk Q + ax.bytes Q := hPmin hQK
  have hlt' : ax.obj Q + ax.risk Q + ax.bytes Q
      < ax.obj P + ax.risk P + ax.bytes P := by
    rcases hlt with h | h | h
    · exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le h h2) h3
    · exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 h) h3
    · exact add_lt_add_of_le_of_lt (add_le_add h1 h2) h
  exact not_lt.2 hle hlt'

/-- **Парето-точка в компактном пространстве** (= предыдущая теорема при `K = univ`). -/
theorem exists_pareto_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (ax : Axes X) (hobj : Continuous ax.obj) (hrisk : Continuous ax.risk)
    (hbytes : Continuous ax.bytes) : ∃ P : X, Pareto ax P := by
  obtain ⟨P, _, hP⟩ := exists_pareto_compact (Set.univ : Set X) isCompact_univ Set.univ_nonempty
    ax hobj hrisk hbytes
  exact ⟨P, fun Q => hP Q (Set.mem_univ Q)⟩



/-- **Острота компактности: без неё Парето-точки может не быть.** На классе `S = ℝ`
    оси `obj x = x`, `risk = 0`, `bytes = 0` непрерывны, но для любой точки `P` точка
    `P − 1` доминирует `P` (`obj` строго меньше, остальные не хуже) — Парето-точки нет
    ни одной. Значит одной непрерывности осей (без компактности) недостаточно для
    `exists_pareto_compact`; некомпактный случай — граница применимости P2-374. -/
theorem no_pareto_noncompact :
    ∃ ax : Axes ℝ, ∀ P : ℝ, ¬ Pareto ax P := by
  refine ⟨⟨fun x => x, fun _ => 0, fun _ => 0⟩, ?_⟩
  intro P hP
  apply hP (P - 1)
  refine ⟨by simp, by simp, by simp, ?_⟩
  left
  simp




/-- **Невыпуклый («зубчатый») класс из трёх точек.** Оси: `A = (0, 2, 0)`, `B = (2, 0, 0)`,
    `P = (1, 1.6, 0)`; `P` лежит НАД хордой `AB` по сумме осей (`2.6 > 2`). -/
noncomputable def dentAxes : Axes (Fin 3) :=
  { obj := fun i => if i.val = 0 then (0 : ℝ) else if i.val = 1 then 2 else 1
    risk := fun i => if i.val = 0 then (2 : ℝ) else if i.val = 1 then 0 else 16 / 10
    bytes := fun _ => (0 : ℝ) }

/-- **`P` — Парето-точка**: ни `A`, ни `B` не доминируют `P` (у каждого одна ось хуже). -/
theorem dent_pareto : Pareto dentAxes 2 := by
  intro Q hdom
  rcases hdom with ⟨h1, h2, h3, hlt⟩
  fin_cases Q
  · norm_num [dentAxes] at h2
  · norm_num [dentAxes] at h1
  · norm_num [dentAxes] at hlt

/-- **Но `P` не минимизирует НИ ОДНУ положительно-взвешенную сумму осей** (неподдерживаемая
    Парето-точка): для любых `w > 0` либо `A`, либо `B` строго меньше по взвешенной сумме
    (`2w₂ < w₁+1.6w₂` при `w₁ ≤ 0.4w₂`, иначе `2w₁ < w₁+1.6w₂`). Следствие: скаляризация
    (минимум взвешенной суммы, как в `exists_pareto_finite`) находит Парето-точки, но НЕ все -
    в невыпуклом классе есть не поддерживаемые ею. -/
theorem dent_weighted_not_min (w1 w2 w3 : ℝ) (h1 : 0 < w1) (_h2 : 0 < w2) (_h3 : 0 < w3) :
    ∃ Q : Fin 3,
      w1 * dentAxes.obj Q + w2 * dentAxes.risk Q + w3 * dentAxes.bytes Q
        < w1 * dentAxes.obj 2 + w2 * dentAxes.risk 2 + w3 * dentAxes.bytes 2 := by
  by_cases hc : w1 ≤ 0.4 * w2
  · refine ⟨1, ?_⟩
    simp [dentAxes]
    nlinarith [h1, _h2]
  · refine ⟨0, ?_⟩
    simp [dentAxes]
    nlinarith [h1, _h2]

/-- **Ключевая арифметика весов:** при `d > 0` и `ε = d/(2·(1+|r|+|b|))` имеем
    `d + ε·(r+b) > 0`: `ε·|r+b| ≤ ε·(|r|+|b|) < d/2`. -/
lemma pos_of_eps (d r b : ℝ) (hd : 0 < d) :
    0 < d + (d / (2 * (1 + |r| + |b|))) * (r + b) := by
  have hS : 0 ≤ |r| + |b| := by positivity
  have hrb : |r + b| ≤ |r| + |b| := abs_add_le r b
  have h1 : 0 < 1 + |r| + |b| := by linarith
  have hε0 : 0 < d / (2 * (1 + |r| + |b|)) := by positivity
  have hεS : (d / (2 * (1 + |r| + |b|))) * (|r| + |b|) < d / 2 := by
    have hstep : (d / (2 * (1 + |r| + |b|))) * (|r| + |b|)
        < (d / (2 * (1 + |r| + |b|))) * (1 + |r| + |b|) :=
      mul_lt_mul_of_pos_left (by linarith) hε0
    have heq : (d / (2 * (1 + |r| + |b|))) * (1 + |r| + |b|) = d / 2 := by
      have hne : (1 : ℝ) + |r| + |b| ≠ 0 := by linarith
      field_simp
    linarith
  have hlo : -(|r| + |b|) ≤ r + b := by
    have := abs_le.mp hrb
    linarith
  have h2 := mul_le_mul_of_nonneg_left hlo hε0.le
  linarith

/-- **Класс из двух точек: Парето-точка поддерживается скаляризацией.** Если оси различают
    `A` и `B` и `B` не доминирует `A` (`¬ Dominates ax A B`), то есть положительный вектор
    весов `w` с `w·A < w·B`: вес 1 на оси, где `A` строго лучше, и `ε` на остальных.
    Контраст с `dent_weighted_not_min` (P2-378): в классе из ТРЁХ точек это уже неверно -
    граница поддерживаемости начинается с трёх точек. -/
theorem two_point_supported {X : Type*} (ax : Axes X) (A B : X)
    (hne : ax.obj A ≠ ax.obj B ∨ ax.risk A ≠ ax.risk B ∨ ax.bytes A ≠ ax.bytes B)
    (hAB : ¬ Dominates ax A B) :
    ∃ w1 w2 w3 : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧
      w1 * ax.obj A + w2 * ax.risk A + w3 * ax.bytes A
        < w1 * ax.obj B + w2 * ax.risk B + w3 * ax.bytes B := by
  have hex : ax.obj A < ax.obj B ∨ ax.risk A < ax.risk B ∨ ax.bytes A < ax.bytes B := by
    by_contra h
    push Not at h
    refine hAB ?_
    rcases h with ⟨h1, h2, h3⟩
    have hstrict : ax.obj B < ax.obj A ∨ ax.risk B < ax.risk A ∨ ax.bytes B < ax.bytes A := by
      rcases hne with h | h | h
      · left; exact lt_of_le_of_ne h1 (Ne.symm h)
      · right; left; exact lt_of_le_of_ne h2 (Ne.symm h)
      · right; right; exact lt_of_le_of_ne h3 (Ne.symm h)
    exact ⟨h1, h2, h3, hstrict⟩
  rcases hex with h | h | h
  · set e := (ax.obj B - ax.obj A)
      / (2 * (1 + |ax.risk B - ax.risk A| + |ax.bytes B - ax.bytes A|)) with he
    refine ⟨1, e, e, ?_, ?_, ?_, ?_⟩
    · norm_num
    · rw [he]; positivity
    · rw [he]; positivity
    · have k := pos_of_eps (ax.obj B - ax.obj A) (ax.risk B - ax.risk A)
        (ax.bytes B - ax.bytes A) (by linarith)
      rw [← he] at k
      linarith
  · set e := (ax.risk B - ax.risk A)
      / (2 * (1 + |ax.obj B - ax.obj A| + |ax.bytes B - ax.bytes A|)) with he
    refine ⟨e, 1, e, ?_, ?_, ?_, ?_⟩
    · rw [he]; positivity
    · norm_num
    · rw [he]; positivity
    · have k := pos_of_eps (ax.risk B - ax.risk A) (ax.obj B - ax.obj A)
        (ax.bytes B - ax.bytes A) (by linarith)
      rw [← he] at k
      linarith
  · set e := (ax.bytes B - ax.bytes A)
      / (2 * (1 + |ax.obj B - ax.obj A| + |ax.risk B - ax.risk A|)) with he
    refine ⟨e, e, 1, ?_, ?_, ?_, ?_⟩
    · rw [he]; positivity
    · rw [he]; positivity
    · norm_num
    · have k := pos_of_eps (ax.bytes B - ax.bytes A) (ax.obj B - ax.obj A)
        (ax.risk B - ax.risk A) (by linarith)
      rw [← he] at k
      linarith


/-- **Оси «идеальной модели» на тройках (цель, риск, байты) ∈ ℝ³** — координатные проекции. -/
noncomputable def tripleAxes : Axes (ℝ × ℝ × ℝ) where
  obj := fun p => p.1
  risk := fun p => p.2.1
  bytes := fun p => p.2.2

/-- **Идеальная модель существует, если достижимое множество по осям компактно.**
    Специализация `exists_pareto_compact` (P2-374) на оси-проекции ℝ³: если множество
    достижимых троек `K ⊆ (цель, риск, байты)` компактно и непусто, то в `K` есть
    недоминируемая точка (`Dominates tripleAxes`). Непрерывность осей — проекций — тривиальна. -/
theorem ideal_model_exists_compact (K : Set (ℝ × ℝ × ℝ)) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ P ∈ K, ∀ Q ∈ K, ¬ Dominates tripleAxes P Q := by
  refine exists_pareto_compact K hK hne tripleAxes ?_ ?_ ?_
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

end Hagi.Unified.IdealModel
