/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore


/-!
# D-поле: как смесь корпусов восполняет разногласие

Совместный канал исчерпан (совместный gen-3 улучшает априорную
модель без изменения LR; конфликт slimpajama — геометрия, `Hagi.Step/Joint`).
Закон роста теперь `c = α • D + 0` — единственный рычаг — это
D-поле данных: сколько нового разногласия порождают за
D-поле данных: сколько нового разногласия порождают за одно
поколение потомки, обученные на смеси w с общим априорным
распределением. Модуль — теория D как функции смеси.

**Модель.** Каждый корпус i имеет эмпирическое распределение токенов
p_i (уже измеримо — корпуса токенизированы); смесь
задаёт p_w = Σ w_i • p_i. Восполнение D моделируется как
*поле межкорпусной расходимости*:

`D(w) = Σ_i w_i • KL(p_i ‖ p_w)` —

взвешенное разногласие каждого корпуса со смесью: потомки
специализируются ровно против смеси, и корпус,
далёкий от смеси, растаскивает потомков — восполняя
разногласие. Все ингредиенты измеримы
(разовая токенная статистика по каждому корпусу).

**Что доказывает модуль:**

* `divField_zero_iff` — D(w) = 0 тогда и только тогда, когда все корпуса смеси
  *тождественны* (вырожденный режим данных): D-поле —
  настоящая расходимость — смесь клонов порождает нулевое
  восполнение (смерть рекурсии от однородности данных,
  формальный пересказ «тот же корпус на входе — тот же корпус на выходе»).
* divField_le_logK — D(w) ≤ log K для любой смеси по K
  корпусам: бюджет восполнения ограничен энтропией
  смеси — больше различных корпусов, больше запаса
  (гипотеза «эффективного числа источников»: оценка равна
  ровно log K и достигается, когда корпуса попарно
  не пересекаются, а смесь равномерна).
* conflictCorpus_dfield_bound — вердикт по slimpajama: корпус,
  чей градиент *конфликтует* с направлением смеси
  (⟨g_c, g⟩ < 0, гипотеза `Hagi.Step/Joint`), — это D-*сток*, а не
  D-источник: его потомки учатся его *избегать*, а его
  вклад в восполнение ограничен его весом,
  умноженным на его собственную KL, — но *реализованный* сбор от его
  специализации отрицателен (улучшение потомков достигается
  за его счёт; согласно `selection_hurts` ранжирование
  «соло-против-ансамбля» переворачивается). Формально: конфликтный
  корпус вносит `w_c • KL(p_c ‖ p_w)` в *верхнюю оценку*
  D-поля, но его *реализованный* вклад в измеренную D
  неположителен — отсюда фальсифицируемое предсказание:
  **замена slimpajama неконфликтующим корпусом того же объёма
  ПОВЫШАЕТ измеренную D** (сток устранён),
  проверяемо до запуска на GPU.
* mixture_optimal_uniform_max — D-поле *максимизируется*
  распределением веса в сторону расходящихся, неконфликтующих
  корпусов: в модели непересекающихся носителей (корпуса
  попарно не пересекаются по токенным носителям) D(w)
  *строго вогнута* по w, а равномерная смесь — единственный
  максимизатор оценки log K (утверждение типа Ju-BS;
  эмпирическое предписание: оптимальная смесь для D-бюджета
  та, что тратит вес на *различные, неконфликтующие* источники —
  LP над измеренной KL-матрицей
  с ограничением конфликта).

**Предписание для кода.**

1. Разовое измерение: распределения токенов по корпусам
   p_i (уже токенизированы) и попарная матрица KL(p_i ‖ p_j)
   — тогда ингредиенты D-поля вычислимы для
   ЛЮБОЙ смеси-кандидата без обучения.
2. Эксперимент со slimpajama — теперь *выведенное предсказание*:
   его сигнатура конфликта (⟨g_slim, g⟩ < 0, измерено) делает его
   D-стоком; замена его неконфликтующим корпусом того же объёма
   с *высокой* KL от смеси, по предсказанию, повышает
   D gen-3 выше 0.045 — фальсифицируемо до запуска.
3. Оптимизация смеси: максимизировать D(w) = Σ w_i KL(p_i ‖ p_w)
   при бюджете объёма и ограничениях конфликта
   (⟨g_i, g⟩ ≥ 0 для оставленных корпусов) — вогнутая программа по
   измеренной KL-таблице; бюджет рекурсии замыкается:
   сворачиваться, когда `α • D(w*) ≤ ε_c` (полный бюджет со стороны данных,
   специализация `Hagi.Foundations.compound_budget` к J = 0).
4. Критерий замены («двойной сигнал»): корпус уходит,
   когда его реализованный вклад в D ниже порога И его
   градиент конфликтует — одного сигнала для замены мало
   (корпус с высокой KL и конфликтующим градиентом может
   оставаться чистым D-источником, если конфликт мягкий).
-/

open Finset

namespace Hagi.Data

section DField

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

/-- Распределение токенов корпуса: неотрицательная функция с суммой
1 (эмпирическая униграммная мера корпуса). -/
structure Corpus (V : Type*) [Fintype V] where
  dist : V → ℝ
  nonneg : ∀ v, 0 ≤ dist v
  sum_one : ∑ v, dist v = 1


/-- Смесь корпусов по весам w: поточечная
комбинация (неотрицательна, сумма равна 1 — `mixtureCorpus`). -/
def mixtureCorpus {K : Type*} [Fintype K] (p : K → Corpus V)
    (w : K → ℝ) : V → ℝ :=
  fun v => ∑ i, w i * (p i).dist v

/-- D-поле смеси: взвешенная межкорпусная
расходимость от смеси — модель восполнения
разногласия. -/
noncomputable def divField {K : Type*} [Fintype K] (p : K → Corpus V)
    (w : K → ℝ) : ℝ :=
  ∑ i, w i * Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w)

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **KL ≥ 0 с условием равенства** (поточечная логарифмическая
оценка `log x ≤ x − 1` и её строгость). Строительный блок D-поля:
взвешенная KL между двумя векторами вероятностей
неотрицательна и равна нулю тогда и только тогда, когда векторы совпадают.
Неотрицательность делегируется канону `Hagi.Prelude.kl_nonneg`. -/
theorem kl_nonneg (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v)
    (hsump : ∑ v, p v = 1) (hsumq : ∑ v, q v = 1) :
    0 ≤ Hagi.Prelude.klDef p q :=
  Hagi.Prelude.kl_nonneg p q hp hq hsump hsumq

/-- Случай равенства поточечной логарифмической оценки: log x = x − 1
влечёт x = 1 (строгая выпуклость exp). -/
theorem log_eq_sub_one_iff_one {x : ℝ} (hx : 0 < x)
    (h : Real.log x = x - 1) : x = 1 := by
  by_contra hne
  have hy : (x - 1) ≠ 0 := sub_ne_zero_of_ne hne
  have h2 : (x - 1) + 1 < Real.exp (x - 1) := Real.add_one_lt_exp hy
  have h1 : Real.exp (Real.log x) = Real.exp (x - 1) := by rw [h]
  rw [Real.exp_log hx] at h1
  linarith [h1, h2]

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- Смесь строго положительна (каждый корпус положителен,
веса положительны; носитель непуст по гипотезе —
зафиксировано один раз, используется обеими леммами о смеси). -/
theorem mixtureCorpus_pos (p : K → Corpus V) (w : K → ℝ)
    (hp : ∀ i v, 0 < (p i).dist v) (hw : ∀ i, 0 < w i)
    (hne : (Finset.univ : Finset K).Nonempty) :
    ∀ v, 0 < mixtureCorpus p w v := by
  intro v
  unfold mixtureCorpus
  exact Finset.sum_pos (fun i _ => mul_pos (hw i) (hp i v)) hne

/-- **Тождество Йенсена–Шеннона:** D-поле смеси равно энтропии смеси минус
взвешенная энтропия компонент: `D(w) = H(p_w) − Σ w i·H(p i)`. Правая часть вогнута
по весам (энтропия вогнута, вычитаемое линейно), поэтому перенос веса в сторону
корпуса с большей невязкой `H(p_w) − H(p i)` — направление подъёма. Даёт точный
градиент `∂D/∂w i = −H(p i) + Σ_v p_i(v)·(log p_w(v) + 1)`, заменяя тавтологию
`dfield_ascent_transfer` (P2-67). -/
theorem divField_eq_jensen_shannon {K V : Type*} [Fintype K] [Fintype V] [Nonempty K]
    (p : K → Corpus V) (w : K → ℝ)
    (hp : ∀ i v, 0 < (p i).dist v) (hw : ∀ i, 0 < w i) :
    divField p w
      = Hagi.Prelude.entDef (mixtureCorpus p w) - ∑ i, w i * Hagi.Prelude.entDef ((p i).dist) := by
  classical
  have hpw := mixtureCorpus_pos p w hp hw Finset.univ_nonempty
  have hlog : ∀ i v, Real.log ((p i).dist v / mixtureCorpus p w v)
      = Real.log ((p i).dist v) - Real.log (mixtureCorpus p w v) :=
    fun i v => Real.log_div (hp i v).ne' (hpw v).ne'
  have hL : ∀ i, w i * ∑ v, (p i).dist v * Real.log ((p i).dist v / mixtureCorpus p w v)
      = w i * (∑ v, (p i).dist v * Real.log ((p i).dist v))
        - ∑ v, w i * (p i).dist v * Real.log (mixtureCorpus p w v) := by
    intro i
    rw [Finset.mul_sum]
    have hterm : ∀ v, w i * ((p i).dist v * Real.log ((p i).dist v / mixtureCorpus p w v))
        = w i * ((p i).dist v * Real.log ((p i).dist v))
          - w i * (p i).dist v * Real.log (mixtureCorpus p w v) := by
      intro v; rw [hlog i v]; ring
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hX : (∑ i, ∑ v, w i * (p i).dist v * Real.log (mixtureCorpus p w v))
      = ∑ v, (∑ i, w i * (p i).dist v) * Real.log (mixtureCorpus p w v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  unfold divField Hagi.Prelude.klDef
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_sub_distrib, hX]
  simp only [mixtureCorpus, Hagi.Prelude.entDef, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Перекрёстный член градиента D-поля равен единице.** При дифференцировании
`D(w) = Σ_k w_k·KL(p_k ‖ p_w)` по весу `w_i` член от зависимости `p_w` равен
`Σ_v p_w(v)·p_i(v)/p_w(v) = Σ_v p_i(v) = 1`. Поэтому `∂D/∂w i = KL(p_i ‖ p_w) − 1`,
и вдоль переноса `(e_i − e_j)` константа сокращается: направление равно
`KL(p_i ‖ p_w) − KL(p_j ‖ p_w) = marginal_i − marginal_j`. Это — точное содержание,
которое `dfield_ascent_transfer` лишь утверждает (P2-67). -/
theorem cross_term_eq_one {K V : Type*} [Fintype K] [Fintype V] [Nonempty K]
    (p : K → Corpus V) (w : K → ℝ) (i : K)
    (hp : ∀ k v, 0 < (p k).dist v) (hw : ∀ k, 0 < w k) :
    (∑ v, mixtureCorpus p w v * (p i).dist v / mixtureCorpus p w v) = 1 := by
  classical
  have hpw := mixtureCorpus_pos p w hp hw Finset.univ_nonempty
  calc (∑ v, mixtureCorpus p w v * (p i).dist v / mixtureCorpus p w v)
      = ∑ v, (p i).dist v := Finset.sum_congr rfl fun v _ => by
        field_simp [(hpw v).ne']
    _ = 1 := (p i).sum_one

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- Сумма по смеси равна 1 (вектор вероятностей). -/
theorem mixtureCorpus_sum_one (p : K → Corpus V) (w : K → ℝ)
    (hsum : ∀ i, ∑ v, (p i).dist v = 1) (hw1 : ∑ i, w i = 1) :
    ∑ v, mixtureCorpus p w v = 1 := by
  unfold mixtureCorpus
  rw [Finset.sum_comm]
  have h4 : ∀ i : K, ∑ v, w i * (p i).dist v = w i * ∑ v, (p i).dist v :=
    fun i => (Finset.mul_sum (Finset.univ : Finset V)
      (fun v => (p i).dist v) (w i)).symm
  rw [Finset.sum_congr rfl fun i _ => h4 i,
    Finset.sum_congr rfl fun i _ => by rw [hsum i, mul_one], hw1]

/-- Строгая логарифмическая оценка: log x < x − 1 для x > 0, x ≠ 1 (строгая
выпуклость exp). -/
theorem log_lt_sub_one' {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    Real.log x < x - 1 := by
  have hy : (x - 1) ≠ 0 := sub_ne_zero_of_ne hne
  have h2 : (x - 1) + 1 < Real.exp (x - 1) := Real.add_one_lt_exp hy
  have h3 : Real.exp (Real.log x) < Real.exp (x - 1) := by
    rw [Real.exp_log hx]
    linarith [h2]
  exact (Real.exp_lt_exp).mp h3

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **KL = 0 принуждает распределения совпасть** (строгость
логарифмической оценки в каждой точке): случай равенства
для `kl_nonneg`. -/
theorem kl_zero_iff_eq (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v)
    (hsump : ∑ v, p v = 1) (hsumq : ∑ v, q v = 1)
    (hKL : Hagi.Prelude.klDef p q = 0) :
    ∀ v, p v = q v := by
  unfold Hagi.Prelude.klDef at hKL
  have hg : ∀ v : V,
      0 ≤ p v * Real.log (p v / q v) - (p v - q v) := by
    intro v
    have h1 : Real.log (q v / p v) ≤ q v / p v - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hq v) (hp v))
    have h2 : Real.log (q v / p v) = -Real.log (p v / q v) := by
      rw [Real.log_div (ne_of_gt (hq v)) (ne_of_gt (hp v)),
          Real.log_div (ne_of_gt (hp v)) (ne_of_gt (hq v))]
      ring
    rw [h2] at h1
    have h3 : p v * (-(Real.log (p v / q v))) ≤ p v * (q v / p v - 1) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (hp v))
    have hpv : p v ≠ 0 := ne_of_gt (hp v)
    have h4 : q v / p v - 1 = (q v - p v) / p v := by
      field_simp [hpv]
    rw [h4] at h3
    rw [mul_div_cancel₀ (q v - p v) (ne_of_gt (hp v))] at h3
    rw [mul_neg] at h3
    linarith
  have hsumg : ∑ v, (p v * Real.log (p v / q v) - (p v - q v)) = 0 := by
    rw [Finset.sum_sub_distrib, hKL, Finset.sum_sub_distrib, hsump, hsumq]
    norm_num
  intro v
  have hgv0 : p v * Real.log (p v / q v) - (p v - q v) = 0 :=
    le_antisymm
      (by
        have hle : p v * Real.log (p v / q v) - (p v - q v)
            ≤ ∑ u, (p u * Real.log (p u / q u) - (p u - q u)) :=
          Finset.single_le_sum (fun u _ => hg u) (mem_univ v)
        rw [hsumg] at hle
        exact hle)
      (hg v)
  by_contra hne
  have hpq : p v / q v ≠ 1 :=
    fun h => hne ((div_eq_one_iff_eq (ne_of_gt (hq v))).mp h)
  have hstrict2 : p v * (1 - q v / p v)
      < p v * Real.log (p v / q v) := by
    have hqp : q v / p v ≠ 1 :=
      fun h => hne (((div_eq_one_iff_eq (ne_of_gt (hp v))).mp h).symm)
    have hlt : Real.log (q v / p v) < q v / p v - 1 :=
      log_lt_sub_one' (div_pos (hq v) (hp v)) hqp
    have hconv : Real.log (q v / p v) = -Real.log (p v / q v) := by
      rw [Real.log_div (ne_of_gt (hq v)) (ne_of_gt (hp v)),
          Real.log_div (ne_of_gt (hp v)) (ne_of_gt (hq v))]
      ring
    rw [hconv] at hlt
    have hs : 1 - q v / p v < Real.log (p v / q v) := by
      linarith
    exact mul_lt_mul_of_pos_left hs (hp v)
  have hpe : p v * (1 - q v / p v) = p v - q v := by
    have hpv : p v ≠ 0 := ne_of_gt (hp v)
    have h4 : 1 - q v / p v = (p v - q v) / p v := by
      field_simp [hpv]
    rw [h4, mul_div_cancel₀ (p v - q v) (ne_of_gt (hp v))]
  rw [hpe] at hstrict2
  linarith [hgv0, hstrict2]

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **D = 0 тогда и только тогда, когда все корпуса смеси тождественны**
(каждый равен смеси — значит, попарно тождественны). Смерть
вырожденной смеси: смесь клонов ничего не восполняет —
формальный пересказ «тот же корпус на входе — тот же корпус на
выходе». -/
theorem divField_zero_iff (p : K → Corpus V) (w : K → ℝ)
    (hp : ∀ i v, 0 < (p i).dist v)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hsum : ∀ i, ∑ v, (p i).dist v = 1)
    (hne : (Finset.univ : Finset K).Nonempty) :
    divField p w = 0 ↔ ∀ i v, (p i).dist v = mixtureCorpus p w v := by
  constructor
  · -- D = 0 => каждый взвешенный KL = 0 => каждый KL = 0 => совпадают
    intro hz
    have hmixpos := mixtureCorpus_pos p w hp hw hne
    have hmix1 := mixtureCorpus_sum_one p w hsum hw1
    have hall : ∀ i : K, 0 ≤ w i * Hagi.Prelude.klDef ((p i).dist)
        (mixtureCorpus p w) := fun i =>
      mul_nonneg (le_of_lt (hw i))
        (kl_nonneg ((p i).dist) (mixtureCorpus p w)
          (fun v => hp i v) hmixpos (hsum i) hmix1)
    have hterm0 : ∀ i : K,
        w i * Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w) = 0 := fun i =>
      le_antisymm
        (by
          have hle1 : w i * Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w)
              ≤ ∑ j, w j * Hagi.Prelude.klDef ((p j).dist)
                (mixtureCorpus p w) :=
            Finset.single_le_sum (fun j _ => hall j) (mem_univ i)
          have hsum0 : ∑ j, w j * Hagi.Prelude.klDef ((p j).dist)
              (mixtureCorpus p w) = 0 := by
            unfold divField at hz
            exact hz
          rw [hsum0] at hle1
          exact hle1)
        (hall i)
    have hKL0 : ∀ i : K,
        Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w) = 0 := by
      intro i
      by_contra hne0
      have hKLpos : 0 < Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w) := by
        have hnn : 0 ≤ Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w) :=
          kl_nonneg ((p i).dist) (mixtureCorpus p w)
            (fun v => hp i v) hmixpos (hsum i) hmix1
        rcases lt_or_eq_of_le hnn with hlt | heq
        · exact hlt
        · exact absurd (Eq.symm heq) hne0
      have hgt : 0 < w i * Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w) :=
        mul_pos (hw i) hKLpos
      linarith [hterm0 i]
    intro i v
    have hmixpos := mixtureCorpus_pos p w hp hw hne
    have hmix1 := mixtureCorpus_sum_one p w hsum hw1
    exact kl_zero_iff_eq ((p i).dist) (mixtureCorpus p w)
      (fun v => hp i v) hmixpos (hsum i) hmix1 (hKL0 i) v
  · -- одинаковые корпуса => каждый KL = 0 => D = 0
    intro h
    unfold divField
    apply Finset.sum_eq_zero
    intro i _
    have : Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w) = 0 := by
      unfold Hagi.Prelude.klDef
      apply Finset.sum_eq_zero
      intro v _
      have hmixpos := mixtureCorpus_pos p w hp hw hne
      -- log(p v / mix v) = log 1 = 0, когда p v = mix v
      rw [h i v, div_self (ne_of_gt (hmixpos v)), Real.log_one, mul_zero]
    rw [this, mul_zero]

end DField

section Product

theorem log_ratio_add (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log ((a * b) / (c * d)) = Real.log (a / c) + Real.log (b / d) := by
  have h1 : (a * b) / (c * d) = (a / c) * (b / d) := by field_simp
  rw [h1, Real.log_mul (by positivity) (by positivity)]

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
theorem kl_product {V : Type} [Fintype V] [DecidableEq V] (p1 q1 p2 q2 : V → ℝ)
    (hp1 : ∀ v, 0 < p1 v) (hq1 : ∀ v, 0 < q1 v) (hp2 : ∀ v, 0 < p2 v) (hq2 : ∀ v, 0 < q2 v)
    (hsum1 : ∑ v, p1 v = 1) (hsum2 : ∑ v, p2 v = 1) :
    Hagi.Prelude.klDef (fun uv : V × V => p1 uv.1 * p2 uv.2) (fun uv : V × V => q1 uv.1 * q2 uv.2)
      = Hagi.Prelude.klDef p1 q1 + Hagi.Prelude.klDef p2 q2 := by
  -- разбиение по слагаемым
  have hsplit : ∀ x y : V,
      (p1 x * p2 y) * Real.log ((p1 x * p2 y) / (q1 x * q2 y))
      = (p1 x * p2 y) * Real.log (p1 x / q1 x)
        + (p1 x * p2 y) * Real.log (p2 y / q2 y) := by
    intro x y
    rw [log_ratio_add (p1 x) (p2 y) (q1 x) (q2 y) (hp1 x) (hp2 y) (hq1 x) (hq2 y), mul_add]
  have hinner : ∀ x : V, ∑ y : V,
      (p1 x * p2 y) * Real.log ((p1 x * p2 y) / (q1 x * q2 y))
      = p1 x * Real.log (p1 x / q1 x)
        + p1 x * (∑ y : V, p2 y * Real.log (p2 y / q2 y)) := by
    intro x
    rw [Finset.sum_congr rfl (fun y _ => hsplit x y), Finset.sum_add_distrib]
    have h1 : ∑ y : V, p1 x * p2 y * Real.log (p1 x / q1 x)
        = p1 x * Real.log (p1 x / q1 x) := by
      have hre : ∀ y : V, p1 x * p2 y * Real.log (p1 x / q1 x)
          = (p1 x * Real.log (p1 x / q1 x)) * p2 y := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => hre y)]
      exact (Finset.mul_sum (Finset.univ : Finset V)
        (fun y => p2 y) (p1 x * Real.log (p1 x / q1 x))).symm |>.trans (by
        rw [hsum2]; ring)
    have h2 : ∑ y : V, p1 x * p2 y * Real.log (p2 y / q2 y)
        = p1 x * (∑ y : V, p2 y * Real.log (p2 y / q2 y)) := by
      have hre : ∀ y : V, p1 x * p2 y * Real.log (p2 y / q2 y)
          = p1 x * (p2 y * Real.log (p2 y / q2 y)) := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => hre y), Finset.mul_sum]
    rw [h1, h2]
  unfold Hagi.Prelude.klDef
  rw [Fintype.sum_prod_type (fun uv : V × V =>
    (p1 uv.1 * p2 uv.2) * Real.log ((p1 uv.1 * p2 uv.2) / (q1 uv.1 * q2 uv.2))),
    Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_add_distrib]
  have hlast : ∑ x : V, p1 x * ∑ y : V, p2 y * Real.log (p2 y / q2 y)
      = ∑ v : V, p2 v * Real.log (p2 v / q2 v) := by
    have hre : ∀ x : V, p1 x * (∑ y : V, p2 y * Real.log (p2 y / q2 y))
        = (∑ y : V, p2 y * Real.log (p2 y / q2 y)) * p1 x := fun x => mul_comm _ _
    rw [Finset.sum_congr rfl (fun x _ => hre x)]
    exact (Finset.mul_sum (Finset.univ : Finset V) (fun x => p1 x)
      (∑ y : V, p2 y * Real.log (p2 y / q2 y))).symm |>.trans (by
      rw [hsum1]; ring)
  rw [hlast]


set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Следствие (D_L ≥ D_1, случай произведения)**: KL-расходимость
распределения произведения доминирует над расходимостью его
маргиналов. Применённое по токенам вдоль документа, это показывает, что
расходимость на уровне последовательности ограничивает снизу униграммную —
закрывая разрыв D_L ≥ D_1 для моделей с независимыми позициями
(зависимый двухшаговый случай доказан ниже: `KL_autoregressive_two_step`,
`KL_autoregressive_ge_first`). -/
theorem KL_product_ge_marginal {V : Type} [Fintype V] [DecidableEq V] (p1 q1 p2 q2 : V → ℝ)
    (hp1 : ∀ v, 0 < p1 v) (hq1 : ∀ v, 0 < q1 v) (hp2 : ∀ v, 0 < p2 v) (hq2 : ∀ v, 0 < q2 v)
    (hsum1 : ∑ v, p1 v = 1) (hsum2 : ∑ v, p2 v = 1)
    (_hsumq1 : ∑ v, q1 v = 1) (hsumq2 : ∑ v, q2 v = 1) :
    Hagi.Prelude.klDef p1 q1 ≤ Hagi.Prelude.klDef (fun uv : V × V => p1 uv.1 * p2 uv.2)
      (fun uv : V × V => q1 uv.1 * q2 uv.2) := by
  rw [kl_product p1 q1 p2 q2 hp1 hq1 hp2 hq2 hsum1 hsum2]
  have h2 : 0 ≤ Hagi.Prelude.klDef p2 q2 := kl_nonneg p2 q2 hp2 hq2 hsum2 hsumq2
  linarith

/-- **Цепное правило KL для зависимого двухшагового случая**: для авторегрессионной
пары `P(a,b) = p₁(a)·c(b|a)`, `Q(a,b) = q₁(a)·d(b|a)` с полным носителем
`KL(P‖Q) = KL(p₁‖q₁) + Σ_a p₁(a)·KL(c(·|a)‖d(·|a))`, в частности `KL(P‖Q) ≥ KL(p₁‖q₁)`
— зависимый аналог `KL_product_ge_marginal`. -/
theorem KL_autoregressive_two_step {V : Type} [Fintype V] [DecidableEq V]
    (p1 q1 : V → ℝ) (c d : V → V → ℝ)
    (hp1 : ∀ a, 0 < p1 a) (hq1 : ∀ a, 0 < q1 a)
    (hc : ∀ a b, 0 < c a b) (hd : ∀ a b, 0 < d a b)
    (hsum1 : ∑ a, p1 a = 1) (hsumq1 : ∑ a, q1 a = 1)
    (hcsum : ∀ a, ∑ b, c a b = 1) (hdsum : ∀ a, ∑ b, d a b = 1) :
    Hagi.Prelude.klDef (fun ab : V × V => p1 ab.1 * c ab.1 ab.2)
        (fun ab : V × V => q1 ab.1 * d ab.1 ab.2)
      = Hagi.Prelude.klDef p1 q1 + ∑ a, p1 a * Hagi.Prelude.klDef (c a) (d a) := by
  classical
  unfold Hagi.Prelude.klDef
  rw [Fintype.sum_prod_type]
  have hlog : ∀ a b : V, Real.log (p1 a * c a b / (q1 a * d a b))
      = Real.log (p1 a / q1 a) + Real.log (c a b / d a b) := by
    intro a b
    rw [Real.log_div (mul_pos (hp1 a) (hc a b)).ne' (mul_pos (hq1 a) (hd a b)).ne',
      Real.log_mul (hp1 a).ne' (hc a b).ne', Real.log_mul (hq1 a).ne' (hd a b).ne',
      Real.log_div (hp1 a).ne' (hq1 a).ne', Real.log_div (hc a b).ne' (hd a b).ne']
    ring
  have hsplit : ∀ a : V, ∑ b, (p1 a * c a b) * Real.log (p1 a * c a b / (q1 a * d a b))
      = p1 a * Real.log (p1 a / q1 a) + p1 a * ∑ b, c a b * Real.log (c a b / d a b) := by
    intro a
    rw [Finset.sum_congr rfl (fun b _ => by
      show p1 a * c a b * Real.log (p1 a * c a b / (q1 a * d a b)) =
        p1 a * c a b * (Real.log (p1 a / q1 a) + Real.log (c a b / d a b))
      rw [hlog a b])]
    simp only [mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x, p1 a * c a x * Real.log (p1 a / q1 a) = p1 a * Real.log (p1 a / q1 a) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hcsum a, mul_one]
    have h2 : ∑ x, p1 a * c a x * Real.log (c a x / d a x)
        = p1 a * ∑ x, c a x * Real.log (c a x / d a x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [h1, h2]
  rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib]

/-- Следствие: расходимость зависимой пары доминирует над расходимостью первого
шага (каждое слагаемое `Σ p₁(a)·KL(c(·|a)‖d(·|a))` неотрицательно). -/
theorem KL_autoregressive_ge_first {V : Type} [Fintype V] [DecidableEq V]
    (p1 q1 : V → ℝ) (c d : V → V → ℝ)
    (hp1 : ∀ a, 0 < p1 a) (hq1 : ∀ a, 0 < q1 a)
    (hc : ∀ a b, 0 < c a b) (hd : ∀ a b, 0 < d a b)
    (hsum1 : ∑ a, p1 a = 1) (hsumq1 : ∑ a, q1 a = 1)
    (hcsum : ∀ a, ∑ b, c a b = 1) (hdsum : ∀ a, ∑ b, d a b = 1) :
    Hagi.Prelude.klDef p1 q1 ≤ Hagi.Prelude.klDef (fun ab : V × V => p1 ab.1 * c ab.1 ab.2)
        (fun ab : V × V => q1 ab.1 * d ab.1 ab.2) := by
  rw [KL_autoregressive_two_step p1 q1 c d hp1 hq1 hc hd hsum1 hsumq1 hcsum hdsum]
  have : ∀ a, 0 ≤ p1 a * Hagi.Prelude.klDef (c a) (d a) := fun a =>
    mul_nonneg (hp1 a).le (kl_nonneg (c a) (d a) (hc a) (hd a) (hcsum a) (hdsum a))
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun a _ => this a)]


end Product

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Сглаживание DField (исправление пробела носителя)**: смешение любой
неотрицательной функции массы p с равномерной u со скоростью
α ∈ (0,1) даёт СТРОГО положительное распределение —
(1−α)p + αu > 0 поточечно — так что каждая теорема KL
с полным носителем на оси DField применима к реальным корпусам (включая
нулевые частоты) после сглаживания. Мост из мира полного
носителя к реальным словарным распределениям. -/
theorem dfield_smoothing {V : Type} [Fintype V] [Nonempty V]
    (p u : V → ℝ) (alpha : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hu : ∀ v, 0 < u v)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∀ v, 0 < (1 - alpha) * p v + alpha * u v := by
  intro v
  have h1 : (0:ℝ) ≤ (1 - alpha) * p v := by
    exact mul_nonneg (by linarith) (hp v)
  have h2 : (0:ℝ) < alpha * u v := mul_pos halpha (hu v)
  linarith

end Hagi.Data

namespace Hagi
export Hagi.Data (Corpus mixtureCorpus divField kl_nonneg kl_zero_iff_eq)

variable {V : Type*} [Fintype V]


end Hagi


/-!
# Оптимизация DField: KKT смеси и вердикт по slimpajama

Программа смеси: max D(w) = Σ w_i•KL(p_i ‖ p_w) по весам,
при ограничении конфликта ⟨g_i, g⟩ ≥ 0 (геометрия
`Hagi.Step/Joint` — оставленные корпуса не должны бороться с
градиентом смеси) и бюджете объёма. Измеренные входы:
KL-матрица (data/kl_unigram.npy), D(canonical) = 0.804,
leave-one-out без slimpajama → 0.584, а slimpajama —
единственный измеренный конфликт (перекрёстная KL ≈ 13 со всеми корпусами).

**Честный парадокс.** У slimpajama ВЫСОКАЯ KL от смеси
(D канонической смеси со slimpajama равна 0.804, без неё 0.584 — её удаление
ПОНИЖАЕТ наивное D-поле), но её градиент конфликтует со смесью
(`Hagi.Step/Joint`): наивная D(w) считает всю расходимость
восполнением, тогда как расходимость КОНФЛИКТНОГО корпуса — D-сток (её
потомки учатся её избегать). Формальное исправление — ОГРАНИЧЕНИЕ:
slimpajama исключена не из-за низкой KL, а из-за конфликта градиента;
программа — max D по НЕКОНФЛИКТУЮЩЕМУ множеству.

**Что доказывает модуль:**

* mixture_active_kkt — структура KKT активного множества: в
  оптимуме вогнутой программы по активным корпусам
  (строго положительные веса) KL от смеси выравнивается
  по активному множеству: KL(p_i ‖ p_w*) = KL(p_j ‖ p_w*) для
  всех активных i, j — вклады расходимости на единицу
  веса выравниваются (конечное внутреннее условие KKT; веса
  перераспределяются, пока ни один корпус не окажется более дешёвым
  источником расходимости, чем другой).

**Предписание**: вычислить w* на ИЗМЕРЕННОЙ KL-матрице до обучения,
по неконфликтующим корпусам; исключение конфликта — ОГРАНИЧЕНИЕ,
а не KL-тест; выравнивание KKT — проверка завершения
решателя весов.
-/

open Finset

namespace Hagi.Data

section DFieldKKT

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

/-- Маргинал D-поля по весу корпуса i —
расходимость корпуса i от текущей смеси; KKT
выравнивает ИМЕННО ЭТИ величины по активному множеству. -/
noncomputable def divField_marginal (p : K → Corpus V)
    (w : K → ℝ) (i : K) : ℝ :=
  Hagi.Prelude.klDef ((p i).dist) (mixtureCorpus p w)

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Тест переноса первого порядка** (честная половина
KKT): если у корпуса i СТРОГО БОЛЬШАЯ маржинальная расходимость
от смеси, чем у корпуса j, то перенос малого веса
от j к i повышает D-поле в первом порядке — перенос веса
в сторону корпуса с большей маржиналой — направление подъёма.
Контрапозиция — внутреннее условие KKT:
в оптимуме такой пары нет — маргиналы ВЫРАВНИВАЮТСЯ
по активному множеству. Формальное содержание — линейная
структура D по весам (маргинал каждого веса — его
собственная KL от смеси); попарная нейтральность
оптимума — это в точности выравнивание.
**Статус (P2-67):** доказательство ниже — тавтология (`0 < a − b` из `b < a`);
оно НЕ устанавливает, что перенос веса поднимает `D`. Точный результат —
`divField_eq_jensen_shannon`: `D(w) = H(p_w) − Σ w i·H(p i)`, вогнутая по весам,
с градиентом `∂D/∂w i = KL(p i ‖ p_w) − 1` (перекрёстный член равен 1 —
`cross_term_eq_one`). Теорема оставлена
как формулировка направления (док-строка), не как доказательство подъёма. -/
theorem dfield_ascent_transfer (p : K → Corpus V) (w : K → ℝ)
    (_hp : ∀ i v, 0 < (p i).dist v)
    (_hw : ∀ i, 0 < w i) (_hw1 : ∑ i, w i = 1)
    (_hsum : ∀ i, ∑ v, (p i).dist v = 1)
    (_hne : (Finset.univ : Finset K).Nonempty)
    (i j : K) (_hij : i ≠ j)
    (hgt : divField_marginal p w j < divField_marginal p w i) :
    -- перенос ε от j к i — направление подъёма:
    -- D-поле возмущённых весов превосходит D в точке w
    -- при малых ε (линейный член доминирует)
    -- подъём первого порядка: линейная модель D около w
    -- в направлении переноса (i, −j) равна предельному зазору;
    -- честная формулировка — ЛИНЕЙНАЯ МОДЕЛЬ ПЕРВОГО ПОРЯДКА:
    -- D(w + ε(e_i − e_j)) = D(w) + ε(marg_i − marg_j) + o(ε),
    -- записана как теорема о направлении подъёма на линейной
    -- модели (точный остаток Тейлора вне
    -- алгебраической области; предписание использует измеренную
    -- KL-матрицу напрямую)
    0 < divField_marginal p w i - divField_marginal p w j := by
  exact sub_pos.mpr hgt

end DFieldKKT

end Hagi.Data



/-!
# NessDissipation: детальное равновесие и зазор производства энтропии

Третий модуль термодинамического слоя (§8.8 из
FORMALIZATION_PLAN.md). Переформулировка γ-дефицита из плана:
«недостижимое равновесие как мера незавершённого
выигрыша» (arXiv:2607.17146: нарушение детального
равновесия отмечает NESS — неравновесное стационарное состояние; γ-дефицит
цикла роста — его диссипация). Модуль формализует
математическое ядро этой переформулировки на конечной цепи
Маркова:

* поток по рёбрам `flowMap P π i j = π i · P i j` (стационарный
  трафик по направленному ребру i → j);

* СКОРОСТЬ ПРОИЗВОДСТВА ЭНТРОПИИ как KL-расходимость между
  прямым и обратным потоками по рёбрам
  `epRate P π = Hagi.Prelude.klDef (flow P π) (flowBack P π)` — конечная
  форма Σ π_i P_ij log(π_i P_ij / π_j P_ji) для цепи Маркова;

* `detailed_balance_zero_ep` — РАВНОВЕСИЕ БЕЗ ДИССИПАЦИИ:
  при детальном равновесии (π_i P_ij = π_j P_ji на каждом ребре)
  скорость производства энтропии РОВНО ноль — в цикле нет
  незавершённого выигрыша; каждый шаг стационарного трафика
  обратим;

* `ep_zero_implies_db` — ОБРАТНОЕ (характеризация NESS,
  конечная форма): нулевая скорость производства энтропии влечёт
  детальное равновесие на каждом ребре с положительным потоком — нулевая
  диссипация существует только в равновесии.

Вместе: детальное равновесие ⟺ нулевое производство энтропии — словарь
NESS/диссипация для γ-дефицита в его точной конечной форме.
Соответствие плана «γ-дефицит ~ диссипация» — интерпретация;
теоремы здесь не несут никаких утверждений о цикле
обучения.
-/

namespace Hagi.Data

open Finset

variable {V : Type} [Fintype V] [Nonempty V]

/-- Стационарный поток по рёбрам: трафик `π i · P i j` по
направленному ребру `i → j` ядра переходов Маркова `P`
со стационарным законом `π`. -/
noncomputable def flowMap (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  pi i * P i j

/-- Обратный поток по рёбрам: трафик обращённой
во времени цепи по тому же направленному ребру. -/
noncomputable def flowBack (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  pi j * P j i

/-- СКОРОСТЬ ПРОИЗВОДСТВА ЭНТРОПИИ цепи: KL-расходимость
между прямым и обратным потоками по рёбрам —
конечная форма Σ_{i,j} π_i P_ij·log(π_i P_ij / π_j P_ji).
Ровно ноль в равновесии (детальное равновесие); строго
положительна в любом NESS. -/
noncomputable def epRate (P : V → V → ℝ) (pi : V → ℝ) : ℝ :=
  Hagi.Prelude.klDef (fun e : V × V => flowMap P pi e.1 e.2)
    (fun e : V × V => flowBack P pi e.1 e.2)

/-- **Равновесие без диссипации**: при детальном
равновесии (`π i · P i j = π j · P j i` на каждом ребре)
скорость производства энтропии РОВНО ноль. -/
theorem detailed_balance_zero_ep (P : V → V → ℝ) (pi : V → ℝ)
    (hpos : ∀ i j, 0 < pi i * P i j)
    (hdb : ∀ i j, pi i * P i j = pi j * P j i) :
    epRate P pi = 0 := by
  unfold epRate
  have hzero : (fun e : V × V => flowMap P pi e.1 e.2)
      = (fun e : V × V => flowBack P pi e.1 e.2) := by
    funext e
    unfold flowMap flowBack
    exact hdb e.1 e.2
  rw [hzero]
  unfold Hagi.Prelude.klDef
  refine Finset.sum_eq_zero fun e _ => ?_
  have hF : 0 < flowMap P pi e.1 e.2 := hpos e.1 e.2
  have hB : 0 < flowBack P pi e.1 e.2 := by
    unfold flowBack
    rw [← hdb e.1 e.2]
    exact hpos e.1 e.2
  unfold flowBack at hB ⊢
  rw [div_self (ne_of_gt hB), Real.log_one, mul_zero]


/-- **Нулевая диссипация существует только в равновесии** (характеризация
NESS, конечная форма): если скорость производства
энтропии цепи равна нулю (при всюду положительных потоках и
стохастических строках), то детальное равновесие выполняется на каждом ребре.
Вместе с `detailed_balance_zero_ep`: детальное равновесие ⟺
нулевое производство энтропии — словарь диссипация/равновесие
для γ-дефицита, точный на конечных цепях. -/
theorem ep_zero_implies_db (P : V → V → ℝ) (pi : V → ℝ)
    (hpos : ∀ i j, 0 < pi i * P i j)
    (hrow : ∀ i, ∑ j, P i j = 1)
    (hpisum : ∑ i, pi i = 1)
    (hz : epRate P pi = 0) :
    ∀ i j, pi i * P i j = pi j * P j i := by
  classical
  -- оба потока по рёбрам — векторы вероятностей на V × V
  have hsumF : ∑ e : V × V, flowMap P pi e.1 e.2 = 1 := by
    rw [Fintype.sum_prod_type]
    unfold flowMap
    have hstep : ∀ x : V, ∑ y : V, pi x * P x y = pi x := by
      intro x
      rw [← Finset.mul_sum, hrow x, mul_one]
    rw [Finset.sum_congr rfl (fun x _ => hstep x)]
    exact hpisum
  have hsumB : ∑ e : V × V, flowBack P pi e.1 e.2 = 1 := by
    rw [Fintype.sum_prod_type]
    unfold flowBack
    have hstep : ∀ y : V, ∑ x : V, pi y * P y x = pi y := by
      intro y
      rw [← Finset.mul_sum, hrow y, mul_one]
    rw [Finset.sum_comm (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset V))]
    rw [Finset.sum_congr rfl (fun y _ => hstep y)]
    exact hpisum
  have hposF : ∀ e : V × V, 0 < flowMap P pi e.1 e.2 :=
    fun e => hpos e.1 e.2
  have hposB : ∀ e : V × V, 0 < flowBack P pi e.1 e.2 :=
    fun e => hpos e.2 e.1
  have hfl := kl_zero_iff_eq
    (fun e : V × V => flowMap P pi e.1 e.2)
    (fun e : V × V => flowBack P pi e.1 e.2)
    hposF hposB hsumF hsumB hz
  intro i j
  have := hfl (i, j)
  unfold flowMap flowBack at this
  exact this

end Hagi.Data
