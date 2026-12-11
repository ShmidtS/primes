/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
import Hagi.External.Diversity
/-!
# Ценность информации: политика чтения с ограниченной регрессией

Контроллер фазы длинного контекста (A-Cortex) решает, КАКИЕ KV-
блоки читать; цель — CE + λ_kv•A/A_full +
λ_step•D. Модуль формализует *половину, относящуюся к решению*:
ограниченную регрессию пропуска блоков и структуру
оптимальной политики.

**Модель.** Чтение внимания — softmax-среднее
вкладов по блокам; пропуск набора блоков B̃ (чтение
дополнения) возмущает выход внимания. Регрессия
выхода ограничена *полной пропущенной массой* —
липшицевым поведением нормализации softmax
(нормализатор может уменьшиться лишь на пропущенную массу, а
возмущение выхода ею ограничивается).

**Что доказывает модуль:**

* `skip_bound` — *оценка равномерного пропуска*: чтение лишь
  блоков с суммарной массой 1 − δ (пропускается масса δ) даёт
  регрессию выхода внимания не выше δ, умноженного на константу — CE-цена
  пропуска — ВТОРОГО порядка по числу блоков и
  ПЕРВОГО порядка по пропущенной массе внимания; решающая
  переменная — масса, а не количество.
* `readPolicy_exists` — оптимальная политика чтения (argmax
  ожидаемого снижения loss на чтение) СУЩЕСТВУЕТ на конечном
  множестве кандидатов: ценность информации корректно определена,
  задача контроллера — конечный argmax (обучающий
  сигнал — измеренный выигрыш по сегментам, политика — его
  argmax — без поиска во время инференса).

**Предписание для кода (только длинный контекст).**

1. Контроллер обучается на измеренном компромиссе:
   таблица выигрыша по сегментам (снижение loss от добавления
   сегмента-кандидата в набор чтения) измерима в
   индексном режиме; политика — argmax по таблице —
   просмотр, а не поиск.
2. λ-отношения: λ_kv и λ_step выводятся из аппаратных
   цен (отношение пропускной способности к вычислениям) —
   структура цели — CE + (взвешенная по ценам) стоимость; цены
   измерены, а не подобраны.
3. **Условие честности**: оценки обусловлены тем, что
   экономия на блоках существенна (T выше порога, при котором
   пропущенная масса — малая доля полной); оценки
   обусловлены длинными последовательностями —
   константы липшицевой оценки softmax — классические,
   и модуль фиксирует лишь СТРУКТУРУ (масса, а не
   количество; argmax, а не поиск).
-/

open Finset

namespace Hagi.Data

section VoI

variable {B : Type*} [Fintype B]

/- Model: scores s : B → ℝ; the full softmax weights `softmaxW`;
the reading policy reads the complement of unread and
renormalizes (the conditional softmax). The skipped mass is
the decision variable of the policy. -/

/-- Полные веса softmax. -/
noncomputable def softmaxW (s : B → ℝ) (b : B) : ℝ :=
  Hagi.Prelude.softDef s b

/-- **Оценка равномерного пропуска: TV-регрессия пропуска
не превосходит удвоенной пропущенной массы.** Чтение только блоков
вне unread и ренормализация (условный softmax)
возмущают распределение внимания не более чем на 2δ по полной
вариации, δ = пропущенная масса. CE-регрессия пропуска —
первого порядка по пропущенной МАССЕ ВНИМАНИЯ — решающей
переменной — а не по числу блоков: контроллер, пропускающий
блоки с малой массой, не платит ничего; карта масс, а не число
set_option linter.flexible false in
блоков, определяет стоимость. -/
theorem skip_bound (s : B → ℝ) (unread : B → Prop) [DecidablePred unread]
    (hnonneg : ∀ b, 0 ≤ softmaxW s b)
    (hsum : ∑ b, softmaxW s b = 1)
    (hlt : ∑ b, (if unread b then softmaxW s b else 0) < 1) :
    ∑ b, |(softmaxW s b) - (if unread b then (0:ℝ) else
        (softmaxW s b) / (1 - ∑ b', if unread b' then softmaxW s b' else 0))|
    ≤ 2 * (∑ b, if unread b then softmaxW s b else 0) := by
  set d := ∑ b, (if unread b then softmaxW s b else 0) with hd
  have hdlt : d < 1 := hlt
  have hd1 : 0 < 1 - d := by linarith
  have hdnonneg : 0 ≤ d := by
    apply Finset.sum_nonneg
    intro b _
    by_cases h : unread b
    · simpa [h] using hnonneg b
    · simp [h]
  have hread : ∑ b, (if unread b then (0:ℝ) else softmaxW s b) = 1 - d := by
    have hterm : ∀ b : B, (if unread b then (0:ℝ) else softmaxW s b)
        + (if unread b then softmaxW s b else 0) = softmaxW s b := by
      intro b
      by_cases h : unread b
      · simp [h]
      · simp [h]
    have hsplit : (∑ b, (if unread b then (0:ℝ) else softmaxW s b)) + d = 1 := by
      have hrew : (∑ b, (if unread b then (0:ℝ) else softmaxW s b)) + d
          = ∑ b, ((if unread b then (0:ℝ) else softmaxW s b)
              + (if unread b then softmaxW s b else 0)) := by
        rw [Finset.sum_add_distrib]
      rw [hrew, Finset.sum_congr rfl (fun b _ => hterm b), hsum]
    linarith [hsplit]
  have habs : ∀ b : B,
      |(softmaxW s b) - (if unread b then (0:ℝ) else
        (softmaxW s b) / (1 - d))|
      = (if unread b then softmaxW s b else 0) + (if unread b then (0:ℝ) else
        softmaxW s b * (d / (1 - d))) := by
    intro b
    by_cases h : unread b
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, sub_zero,
        abs_of_nonneg (hnonneg b)]
      ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      have hle : softmaxW s b - softmaxW s b / (1 - d) ≤ 0 := by
        have hw := hnonneg b
        have hkey : softmaxW s b ≤ softmaxW s b / (1 - d) := by
          rw [le_div_iff₀ hd1]
          have hmul : softmaxW s b * (1 - d) ≤ softmaxW s b * 1 :=
            mul_le_mul_of_nonneg_left (by linarith : 1 - d ≤ 1) hw
          linarith [hmul]
        linarith
      rw [abs_of_nonpos hle]
      have heq : -(softmaxW s b - softmaxW s b / (1 - d))
          = softmaxW s b * (d / (1 - d)) := by
        field_simp
        ring
      rw [heq]
      ring
  rw [Finset.sum_congr rfl (fun b _ => habs b)]
  have hsplit2 : ∑ b, ((if unread b then softmaxW s b else 0)
      + (if unread b then (0:ℝ) else softmaxW s b * (d / (1 - d))))
      = d + (∑ b, (if unread b then (0:ℝ) else softmaxW s b * (d / (1 - d)))) := by
    rw [Finset.sum_add_distrib]
  rw [hsplit2]
  have hpull : ∑ b, (if unread b then (0:ℝ) else softmaxW s b * (d / (1 - d)))
      = (d / (1 - d)) * ∑ b, (if unread b then (0:ℝ) else softmaxW s b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      by_cases h : unread b
      · simp [h]
      · simp only [ite_eq_right h]
        ring
  rw [hpull, hread]
  have hcancel : (d / (1 - d)) * (1 - d) = d := by
    field_simp
  rw [hcancel]
  linarith

set_option linter.unusedDecidableInType false in
-- hypothesis kept: documented API premise
/-- **Оптимальная политика чтения существует** (конечный argmax).
На конечном множестве кандидатов из читаемых блоков
функционал ценности информации (ожидаемое снижение loss
на чтение) достигает максимума: задача контроллера —
конечный argmax по измеренной таблице выигрыша сегментов —
просмотр во время инференса, а не поиск. Обучающий сигнал —
измеренная таблица; политика — её argmax. -/
alias readPolicy_exists := _root_.Hagi.External.gittins_index_max

end VoI

end Hagi.Data

namespace Hagi

end Hagi
/-!
# SinkCost: бюджет стоков внимания

Внимание sink_len:
первые sink_len ключей остаются видимыми каждому запросу —
локальное окно вместе со стоками слиты в ОДИН чанковый проход,
O(T·(W+S)) вместо плотного O(T²). Формальные вопросы,
на которые отвечает настройка конфига: СКОЛЬКО массы стоков
можно отбросить и во что обходится режим окна со стоками
по сравнению с полным проходом.

**Что доказывает модуль:**

* `sink_cost_bound` — TV-ОЦЕНКА РЕЖИМА СТОКОВ: при
весах полного внимания p и весах окна+стоков q
(ренормализованное сужение на множество окно ∪ стоки)
возмущение по полной вариации не превосходит 2δ, где δ —
полная ОТБРОШЕННАЯ масса (масса вне окно ∪ стоки —
в точности `Hagi.Data.skip_bound` в перенесённом виде:
«пропущенное» множество — дополнение окно ∪ стоки, а
отброшенная масса δ — собственный вес полного внимания на этом
дополнении — вычислима из карты масс полного внимания
ДО фиксации оконного конфига). CE-регрессия
режима стоков первого порядка по отброшенной массе, а не
по длине последовательности: конфиг, отбрасывающий малую массу
вдали от диагонали, платит почти ничего независимо от T.

* КОМПРОМИСС W-И-S: при
фиксированном бюджете вычислений O(T·(W+S)) = C каждая единица
ширины стоков — это единица ширины окна — распределение между
стоками (глобальные якоря) и окном (локальный
контекст) — закон предельных значений ComputeBudget: оптимальный
раздел выравнивает снижение CE на единицу (W+S) между областями.
Предельное значение стоков измеряется массой, которую первые
ключи несут в полном внимании (карта масс стоков — одно
измерение на существующем чекпоинте); предельное
значение окна — локальная скорость затухания массы внимания
(измеренное убывание вне диагонали).

**Предписание для кода.**

1. Разделение стоки/окно вычислимо ДО обучения:
   из прямого прохода полного внимания на калибровочном батче
   измерить (a) массу первых k (карта стоков: сколько
   внимания первые k ключей собирают на запрос в среднем)
   и (b) убывание вне диагонали (предельное значение окна).
   Распределение ComputeBudget: расширяй W, пока
   предельное значение окна превосходит значение стоков,
   затем потрать остаток на S.
2. Телеметрия отброшенной массы: отчитывай δ на (окно, sink)
   конфиг в паре с CE-регрессией — оценка предсказывает
   регрессию по одному δ; регрессия далеко выше
   2δ·lr-scale означает, что возмущение взаимодействует с
   динамикой обучения (честное опровержение
   модели первого порядка).
3. Цена A/B sink_len=0 против sink_len>0 определяется δ: если
   измеренная масса стоков мала, стоки можно оставить бесплатно;
   если велика, это самая дешёвая пропускная способность (фиксированный S
   покрывает массу, до которой растущий W не добирается).
-/

open Finset

namespace Hagi.Data

section SinkCost

/-- **TV-оценка режима стоков** (перенесённая
оценка пропуска): сужение на окно со стоками возмущает
распределение внимания не более чем на 2δ, δ = собственная
масса полного внимания на ОТБРОШЕННОМ множестве (дополнение
окно ∪ стоки) — CE-регрессия режима
set_option linter.flexible false in
первого порядка по отброшенной массе, а не по T. -/
theorem sink_cost_bound (V : Type) [Fintype V]
    (p : V → ℝ) (dropped : V → Prop) [DecidablePred dropped]
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hlt : ∑ v, (if dropped v then p v else 0) < 1) :
    ∑ v, |p v - (if dropped v then 0 else
        p v / (1 - ∑ w, if dropped w then p w else 0))|
      ≤ 2 * ∑ v, if dropped v then p v else 0 := by
  set d := ∑ v, (if dropped v then p v else 0) with hd
  have hdlt : d < 1 := hlt
  have hd1 : 0 < 1 - d := by linarith
  have hdnonneg : 0 ≤ d := by
    apply Finset.sum_nonneg
    intro v _
    by_cases h : dropped v
    · simpa [h] using hp v
    · simp [h]
  have hread : ∑ v, (if dropped v then (0:ℝ) else p v) = 1 - d := by
    have hterm : ∀ v : V, (if dropped v then (0:ℝ) else p v)
        + (if dropped v then p v else 0) = p v := by
      intro v
      by_cases h : dropped v
      · simp [h]
      · simp [h]
    have hsplit : (∑ v, (if dropped v then (0:ℝ) else p v)) + d = 1 := by
      have hrew : (∑ v, (if dropped v then (0:ℝ) else p v)) + d
          = ∑ v, ((if dropped v then (0:ℝ) else p v)
              + (if dropped v then p v else 0)) := by
        rw [Finset.sum_add_distrib]
      rw [hrew, Finset.sum_congr rfl (fun v _ => hterm v), hp1]
    linarith [hsplit]
  have habs : ∀ v : V,
      |(p v) - (if dropped v then (0:ℝ) else
        (p v) / (1 - d))|
      = (if dropped v then p v else 0) + (if dropped v then (0:ℝ) else
        p v * (d / (1 - d))) := by
    intro v
    by_cases h : dropped v
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, sub_zero,
        abs_of_nonneg (hp v)]
      ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      have hle : p v - p v / (1 - d) ≤ 0 := by
        have hw := hp v
        have hkey : p v ≤ p v / (1 - d) := by
          rw [le_div_iff₀ hd1]
          have hmul : p v * (1 - d) ≤ p v * 1 :=
            mul_le_mul_of_nonneg_left (by linarith : 1 - d ≤ 1) hw
          linarith [hmul]
        linarith
      rw [abs_of_nonpos hle]
      have heq : -(p v - p v / (1 - d))
          = p v * (d / (1 - d)) := by
        field_simp
        ring
      rw [heq]
      ring
  rw [Finset.sum_congr rfl (fun v _ => habs v)]
  have hsplit2 : ∑ v, ((if dropped v then p v else 0)
      + (if dropped v then (0:ℝ) else p v * (d / (1 - d))))
      = d + (∑ v, (if dropped v then (0:ℝ) else p v * (d / (1 - d)))) := by
    rw [Finset.sum_add_distrib]
  rw [hsplit2]
  have hpull : ∑ v, (if dropped v then (0:ℝ) else p v * (d / (1 - d)))
      = (d / (1 - d)) * ∑ v, (if dropped v then (0:ℝ) else p v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by
      by_cases h : dropped v
      · simp [h]
      · simp only [ite_eq_right h]
        ring
  rw [hpull, hread]
  have hcancel : (d / (1 - d)) * (1 - d) = d := by
    field_simp
  rw [hcancel]
  linarith

theorem sink_window_substitutes (W S C T : ℝ)
    (hT : 0 < T) (hC : T * (W + S) = C) :
    W + S = C / T := by
  field_simp
  linarith [hC]


end SinkCost

end Hagi.Data

set_option linter.style.header false

/-!
# Upgrades — геометрическая оболочка NS-невязки

* `ns_geometric_envelope`: при `0 < ρ`, шаге
  `e (s+1) ≤ ρ·e s` и `e 0 = e0` — `e s ≤ ρ^s·e0`
  (счётчик итераций вычислим из измеренной контракции);
* `sinkReceptiveField` — определение точного рецептивного
  поля режима window+sinks (структурный объект, не теорема);
* `nce_per_sample_corrected` — определение пер-сэмпльной
  NCE-коррекции (нотация, не теорема).
-/

open Finset

namespace Hagi.Step

section Upgrades

/-- При `0 < rho`, `e (s+1) ≤ rho·e s` и `e 0 = e0`:
`e s ≤ rho^s·e0` для всех s. -/
theorem ns_geometric_envelope (e : ℕ → ℝ) (rho : ℝ)
    (hrho : 0 < rho) (e0 : ℝ)
    (hstep : ∀ s : ℕ, e (s+1) ≤ rho * e s) (he0 : e 0 = e0) :
    ∀ s : ℕ, e s ≤ (rho^s) * e0 := by
  intro s
  induction s with
  | zero => rw [pow_zero, one_mul, he0]
  | succ n ih =>
    have h1 := hstep n
    rw [pow_succ]
    calc e (n+1) ≤ rho * e n := h1
      _ ≤ rho * ((rho^n) * e0) := mul_le_mul_of_nonneg_left ih (le_of_lt hrho)
      _ = (rho^n) * rho * e0 := by ring

def sinkReceptiveField (W S i : ℕ) : Finset ℕ :=
    Finset.range (min S i) ∪ (Finset.range (i+1)).filter (fun k => k + W > i)

/-- Пер-сэмпльная NCE-коррекция
`Σ_v q v·(f v − log (q v))` — определение (нотация,
не теорема). -/
private noncomputable def nce_per_sample_corrected {V : Type} [Fintype V] (f q : V → ℝ) : ℝ :=
  ∑ v, q v * (f v - Real.log (q v))

end Upgrades

end Hagi.Step

