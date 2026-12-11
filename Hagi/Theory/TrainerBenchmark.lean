/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Theory.Softmax

/-!
# Сертифицированный бенчмарк тренера

Бенчмарк (`--mode vs-trainer` из `scripts/bench_bridge.py`):
mini-HAGI (сертифицированное семейство тренеров с рациональным сэндвичем,
обученное на ЖИВОМ корпусе HAGI_v2 `unified_ledger`)
сравнивается с реальным тренером — измеренные метки `ce` его holdout-моделей
предсказываются СЕРТИФИЦИРОВАННЫМИ прогнозами
(непересекающиеся интервалы сэндвича), а не точечными оценками.

## Контракт корректности

`certified_forecast_sound`: если сертифицированные интервалы сэндвича
holdout-модели попарно не пересекаются (зазор
`hi a / ∑ lo < lo b / ∑ hi`), и модель-реальность (истинный softmax)
лежит внутри сертифицированной полосы (`BandDescribes`), то
сертифицированный прогноз — argmax рационального суррогата середины —
совпадает с argmax истинного ранжирования.
Оба упорядочения выведены;
`ε` не нужен.

## Ограничение (посылка измерения)

`BandDescribes z lo hi` вытекает из гипотез корректности
`Hagi.Theory.RationalSoftmax.rationalSoftmaxCert`
(`lo v ≤ e ^ z v ≤ hi v`) — `bandDescribes_of_pointwise`
(`bandDescribes_of_pointwise` ниже), и полосы бенчмарка (форма Бернулли
на логитах, сдвинутых на максимум) точно удовлетворяют этим гипотезам
(`bernoulliBandDescribes`); вклад `certified_forecast_sound` —
непересечение переносит сертифицированный прогноз
на истинное ранжирование. Бенчмарк `--mode
band-check` — эмпирический детектор дрейфа
(реализация против теоремы).

## Числовой пример (реальный holdout)

Прогон на живом ledger (31 пригодная модель, 25 train
/ 6 holdout, 8 сертифицированных шагов обучения) даёт для holdout-модели
ns_0019 точные рациональные границы сэндвича ниже;
`trainer_benchmark_sep_example` сертифицирует их непересечение через
`norm_num`, и применение `certified_forecast_sound` даёт
сертифицированный прогноз (класс 0) — верную метку
этой модели.
-/

set_option linter.style.header false

namespace Hagi.Theory.TrainerBenchmark

open Real Hagi.Prelude Hagi.Theory.RationalSoftmax
open Hagi.Theory.SandwichMonotone

variable {V : Type} [Fintype V] [Nonempty V]

/-- Посылка «модель-реальность внутри полосы»: истинное значение softmax
каждого класса лежит внутри НОРМАЛИЗОВАННОЙ сертифицированной полосы сэндвича
`[lo v / ∑ hi, hi v / ∑ lo]`. Здесь посылка; для сертифицированных полос
выведена в мосте измерения ниже. -/
def BandDescribes (z lo hi : V → ℝ) : Prop :=
  ∀ v, lo v / ∑ w, hi w ≤ softDef z v ∧
       softDef z v ≤ hi v / ∑ w, lo w

omit [Nonempty V] in
/-- Корректность сертифицированного прогноза: попарно непересекающиеся
сертифицированные интервалы (зазор) плюс измерение «реальность внутри полосы»
заставляют сертифицированный прогноз (argmax рациональной середины) совпасть
с argmax истинного ранжирования — оба упорядочения, суррогата и истинного softmax,
ставят `b` строго выше каждого конкурента.
-/
theorem certified_forecast_sound {z lo hi : V → ℝ} {b : V}
    (hband : BandDescribes z lo hi)
    (hsep : ∀ a, a ≠ b →
      hi a / ∑ w, lo w < lo b / ∑ w, hi w) :
    ∀ a, a ≠ b →
      sandwichMid lo hi a < sandwichMid lo hi b ∧
      softDef z a < softDef z b := by
  intro a ha
  obtain ⟨hla, hha⟩ := hband a
  obtain ⟨hlb, hhb⟩ := hband b
  have hsep' := hsep a ha
  -- surrogate: mid a ≤ hi a / ∑ lo < lo b / ∑ hi ≤ mid b,
  -- where the endpoint orderings come from the band itself
  have hmid_le : lo a / ∑ w, hi w ≤ hi a / ∑ w, lo w :=
    le_trans hla hha
  have hmid_ge : lo b / ∑ w, hi w ≤ hi b / ∑ w, lo w :=
    le_trans hlb hhb
  refine ⟨?_, lt_of_le_of_lt hha (lt_of_lt_of_le hsep' hlb)⟩
  unfold sandwichMid
  linarith

/-! ## Числовой пример: реальная holdout-модель ns_0019 -/

/-- Точные рациональные нижние границы сэндвича holdout-модели
ns_0019 (прогон на живом ledger; `z` сдвинут на свой максимум, поэтому
граница логита класса 0 равна точно `1`). -/
noncomputable def loTB : Bool → ℝ := fun v =>
  if v then 13392445265761 / 16000000000000 else 1

/-- Точные рациональные верхние границы сэндвича той же
holdout-модели. -/
noncomputable def hiTB : Bool → ℝ := fun v =>
  if v then 16000000000000 / 18970981313761 else 1

/-- Сертифицированные интервалы ns_0019 не пересекаются: верхний конец
класса 1 `hi_1 / (lo_0 + lo_1)` строго ниже нижнего конца класса 0
`lo_0 / (hi_0 + hi_1)`
(≈ 0.4591 < 0.5425), сертифицировано через `norm_num` на
буквальных рациональных числах. -/
theorem trainer_benchmark_sep_example :
    hiTB true / ∑ w, loTB w < loTB false / ∑ w, hiTB w := by
  norm_num [loTB, hiTB]

/-- Применение сертифицированного прогноза: при посылке полосы
на реальной holdout-модели ns_0019 сертифицированный прогноз
(argmax середины) — класс `false`, и он совпадает
с argmax истинного ранжирования. Посылка полосы здесь
гипотеза; для сертифицированных полос это теорема
(см. мост измерения ниже). -/
example (z : Bool → ℝ) (hband : BandDescribes z loTB hiTB) :
    ∀ a, a ≠ false →
      sandwichMid loTB hiTB a < sandwichMid loTB hiTB false ∧
      softDef z a < softDef z false :=
  certified_forecast_sound hband
    (by intro a ha; cases a; exact absurd rfl ha; exact
      trainer_benchmark_sep_example)

/-! ## Мост измерения: BandDescribes — теорема

Поточечный сертифицированный экспоненциальный сэндвич влечёт нормализованное
свойство описания полосы; форма полосы бенчмарка — его частный случай. -/

/-- Softmax инвариантен к сдвигу: вычитание константы из каждого логита
умножает числитель и знаменатель на один и тот же экспоненциальный множитель,
поэтому `softDef` не меняется. -/
theorem softDef_shift (z : V → ℝ) (c : ℝ) (v : V) :
    softDef (fun w => z w - c) v = softDef z v := by
  have hsum : ∑ w, Real.exp (z w - c)
      = Real.exp (-c) * ∑ w, Real.exp (z w) := by
    simp only [Real.exp_sub, Real.exp_neg, div_eq_inv_mul,
      Finset.mul_sum]
  show Real.exp (z v - c) / _ = Real.exp (z v) / _
  rw [hsum, Real.exp_sub, Real.exp_neg]
  field_simp

/-- Мост измерения: если `lo ≤ e ^ (z ·) ≤ hi` выполнено
ПОТОЧЕЧНО (при `0 < lo`), то нормализованная сертифицированная полоса
описывает истинный softmax КАЖДОГО класса — в точности посылка
`BandDescribes` из `certified_forecast_sound`, теперь выведенная,
а не предполагаемая. -/
theorem bandDescribes_of_pointwise {z lo hi : V → ℝ}
    (hlo : ∀ v, lo v ≤ Real.exp (z v)) (hlo0 : ∀ v, 0 < lo v)
    (hhi : ∀ v, Real.exp (z v) ≤ hi v) :
    BandDescribes z lo hi :=
  fun v => rationalSoftmaxCert hlo hlo0 hhi v

/-- Форма полосы бенчмарка описывает: полосы на логитах,
сдвинутых на максимум, — `lo v = (1 + s v / n) ^ n`,
`hi v = 1 / (1 - s v / n) ^ n`, где `s v = z v - z b` и
`b` — любой максимизатор логита, — удовлетворяют поточечному сэндвичу
(`expLower_le_exp`, `exp_le_expUpper_inv`),
а значит, `BandDescribes`. Посылка строгого диапазона `-n < s v`
отражает защиту диапазона бенчмарка (построитель cs_terms_nm вне неё
HOLDит) и даёт `0 < lo`. -/
theorem bernoulliBandDescribes {n : ℕ} (hn : 0 < n)
    {z : V → ℝ} {b : V} (hmax : ∀ w, z w ≤ z b)
    (hgt : ∀ w, -n < z w - z b) :
    BandDescribes z
      (fun v => (1 + (z v - z b) / n) ^ n)
      (fun v => 1 / (1 - (z v - z b) / n) ^ n) := by
  have hnR : (0:ℝ) < n := by positivity
  have key := bandDescribes_of_pointwise
    (z := fun w => z w - z b)
    (fun v => expLower_le_exp hn (by have := hgt v; linarith))
    (fun v => pow_pos (by
      have h := hgt v
      have h2 : (-1:ℝ) < (z v - z b) / n := by
        rw [lt_div_iff₀ hnR]; linarith
      linarith) n)
    (fun v => exp_le_expUpper_inv hn (by
      have hb := hmax v
      linarith))
  unfold BandDescribes at key ⊢
  simpa only [softDef_shift z (z b)] using key

end Hagi.Theory.TrainerBenchmark
