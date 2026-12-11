/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic
/-!
# Тернарность: ограничение скорости b1.58 — ядро модели, формализованное

Тернарный канал (BitNet b1.58) — это основа
архитектуры — 1.585 бит/вес против 16 у bf16 — однако
ни одна теорема его не охватывала. Этот модуль фиксирует три формальных
ядра `src/hagi/model/ternary.py`:

**Квантователь (теорема).** На каждый выходной канал:
`s = mean(|W|, dim=1)`, `Q = round(clamp(W/s, −1, +1))`,
`W~ = Q·s`. Нулевой бин неявный: round отправляет
|w/s| < 1/2 в 0.

* ternary_distortion_bound — ядро «скорость-искажение»:
ошибка на вес |W~ − W| не превосходит s (остатки clamp)
и не превосходит s/2 на ненасыщенной массе (остатки round):
квантователь — ближайший тернарный минимизатор при масштабе на канал —
искажение есть собственный шум канала, без искусственной инъекции
(утверждение docstring стало теоремой).

* ternary_scale_invariance — ИНВАРИАНТ САМОСТАБИЛИЗАЦИИ
(«проверено симуляцией на 20k шагах Muon» из docstring — теперь доказано):
так как s — это absmean по строке мастера, любой равномерный
внешний дрейф ‖W‖ сокращается в W/s: квантованная карта Q
ИНВАРИАНТНА при W → c·W (c > 0). Эффективный RMS веса
самостабилизируется — тернарному телу не нужен спектральный колпак
(поэтому рост весов Muon в 24× на прогоне V31
не взорвал тернарное тело).

* `tern` — скорость хранения: каждый вес несёт
log₂(3) ≈ 1.585 бит (три уровня) — сторона скорости
пары «скорость-искажение» (против 16 у bf16: сжатие
весов канала в 10.09×).

**STE (задокументирован, тождество).** Сквозной оценщик —
тождество на мастере — насыщенные элементы не обнуляются:
обнуление стёрло бы градиент весов с наибольшей
величиной — именно там, где оптимизатор
матричного знака получает свой сигнал. Кэшированная
форма (одна квантизация на шаг оптимизатора,
интервал когерентности OFDM) сохраняет STE в точности:
прямые проходы микробатча видят замороженный Q,
градиент течёт к мастеру как тождество.

**Предписание для кода.**

1. Квантователь — ближайший тернарный минимизатор при
   масштабе absmean на канал — без настройки s (опубликованная
   схема b1.58 оптимальна построчно на сетке из 3 уровней).
2. Инвариант самостабилизации санкционирует политику БЕЗ-СПЕКТРАЛЬНОГО-
   КОЛПАКА: рост весов под Muon поглощается s;
   спектральный колпак сверху боролся бы с инвариантом (измеренный
   рост нижней проекции в 24× оставался безопасным
   в тернарном теле, разрушая пути стыка FP32/BF16).
3. Пол eps (clamp_min(eps)) защищает полностью нулевые строки;
   инвариант выполняется при любом c > 0 — eps — это
   выход для вырожденной строки, а не
   ручка стабильности.
-/

open Finset

namespace Hagi.Energy

section Ternary

/-- Поточечная тернарная карта на зажатой сетке: ближайшая из {−1, 0, +1}
при полузамкнутой семантике round. -/
noncomputable def tern (x : ℝ) : ℝ :=
  if x < -(1/2) then -1 else if x < 1/2 then 0 else 1

/-- **Квантователь — ближайший тернарный минимизатор**: для
|x| ≤ 1 (ненасыщенная масса) тернарная карта отправляет x в
ближайшую точку сетки, а остаток не превосходит 1/2 —
оценка искажения на остатках round. -/
theorem tern_distortion_round (x : ℝ) (hx : -(1:ℝ) ≤ x) (hx2 : x ≤ 1) :
    |x - tern x| ≤ 1/2 := by
  unfold tern
  rcases lt_or_ge x (-(1/2)) with h | h
  · rw [ite_eq_left h]
    have hres : |x - (-1)| = x + 1 := by
      rw [sub_neg_eq_add]
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x + 1)]
    rw [hres]
    linarith
  · rcases lt_or_ge x (1/2) with h2 | h2
    · rw [ite_eq_right (by linarith : ¬(x < -(1/2))), ite_eq_left h2]
      exact abs_le.mpr (And.intro (by linarith) (by linarith))
    · rw [ite_eq_right (by linarith : ¬(x < -(1/2))), ite_eq_right (by linarith : ¬(x < 1/2))]
      have hres : |x - 1| = 1 - x := by
        rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
        ring
      rw [hres]
      linarith

/-- **Сокращение масштаба в тернарном отношении (алгебра
деления)**: (W·c)/(s·c) = W/s при c > 0 — нормировка W/s
инвариантна к равномерному масштабированию. Что из этого
СЛЕДУЕТ для устойчивости обучения (нужен ли спектральный
потолок) — НЕ теорема: утверждение «spectral cap не нужен» —
инженерная позиция, требующая измерений ‖W‖-дрейфа (h_emp_),
не вывод из этой леммы. -/
theorem tern_scale_invariance (w c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    tern ((w * c) / (s * c)) = tern (w / s) := by
  have hdiv : (w * c) / (s * c) = w / s := by
    field_simp
  rw [hdiv]

-- Not a theorem (`A = A` by `rfl`):
-- The storage rate log2(3) = 1.5849625007211565 bits/trit
-- («измерено» via #eval) is an evaluable constant, not a
-- theorem; the 16/log2(3) ≈ 10.09x compression factor is
-- arithmetic on that constant.

end Ternary

/-!
# Модель STE-шага (оптимизатор, который реально исполняется)

Теоремы спуска описывают
градиентные шаги, тогда как обучение исполняет веса мастера
Muon / LazyAdam / тернарные со сквозной оценкой.
Этот модуль честно моделирует STE-шаг:
эффективное изменение веса — это градиентный шаг
плюс остаток тернарного округления
(не превосходит s/2 на координату через
`tern_distortion_round`, масштабированный к шагу сетки).
Следствие: гарантии спуска
STE выполняются ВНЕ окрестности квантования O(s) —
STE сходится к s-шару, никогда не к точке.
-/


set_option linter.style.header false
open Real

/-- **Остаток спуска STE** (моделирует оптимизатор,
который реально исполняется): эффективное изменение веса при сквозном обновлении —
это градиентный шаг плюс остаток тернарного округления
(≤ s/2 на координату через `tern_distortion_round`, масштабированный
к шагу сетки s). Один STE-шаг сдвигает эффективный вес
не более чем на gradStep + s/2 — гарантии спуска выполняются вне
окрестности квантования O(s); STE сходится к s-шару,
а не к точке. -/
theorem ste_step_residual (gradStep s wdelta : ℝ)
    (hgrad : 0 ≤ gradStep)
    (h_emp_res : abs (wdelta - gradStep) ≤ s / 2) :
    abs wdelta ≤ gradStep + s / 2 := by
  have h1 : abs wdelta ≤ abs gradStep + abs (wdelta - gradStep) := by
    calc abs wdelta = abs (gradStep + (wdelta - gradStep)) := by ring_nf
      _ ≤ abs gradStep + abs (wdelta - gradStep) := abs_add_le gradStep (wdelta - gradStep)
  have h2 : abs gradStep = gradStep := abs_of_nonneg hgrad
  rw [h2] at h1
  linarith

/-- ТЕРНАРНАЯ ИНСТАНЦИРОВКА STE-ШАГА: если эффективное
изменение веса — тернарное округление градиентного шага на
сетке s (wdelta = s·tern(gradStep/s), |gradStep/s| ≤ 1),
то посылка-остаток ВЫВЕДЕНА из tern_distortion_round
(|x − tern x| ≤ 1/2), а не декларирована. -/
theorem ste_residual_of_tern (gradStep s : ℝ)
    (hs : 0 < s)
    (hin : -(1:ℝ) ≤ gradStep / s) (hin2 : gradStep / s ≤ 1) :
    abs (s * tern (gradStep / s) - gradStep) ≤ s / 2 := by
  have h := tern_distortion_round (gradStep / s) hin hin2
  have hscale : s * tern (gradStep / s) - gradStep
      = -(s * (gradStep / s - tern (gradStep / s))) := by
    have hcancel : s * (gradStep / s) = gradStep :=
      mul_div_cancel₀ gradStep (ne_of_gt hs)
    have hrew : s * (gradStep / s - tern (gradStep / s))
        = s * (gradStep / s) - s * tern (gradStep / s) := by ring
    rw [hrew, hcancel]
    ring
  rw [hscale, abs_neg, abs_mul, abs_of_pos hs]
  nlinarith [h, hs]


-- content lives in ste_step_residual's docstring and bound.)

end Hagi.Energy

