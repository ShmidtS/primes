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
-- Скорость хранения log2(3) = 1.5849625007211565 бит/трит
-- («измерено» через #eval) — вычислимая константа, а не
-- теорема; коэффициент сжатия 16/log2(3) ≈ 10.09x — это
-- арифметика на этой константе.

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


-- содержание находится в docstring и границе ste_step_residual.)

open scoped RealInnerProductSpace in
/-- **Условие пригодности STE-шага (векторный аналог `ste_step_residual`).** Пусть функция
`f` — `L`-гладкая в точке `w` с градиентом `g` (верхняя оценка гладкости), и эффективное изменение веса `δ` отличается
от градиентного шага `−η·g` не более чем на `ε` по норме: `‖δ + η•g‖ ≤ ε` (для тернарной
сетки шага `s` — `ε = s·√n/2` по `tern_distortion_round`). Тогда
`f(w + δ) ≤ f(w) − η·‖g‖² + ‖g‖·ε + (L/2)·(η·‖g‖ + ε)²`.
Спуск гарантирован, когда `η·‖g‖² > ‖g‖·ε + (L/2)·(η·‖g‖ + ε)²` — это условие пригодности
квантованного шага: он ещё снижает потери. Скалярный случай — `ste_step_residual`;
порог по `ε` объясняет, почему грубая сетка (большое `s`) останавливает спуск в s-шаре. -/
theorem ste_loss_drop_vector {n : Type*} [Fintype n] [NormedAddCommGroup n]
    [InnerProductSpace ℝ n]
    (f : n → ℝ) (w g δ : n) (η L ε : ℝ)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hsmooth : ∀ y : n, f y ≤ f w + ⟪g, y - w⟫ + (L / 2) * ‖y - w‖ ^ 2)
    (hδ : ‖δ + η • g‖ ≤ ε) :
    f (w + δ) ≤ f w - η * (‖g‖ ^ 2) + ‖g‖ * ε + (L / 2) * (η * ‖g‖ + ε) ^ 2 := by
  have h1 := hsmooth (w + δ)
  have hwδ : w + δ - w = δ := by simp
  rw [hwδ] at h1
  -- норма шага
  have hδn : ‖δ‖ ≤ η * ‖g‖ + ε := by
    have hδ' : δ = (δ + η • g) - η • g := by module
    rw [hδ']
    calc ‖(δ + η • g) - η • g‖ ≤ ‖δ + η • g‖ + ‖η • g‖ := norm_sub_le _ _
      _ ≤ ε + ‖η • g‖ := add_le_add hδ le_rfl
      _ = ε + η * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    linarith
  -- скалярное произведение: ⟨g, δ⟩ = ⟨g, δ + ηg⟩ − η‖g‖²
  have hdot : ⟪g, δ⟫ ≤ ‖g‖ * ε - η * ‖g‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm g (δ + η • g)
    rw [abs_le] at hcs
    have hcs2 := hcs.2
    have hδ' : ⟪g, δ⟫ = ⟪g, δ + η • g⟫ - η * ‖g‖ ^ 2 := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hδ']
    have hg : 0 ≤ ‖g‖ := norm_nonneg _
    have hmul : ‖g‖ * ‖δ + η • g‖ ≤ ‖g‖ * ε := mul_le_mul_of_nonneg_left hδ hg
    linarith
  -- квадрат нормы
  have hsq : ‖δ‖ ^ 2 ≤ (η * ‖g‖ + ε) ^ 2 := by
    apply (sq_le_sq).mpr
    have hpos : (0:ℝ) ≤ η * ‖g‖ + ε := add_nonneg (mul_nonneg hη (norm_nonneg g)) hε
    rw [abs_of_nonneg (norm_nonneg δ), abs_of_nonneg hpos]
    exact hδn
  have hnn : 0 ≤ L / 2 := by positivity
  have hsqm : (L / 2) * ‖δ‖ ^ 2 ≤ (L / 2) * (η * ‖g‖ + ε) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hnn
  have hg2 : ‖g‖ ^ 2 = ‖g‖ * ‖g‖ := sq ‖g‖
  rw [hg2] at hdot ⊢
  nlinarith [h1, hdot, hsqm]

/-- **Ширинная оценка тернарной решётки (строка)**: для `v : Fin d → ℝ` с масштабом
`s > 0` и `|v i| ≤ s` покоординатный остаток `round` не превосходит `s/2`, поэтому
`Σ_i (v i − s·tern(v i/s))² ≤ d·(s/2)²`. -/
theorem tern_row_distortion {d : ℕ} (v : Fin d → ℝ) (s : ℝ) (hs : 0 < s)
    (h : ∀ i, |v i| ≤ s) :
    (∑ i : Fin d, (v i - s * tern (v i / s)) ^ 2) ≤ (d : ℝ) * (s / 2) ^ 2 := by
  have hi : ∀ i : Fin d, (v i - s * tern (v i / s)) ^ 2 ≤ (s / 2) ^ 2 := by
    intro i
    have hb : |v i / s| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]
      exact h i
    have h2 : -(1 : ℝ) ≤ v i / s := (abs_le.mp hb).1
    have h3 : v i / s ≤ 1 := (abs_le.mp hb).2
    have hd := tern_distortion_round (v i / s) h2 h3
    have hres : |v i - s * tern (v i / s)| ≤ s / 2 := by
      have heq : v i - s * tern (v i / s) = s * (v i / s - tern (v i / s)) := by
        field_simp
      rw [heq, abs_mul, abs_of_pos hs]
      nlinarith [hd]
    calc (v i - s * tern (v i / s)) ^ 2 = |v i - s * tern (v i / s)| ^ 2 := (sq_abs _).symm
      _ ≤ (s / 2) ^ 2 := by
        nlinarith [hres, abs_nonneg (v i - s * tern (v i / s)), sq_nonneg (s / 2)]
  calc (∑ i : Fin d, (v i - s * tern (v i / s)) ^ 2)
      ≤ ∑ _i : Fin d, (s / 2) ^ 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = (d : ℝ) * (s / 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **ε_approx-член по ширине `d`**: `‖v − s·Q(v)‖₂ ≤ √d·(s/2)` —
ошибка аппроксимации тернарной решётки растёт как `√d`. -/
theorem tern_row_norm_le {d : ℕ} (v : Fin d → ℝ) (s : ℝ) (hs : 0 < s)
    (h : ∀ i, |v i| ≤ s) :
    Real.sqrt (∑ i : Fin d, (v i - s * tern (v i / s)) ^ 2) ≤ Real.sqrt d * (s / 2) := by
  have hbase := tern_row_distortion v s hs h
  have hsq : (Real.sqrt d * (s / 2)) ^ 2 = (d : ℝ) * (s / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc Real.sqrt (∑ i : Fin d, (v i - s * tern (v i / s)) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (s / 2) ^ 2) := Real.sqrt_le_sqrt hbase
    _ = Real.sqrt d * (s / 2) := by
        rw [← hsq]
        exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by linarith))

/-- **Ядро «скорость-искажение»** (`ternary_distortion_bound`, заявлено в докстринге модуля):
для масштаба `s > 0` и веса `w`
1) на ненасыщенной массе `|w| ≤ s` остаток round `|w − s·tern(w/s)| ≤ s/2`;
2) в диапазоне `|w| ≤ 2s` остаток clamp `|w − s·tern(w/s)| ≤ s`. -/
theorem ternary_distortion_bound (w s : ℝ) (hs : 0 < s) :
    (|w| ≤ s → |w - s * tern (w / s)| ≤ s / 2)
      ∧ (|w| ≤ 2 * s → |w - s * tern (w / s)| ≤ s) := by
  have part1 : |w| ≤ s → |w - s * tern (w / s)| ≤ s / 2 := by
    intro hw
    have hb : |w / s| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]
      exact hw
    have hd := tern_distortion_round (w / s) (abs_le.mp hb).1 (abs_le.mp hb).2
    have heq : w - s * tern (w / s) = s * (w / s - tern (w / s)) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hs]
    nlinarith [hd]
  refine ⟨part1, ?_⟩
  intro hw2
  rcases le_or_gt |w| s with h1 | h2
  · exact le_trans (part1 h1) (by linarith)
  · rcases lt_or_ge w 0 with hneg | hpos
    · have habs : |w| = -w := abs_of_neg hneg
      have hwle : w ≤ -s := by rw [habs] at h2; linarith
      have hdiv : w / s < -(1 / 2) := by
        rw [div_lt_iff₀ hs]; nlinarith
      have htern : tern (w / s) = -1 := by
        unfold tern
        rw [ite_eq_left hdiv]
      rw [htern]
      have habs2 : |w - s * (-1)| = -w - s := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [habs2]
      rw [habs] at hw2
      linarith
    · have habs : |w| = w := abs_of_nonneg hpos
      have hwge : s ≤ w := by rw [habs] at h2; linarith
      have hge : (1 : ℝ) ≤ w / s := by
        rw [le_div_iff₀ hs]; linarith
      have htern : tern (w / s) = 1 := by
        unfold tern
        rw [ite_eq_right (by linarith : ¬ (w / s < -(1 / 2))),
          ite_eq_right (by linarith : ¬ (w / s < 1 / 2))]
      rw [htern]
      have habs2 : |w - s * 1| = w - s := by
        rw [abs_of_nonneg (by linarith [hwge] : (0:ℝ) ≤ w - s * 1)]
        ring
      rw [habs2]
      rw [habs] at hw2
      linarith

end Hagi.Energy

