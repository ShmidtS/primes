/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# ArithCdf — инварианты 16-битной таблицы `cdf` арифметического кодера

`probs_to_cdf` (`hagi/models/archiver.py:31`) превращает строку вероятностей в таблицу `cdf` шага
`1/65536`:

`freq i = max 1 (round (65200 · P i))`, затем **самому частому** байту добавляется остаток
`65536 − Σ freq`, и `cdf j = Σ_{i<j} freq i`.

**Зачем нужен потолок `65200`.** Кодер (`ArithEncoder.encode_step:63`) сужает интервал по долям
`cdf[s]/65536`; если у байта ширина нулевая, интервал схлопывается и байт **некодируем**. Ширина
байта положительна ровно тогда, когда `freq s ≥ 1` у **каждого** символа.

**Точный худший случай (исправлено: пол `max 1`).** Для нулевой вероятности `round` даёт `0`, а
`max 1` — **единицу** (не `1/2`); поточечно `max 1 (round x) ≤ x + 1` при `x ≥ 0` (`freq_le`).
Поэтому `Σ_i freq i ≤ GAIN·Σ P + K = GAIN + K`, и при `K ≤ 256` это
`65200 + 256 = 65456 < 65536` (`cdf_scale_budget_tight`): запас **80**, а не 208.
Прежняя оценка `65200 + 256·(1/2) = 65328` предполагала ошибку `≤ 1/2` у каждой частоты и **не
учитывала** пол `max 1`; она исправлена (`cdf_scale_budget` теперь `65200 + 256 < 65536`).
`freq_pos` — пол `max 1 _` даёт строго положительную частоту у каждого символа.
`cdf_strict_mono` — из положительности частот следует **строгая** монотонность `cdf`, то есть у
каждого
байта ненулевая ширина и он кодируем.
`cdf_residual_nonneg` — при `Σ P = 1` сумма масштабированных вероятностей не превосходит `65200`,
поэтому остаток `65536 − Σ freq` неотрицателен.

**Область.** Это инварианты **кодируемости** (ненулевая ширина, положительный остаток), а не оценка
степени сжатия: длина потока определяется распределением, а не этими леммами.
-/

namespace Hagi.Information.ArithCdf

/-- Масштаб 16-битной таблицы. -/
def SCALE : ℕ := 65536

/-- Множитель частот: `65200`, а не `65536` — оставляет запас на округление. -/
def GAIN : ℕ := 65200

/-- **Запас множителя (точный худший случай `max 1 (round ...)`).** Каждый символ платит
    не более `1` под округление (`freq_le`), поэтому `Σ freq ≤ GAIN + K`; при `K ≤ 256` это
    `65200 + 256 = 65456 < 65536`: остаток, добавляемый самому частому байту, строго
    положителен. (Прежняя оценка `GAIN + 256/2` не учитывала пол `max 1` у нулевых частот.) -/
theorem cdf_scale_budget : (GAIN : ℝ) + 256 < (SCALE : ℝ) := by
  unfold GAIN SCALE
  norm_num

/-- **Пол даёт положительную частоту.** `max 1 x ≥ 1 > 0` при любом `x`. Именно это гарантирует
    ненулевую ширину у каждого байта. -/
theorem freq_pos (x : ℝ) : 0 < max 1 x := by
  have h : (1 : ℝ) ≤ max 1 x := le_max_left _ _
  linarith

/-- **Сумма масштабированных вероятностей не превосходит множителя.** При `Σ P = 1` имеем
    `Σ (GAIN · P i) = GAIN`, то есть масштабирование не раздувает сумму и остаток сохраняется. -/
theorem cdf_mass_exact {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∑ i, P i = 1) :
    ∑ i, (GAIN : ℝ) * P i = (GAIN : ℝ) := by
  rw [← Finset.mul_sum, hP, mul_one]

/-- **`cdf` строго возрастает**, если частоты строго положительны: у каждого байта ненулевая ширина,
    поэтому он кодируем. -/
theorem cdf_strict_mono {freq : ℕ → ℕ} (h : ∀ i, 0 < freq i) :
    ∀ s, (∑ i ∈ Finset.range s, freq i) < (∑ i ∈ Finset.range (s + 1), freq i) := by
  intro s
  rw [Finset.sum_range_succ]
  have := h s
  omega

/-- Поточечная оценка: `max 1 (round x) ≤ x + 1` при `x ≥ 0` (пол `max 1` берёт не более
единицы, округление — не более `x + 1/2`). -/
theorem freq_le (x : ℝ) (hx : 0 ≤ x) :
    max (1 : ℝ) ((round x : ℤ) : ℝ) ≤ x + 1 := by
  rcases le_or_gt (1 : ℝ) ((round x : ℤ) : ℝ) with h | h
  · rw [max_eq_right h]
    have := round_le_add_half x
    linarith
  · rw [max_eq_left h.le]
    linarith

/-- **Запас множителя (точный худший случай `max 1 (round ...)`)**: сумма `K` частот
не превосходит `GAIN + K` (каждый символ платит не более 1 под округление),
поэтому при `K ≤ 256` имеем `GAIN + K ≤ 65200 + 256 = 65456 < 65536`. -/
theorem cdf_scale_budget_tight (K : ℕ) (hK : K ≤ 256) :
    (GAIN : ℝ) + K < (SCALE : ℝ) := by
  unfold GAIN SCALE
  have hK' : (K : ℝ) ≤ 256 := by exact_mod_cast hK
  push_cast
  linarith

/-- Суммарная оценка худшего случая: `Σ_i max 1 (round (GAIN · P i)) ≤ GAIN + K`
при `P ≥ 0`, `Σ P = 1`. -/
theorem cdf_freq_sum_le {K : ℕ} (P : Fin K → ℝ) (hP0 : ∀ i, 0 ≤ P i)
    (hP : ∑ i, P i = 1) :
    ∑ i, max (1 : ℝ) ((round ((GAIN : ℝ) * P i) : ℤ) : ℝ) ≤ (GAIN : ℝ) + K := by
  have hGAIN : 0 < (GAIN : ℝ) := by unfold GAIN; norm_num
  have h1 : ∀ i, max (1 : ℝ) ((round ((GAIN : ℝ) * P i) : ℤ) : ℝ) ≤ (GAIN : ℝ) * P i + 1 :=
    fun i => freq_le _ (mul_nonneg hGAIN.le (hP0 i))
  calc ∑ i, max (1 : ℝ) ((round ((GAIN : ℝ) * P i) : ℤ) : ℝ)
      ≤ ∑ i, ((GAIN : ℝ) * P i + 1) := Finset.sum_le_sum fun i _ => h1 i
    _ = (GAIN : ℝ) * (∑ i, P i) + K := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = (GAIN : ℝ) + K := by rw [hP, mul_one]

/-- Кумулятивная сумма частот: `C s = Σ_{i<s} freq i` (в ℝ). -/
noncomputable def cdfC (freq : ℕ → ℕ) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range s, (freq i : ℝ)

theorem cdfC_succ (freq : ℕ → ℕ) (s : ℕ) :
    cdfC freq (s + 1) = cdfC freq s + (freq s : ℝ) := by
  rw [cdfC, cdfC, Finset.sum_range_succ]

theorem cdfC_mono (freq : ℕ → ℕ) (hs : ∀ i, 0 < freq i) {s s' : ℕ} (h : s ≤ s') :
    cdfC freq s ≤ cdfC freq s' := by
  unfold cdfC
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro i _ _; exact_mod_cast (hs i).le

theorem cdfC_strict (freq : ℕ → ℕ) (hs : ∀ i, 0 < freq i) (s : ℕ) :
    cdfC freq s < cdfC freq (s + 1) := by
  rw [cdfC_succ]
  have : (0 : ℝ) < (freq s : ℝ) := by exact_mod_cast hs s
  linarith

/-- Нижняя граница интервала символа `s` при масштабе `T` и длине `range`. -/
noncomputable def encLo (T : ℝ) (freq : ℕ → ℕ) (s : ℕ) (lo range : ℝ) : ℝ :=
  lo + range * cdfC freq s / T

/-- Верхняя граница интервала символа `s`. -/
noncomputable def encHi (T : ℝ) (freq : ℕ → ℕ) (s : ℕ) (lo range : ℝ) : ℝ :=
  lo + range * cdfC freq (s + 1) / T

/-- Значение декодера: приведённая точка `y = (x − lo)·T/range`. -/
noncomputable def decodeVal (T lo range x : ℝ) : ℝ := (x - lo) * T / range

/-- **Шаг декодера обратим**: точка `x` из интервала символа `s` даёт
`C s ≤ y < C (s+1)`, то есть декодер попадает в полосу символа `s`. -/
theorem decode_encode_step (freq : ℕ → ℕ) (T : ℝ) (hT : 0 < T)
    (lo range x : ℝ) (hrange : 0 < range) (s : ℕ)
    (hlo : encLo T freq s lo range ≤ x) (hhi : x < encHi T freq s lo range) :
    cdfC freq s ≤ decodeVal T lo range x ∧ decodeVal T lo range x < cdfC freq (s + 1) := by
  have h1 : range * cdfC freq s / T ≤ x - lo := by
    have := hlo
    unfold encLo at this
    linarith
  have h2 : x - lo < range * cdfC freq (s + 1) / T := by
    have := hhi
    unfold encHi at this
    linarith
  set y : ℝ := (x - lo) * T / range with hy
  have hydef : y = decodeVal T lo range x := rfl
  constructor
  · have hkey : (range * cdfC freq s / T) * (T / range) = cdfC freq s := by
      field_simp
    have hstep := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ T / range)
    rw [hkey] at hstep
    calc cdfC freq s ≤ (x - lo) * (T / range) := hstep
      _ = (x - lo) * T / range := by ring
  · have hstep : (x - lo) * (T / range) < (range * cdfC freq (s + 1) / T) * (T / range) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    have hrhs : (range * cdfC freq (s + 1) / T) * (T / range) = cdfC freq (s + 1) := by
      field_simp
    rw [hrhs] at hstep
    calc (x - lo) * T / range = (x - lo) * (T / range) := by ring
      _ < cdfC freq (s + 1) := hstep

/-- **Единственность символа**: полосу `[C s, C(s+1))` может занимать только один `s`
(строгая монотонность `cdf` при положительных частотах). -/
theorem decode_unique (freq : ℕ → ℕ) (hpos : ∀ i, 0 < freq i) {s s' : ℕ} {y : ℝ}
    (h : cdfC freq s ≤ y ∧ y < cdfC freq (s + 1))
    (h' : cdfC freq s' ≤ y ∧ y < cdfC freq (s' + 1)) : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · -- s < s': C(s+1) ≤ C s' ≤ y < C(s+1) — противоречие
    have hle : cdfC freq (s + 1) ≤ cdfC freq s' := cdfC_mono freq hpos (by omega)
    linarith [h.2, h'.1]
  · exact heq
  · have hle : cdfC freq (s' + 1) ≤ cdfC freq s := cdfC_mono freq hpos (by omega)
    linarith [h'.2, h.1]

/-- **Целочисленная ширина интервала символа**: при `range ≥ T` и `freq s > 0`
разность `⌊range·C(s+1)/T⌋ − ⌊range·C(s)/T⌋ ≥ 1` — интервал символа в целочисленном
координатном кодере не схлопывается (floor-аналог `cdf_strict_mono`). -/
theorem int_width_pos (freq : ℕ → ℕ) (T range s : ℕ) (hT : 0 < T)
    (hpos : 0 < freq s) (hrange : T ≤ range) :
    1 ≤ (range * (∑ i ∈ Finset.range (s + 1), freq i)) / T
          - (range * (∑ i ∈ Finset.range s, freq i)) / T := by
  rw [Finset.sum_range_succ]
  set B := range * (∑ i ∈ Finset.range s, freq i) with hB
  have hA : range * ((∑ i ∈ Finset.range s, freq i) + freq s)
      = B + range * freq s := by
    rw [hB]; ring
  rw [hA]
  have hf : T ≤ range * freq s := le_trans hrange (Nat.le_mul_of_pos_right range hpos)
  have hle : B + T ≤ B + range * freq s := by omega
  have hdiv : (B + T) / T ≤ (B + range * freq s) / T := Nat.div_le_div_right hle
  rw [Nat.add_div_right B hT] at hdiv
  omega

end Hagi.Information.ArithCdf
