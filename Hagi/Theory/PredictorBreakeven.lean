import Hagi.Theory.VolumeMDLAdmissibility

/-!
# PredictorBreakeven: при каком CE модель окупает собственный объём

Вопрос «максимальное качество при минимальном объёме» сводится к сравнению двух способов
представить корпус:

* **плоское сжатие** того же корпуса: `C` байт (LZP/PPM и подобное);
* **модель + арифметическое кодирование по ней**: `M` байт модели плюс `N·H/(8·ln2)` байт кода,
  где `H` — перекрёстная энтропия модели в нат на символ.

Модель окупает своё существование только если второе не больше первого.

* `modelTotal M N H = M + N·H/(8·ln2)` — полный объём «модель + код».
* `frameVolume C` — объём плоского сжатия.
* `breakevenCE M N C = (C − M)·8·ln2/N` — **порог**: при `H` ниже него модель выигрывает, при `H`
  выше — проигрывает.
* `model_pays_of_le` — при `H` не выше порога модель выигрывает: `modelTotal ≤ C`.
  Порог не зависит от того, как измерен `H`, и считается из трёх чисел.
* `model_does_not_pay` — если `H` выше порога, никакое усложнение модели не окупает вложенные
  байты **до тех пор**, пока не снизит `H` ниже порога: байты модели входят в сравнение целиком.

Практическое следствие (числа — `docs/PRIORITY-FIXES.md` P2-140): при `M = 14 392 203` байт,
`N = 1.0384·10⁸` и `C` на уровне `2` бит/байт (`= 26.0` МБ) порог равен
`H* = (26.0·10⁶ − 14.4·10⁶)·8·ln2/1.0384·10⁸ = **0.6177**` ната на байт. Измеренные значения:
чистая модель `2.04` — **в 3.3 раза выше порога**, то есть **не окупается**; смесь
(модель + PPM + LZP) `0.63` — на паритете (`0.98×`); черновик `0.84` — не окупается. Вывод:
собственная предсказательная сила модели пока не покрывает её четырнадцати мегабайт, а смесь
выигрывает **за счёт посторонних экспертов**, не за счёт модели.
-/

namespace Hagi.Theory.PredictorBreakeven

open Real

/-- Полный объём «модель + арифметический код по ней», в байтах. -/
noncomputable def modelTotal (M N H : ℝ) : ℝ := M + N * H / (8 * Real.log 2)

/-- Объём плоского сжатия того же корпуса, в байтах. -/
noncomputable def frameVolume (C : ℝ) : ℝ := C

/-- **Порог окупаемости**: перекрёстная энтропия, при которой модель ровно сравнивается с плоским
    сжатием. -/
noncomputable def breakevenCE (M N C : ℝ) : ℝ := (C - M) * (8 * Real.log 2) / N

/-- **Модель окупается при `CE` не выше порога.** -/
theorem model_pays_of_le {M N C H : ℝ} (hN : 0 < N) (hln : 0 < 8 * Real.log 2)
    (h : H ≤ breakevenCE M N C) : modelTotal M N H ≤ frameVolume C := by
  unfold modelTotal frameVolume breakevenCE at *
  rw [le_div_iff₀ hN] at h
  have h1 : N * H / (8 * Real.log 2) ≤ C - M := by
    rw [div_le_iff₀ hln]
    nlinarith
  linarith

/-- **Модель не окупается при `CE` выше порога**: плоское сжатие строго меньше. -/
theorem model_does_not_pay {M N C H : ℝ} (hN : 0 < N) (hln : 0 < 8 * Real.log 2)
    (h : breakevenCE M N C < H) : frameVolume C < modelTotal M N H := by
  unfold modelTotal frameVolume breakevenCE at *
  rw [div_lt_iff₀ hN] at h
  have h1 : C - M < N * H / (8 * Real.log 2) := by
    rw [lt_div_iff₀ hln]
    nlinarith
  linarith

/-- Порог тем выше, чем лучше плоское сжатие: если `C` меньше байтов модели, порог отрицателен,
    то есть модель не окупается ни при какой точности. -/
theorem breakeven_negative_of_small_frame {M N C : ℝ} (hN : 0 < N) (hln : 0 < 8 * Real.log 2)
    (h : C < M) : breakevenCE M N C < 0 := by
  unfold breakevenCE
  have : C - M < 0 := by linarith
  exact div_neg_of_neg_of_pos (by nlinarith) hN

/-- Объём модели в байтах при `bpw` битах на параметр. -/
noncomputable def modelBytes (params bpw : ℝ) : ℝ := params * bpw / 8

/-- **Порог разрядности**: модель окупается тогда и только тогда, когда разрядность её хранения не
    выше `(C_без − C_с)·8/params`. Квантизация здесь — не оптимизация, а предусловие: при слишком
    большой разрядности модель не окупается **ни при какой точности предсказания**. -/
theorem bpw_threshold {params bpw C_without C_with : ℝ}
    (h : C_without - C_with < params * bpw / 8) :
    C_without < modelBytes params bpw + C_with := by
  unfold modelBytes
  linarith

/-- Обратная сторона: при разрядности не выше порога модель окупается с запасом. -/
theorem bpw_pays {params bpw C_without C_with : ℝ}
    (h : params * bpw / 8 ≤ C_without - C_with) :
    modelBytes params bpw + C_with ≤ C_without := by
  unfold modelBytes
  linarith

end Hagi.Theory.PredictorBreakeven

