import Mathlib

/-!
# TrimEconomics: безпотерьное урезание снижает порог окупаемости пропорционально

Порог окупаемости архиватора (`BreakevenCorpus.breakevenN`): `N* = bpw · P / gain`, где `P` — объём
модели, `gain` — выигрыш на байт, `bpw` — бит на параметр. Модель окупается при `N ≥ N*` (`pays`).

**Содержание.** `P` входит в `N*` линейно, поэтому урезание модели в `r` раз урезает порог ровно в
`r` раз (`breakeven_scales`), и окупаемость монотонна: если модель окупалась при большем `P`, она
окупается и при меньшем (`pays_mono_of_le`). Значит безпотерьное удаление сервисных данных есть
прямое улучшение экономики, а не косметика.

Численно (`docs/PRIORITY-FIXES.md` P2-180): живой чекпойнт `14 392 203` Б, безпотерьные вычеты
`6 824 348` Б (адаптеры `3 137 280` + реестр законов `995 468` + блочное хранилище `2 457 600`) =
**`47.4 %`**; остаток `7 567 855` Б есть `r = 0.5258`. Отсюда `N*` падает в `0.526` раза, и при
`N = 103.8` МБ **окупаются**: `fp16` (`77.3` МБ, запас `1.34×`), `2.26` бит (`84.0`, `1.24×`),
`2` бит (`74.4`, **`1.40×`**). Не окупаются: `fp32` (`146.9`, `0.71×`), `int8` (`122.5`, `0.85×`),
`4` бита (`119.8`, `0.87×`) — немонотонность по `bpw` сохраняется, её причина `gain_drop_dominates`.
-/

namespace Hagi.Theory.TrimEconomics

/-- Порог окупаемости `N* = bpw · P / gain`. -/
noncomputable def breakeven (bpw P gain : ℝ) : ℝ := bpw * P / gain

/-- **Модель окупается** при корпусе `N`: `N ≥ N*`. -/
def pays (N bpw P gain : ℝ) : Prop := breakeven bpw P gain ≤ N

/-- **Порог линеен по объёму модели**: урезание `P` в `r` раз урезает `N*` в `r` раз. -/
theorem breakeven_scales {bpw P gain r : ℝ} :
    breakeven bpw (P * r) gain = breakeven bpw P gain * r := by
  unfold breakeven
  ring

/-- **Окупаемость монотонна по объёму**: если модель окупалась при `P`, она окупается и при меньшем
    `P' ≤ P`. Значит безпотерьное урезание не может испортить окупаемость — только улучшить. -/
theorem pays_mono_of_le {N bpw gain P P' : ℝ} (hgain : 0 < gain) (hbpw : 0 ≤ bpw)
    (hle : P' ≤ P) (h : pays N bpw P gain) : pays N bpw P' gain := by
  unfold pays breakeven at *
  have h1 : bpw * P' / gain ≤ bpw * P / gain := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hgain)
    exact mul_le_mul_of_nonneg_left hle hbpw
  linarith

/-- **Урезание может включить окупаемость там, где её не было**: «окупается целиком» и «окупается
    после урезания» — разные утверждения, и второе слабее. -/
theorem trim_can_enable {bpw gain P P' : ℝ} (hgain : 0 < gain) (hbpw : 0 < bpw)
    (hle : P' < P) :
    breakeven bpw P' gain < breakeven bpw P gain := by
  unfold breakeven
  apply div_lt_div_of_pos_right _ hgain
  exact mul_lt_mul_of_pos_left hle hbpw

end Hagi.Theory.TrimEconomics
