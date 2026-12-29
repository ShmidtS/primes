import Mathlib.Tactic

/-!
# BreakevenCorpus: при каком объёме корпуса модель окупает своё хранение

Выгода модели пропорциональна объёму данных (`gain · N` бит), цена хранения — нет (`bpw · P` бит).
Значит существует **порог объёма**, за которым модель окупается:

* `totalGain` — `gain · N`; `totalPrice` — `bpw · P`;
* `breakevenN` — `bpw · P / gain`, порог объёма;
* `pays_iff_breakeven` — модель окупается тогда и только тогда, когда `N ≥ N*`;
* `price_share_at_N` — доля цены, отнесённая к текущему объёму;
* `breakeven_shrinks_with_bpw` — при **сохранённой** выгоде меньшая разрядность снижает порог;
* `gain_drop_dominates` — **но** если выгода падает быстрее разрядности, порог может вырасти:
  именно поэтому int8 и 4 бита хуже fp16.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-155): при `P = 2 226 810` и текущем
`N = 1.0384·10⁸` порог окупаемости:

| режим | `bpw` | выгода, бит/байт | `N*`, МБ | рост корпуса |
|---|---:|---:|---:|---:|
| `fp32` | 32 | 0.2550 | 279.4 | 2.69× |
| fp16 | 16 | 0.2422 | 147.1 | 1.42× |
| int8 | 8 | 0.0765 | 232.9 | 2.24× |
| `4` бита | 4 | 0.0391 | 227.8 | 2.19× |
| `2.26` бита | 2.26 | 0.0315 | 159.8 | 1.54× |
| **`2` бита** | 2 | 0.0315 | **141.4** | **1.36×** |

То есть модель **не убыточна по природе** — она убыточна **на этом объёме**. При хранении в `2`
бита достаточно, чтобы корпус вырос в `1.36` раза (`141` МБ), и модель начнёт окупать свои байты.
-/

namespace Hagi.Theory.BreakevenCorpus

/-- Выгода модели в битах на объёме `N` при скорости `gain` бит/байт. -/
def totalGain (gain N : ℝ) : ℝ := gain * N

/-- Цена хранения в битах: `bpw` бит на параметр на `P` параметров. -/
def totalPrice (bpw P : ℝ) : ℝ := bpw * P

/-- Порог объёма, за которым выгода покрывает цену. -/
noncomputable def breakevenN (gain bpw P : ℝ) : ℝ := bpw * P / gain

/-- **Модель окупается тогда и только тогда, когда объём не ниже порога.** -/
theorem pays_iff_breakeven {gain N bpw P : ℝ} (hg : 0 < gain) :
    totalPrice bpw P ≤ totalGain gain N ↔ breakevenN gain bpw P ≤ N := by
  unfold totalPrice totalGain breakevenN
  rw [div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- **При сохранённой выгоде меньшая разрядность снижает порог.** -/
theorem breakeven_shrinks_with_bpw {gain P bpw₁ bpw₂ : ℝ} (hg : 0 < gain) (hP : 0 < P)
    (h : bpw₁ < bpw₂) : breakevenN gain bpw₁ P < breakevenN gain bpw₂ P := by
  unfold breakevenN
  gcongr

/-- **Если выгода падает быстрее разрядности, порог растёт.** Это и объясняет, почему `int8` и
    `4` бита хуже `fp16`, хотя хранят компактнее. -/
theorem gain_drop_dominates {P bpw₁ bpw₂ g₁ g₂ : ℝ} (hP : 0 < P) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hratio : bpw₂ / g₂ < bpw₁ / g₁) :
    breakevenN g₂ bpw₂ P < breakevenN g₁ bpw₁ P := by
  unfold breakevenN
  have key : bpw₂ * P / g₂ < bpw₁ * P / g₁ := by
    rw [div_lt_div_iff₀ hg₂ hg₁]
    rw [div_lt_div_iff₀ hg₂ hg₁] at hratio
    nlinarith
  linarith

/-- **Доля цены, приходящаяся на один байт корпуса**: `bpw·P/N`. -/
noncomputable def pricePerByte (bpw P N : ℝ) : ℝ := bpw * P / N

/-- **Цена на байт падает с объёмом** — механизм окупаемости. -/
theorem price_per_byte_falls {bpw P N N' : ℝ} (h : 0 < bpw * P) (hNN : N < N') (hN : 0 < N) :
    pricePerByte bpw P N' < pricePerByte bpw P N := by
  unfold pricePerByte
  gcongr



/-! ## Монотонность порога по объёму модели

`breakevenN gain bpw P = bpw · P / gain` линеен по `P`, поэтому урезание модели в `r` раз урезает
порог ровно в `r` раз (`breakevenN_scales`), и окупаемость монотонна: окупавшаяся при большем `P`
модель окупается и при меньшем (`pays_mono_of_le`). Значит безпотерьное удаление сервисных данных
есть прямое улучшение экономики, и оно не может испортить окупаемость.

Численно (`docs/PRIORITY-FIXES.md` P2-180): живой чекпойнт `14 392 203` Б, безпотерьные вычеты
`6 824 348` Б (`47.4 %`), `r = 0.5258`; при `N = 103.8` МБ окупаются `2` бита (`N* = 74.4` МБ,
запас `1.40×`), `2.26` бита (`84.0`, `1.24×`), `fp16` (`77.3`, `1.34×`).
-/

/-- **Порог линеен по объёму модели**: урезание `P` в `r` раз урезает `N*` в `r` раз. -/
theorem breakevenN_scales {gain bpw P r : ℝ} :
    breakevenN gain bpw (P * r) = breakevenN gain bpw P * r := by
  unfold breakevenN
  ring

/-- **Окупаемость монотонна по объёму**: окупавшаяся при `P` модель окупается и при `P' ≤ P`. -/
theorem pays_mono_of_le {N gain bpw P P' : ℝ} (hgain : 0 < gain) (hbpw : 0 ≤ bpw)
    (hle : P' ≤ P) (h : breakevenN gain bpw P ≤ N) : breakevenN gain bpw P' ≤ N := by
  unfold breakevenN at *
  have h1 : bpw * P' / gain ≤ bpw * P / gain := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hgain)
    exact mul_le_mul_of_nonneg_left hle hbpw
  linarith

/-- **Урезание строго снижает порог**, то есть «окупается целиком» и «окупается после урезания» —
    разные утверждения, и второе слабее. -/
theorem trim_lowers_breakeven {gain bpw P P' : ℝ} (hgain : 0 < gain) (hbpw : 0 < bpw)
    (hle : P' < P) :
    breakevenN gain bpw P' < breakevenN gain bpw P := by
  unfold breakevenN
  apply div_lt_div_of_pos_right _ hgain
  exact mul_lt_mul_of_pos_left hle hbpw

/-- **Производный порог числа использований волокна.** Волокно даёт `gain` нат/байт на домене
    размера `S` и стоит `cost` байт. Экономия за одно использование `gain·S/8` байт, значит волокно
    окупается при `gain·S/8 · reuse ≥ cost` ⟺ **`reuse ≥ 8·cost / (gain·S)`**.

    Измерено (`PRIORITY-FIXES.md` P2-226): `gain = 0.0909`, `cost = 13 393` Б, `S = 200` КБ ⇒
    **`reuse ≥ 5.9`**, то есть `≥ 6` проходов; при одном — `0.17×`. Волокно полезно качественно
    (`−0.0909` нат) и строго доменно (`+0.04…+0.19` нат чужому, P2-227). -/
theorem fiber_min_reuse {gain S cost reuse : ℝ} (hg : 0 < gain) (hS : 0 < S) :
    (gain * S / 8 * reuse ≥ cost ↔ reuse ≥ 8 * cost / (gain * S)) := by
  have h : 0 < gain * S := mul_pos hg hS
  constructor
  · intro h1
    rw [ge_iff_le, div_le_iff₀ (by positivity)]
    nlinarith
  · intro h1
    rw [ge_iff_le] at *
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith

end Hagi.Theory.BreakevenCorpus
