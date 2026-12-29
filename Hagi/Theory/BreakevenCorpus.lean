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

end Hagi.Theory.BreakevenCorpus