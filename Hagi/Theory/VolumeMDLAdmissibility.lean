import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# VolumeMDLAdmissibility: при какой цене объём допустим по MDL

Гейт вреда (`Hagi.Theory.MDLPriceUnits`) сравнивает выигрыш с ценой объёма

`price = 8·ln2·bytes / N`   (нат на символ),

где `bytes` — прирост объёма в байтах, `N` — число **оценённых символов**. Здесь фиксируется
обратная сторона того же закона: **сколько данных нужно, чтобы объём себя оправдал**.

* `mdlFactor = 8·ln 2` — цена байта в битах (`mdlFactor_pos`).
* `mdlPrice bytes N` — цена объёма в нат на символ.
* `breakEvenSymbols bytes gain` — число символов, при котором цена **равна** выигрышу `gain`:
  `N* = mdlFactor·bytes / gain`.
* `price_le_iff_breakEven_le` — **точное тождество**: цена не выше выигрыша тогда и только
  тогда, когда данных не меньше `N*`. То есть допустимость объёма по MDL — это не порог по
  байтам, а порог по **объёму доказательства**.
* `price_mono_in_bytes`, `price_antitone_in_symbols` — цена растёт с объёмом и падает с числом
  символов (тот же закон `1/N`, что и `GateDetectionBudget` — но здесь рост объёма, а там
  бюджет окон).
* `inadmissible_of_lt_breakEven` — если данных меньше `N*`, цена **строго** выше выигрыша.
* `required_data_multiple` — во сколько раз нужных данных больше, чем есть.

Практическое следствие (числа — в `docs/PRIORITY-FIXES.md` P2-133): при измеренной пользе
волокна `0.00211` ната/символ и `bytes = 815 920·4 = 3 263 680` точка окупаемости
`N* = 5.545·3 263 680 / 0.00211 ≈ 8.58·10⁹` символов, тогда как книга даёт порядка `1.5·10⁷`.
Разрыв — `561×`. Для модели целиком (`2 226 810·4 = 8 907 240` байт) нужны уже `2.34·10¹⁰`
символов. Для **надстроек** (банки, адаптеры, волокна) это верно буквально: их польза измерена
как разность `CE` при почти неизменной нулевой модели, поэтому она и есть их выигрыш, и объём
недопустим.

Для **ствола** так рассуждать нельзя: он и создаёт основной выигрыш над нулевой моделью, поэтому
его цена сравнивается с `CE_null − CE_model`, а не с абсолютным `CE`. В той же форме закона
(`price_le_iff_bytes_le_budget`) это даёт бюджет объёма `N·gain/(8·ln2)`: при `N = 1.5·10⁷` и
`gain = 4.17` (нулевая модель `4.5` ната/символ) бюджет `11.29 МБ` против факта `8.91 МБ`, запас
`1.27×`. То есть модель **целиком** объём оправдывает, но с запасом в десятки процентов, а не в
порядки — дальнейший рост требует роста данных.
-/

namespace Hagi.Theory.VolumeMDL

open Real

/-- Цена байта в битах: `8·ln 2`. Положительна, потому что `ln 2 > 0`. -/
noncomputable def mdlFactor : ℝ := 8 * Real.log 2

/-- Цена объёма в нат на символ при `N` оценённых символах. -/
noncomputable def mdlPrice (bytes N : ℝ) : ℝ := mdlFactor * bytes / N

/-- Число символов, при котором цена объёма равна выигрышу `gain`. -/
noncomputable def breakEvenSymbols (bytes gain : ℝ) : ℝ := mdlFactor * bytes / gain

/-- Множитель цены положителен. -/
theorem mdlFactor_pos : 0 < mdlFactor := by
  unfold mdlFactor
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- **Тождество допустимости**: цена не выше выигрыша тогда и только тогда, когда данных не
меньше точки окупаемости. Символы и байты входят только через это отношение. -/
theorem price_le_iff_breakEven_le {bytes gain N : ℝ} (hg : 0 < gain) (hN : 0 < N) :
    mdlPrice bytes N ≤ gain ↔ breakEvenSymbols bytes gain ≤ N := by
  unfold mdlPrice breakEvenSymbols
  rw [div_le_iff₀ hN, div_le_iff₀ hg]
  constructor <;> intro h <;> nlinarith

/-- **Бюджет объёма**: сколько байт можно позволить при `N` символах и выигрыше `gain`. -/
noncomputable def volumeBudget (N gain : ℝ) : ℝ := N * gain / mdlFactor

/-- **Инженерная форма закона**: цена не выше выигрыша тогда и только тогда, когда объём не
превышает бюджет. Это та же точка окупаемости, вывернутая на объём, — в таком виде её можно
применять к архитектуре: бюджет параметров считается из данных и качества. -/
theorem price_le_iff_bytes_le_budget {bytes gain N : ℝ} (hN : 0 < N) :
    mdlPrice bytes N ≤ gain ↔ bytes ≤ volumeBudget N gain := by
  unfold mdlPrice volumeBudget
  rw [div_le_iff₀ hN, le_div_iff₀ (mdlFactor_pos)]
  constructor <;> intro h <;> nlinarith

/-- Если данных меньше точки окупаемости, объём по MDL недопустим: цена строго выше выигрыша. -/
theorem inadmissible_of_lt_breakEven {bytes gain N : ℝ} (hg : 0 < gain)
    (hN : 0 < N) (h : N < breakEvenSymbols bytes gain) : gain < mdlPrice bytes N := by
  have hiff := price_le_iff_breakEven_le (bytes := bytes) (gain := gain) (N := N) hg hN
  have hnle : ¬ breakEvenSymbols bytes gain ≤ N := not_le.mpr h
  have hnp : ¬ mdlPrice bytes N ≤ gain := fun hc => hnle (hiff.mp hc)
  exact not_le.mp hnp

/-- Цена растёт с объёмом: больший объём при тех же данных дороже. -/
theorem price_mono_in_bytes {bytes₁ bytes₂ N : ℝ} (hN : 0 < N) (h : bytes₁ ≤ bytes₂) :
    mdlPrice bytes₁ N ≤ mdlPrice bytes₂ N := by
  unfold mdlPrice
  have hf := mdlFactor_pos
  exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hN)

/-- Цена падает с числом символов: тот же закон `1/N`, что и у предела обнаружения. -/
theorem price_antitone_in_symbols {bytes N₁ N₂ : ℝ} (hb : 0 < bytes) (h₁ : 0 < N₁)
    (h : N₁ ≤ N₂) : mdlPrice bytes N₂ ≤ mdlPrice bytes N₁ := by
  unfold mdlPrice
  have hf := mdlFactor_pos
  have hpos : 0 < mdlFactor * bytes := by nlinarith
  exact div_le_div_of_nonneg_left (le_of_lt hpos) h₁ h

/-- Во сколько раз нужных данных больше, чем есть. При `N < N*` множитель больше единицы. -/
theorem required_data_multiple {bytes gain N : ℝ} (hb : 0 < bytes) (hg : 0 < gain)
    (hN : 0 < N) (h : N < breakEvenSymbols bytes gain) :
    1 < breakEvenSymbols bytes gain / N := by
  have hbe : 0 < breakEvenSymbols bytes gain := by
    unfold breakEvenSymbols
    have hf := mdlFactor_pos
    exact div_pos (by nlinarith) hg
  rw [one_lt_div hN]
  exact h

end Hagi.Theory.VolumeMDL
