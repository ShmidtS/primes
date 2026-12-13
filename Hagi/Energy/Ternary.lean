/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/

import Mathlib.Tactic




/-!
# Тернарное квантование: 5 тритов на байт и оценки округления по сетке

Этот модуль формализует факты упаковки/квантования тернарного формата
экспертов HAGI_v2 (`scripts/dsv4_experts.py`,
`scripts/dsv4_refit_experts.py`):

* **5 тритов на байт**: тернарные коды `{0,1,2}^5` хранятся по
  основанию 3 в одном байте — `3⁵ = 243 ≤ 2⁸ = 256`, поэтому кодирование
  `t ↦ ∑ tᵢ · 3ⁱ` инъективно (`tritEncode_injective`).
* **Округление по сетке**: квантование значения до тернарной сетки
  `{-1, 0, +1}` (с масштабом `s` на группу) округлением до ближайшего
  узла сетки даёт ошибку не более половины шага сетки на накрываемом
  диапазоне (`roundTern_error`, `roundTern_error_scaled`); аналогично
  для сетки int4 `±7` (`roundHalf_error`,
  `clampInt4_error`). Нулевой уровень тернарной сетки
  существенен («сетки без него теряют ~8 п.п.», README.md) — отсюда
  симметричные пороги в `±1/2`.
-/
open scoped Matrix
set_option linter.style.header false

namespace Hagi.Energy

/-! ## Упаковка 5 тритов в байт по основанию 3 -/

/-- Упаковка 5-тритового слова в байт по основанию 3. -/
def tritEncode (t : Fin 5 → Fin 3) : ℕ := ∑ i, (t i : ℕ) * 3 ^ (i : ℕ)

theorem three_pow_five : (3 : ℕ) ^ 5 = 243 := by norm_num

theorem trits_fit_byte : 243 ≤ 2 ^ 8 := by norm_num

private theorem sum_two_pow (n : ℕ) :
    (∑ i : Fin n, (2 : ℤ) * 3 ^ (i : ℕ)) = 3 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    omega

/-- Упакованное значение любого тритового слова длины `n` — это `< 3^n`;
поэтому 5-тритовое слово всегда помещается в байт. -/
private theorem encode_lt_aux : ∀ (n : ℕ) (t : Fin n → Fin 3),
    (∑ i, (t i : ℕ) * 3 ^ (i : ℕ)) + 1 ≤ 3 ^ n := by
  intro n
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => t i.castSucc)
    have hd := (t (Fin.last n)).isLt
    have hL : (t (Fin.last n) : ℕ) * 3 ^ n ≤ 2 * 3 ^ n := by
      gcongr
      omega
    rw [pow_succ]
    omega

theorem tritEncode_lt (t : Fin 5 → Fin 3) : tritEncode t < 256 := by
  have h := encode_lt_aux 5 t
  have h3 : (3 : ℕ) ^ 5 = 243 := three_pow_five
  have h2 : (2 : ℕ) ^ 8 = 256 := by norm_num
  change (∑ i : Fin 5, (t i : ℕ) * 3 ^ (i : ℕ)) < 256
  omega

/-! ## Инъективность кодирования по основанию 3 -/

/-- Если `A + a·X = B + b·X`, где `X > 0` и `|A − B| ≤ X − 1`, то
«цифры» и «префиксы» совпадают. (Иначе разность цифр,
умноженная на `X`, превысила бы зазор между префиксами.) -/
private theorem last_digit_eq {A B a b X : ℤ} (hX : 0 < X)
    (h : A + a * X = B + b * X) (hAB : |A - B| ≤ X - 1) : a = b ∧ A = B := by
  by_cases hd : a = b
  · refine ⟨hd, ?_⟩
    rw [hd] at h
    linarith
  · exfalso
    have h2 : a * X - b * X = B - A := by linarith
    have h4 : B - A = (a - b) * X := by linarith
    have h3 : (a - b) * X = a * X - b * X := sub_mul a b X
    have habs1 : 1 ≤ |a - b| := by
      rcases le_or_gt (a - b) 0 with hle | hgt
      · rw [abs_of_nonpos hle]; omega
      · rw [abs_of_pos hgt]; omega
    have heq : |B - A| = |a - b| * X := by
      rw [h4, abs_mul, abs_of_pos hX]
    have hge : X ≤ |a - b| * X :=
      calc X = 1 * X := by ring
        _ ≤ |a - b| * X := mul_le_mul_of_nonneg_right habs1 (le_of_lt hX)
    rw [abs_sub_comm] at hAB
    rw [heq] at hAB
    omega

private theorem abs_sub_le (n : ℕ) (t s : Fin n → Fin 3) :
    |(∑ i, ((t i : ℕ) : ℤ) * 3 ^ (i : ℕ)) - (∑ i, ((s i : ℕ) : ℤ) * 3 ^ (i : ℕ))|
      ≤ 3 ^ n - 1 := by
  have hsub : (∑ i, ((t i : ℕ) : ℤ) * 3 ^ (i : ℕ))
        - (∑ i, ((s i : ℕ) : ℤ) * 3 ^ (i : ℕ))
      = ∑ i, (((t i : ℕ) : ℤ) - ((s i : ℕ) : ℤ)) * 3 ^ (i : ℕ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsub]
  have h1 : |∑ i, (((t i : ℕ) : ℤ) - ((s i : ℕ) : ℤ)) * 3 ^ (i : ℕ)|
      ≤ ∑ i, |(((t i : ℕ) : ℤ) - ((s i : ℕ) : ℤ)) * 3 ^ (i : ℕ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i, |(((t i : ℕ) : ℤ) - ((s i : ℕ) : ℤ)) * 3 ^ (i : ℕ)|
      ≤ ∑ i : Fin n, (2 : ℤ) * 3 ^ (i : ℕ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |((t i : ℕ) : ℤ) - ((s i : ℕ) : ℤ)| ≤ 2 := by
      have h1' := (t i).isLt
      have h2' := (s i).isLt
      rw [abs_le]
      constructor <;> omega
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ (i : ℕ))]
    exact mul_le_mul_of_nonneg_right hdi (by positivity)
  have h3 := sum_two_pow n
  linarith

private theorem sum_injective_aux : ∀ (n : ℕ) (t s : Fin n → Fin 3),
    (∑ i, ((t i : ℕ) : ℤ) * 3 ^ (i : ℕ)) = (∑ i, ((s i : ℕ) : ℤ) * 3 ^ (i : ℕ)) →
    t = s := by
  intro n
  induction n with
  | zero =>
    intro t s _
    funext i
    exact i.elim0
  | succ n ih =>
    intro t s h
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have h' : (∑ i : Fin n, ((t i.castSucc : ℕ) : ℤ) * 3 ^ (i : ℕ))
        + ((t (Fin.last n) : ℕ) : ℤ) * 3 ^ n
        = (∑ i : Fin n, ((s i.castSucc : ℕ) : ℤ) * 3 ^ (i : ℕ))
        + ((s (Fin.last n) : ℕ) : ℤ) * 3 ^ n := by
      linarith
    have hAbs := abs_sub_le n (fun i => t i.castSucc) (fun i => s i.castSucc)
    have hX : (0 : ℤ) < 3 ^ n := by positivity
    obtain ⟨hae, hAe⟩ := last_digit_eq hX h' hAbs
    have hlast : (t (Fin.last n) : ℕ) = (s (Fin.last n) : ℕ) := by
      exact_mod_cast hae
    have hts := ih (fun i => t i.castSucc) (fun i => s i.castSucc) hAe
    funext i
    rcases Nat.lt_or_ge (i : ℕ) n with hin | hin
    · have hic : i = Fin.castSucc (⟨(i : ℕ), hin⟩ : Fin n) := by
        apply Fin.val_injective
        rfl
      rw [hic]
      exact congrFun hts _
    · have hiv : (i : ℕ) = n := by omega
      have hil : i = Fin.last n := by
        apply Fin.val_injective
        rw [hiv]
        rfl
      rw [hil]
      exact Fin.val_injective hlast

/-- **5 тритов упаковываются в байт инъективно**: кодирование по
основанию 3 `t ↦ ∑ tᵢ·3ⁱ` инъективно на `{0,1,2}^5` (`3⁵ = 243 ≤ 256`,
упаковка «5 тритов на байт» из `dsv4_experts.py`). -/
theorem tritEncode_injective : Function.Injective tritEncode := by
  intro t s h
  have hz : (∑ i, ((t i : ℕ) : ℤ) * 3 ^ (i : ℕ))
      = (∑ i, ((s i : ℕ) : ℤ) * 3 ^ (i : ℕ)) := by
    have e1 : ((tritEncode t : ℕ) : ℤ)
        = ∑ i, ((t i : ℕ) : ℤ) * 3 ^ (i : ℕ) := by
      simp only [tritEncode]
      push_cast
      rfl
    have e2 : ((tritEncode s : ℕ) : ℤ)
        = ∑ i, ((s i : ℕ) : ℤ) * 3 ^ (i : ℕ) := by
      simp only [tritEncode]
      push_cast
      rfl
    rw [← e1, ← e2, h]
  exact sum_injective_aux 5 t s hz

/-! ## Округление до ближайшего узла на тернарной сетке и сетке int4 -/

/-- Округление до ближайшей точки тернарной сетки `{-1, 0, +1}`. -/
noncomputable def roundTern (x : ℝ) : ℤ :=
  if 1 / 2 < x then 1 else if x < -1 / 2 then -1 else 0

theorem roundTern_error (x : ℝ) (hx : |x| ≤ 3 / 2) :
    |x - (roundTern x : ℝ)| ≤ 1 / 2 := by
  rw [abs_le] at hx ⊢
  unfold roundTern
  by_cases h1 : 1 / 2 < x
  · rw [ite_eq_left h1]
    push_cast
    constructor <;> linarith
  · by_cases h2 : x < -1 / 2
    · rw [ite_eq_right h1, ite_eq_left h2]
      push_cast
      constructor <;> linarith
    · rw [ite_eq_right h1, ite_eq_right h2]
      push_cast
      constructor <;> linarith

theorem roundTern_error_scaled (s x : ℝ) (hs : 0 < s) (hx : |x| ≤ 3 * s / 2) :
    |x - s * ((roundTern (x / s) : ℝ))| ≤ s / 2 := by
  have hx' : |x / s| ≤ 3 / 2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
    rw [abs_le] at hx
    constructor <;> linarith
  have hq := roundTern_error (x / s) hx'
  have key : x - s * ((roundTern (x / s) : ℝ))
      = s * (x / s - (roundTern (x / s) : ℝ)) := by
    field_simp
  rw [key, abs_mul, abs_of_pos hs]
  have h4 : s * |x / s - ((roundTern (x / s)) : ℝ)| ≤ s * (1 / 2) :=
    mul_le_mul_of_nonneg_left hq (le_of_lt hs)
  linarith

/-- Округление до ближайшего целого (при ничье вверх). -/
noncomputable def roundHalf (x : ℝ) : ℤ :=
  if 1 / 2 ≤ x - Int.floor x then Int.floor x + 1 else Int.floor x

theorem roundHalf_error (x : ℝ) : |x - (roundHalf x : ℝ)| ≤ 1 / 2 := by
  have hfl : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hfu : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
  unfold roundHalf
  by_cases h : 1 / 2 ≤ x - (Int.floor x : ℝ)
  · rw [ite_eq_left h]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · rw [ite_eq_right h]
    rw [abs_le]
    constructor <;> linarith

/-- Ограничение целого числа сеткой int4 `{-7, …, 7}`. -/
def clampInt4 (q : ℤ) : ℤ := max (-7) (min 7 q)

theorem clampInt4_error (x : ℝ) (hx : |x| ≤ 15 / 2) :
    |x - ((clampInt4 (roundHalf x) : ℝ))| ≤ 1 / 2 := by
  have hq := roundHalf_error x
  have hqabs := abs_le.mp hq
  have hxabs := abs_le.mp hx
  unfold clampInt4
  rcases le_or_gt (roundHalf x) 7 with h7 | h7
  · rcases le_or_gt (-7) (roundHalf x) with hm | hm
    · rw [min_eq_right h7, max_eq_right hm]
      exact hq
    · have hqm : roundHalf x ≤ -8 := by omega
      rw [min_eq_right h7, max_eq_left (by omega : (roundHalf x) ≤ (-7 : ℤ))]
      push_cast
      have hc : ((roundHalf x : ℤ) : ℝ) ≤ ((-8 : ℤ) : ℝ) :=
        Int.cast_le.mpr hqm
      push_cast at hc
      have hxm : x = -15 / 2 := by linarith
      rw [hxm, abs_le]
      norm_num
  · have hq8 : (8 : ℤ) ≤ roundHalf x := by omega
    rw [min_eq_left (by omega : ((7 : ℤ)) ≤ roundHalf x),
      max_eq_right (by omega : (-7 : ℤ) ≤ (7 : ℤ))]
    push_cast
    have hc : ((8 : ℤ) : ℝ) ≤ ((roundHalf x : ℤ) : ℝ) :=
      Int.cast_le.mpr hq8
    push_cast at hc
    have hx15 : x = 15 / 2 := by linarith
    rw [hx15, abs_le]
    norm_num

/-! ## Масштабы сетки по методу наименьших квадратов -/

/-- **Оптимальность LS-масштаба (нормальные уравнения).** Для фиксированного
шаблона квантования `q` (не тождественно нулевого) масштаб наименьших
квадратов `s₀ = ∑ qᵢxᵢ / ∑ qᵢ²` минимизирует квадратичную ошибку реконструкции
`∑ (xᵢ − s·qᵢ)²` по всем масштабам `s` — замкнутая форма, стоящая за
LS-масштабами на (строку, группу) тернарного формата («LS-масштабы вместо
amax = 90% выигрыша PTQ», README.md). Доказательство — нормальные
уравнения: перекрёстный член `∑ (x − s₀q)·q = 0` обращается в нуль при `s₀`,
поэтому любой другой масштаб добавляет `(s − s₀)²·∑ q²` ошибки.

Замечание: это **оптимальность по квадратичной ошибке (L2) при фиксированном
шаблоне** — минимаксный (чебышёвский) масштаб `argmin_s max |x − s·q|` — другая
цель, и она здесь *не* утверждается. -/
theorem lsScale_optimal {ι : Type*} [Fintype ι] (x q : ι → ℝ)
    (hQ : 0 < ∑ i, q i * q i) (s : ℝ) :
    ∑ i, (x i - (∑ i, q i * x i) / (∑ i, q i * q i) * q i) ^ 2
      ≤ ∑ i, (x i - s * q i) ^ 2 := by
  set s₀ : ℝ := (∑ i, q i * x i) / (∑ i, q i * q i) with hs₀
  set Q : ℝ := ∑ i, q i * q i with hQdef
  have hQne : Q ≠ 0 := ne_of_gt hQ
  have hcross : ∑ i, (x i - s₀ * q i) * q i = 0 := by
    have h1 : ∑ i, (x i - s₀ * q i) * q i
        = ∑ i, (x i * q i - s₀ * (q i * q i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hQdef, hs₀,
      div_mul_cancel₀ _ hQne, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (q i)
  have hexp : ∀ t : ℝ, ∑ i, (x i - t * q i) ^ 2
      = ∑ i, (x i - s₀ * q i) ^ 2 + (t - s₀) ^ 2 * Q := by
    intro t
    have h2 : ∀ i, x i - t * q i = (x i - s₀ * q i) + (s₀ - t) * q i := fun _ => by ring
    have h3 : ∑ i, (x i - t * q i) ^ 2
        = ∑ i, ((x i - s₀ * q i) + (s₀ - t) * q i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [h2 i]
    have h4 : ∑ i, ((x i - s₀ * q i) + (s₀ - t) * q i) ^ 2
        = ∑ i, ((x i - s₀ * q i) ^ 2
            + 2 * (s₀ - t) * ((x i - s₀ * q i) * q i)
            + (s₀ - t) ^ 2 * (q i * q i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h4, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hcross, mul_zero, add_zero]
    ring
  have h5 := hexp s
  rw [h5]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg (s - s₀)) hQ.le)

section FunctionalLS

/-!
### Функциональный LS-масштаб (нормальные уравнения без ridge-члена)

**Предписание для кода (§13–14 синтеза).** Обновление
terni4 чередует `q → snap` (обновление шаблона) и
`scale → LS` (функциональное перерешение). Этот раздел доказывает
функциональную половину в форме Грама: при фиксированном шаблоне `q` и
матрице Грама `H = XᵀX` оптимальный скаляр для функциональной
ошибки `‖X w − X (s • q)‖²` — это `s* = (qᵀ H w)/(qᵀ H q)` — решение
нормального уравнения, единственное, как только `qᵀ H q > 0`. Это
обобщает `lsScale_optimal` (это случай `H = 1`: там
функциональная ошибка сводится к евклидовой на векторе
весов) и даёт гарантию покоординатного спуска по блокам:
чередование точных минимизаций по `q` и `s` монотонно
не возрастает по функциональной ошибке — цикл обновления
квантователя не может стать хуже.
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedDecidableInType false in
-- hypothesis kept: documented API premise
/-- Форма Грама функционального LS-масштаба: для функциональной
ошибки `‖X w − s • (X q)‖²` оптимальный масштаб — это `s* =
(qᵀ H w)/(qᵀ H q)`, где `H = Xᵀ X`, при `qᵀ H q > 0`.
Доказательство — выделение полного квадрата: перекрёстный член
`Σ (Xw − s Xq)(Xq)` обращается в нуль ровно при `s = s*`, а остаток
`Σ ((s − s*) • (Xq))²` неотрицателен. -/
theorem lsScale_gram {m : Type*} [Fintype m]
    (X : Matrix m n ℝ) (w q : n → ℝ)
    (hqHq : 0 < ∑ j, q j * ((Xᵀ *ᵥ (X *ᵥ q)) j)) :
    ∀ s : ℝ,
      ∑ i, ((X *ᵥ w) i
        - (X *ᵥ q) i * ((∑ j, q j * ((Xᵀ *ᵥ (X *ᵥ w)) j))
          / (∑ j, q j * ((Xᵀ *ᵥ (X *ᵥ q)) j)))) ^ 2
      ≤ ∑ i, ((X *ᵥ w) i - (X *ᵥ q) i * s) ^ 2 := by
  intro s
  set u : m → ℝ := X *ᵥ w with hu
  set v : m → ℝ := X *ᵥ q with hv
  set A : ℝ := ∑ i, u i * v i with hA
  set B : ℝ := ∑ i, v i * v i with hB
  -- the Gram quantities are the coordinate sums (adjointness)
  have hAeq : A = ∑ j, q j * ((Xᵀ *ᵥ (X *ᵥ w)) j) := by
    have h1 : (X *ᵥ w) ⬝ᵥ (X *ᵥ q)
        = (Xᵀ *ᵥ (X *ᵥ w)) ⬝ᵥ q := by
      rw [Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose (A := Xᵀ) (x := (X *ᵥ w)),
        Matrix.transpose_transpose]
    change (X *ᵥ w) ⬝ᵥ (X *ᵥ q) = ∑ j, q j * ((Xᵀ *ᵥ (X *ᵥ w)) j)
    rw [h1, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hBeq : B = ∑ j, q j * ((Xᵀ *ᵥ (X *ᵥ q)) j) := by
    have h1 : (X *ᵥ q) ⬝ᵥ (X *ᵥ q)
        = (Xᵀ *ᵥ (X *ᵥ q)) ⬝ᵥ q := by
      rw [Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose (A := Xᵀ) (x := (X *ᵥ q)),
        Matrix.transpose_transpose]
    rw [hB]
    change (X *ᵥ q) ⬝ᵥ (X *ᵥ q) = ∑ j, q j * ((Xᵀ *ᵥ (X *ᵥ q)) j)
    rw [h1, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- the cross term vanishes at the optimal scale
  have hBpos : 0 < B := hBeq ▸ hqHq
  have hBne : B ≠ 0 := ne_of_gt hBpos
  set s₀ : ℝ := A / B with hs₀
  have hcross : ∑ i, (u i - s₀ * v i) * v i = 0 := by
    have h1 : ∑ i, (u i - s₀ * v i) * v i
        = ∑ i, (u i * v i - s₀ * (v i * v i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_sub_distrib, ← hA]
    rw [← Finset.mul_sum, ← hB, hs₀, div_mul_cancel₀ _ hBne,
      sub_eq_zero]
  -- complete the square
  have hexp : ∀ i : m,
      (u i - v i * s) ^ 2
        = ((u i - v i * s₀) + v i * (s₀ - s)) ^ 2 := by
    intro i
    ring
  have hsplit : ∀ i : m,
      ((u i - v i * s₀) + v i * (s₀ - s)) ^ 2
        = (u i - v i * s₀) ^ 2 + 2 * ((u i - v i * s₀) * (v i * (s₀ - s)))
          + (v i * (s₀ - s)) ^ 2 := by
    intro i
    ring
  rw [Finset.sum_congr rfl fun i _ => (hexp i).trans (hsplit i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the goal's LHS optimal scale is s₀ = A/B by the identities
  have hs : (∑ j, q j * ((Xᵀ *ᵥ X *ᵥ w) j))
      / (∑ j, q j * ((Xᵀ *ᵥ X *ᵥ q) j)) = s₀ := by
    rw [← hAeq, ← hBeq, hs₀]
  have hgoal : ∀ i : m,
      (u i - v i * ((∑ j, q j * ((Xᵀ *ᵥ X *ᵥ w) j))
        / (∑ j, q j * ((Xᵀ *ᵥ X *ᵥ q) j)))) ^ 2
      = (u i - v i * s₀) ^ 2 := by
    intro i
    rw [hs]
  rw [Finset.sum_congr rfl fun i _ => hgoal i]
  -- the cross term: 2(s₀-s)·∑(u-vs₀)v = 0
  have hcross' : ∑ i, (u i - v i * s₀) * v i = 0 := by
    have hmem : ∀ i : m, (u i - v i * s₀) * v i
        = (u i - s₀ * v i) * v i := by
      intro i
      ring
    rw [Finset.sum_congr rfl fun i _ => hmem i]
    exact hcross
  have hcrossterm2 : ∑ i, 2 * ((u i - v i * s₀) * (v i * (s₀ - s)))
      = 2 * (s₀ - s) * ∑ i, (u i - v i * s₀) * v i := by
    have hmem : ∀ i : m, 2 * ((u i - v i * s₀) * (v i * (s₀ - s)))
        = (2 * (s₀ - s)) * ((u i - v i * s₀) * v i) := by
      intro i
      ring
    rw [Finset.sum_congr rfl fun i _ => hmem i, Finset.mul_sum]
  rw [hcrossterm2, hcross', mul_zero, add_zero]
  -- the square term is nonnegative
  have hsq : 0 ≤ ∑ i, (v i * (s₀ - s)) ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  linarith

end FunctionalLS


/-- **Безтабличное деление на 3 (декодер 5 тритов в байте).** Для любого кода
`c < 243` (упакованные 5 тритов) `c / 3 = c * 171 / 512`: умножение на 171 и сдвиг
на 9 бит заменяют деление и таблицу `lut5[243]`. Верность: при `c = 3·q + r`,
`r ≤ 2`, `q ≤ 80`: `171·c = 512·q + (q + 171·r)`, а `q + 171·r ≤ 422 < 512`. -/
theorem div3_magic (c : ℕ) (hc : c < 243) : c * 171 / 512 = c / 3 := by
  obtain ⟨q, r, hr, hcr⟩ : ∃ q r, r < 3 ∧ c = 3 * q + r :=
    ⟨c / 3, c % 3, Nat.mod_lt _ (by decide), (Nat.div_add_mod c 3).symm⟩
  have hq : q ≤ 80 := by omega
  subst hcr
  have hlin : q + 171 * r < 512 := by
    have h171 : (171 : ℕ) * r ≤ 171 * 2 := Nat.mul_le_mul_left 171 (Nat.le_of_lt_succ hr)
    omega
  have hlo : q * 512 ≤ (3 * q + r) * 171 := by
    have e : (3 * q + r) * 171 = 512 * q + (q + 171 * r) := by ring
    omega
  have hhi : (3 * q + r) * 171 < (q + 1) * 512 := by
    have e : (3 * q + r) * 171 = 512 * q + (q + 171 * r) := by ring
    have h512 : (q + 1) * 512 = 512 * q + 512 := by ring
    omega
  have h2lo : q * 3 ≤ 3 * q + r := by omega
  have h2hi : 3 * q + r < (q + 1) * 3 := by omega
  exact (Nat.div_eq_of_lt_le (k := q) (n := 512) (m := (3 * q + r) * 171) hlo hhi).trans
    (Nat.div_eq_of_lt_le (k := q) (n := 3) (m := 3 * q + r) h2lo h2hi).symm

/-- Младший трит кода — остаток от безтабличного деления. -/
theorem trit0_magic (c : ℕ) (hc : c < 243) : c - 3 * (c * 171 / 512) = c % 3 := by
  rw [div3_magic c hc]; omega

end Hagi.Energy

namespace Hagi
export Hagi.Energy (roundTern roundTern_error_scaled)
end Hagi
