/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Contracts.HadamardTernaryBridge
set_option linter.style.header false
set_option linter.style.openClassical false

/-!
# Оценка тернарной ошибки при размытии Адамаром (средний случай,
детерминированная)

«Теорема о контракции реального
квантайзера. Худший случай даёт (α≈0.106,
ε), а для блоков после Адамара нужна средняя версия: измерено ≈0.33».
Этот модуль даёт честное формализуемое ядро «средней версии»:
ДЕТЕРМИНИРОВАННАЯ картина координатного/энергетического размытия, без теории
меры.

Механизм (в стиле QuIP#, но привязанный к носителям ЭТОГО репозитория —
`Hagi.Core.hadamardOrthonormal` и `Hagi.Runtime.qTern`):

* `hadamard_spread_bound` — Парсеваль: ортонормальное преобразование
  Адамара ТОЧНО сохраняет энергию, `∑ (Hx)² = ∑ x²`. Размытие — не потеря
  энергии, а её перемещение.
* `hadamard_large_coord_count_le` — подсчёт Маркова на этой энергии: #{j:
  |Hx j| > t} · t² ≤ ‖x‖². Большими могут быть лишь немногие координаты.
* `hadamard_ternary_error_bound` — главное разложение: полная тернарная
  ошибка квантования на образе Адамара не больше
  `2^k·(s/2)² + (energy in out-of-range coordinates)` —
  `n·ε_small² + energy-above-threshold`, где ε_small = s/2 есть точный
  половинный шаг `qTern_error_in` носителя.
* `hadamard_ternary_error_bound_of_spread` — условная ρ-форма: если
  энергия вне диапазона ≤ ρ·‖x‖², ошибка ≤ n(s/2)² + ρ‖x‖².
  `hadamard_ternary_error_worst_case` — безусловная ссылка при ρ = 1. ρ <
  1 есть ПОСЫЛКА (как μ-некогерентность моста): Адамар НЕ размывает
  универсально — см. `hadamard_not_universally_incoherent` моста.

Замечания о честности: «средний случай» здесь означает детерминированную
посылку о доле энергии, а НЕ вероятностное усреднение по сфере (теория
меры вне охвата). Эмпирические константы (худший случай α ≈ 0.106,
измерено после Адамара ≈ 0.33) остаются в этом docstring только как
мотивация — теоремы не несут эмпирических чисел. Координаты в масштабе
вносят ε_small = s/2 на координату, а не 0 (вещественная тернарная сетка
не точна на ℝ); это честная конкретизация ε_small.
-/

open scoped Matrix Classical
open Hagi.Core Hagi.Runtime Hagi.Contracts.HadamardTernaryBridge

namespace Hagi.Contracts.HadamardSpread

/-! ## 1. Парсеваль (точная энергия) для ортонормального Адамара -/

/-- **`hadamard_spread_bound`** — Парсеваль
для ортонормального преобразования
Сильвестра: `∑ j, (Hx) j ^ 2 = ∑ j, x j * x j`. Нормированный Адамар (элементы
±1/√(2^k), см. `Hagi.Core.hadamardOrthonormal`) точно сохраняет энергию —
ортогональность (`hadamardOrthonormal_mul_transpose`) плюс симметрия
(`hadamardOrthonormal_transpose`) через `dotProduct_mulVec`. -/
theorem hadamard_spread_bound {k : ℕ} (x : (Fin k → ZMod 2) → ℝ) :
    ∑ j, ((hadamardOrthonormal k *ᵥ x) j) ^ 2 = ∑ j, x j * x j := by
  have hsymm := hadamardOrthonormal_transpose k
  have hHT : (hadamardOrthonormal k)ᵀ * hadamardOrthonormal k = 1 := by
    have h2 := hadamardOrthonormal_mul_transpose (k := k)
    rw [hsymm] at h2
    rw [hsymm]
    exact h2
  have h1 : ∑ j, ((hadamardOrthonormal k *ᵥ x) j) ^ 2
      = dotProduct (hadamardOrthonormal k *ᵥ x) (hadamardOrthonormal k *ᵥ x) := by
    simp [dotProduct, pow_two]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hHT, Matrix.one_mulVec]
  rfl

/-- **`hadamard_spread_bound_image`** — Парсеваль через переиндексацию моста
`hadamardImage x : Fin (2^k) → ℝ`: энергия переиндексированного образа Адамара равна
энергии источника. Инвариантность относительно
переиндексации (`Fintype.sum_equiv`) —
нет зависимости от выбора биекции. -/
theorem hadamard_spread_bound_image {k : ℕ} (x : (Fin k → ZMod 2) → ℝ) :
    ∑ i, (hadamardImage x i) ^ 2 = ∑ j, x j * x j := by
  have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp
  unfold hadamardImage
  calc ∑ i : Fin (2 ^ k), ((hadamardOrthonormal k *ᵥ x)
        ((Fintype.equivFinOfCardEq hcard).symm i)) ^ 2
      = ∑ j : (Fin k → ZMod 2), ((hadamardOrthonormal k *ᵥ x) j) ^ 2 :=
        Fintype.sum_equiv (Fintype.equivFinOfCardEq hcard).symm
          (fun i => ((hadamardOrthonormal k *ᵥ x)
            ((Fintype.equivFinOfCardEq hcard).symm i)) ^ 2)
          (fun j => ((hadamardOrthonormal k *ᵥ x) j) ^ 2)
          (fun i => by simp)
    _ = ∑ j, x j * x j := hadamard_spread_bound x

/-! ## 2. Лемма подсчёта Маркова на энергии преобразования -/

/-- **`hadamard_large_coord_count_le`** —
лемма подсчёта Маркова: для `t > 0` число
координат преобразования с `|Hx j| > t` удовлетворяет `count · t² ≤ ∑ x²`. Каждая
большая координата несёт больше `t²` (сохранённой по Парсевалю) энергии, поэтому
большие координаты пропорционально редки — детерминированное ядро истории размытия
после Адамара. Сформулирована на типе индексов источника; переиндексация не
участвует. -/
theorem hadamard_large_coord_count_le {k : ℕ} (t : ℝ) (ht : 0 < t)
    (x : (Fin k → ZMod 2) → ℝ) :
    ((Finset.univ.filter
        (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|)).card : ℝ) * t ^ 2
      ≤ ∑ j, x j * x j := by
  have hle : ∀ j ∈ Finset.univ.filter
      (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|),
      t ^ 2 ≤ ((hadamardOrthonormal k *ᵥ x) j) ^ 2 := by
    intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    have habs : 0 ≤ |(hadamardOrthonormal k *ᵥ x) j| := abs_nonneg _
    have h2 : t ^ 2 < |(hadamardOrthonormal k *ᵥ x) j| ^ 2 := by nlinarith
    rw [sq_abs] at h2
    linarith
  have hsub : ∑ j ∈ Finset.univ.filter
      (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|),
      ((hadamardOrthonormal k *ᵥ x) j) ^ 2 ≤ ∑ j, x j * x j := by
    calc ∑ j ∈ Finset.univ.filter
          (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|),
          ((hadamardOrthonormal k *ᵥ x) j) ^ 2
        ≤ ∑ j, ((hadamardOrthonormal k *ᵥ x) j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
      _ = ∑ j, x j * x j := hadamard_spread_bound x
  have hcard : ((Finset.univ.filter
      (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|)).card : ℝ) * t ^ 2
      ≤ ∑ j ∈ Finset.univ.filter
          (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|),
          ((hadamardOrthonormal k *ᵥ x) j) ^ 2 := by
    calc ((Finset.univ.filter
            (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|)).card : ℝ) * t ^ 2
        = ∑ j ∈ Finset.univ.filter
            (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|), t ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.univ.filter
            (fun j => t < |(hadamardOrthonormal k *ᵥ x) j|),
            ((hadamardOrthonormal k *ᵥ x) j) ^ 2 := Finset.sum_le_sum hle
  exact le_trans hcard hsub

/-! ## 3. Оценка тернарной ошибки при размытии -/

/-- **`hadamard_ternary_error_bound`** (ГЛАВНАЯ) — детерминированное разложение
среднего случая для ошибки тернарного квантизатора на образе Адамара: полная
квадратичная ошибка ≤ `2^k · (s/2)²` (округление в масштабе на половину шага,
`qTern_error_in`, ε_small = s/2) плюс
энергия, сидящая в координатах вне диапазона
(`ternInRange s (·)` ложно). Из `ternary_split_le` + поточечной оценки перелёта
`(|w i| − s)² ≤ w i²`, верной всякий раз, когда `|w i| > 3s/2`. -/
theorem hadamard_ternary_error_bound {k : ℕ} (s : ℝ) (hs : 0 < s)
    (x : (Fin k → ZMod 2) → ℝ) :
    ∑ i, (hadamardImage x i - qTern s (hadamardImage x i)) ^ 2
      ≤ (2 ^ k : ℝ) * (s / 2) ^ 2
        + ∑ i ∈ Finset.univ.filter
            (fun i => ¬ ternInRange s (hadamardImage x i)),
            (hadamardImage x i) ^ 2 := by
  have hsplit := ternary_split_le s hs (hadamardImage x)
  push_cast at hsplit
  have hsat : satTail s (hadamardImage x)
      ≤ ∑ i ∈ Finset.univ.filter
          (fun i => ¬ ternInRange s (hadamardImage x i)),
          (hadamardImage x i) ^ 2 := by
    unfold satTail
    apply Finset.sum_le_sum
    intro i hi
    have hout : 3 * s / 2 < |hadamardImage x i| :=
      not_le.mp (Finset.mem_filter.mp hi).2
    have hnneg : 0 ≤ |hadamardImage x i| := abs_nonneg _
    have h1 : 0 ≤ |hadamardImage x i| - s := by linarith
    have h2 : |hadamardImage x i| - s ≤ |hadamardImage x i| := by linarith
    have h3 : (|hadamardImage x i| - s) ^ 2 ≤ (hadamardImage x i) ^ 2 := by
      rw [← sq_abs (hadamardImage x i)]
      exact sq_le_sq' (by linarith) h2
    exact h3
  linarith

/-- **`hadamard_ternary_error_bound_of_spread`** — условная ρ-форма: если энергия
вне диапазона у образа Адамара не превосходит
`ρ · ‖x‖²`, полная тернарная ошибка не
больше `2^k·(s/2)² + ρ·‖x‖²`. Для размытых векторов (ρ мало) это лучше худшего
случая `hadamard_ternary_error_worst_case` (ρ = 1) — условная теорема,
рассказывающая историю «после Адамара ≈0.33 vs худший случай α≈0.106». ρ есть
ПОСЫЛКА: Адамар размывает не универсально (мост:
`hadamard_not_universally_incoherent`). -/
theorem hadamard_ternary_error_bound_of_spread {k : ℕ} (s ρ : ℝ) (hs : 0 < s)
    (x : (Fin k → ZMod 2) → ℝ)
    (hspread : ∑ i ∈ Finset.univ.filter
        (fun i => ¬ ternInRange s (hadamardImage x i)),
        (hadamardImage x i) ^ 2 ≤ ρ * ∑ j, x j * x j) :
    ∑ i, (hadamardImage x i - qTern s (hadamardImage x i)) ^ 2
      ≤ (2 ^ k : ℝ) * (s / 2) ^ 2 + ρ * ∑ j, x j * x j := by
  have h := hadamard_ternary_error_bound s hs x
  linarith

/-- **`hadamard_ternary_error_worst_case`**
— безусловная точка отсчёта (ρ = 1): без
всякой посылки размытия полная тернарная ошибка на образе Адамара не больше
`2^k·(s/2)² + ‖x‖²` (в худшем случае вся энергия может сидеть в насыщающихся
координатах). Это формальный аналог худшего α-режима, который улучшает посылка
размытия. -/
theorem hadamard_ternary_error_worst_case {k : ℕ} (s : ℝ) (hs : 0 < s)
    (x : (Fin k → ZMod 2) → ℝ) :
    ∑ i, (hadamardImage x i - qTern s (hadamardImage x i)) ^ 2
      ≤ (2 ^ k : ℝ) * (s / 2) ^ 2 + ∑ j, x j * x j := by
  have h := hadamard_ternary_error_bound s hs x
  have hsub : ∑ i ∈ Finset.univ.filter
      (fun i => ¬ ternInRange s (hadamardImage x i)),
      (hadamardImage x i) ^ 2 ≤ ∑ i, (hadamardImage x i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  rw [hadamard_spread_bound_image x] at hsub
  linarith

/-! ## 4. Якоря (n = 2, k = 1): размытый вектор `x0 = (2, 0)` -/

/-- **`x0`** — якорный источник: энергия 4, сосредоточенная в одной координате
(`x0 j = 2` на нулевом индексе, 0 в
остальных), — всплеск до поворота, насыщающий
любую тернарную сетку при масштабе 1 (`|2| > 3/2`). -/
def x0 : (Fin 1 → ZMod 2) → ℝ := fun j => if j 0 = 0 then 2 else 0

/-- **`hsq_two`** — числовой факт `√2 · √2 = 2`, лежащий в основе якорных
вычислений. -/
theorem hsq_two : Real.sqrt 2 * Real.sqrt 2 = 2 := by
  rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **`hsqrt_big`** — `1 < √2` (обе
якорные координаты превосходят t = 1). -/
theorem hsqrt_big : (1 : ℝ) < Real.sqrt 2 := by
  by_contra hc
  have hc' : Real.sqrt 2 ≤ 1 := le_of_not_gt hc
  have h1 : Real.sqrt 2 * Real.sqrt 2 ≤ 1 * 1 :=
    mul_le_mul hc' hc' (by positivity) (by norm_num)
  rw [hsq_two] at h1
  norm_num at h1

/-- **`hsqrt_32`** — `√2 ≤ 3/2` (обе якорные координаты ВНУТРИ тернарного диапазона
при масштабе s = 1). -/
theorem hsqrt_32 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [hsq_two]

/-- **`x0_two_term_sum`** — вспомогательное перечисление для двухэлементного типа
индексов `Fin 1 → ZMod 2`: любая сумма есть два явных слагаемых. -/
theorem x0_two_term_sum (F : (Fin 1 → ZMod 2) → ℝ) :
    ∑ l, F l = F (fun _ => 0) + F (fun _ => 1) := by
  have hne : (fun _ : Fin 1 => (0 : ZMod 2)) ≠ (fun _ : Fin 1 => (1 : ZMod 2)) := by
    intro hc
    exact zero_ne_one (congrFun hc 0)
  have henum : (Finset.univ : Finset (Fin 1 → ZMod 2))
      = ({fun _ => 0, fun _ => (1 : ZMod 2)} :
          Finset (Fin 1 → ZMod 2)) := by
    ext j'
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_iff]
    rcases zmod2_cases (j' 0) with h | h
    · left
      funext l
      rw [show l = 0 from Subsingleton.elim _ _, h]
    · right
      funext l
      rw [show l = 0 from Subsingleton.elim _ _, h]
  rw [henum]
  simp [hne]

/-- **`x0_Hx`** — вычисление размытия: образ Адамара всплеска `x0 = (2, 0)` есть
`H x0 = (√2, √2)` — энергия 4 размыта по
ОБЕИМ координатам, ∞-норма падает с 2 до √2 ≈
1.41, ниже тернарного потолка 3s/2 = 1.5 при s = 1. Это экземпляр n = 2 механизма
размытия после Адамара. -/
theorem x0_Hx (j : Fin 1 → ZMod 2) :
    (hadamardOrthonormal 1 *ᵥ x0) j = Real.sqrt 2 := by
  rcases zmod2_cases (j 0) with h | h
  · unfold hadamardOrthonormal hadamardReal Matrix.mulVec x0
    simp [dotProduct, sylvester, chi2, h, Fin.isValue]
    rw [x0_two_term_sum]
    simp
    field_simp
    nlinarith [hsq_two]
  · unfold hadamardOrthonormal hadamardReal Matrix.mulVec x0
    simp [dotProduct, sylvester, chi2, h, Fin.isValue]
    rw [x0_two_term_sum]
    simp
    field_simp
    nlinarith [hsq_two]

/-- **`spread_anchor_large_coord_count`**
— лемма подсчёта численно: при t = 1 ОБЕ
координаты преобразования превосходят t (count = 2 = полная размерность
`Fin 1 → ZMod 2`), и лемма даёт `2 · 1² ≤ 4` — энергия 4 вмещает две координаты
выше t = 1 и ничего больше. Заметьте, t = 1 здесь — свободный параметр леммы
подсчёта, отличный от тернарного порога 3s/2 = 1.5, используемого
`spread_anchor_error`. -/
theorem spread_anchor_large_coord_count :
    (Finset.univ.filter (fun j : Fin 1 → ZMod 2 =>
      (1 : ℝ) < |(hadamardOrthonormal 1 *ᵥ x0) j|)).card = 2 := by
  have hall : ∀ j : Fin 1 → ZMod 2,
      (1 : ℝ) < |(hadamardOrthonormal 1 *ᵥ x0) j| := by
    intro j
    rw [x0_Hx j, abs_of_pos (by positivity)]
    exact hsqrt_big
  have huniv : Finset.univ.filter (fun j : Fin 1 → ZMod 2 =>
      (1 : ℝ) < |(hadamardOrthonormal 1 *ᵥ x0) j|) = Finset.univ := by
    ext j
    simp [Finset.mem_filter, hall j]
  rw [huniv, Finset.card_univ, Fintype.card_fun]
  norm_num

/-- **`spread_anchor_error`** — оценка ошибки численно: `H x0 = (√2, √2)` полностью
размыт, обе координаты в тернарном диапазоне
при s = 1 (энергия насыщения 0), так что
`hadamard_ternary_error_bound` превращается в полную ошибку ≤ `2 · (1/2)²` — чистое
округление на половину шага. До поворота всплеск 2 насыщался (ошибка (2−1)² = 1 ≥
всего бюджета после поворота); поворот превращает проблему насыщения в проблему
округления. -/
theorem spread_anchor_error :
    ∑ i, (hadamardImage x0 i - qTern 1 (hadamardImage x0 i)) ^ 2
      ≤ (2 : ℝ) * (1 / 2) ^ 2 := by
  have himg : ∀ i, hadamardImage x0 i = Real.sqrt 2 := fun i => x0_Hx _
  have hin : ∀ i, ternInRange 1 (hadamardImage x0 i) := by
    intro i
    rw [himg i, ternInRange, abs_of_pos (by positivity)]
    simpa using hsqrt_32
  have h := hadamard_ternary_error_bound (k := 1) (s := 1) (by norm_num) x0
  have h0 : ∑ i ∈ Finset.univ.filter
      (fun i => ¬ ternInRange 1 (hadamardImage x0 i)),
      (hadamardImage x0 i) ^ 2 = 0 := by
    rw [Finset.sum_eq_zero]
    intro i hi
    exact absurd (hin i) (Finset.mem_filter.mp hi).2
  rw [h0] at h
  norm_num at h ⊢
  linarith

end Hagi.Contracts.HadamardSpread
