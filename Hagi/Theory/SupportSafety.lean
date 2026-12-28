import Mathlib.Tactic
import Hagi.Theory.BlockLipschitz

/-!
# SupportSafety: где точное прореживание законно, а где нет

Точное прореживание (удаление координат, которые уже равны нулю) выглядит
безопасным: ноль не даёт вклада в линейную сумму. Модуль фиксирует **границу
этой безопасности**.

## Линейный слой: носитель достаточен

`matVec_eq_sum_colSupport` — выход матрицы по любой строке равен сумме только
по *точному носителю столбцов* `colSupport W`. Координаты вне носителя входят
с нулевым коэффициентом, поэтому их можно не хранить и не вычислять.
`colSupport_card_lt` — при наличии хотя бы одного целиком нулевого столбца
носитель строго меньше полной размерности: экономия реальна, а не нулевая.

## Нормировка: ноль перестаёт быть невидимым

`rmsDen` — знаменатель RMSNorm — читает **все** координаты вектора
(`∑ v, x v ^ 2`). Поэтому координата, невидимая для линейного слоя, остаётся
видимой для нормировки: `rmsN_dead_coordinate_visible` показывает две точки,
различающиеся только «мёртвой» координатой, у которых выход RMSNorm в
**другой** координате различается.

Практическое следствие, которое обязан учитывать код: удаление точно нулевых
координат состояния законно для чисто линейных участков и **незаконно**, если
после них стоит RMSNorm — норма смешивает координаты, и удаление одной меняет
масштаб всех остальных. Ранее доказанное (`linForm_eq_sum_support`,
`zero_column_invisible`) относится к линейной форме, а не к нормировке;
этот модуль фиксирует, где именно заканчивается та область.
-/

namespace Hagi.Theory.SupportSafety

open Hagi.Theory.BlockLipschitz

section LinearMap

variable {m n : Type} [Fintype n]

/-- Линейный слой: `(W x) i = Σ j, W i j · x j`. -/
noncomputable def matVec (W : m → n → ℝ) (x : n → ℝ) : m → ℝ :=
  fun i => ∑ j, W i j * x j

/-- Точный носитель по входным координатам: столбцы, где есть хоть один
ненулевой элемент. -/
noncomputable def colSupport (W : m → n → ℝ) : Finset n := by
  classical
  exact Finset.univ.filter (fun j => ∃ i, W i j ≠ 0)

/-- **Носитель столбцов достаточен:** выход линейного слоя по любой строке
равен сумме только по `colSupport W`. Столбцы вне носителя нулевые и вклада
не дают — их можно не хранить. -/
theorem matVec_eq_sum_colSupport (W : m → n → ℝ) (x : n → ℝ) (i : m) :
    matVec W x i = ∑ j ∈ colSupport W, W i j * x j := by
  classical
  unfold matVec colSupport
  exact (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => by
    have hzero : ∀ i, W i j = 0 := by
      by_contra hcon
      rw [not_forall] at hcon
      obtain ⟨i', hi'⟩ := hcon
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i', hi'⟩)
    rw [hzero i, zero_mul])).symm

/-- **Экономия строгая, если есть нулевой столбец.** При хотя бы одном целиком
нулевом столбце носитель строго меньше полной размерности. -/
theorem colSupport_card_lt (W : m → n → ℝ) (h : ∃ j, ∀ i, W i j = 0) :
    (colSupport W).card < Fintype.card n := by
  classical
  obtain ⟨j, hj⟩ := h
  have hnot : j ∉ colSupport W := by
    simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro i hne
    exact hne (hj i)
  have hsub : colSupport W ⊂ (Finset.univ : Finset n) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : j ∈ (Finset.univ : Finset n) := Finset.mem_univ j
    rw [← heq] at hmem
    exact hnot hmem
  calc (colSupport W).card < (Finset.univ : Finset n).card := Finset.card_lt_card hsub
    _ = Fintype.card n := Finset.card_univ

/-- Точный носитель по строке `i`: входные координаты, где коэффициент этой строки
ненулевой. Именно эти произведения нужно реально считать. -/
noncomputable def rowSupport (W : m → n → ℝ) (i : m) : Finset n := by
  classical
  exact Finset.univ.filter (fun j => W i j ≠ 0)

/-- **Сертификат минимизации вычислений:** выход строки `i` равен сумме только по её
точному носителю. Значит умножения на точно нулевые коэффициенты можно не выполнять,
и результат при этом **тот же самый**, а не приближённый. -/
theorem matVec_eq_sum_rowSupport (W : m → n → ℝ) (x : n → ℝ) (i : m) :
    matVec W x i = ∑ j ∈ rowSupport W i, W i j * x j := by
  classical
  unfold matVec rowSupport
  exact (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => by
    have hz : W i j = 0 := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [hz, zero_mul])).symm

/-- **Экономия вычислений строгая, если в строке есть нулевой коэффициент:** носитель
строки меньше полной ширины, то есть число умножений этой строки строго падает. -/
theorem rowSupport_card_lt (W : m → n → ℝ) (i : m) (h : ∃ j, W i j = 0) :
    (rowSupport W i).card < Fintype.card n := by
  classical
  obtain ⟨j, hj⟩ := h
  have hnot : j ∉ rowSupport W i := by
    simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hne
    exact hne hj
  have hsub : rowSupport W i ⊂ (Finset.univ : Finset n) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : j ∈ (Finset.univ : Finset n) := Finset.mem_univ j
    rw [← heq] at hmem
    exact hnot hmem
  calc (rowSupport W i).card < (Finset.univ : Finset n).card := Finset.card_lt_card hsub
    _ = Fintype.card n := Finset.card_univ

/-- **Сквозная композиция: внутренняя размерность сокращается до носителя.** Выход двух
слоёв `W₂ (W₁ x)` равен тому же выражению, где внутренняя сумма идёт только по
`colSupport W₁`. Это и есть сертификат сокращения промежуточной ширины для **линейного**
участка; для участка с RMSNorm действует запрет из раздела ниже. -/
theorem matVec_comp_eq_sum_colSupport {m n p : Type} [Fintype n] [Fintype p]
    (W₁ : p → n → ℝ) (W₂ : m → p → ℝ) (x : n → ℝ) (k : m) :
    matVec W₂ (matVec W₁ x) k
      = ∑ i, W₂ k i * (∑ j ∈ colSupport W₁, W₁ i j * x j) := by
  change (∑ i, W₂ k i * (matVec W₁ x) i)
    = ∑ i, W₂ k i * (∑ j ∈ colSupport W₁, W₁ i j * x j)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [matVec_eq_sum_colSupport W₁ x i]

end LinearMap

section NormCoupling

variable {V : Type} [Fintype V] [Nonempty V]

/-- **Нормировка видит «мёртвую» координату.** Две точки `Fin 2 → ℝ`,
различающиеся только координатой `0`, дают разные значения `rmsN` в
координате `1`: знаменатель RMSNorm читает все координаты, поэтому линейная
невидимость координаты не переносится на нормированный выход. -/
theorem rmsN_dead_coordinate_visible {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : Fin 2 → ℝ,
      (∀ i, i ≠ 0 → x i = y i) ∧ x 0 ≠ y 0 ∧
      ∃ i : Fin 2, i ≠ 0 ∧ rmsN ε x i ≠ rmsN ε y i := by
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hsq2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos hsq2pos
  have hlt : (1 : ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one hsq2pos]
    exact hsq2
  refine ⟨fun _ => 1, fun i => if i = 0 then 0 else 1, ?_, ?_, 1, by decide, ?_⟩
  · intro i hi
    simp [hi]
  · simp
  · have hsx : (∑ v : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) v ^ 2) = 2 := by
      rw [Fin.sum_univ_two]
      norm_num
    have hsy : (∑ v : Fin 2, (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1) v ^ 2) = 1 := by
      rw [Fin.sum_univ_two]
      norm_num
    have hdenx : rmsDen ε (fun _ : Fin 2 => (1 : ℝ)) = 1 + ε := by
      unfold rmsDen
      rw [hsx, Fintype.card_fin]
      simp only [Nat.cast_ofNat]
      rw [div_self hsq2pos.ne']
    have hdeny : rmsDen ε (fun i : Fin 2 => if i = 0 then 0 else (1 : ℝ))
        = 1 / Real.sqrt 2 + ε := by
      unfold rmsDen
      rw [hsy, Fintype.card_fin]
      simp only [Nat.cast_ofNat, Real.sqrt_one]
    have hx : rmsN ε (fun _ : Fin 2 => (1 : ℝ)) 1 = 1 / (1 + ε) := by
      unfold rmsN
      rw [hdenx]
    have hy : rmsN ε (fun i : Fin 2 => if i = 0 then 0 else (1 : ℝ)) 1
        = 1 / (1 / Real.sqrt 2 + ε) := by
      unfold rmsN
      rw [hdeny]
      norm_num
    rw [hx, hy]
    intro heq
    have hposa : (0 : ℝ) < 1 + ε := by linarith
    have hposb : (0 : ℝ) < 1 / Real.sqrt 2 + ε := by linarith
    rw [div_eq_div_iff hposa.ne' hposb.ne'] at heq
    have hone : (1 : ℝ) = 1 / Real.sqrt 2 := by linarith
    linarith

/-- **Количественное следствие: подсчёт по меньшему числу координат строго
уменьшает масштаб** всех живых координат. При неизменной сумме квадратов `S`
замена счётчика `d` на `d' < d` повышает среднее `S/d'`, значит увеличивает
знаменатель и уменьшает масштаб. Именно это происходит, если после удаления
точно нулевых координат нормировать по числу *сохранённых* измерений: доля
сохранённых `d'/d` входит в масштаб как `√(d/d')`, то есть все живые
координаты ужимаются согласованно. Отсюда правило: при хранении только
ненулевых измерений счётчик в знаменателе RMSNorm обязан остаться исходным. -/
theorem rms_scale_lt_of_smaller_count {ε S d d' : ℝ} (hε : 0 < ε) (hS : 0 < S)
    (hd : 0 < d') (hlt : d' < d) :
    (Real.sqrt (S / d' + ε))⁻¹ < (Real.sqrt (S / d + ε))⁻¹ := by
  have hdpos : (0 : ℝ) < d := lt_trans hd hlt
  have hdiv : S / d < S / d' := by
    apply div_lt_div_of_pos_left hS hd hlt
  have hle : S / d + ε < S / d' + ε := by linarith
  have hpos1 : (0 : ℝ) < S / d + ε := by
    have : (0 : ℝ) < S / d := div_pos hS hdpos
    linarith
  have hpos2 : (0 : ℝ) < S / d' + ε := by
    have : (0 : ℝ) < S / d' := div_pos hS hd
    linarith
  have hsq : Real.sqrt (S / d + ε) < Real.sqrt (S / d' + ε) :=
    Real.sqrt_lt_sqrt hpos1.le hle
  exact (inv_lt_inv₀ (Real.sqrt_pos.mpr hpos2) (Real.sqrt_pos.mpr hpos1)).2 hsq

end NormCoupling

end Hagi.Theory.SupportSafety
