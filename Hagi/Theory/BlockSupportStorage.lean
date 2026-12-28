import Mathlib.Tactic

/-!
# BlockSupportStorage: прямоугольная опора матрицы позволяет хранить её без потерь

В чекпойнте HAGI_v2 матрицы ствола хранятся как `304 × 304`, но у части из них ненулевые
элементы лежат в **точном прямоугольнике**: `W_gq`/`W_gk`/`W_gv` — `24 × 24` (576 ненулевых из
92 416), `W_hq`/`W_hk`/`W_hv` — `304 × 24` (7 296), `W_go`/`W_ho` — `164 × 304` (49 856).
Хранение только этого прямоугольника не теряет ничего: аппроксимации нет, поэтому и `CE`
измениться не может.

Формально:

* `apply_row_zero` — нулевая строка даёт тождественно нулевой выход в своей координате;
* `apply_eq_of_block` — **основное**: если все ненулевые столбцы лежат в `C`, то действие на
  любой вектор совпадает с действием на вектор, урезанный до `C`.

Практическое следствие (числа — `docs/THEORY-BOOK.md`, гл. 1.3, и `docs/PRIORITY-FIXES.md`):
из `973 130` параметров ствола `616 000` лежат в точных прямоугольных опорах меньше полного
хранения — это `63.3 %` ствола и `27.7 %` полной модели, снимаемые **без** изменения функции.
Вместе с удалением банка адаптеров объём идёт `2 226 810 → 1 173 050` (`−47.3 %`).
-/

namespace Hagi.Theory.BlockSupport

/-- Матрично-векторное произведение: `(W x) i = Σ j, W i j · x j`. -/
noncomputable def mv {m n : Type*} [Fintype n] (W : m → n → ℝ) (x : n → ℝ) (i : m) : ℝ :=
  ∑ j, W i j * x j

/-- Нулевая строка даёт нулевой выход в своей координате при любом входе. -/
theorem apply_row_zero {m n : Type*} [Fintype n] (W : m → n → ℝ) (x : n → ℝ) (i : m)
    (h : ∀ j, W i j = 0) : mv W x i = 0 := by
  unfold mv
  simp only [h, zero_mul, Finset.sum_const_zero]

/-- **Основное**: если все ненулевые столбцы `W` лежат в `C`, то действие на любой вектор
    совпадает с действием на вектор, урезанный до `C`. Хранение только `C` не меняет функцию. -/
theorem apply_eq_of_block {m n : Type*} [Fintype n] [DecidableEq n] (W : m → n → ℝ) (x : n → ℝ)
    (C : Finset n) (hC : ∀ j, j ∉ C → ∀ i, W i j = 0) :
    mv W x = mv W (fun j => if j ∈ C then x j else 0) := by
  funext i
  unfold mv
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : j ∈ C
  · simp [hj]
  · rw [hC j hj i]
    simp [hj]

/-- Опора никогда не дороже полного хранения. -/
theorem support_le_full {n : Type*} [Fintype n] (C : Finset n) :
    C.card ≤ Fintype.card n :=
  Finset.card_le_univ C

/-- Масштабирование вектора: `scale g y i = g i * y i`. -/
noncomputable def scale {n : Type*} (g y : n → ℝ) : n → ℝ := fun i => g i * y i

/-- Нулевой масштаб в координате уничтожает её при любом входе. -/
theorem scale_zero {n : Type*} (g y : n → ℝ) (i : n) (h : g i = 0) :
    scale g y i = 0 := by
  unfold scale
  rw [h, zero_mul]

/-- **Ветка заперта в подпространстве.** Если проекция читает вход только из `C`
    (`apply_eq_of_block`) и масштаб равен нулю вне `C`, то выход ветки равен нулю вне `C`
    и не зависит от входа вне `C`. Это точная формулировка того, что «ширина машинерии»
    равна размеру `C`, как бы ни была широка остальная часть вектора. -/
theorem branch_confined {m n : Type*} [Fintype n] [DecidableEq n] (W : m → n → ℝ) (g : m → ℝ)
    (x : n → ℝ) (C : Finset n) (B : Finset m)
    (hC : ∀ j, j ∉ C → ∀ i, W i j = 0) (hB : ∀ i, i ∉ B → g i = 0) :
    (∀ i, i ∉ B → scale g (mv W x) i = 0) ∧
      scale g (mv W x) = scale g (mv W (fun j => if j ∈ C then x j else 0)) := by
  refine ⟨fun i hi => scale_zero g (mv W x) i (hB i hi), ?_⟩
  rw [apply_eq_of_block W x C hC]

end Hagi.Theory.BlockSupport

