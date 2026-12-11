/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Contracts.LogitGrad
import Hagi.External.Flywheel.EckartYoungLower
import Hagi.Architecture.LiveDelta

set_option relaxedAutoImplicit false

/-!
# Оценка градиентного узкого места через Эккарта–Юнга

`gradient_bottleneck_bound`: любое достижимое обновление логитов `Δ`, матрица
которого имеет ранг не выше `k`, оставляет фробениусов остаток не меньше
квадрата хвоста сингулярных чисел матрицы градиента логитов за `k`.
В использовании из статьи `k = 2D` для головы ранга `D`, так что остаток
сохраняет хвост за `2D`.

Замечания о честности (формулировка в форме посылок):

* Множество достижимых обновлений формализовано посылкой `hΔ : Δ.rank
  ≤ k`. The head-derivation — a rank-`D` head forces achievable logit
  логитов иметь ранг не выше `2D` — ОТЛОЖЕН; прямоугольный носитель —
  раздел `Rectangular` ниже и `Hagi.Contracts.GradientBottleneckIdentification`.
  Здесь `logitGradM` — квадратный `n × n` комплексный вид матрицы
  (вещественные элементы с приведением), требуемый API SVD из Flywheel.

* Оценка может быть пустой при `k ≥ n` (пустой хвост); утверждение остаётся верным.
  remains true.

Всё содержание — это определения плюс посылка ранга: теорема есть прямое
следствие `eckart_young_lower_bound`, применённого к `logitGradM`.
Факты о строках живут в
`Hagi.Contracts.LogitGrad`.
-/

open scoped BigOperators

namespace Hagi.Contracts.GradientBottleneck

open Hagi.External.Flywheel.Matrix.FrobeniusNorm in
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Матричный вид градиента логитов по контекстам и словарю,
оба индексируются `n` (квадратный комплексный носитель, требуемый API
SVD из Flywheel; вещественные элементы с приведением). -/
noncomputable def logitGradM (z N : n → n → ℝ) : Matrix n n ℂ :=
  Matrix.of fun c v => (Hagi.Contracts.LogitGrad.logitGrad z N c v : ℂ)

/-- Оценка градиентного узкого места: любое достижимое обновление логитов `Δ`
с `Δ.rank ≤ k` оставляет остаток не меньше квадрата хвоста сингулярных
чисел `logitGradM z N` за `k`. Прямое следствие `eckart_young_lower_bound`;
замечания о честности в форме посылок см. в модульном
комментарии. -/
theorem gradient_bottleneck_bound (z N : n → n → ℝ) (k : ℕ)
    (Δ : Matrix n n ℂ) (hΔ : Δ.rank ≤ k) :
    ∑ i, (Hagi.External.Flywheel.Matrix.SVD.truncatedSingularValues_tail
            (logitGradM z N) k i)^2
      ≤ ‖logitGradM z N - Δ‖^2 :=
  Hagi.External.Flywheel.Matrix.FrobeniusNorm.eckart_young_lower_bound
    (logitGradM z N) k Δ hΔ


/-!
## Прямоугольное расширение

Аппарат усечённого SVD / Эккарта–Юнга из Flywheel КВАДРАТНЫЙ
(`Matrix n n ℂ`; лишь `Matrix.SVD.singularValues` имеет прямоугольное
определение, без усечённого/EY-слоя сверху). Прямоугольные градиенты
контексты-×-словарь обрабатываются редукцией вложения строк
в квадратный носитель:

* `selP inj` — n×m селектор строк (1 в `inj i`), `coSelQ` — его m×n
  коселектор с `coSelQ_mul_selP : Q * P = 1` (нужна инъективность).
  injectivity).
* `emb_rank_eq` — вложение точно сохраняет ранг (`Q * (P * A) = A` +
  `rank_mul_le_left/right`).
* `frobenius_selP_eq` — вложение есть изометрия Фробениуса
  (строки вне `Set.range inj` нулевые; строка в `inj i` — это
  строка `i` матрицы `C`; `Finset.sum_image` перераспределяет суммы).
* `eckart_young_lower_bound_rect` — MAIN: квадратная оценка
  `eckart_young_lower_bound` дословно переносится на прямоугольный носитель:
  любая `B : Matrix m n ℂ` с `B.rank ≤ k` оставляет `‖A - B‖^2` не меньше
  квадрата хвоста (за `k`) вложенных сингулярных чисел.
  embedded singular values.
* `gradient_bottleneck_bound_rect` — прямоугольное градиентное узкое место
  (посылка `hΔ : Δ.rank ≤ k`, тот же шаблон честности,
  что у квадратной `gradient_bottleneck_bound`).

Граница честности (задокументированная отсрочка): хвост — это хвост
ВЛОЖЕННОЙ квадратной матрицы; его отождествление с прямоугольным спектром
`Matrix.SVD.singularValues` (определён для `Matrix m n ℂ` в `SVD.lean` из
Flywheel, но без усечённого аппарата) отложено — потребовалось бы заново
прогнать построение квадратного SVD на дополненной матрице. Оценка непустая:
при `k = 0` сумма хвоста равна `‖A‖^2`, и утверждение превращается в
`‖A‖^2 ≤ ‖A - B‖^2` для
`B` ранга нуль.

* `factor_update_rank_le` — `rank(A * Bᵀ) ≤ card r` для низкоранговых
  факторных обновлений `A : m×r`, `B : n×r`; `Hagi.Architecture.block_rank_le` покрывает
  ориентацию `Aᵀ * B`.
-/

section Rectangular

open Matrix Finset

open Hagi.External.Flywheel.Matrix.FrobeniusNorm in
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Матрица-селектор строк: `selP inj` имеет 1 в позиции `(inj i, i)`. -/
def selP (inj : m → n) : Matrix n m ℂ :=
  Matrix.of fun j i => if inj i = j then 1 else 0

/-- Матрица-коселектор: `coSelQ inj` имеет 1 в позиции `(i, inj i)`. -/
def coSelQ (inj : m → n) : Matrix m n ℂ :=
  Matrix.of fun i j => if inj i = j then 1 else 0

/-- Коселектор — левый обратный к селектору строк. -/
theorem coSelQ_mul_selP (inj : m → n) (hinj : Function.Injective inj) :
    coSelQ inj * selP inj = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, selP, coSelQ, Matrix.of_apply, Matrix.one_apply]
  by_cases h : inj i = inj i'
  · have hii : i = i' := hinj h
    subst hii
    simp [mul_ite]
  · have hne : i ≠ i' := fun hc => h (by rw [hc])
    have hz : ∀ j ∈ (Finset.univ : Finset n),
        (if inj i = j then (1:ℂ) else 0) * (if inj i' = j then 1 else 0) = 0 := by
      intro j _
      by_cases h1 : inj i = j
      · have h2 : ¬ inj i' = j := fun hc => h (h1.trans hc.symm)
        simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
    simp [hne]

/-- Вложение строк точно сохраняет ранг. -/
theorem emb_rank_eq (inj : m → n) (hinj : Function.Injective inj)
    (A : Matrix m n ℂ) : (selP inj * A).rank = A.rank := by
  have hQA : coSelQ inj * (selP inj * A) = A := by
    rw [← Matrix.mul_assoc, coSelQ_mul_selP inj hinj, Matrix.one_mul]
  have h1 : (selP inj * A).rank ≤ A.rank := rank_mul_le_right _ _
  have h2 : A.rank ≤ (selP inj * A).rank := by
    have hh := rank_mul_le_right (coSelQ inj) (selP inj * A)
    rw [hQA] at hh
    exact hh
  exact le_antisymm h1 h2

/-- Вложение строк — изометрия Фробениуса: `‖selP inj * C‖ = ‖C‖`.
Строки `selP inj * C` вне образа `inj` исчезают; строка в `inj i` —
это строка `i` матрицы `C`; `Finset.sum_image` перераспределяет суммы по
строкам. -/
theorem frobenius_selP_eq (inj : m → n) (hinj : Function.Injective inj)
    (C : Matrix m n ℂ) : ‖selP inj * C‖ = ‖C‖ := by
  have hrowEq : ∀ (i : m) (j' : n),
      (selP inj * C) (inj i) j' = C i j' := by
    intro i j'
    simp only [Matrix.mul_apply, selP, Matrix.of_apply]
    rw [Finset.sum_eq_single i
      (fun i' _ hi' => by
        rw [if_neg (fun hc => hi' (hinj hc)), zero_mul])
      (fun hn => absurd (Finset.mem_univ i) hn)]
    simp
  have hrowZero : ∀ j : n, (∀ i, ¬ inj i = j) →
      ∑ j', ‖(selP inj * C) j j'‖ ^ (2 : ℝ) = 0 := by
    intro j hj
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hval : (selP inj * C) j j' = 0 := by
      simp only [Matrix.mul_apply, selP, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hj i]
    rw [hval]
    simp
  have hsumImg : (∑ j ∈ Finset.univ.image inj, ∑ j', ‖(selP inj * C) j j'‖ ^ (2 : ℝ))
      = ∑ i ∈ (Finset.univ : Finset m), ∑ j', ‖C i j'‖ ^ (2 : ℝ) := by
    rw [Finset.sum_image hinj.injOn]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j' _ => by rw [hrowEq i j']
  have hkey : (∑ j ∈ (Finset.univ : Finset n), ∑ j', ‖(selP inj * C) j j'‖ ^ (2 : ℝ))
      = ∑ i ∈ (Finset.univ : Finset m), ∑ j', ‖C i j'‖ ^ (2 : ℝ) := by
    calc ∑ j ∈ (Finset.univ : Finset n), ∑ j', ‖(selP inj * C) j j'‖ ^ (2 : ℝ)
        = ∑ j ∈ Finset.univ.image inj, ∑ j', ‖(selP inj * C) j j'‖ ^ (2 : ℝ) := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro j _ hj
          exact hrowZero j (fun i hi => hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
      _ = ∑ i ∈ (Finset.univ : Finset m), ∑ j', ‖C i j'‖ ^ (2 : ℝ) := hsumImg
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  exact congrArg (fun t : ℝ => t ^ ((1:ℝ)/2)) hkey

/-- **Нижняя оценка Эккарта–Юнга, прямоугольная**: любая
прямоугольная `B` с `B.rank ≤ k` оставляет ошибку Фробениуса не меньше
квадрата хвоста вложенных сингулярных чисел `A` за `k`. Прямой перенос
квадратной оценки `eckart_young_lower_bound` через изометрическое
вложение строк. -/
theorem eckart_young_lower_bound_rect (inj : m → n)
    (hinj : Function.Injective inj) (A B : Matrix m n ℂ) (k : ℕ)
    (hB : B.rank ≤ k) :
    ∑ j, (Hagi.External.Flywheel.Matrix.SVD.truncatedSingularValues_tail
            (selP inj * A) k j)^2
      ≤ ‖A - B‖^2 := by
  have hEmb : selP inj * A - selP inj * B = selP inj * (A - B) := by
    rw [← Matrix.mul_sub]
  have hrB : (selP inj * B).rank ≤ k := by
    rw [emb_rank_eq inj hinj B]
    exact hB
  have h := Hagi.External.Flywheel.Matrix.FrobeniusNorm.eckart_young_lower_bound
    (selP inj * A) k (selP inj * B) hrB
  rw [hEmb, frobenius_selP_eq inj hinj (A - B)] at h
  exact h

/-- Прямоугольный матричный вид градиента логитов: контексты индексируются
`m`, словарь — `n`, с вложением в квадратный носитель `n × n`
через инъекцию `ctxInj`. -/
noncomputable def logitGradRectM (ctxInj : m → n) (z : m → n → ℝ)
    (N : m → n → ℝ) : Matrix n n ℂ :=
  selP ctxInj * (Matrix.of fun c v =>
    (Hagi.Contracts.LogitGrad.logitGrad (C := m) (V := n) z N c v : ℂ))

/-- **Оценка прямоугольного градиентного узкого места**: любое достижимое
обновление логитов `Δ` на носителе контексты-×-словарь с `Δ.rank ≤ k`
оставляет остаток не меньше квадрата вложенного хвоста сингулярных чисел
градиента логитов за `k`. Посылка `hΔ`, зеркально квадратной оценке
`gradient_bottleneck_bound`; вывод ранг головы `D` ⇒ `k = 2D`
остаётся отложенным здесь, как и там. -/
theorem gradient_bottleneck_bound_rect (ctxInj : m → n)
    (hinj : Function.Injective ctxInj) (z N : m → n → ℝ) (k : ℕ)
    (Δ : Matrix m n ℂ) (hΔ : Δ.rank ≤ k) :
    ∑ j, (Hagi.External.Flywheel.Matrix.SVD.truncatedSingularValues_tail
            (logitGradRectM ctxInj z N) k j)^2
      ≤ ‖(Matrix.of fun c v =>
            (Hagi.Contracts.LogitGrad.logitGrad z N c v : ℂ)) - Δ‖^2 :=
  eckart_young_lower_bound_rect ctxInj hinj _ _ k hΔ

end Rectangular

section FactorRank

open Matrix

/-- Низкоранговые факторные обновления натягивают не более `card r`
направлений: `rank(A * Bᵀ) ≤ card r` для `A : m×r`, `B : n×r`. Та же
оценка, что `Hagi.Architecture.block_rank_le` (блоки LiveDelta,
ориентация `Aᵀ * B`). -/
theorem factor_update_rank_le {r : Type*} [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix n r ℝ) :
    (A * Bᵀ).rank ≤ Fintype.card r := by
  have h1 : (A * Bᵀ).rank ≤ Bᵀ.rank := rank_mul_le_right A Bᵀ
  have h2 : Bᵀ.rank ≤ Fintype.card r := by
    rw [rank_transpose]
    exact rank_le_card_width B
  exact le_trans h1 h2

end FactorRank

end Hagi.Contracts.GradientBottleneck

