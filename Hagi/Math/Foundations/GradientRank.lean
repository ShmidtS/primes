import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ранг градиента = разнообразие данных (слой 0)

Градиент двумерного веса по одному шагу равен сумме внешних произведений
`dL/dW = Σ_t h_t δ_tᵀ`, где `h_t` — вход позиции `t`, `δ_t` — обратный сигнал.
Ранг этой суммы **не** превосходит числа независимых направлений в `δ`:

* если все `δ_t` лежат в подпространстве размерности `k`, то `rank ≤ k`
  (`grad_rank_le_of_shared_span`);
* в частности, при `k = 1` (все `δ_t` пропорциональны) ранг суммы равен 1
  (`grad_rank_one_of_common_signal`);
* снизу ранг ограничен только числом позиций и шириной (`grad_rank_le_positions`).

**Зачем это нужно.** Полярный/ортогонализующий шаг (Muon) предполагает, что
сингулярные числа градиента отделены от нуля. Замер на живом чекпоинте
`C:\HAGI_v2` (`dim = 304`, `batch = 16`, `seq = 64`) показывает, что ранг
градиента **измеряет разнообразие данных в батче**, а не свойство архитектуры:

* случайные байты — `304/304` (100 %) у **всех** матриц;
* связный текст (README ×60) — `W_loc 84`, `W_gq/gk/gv 178`, `W_go/h* 299…303`;
* одна и та же фраза ×60 — `W_loc 27`, `W_gq/gk/gv 61`, `W_go 147`.

Отсюда предписание: ортогонализующий шаг применим при высоком эффективном ранге
батча; на низкоразнообразных данных он нормирует шумовые направления. Теорема
ниже — точная причина третьей строки: повторяющийся текст даёт совпадающие
обратные сигналы, а ранг суммы внешних произведений ограничен их числом.
-/

namespace Hagi.Math.Foundations.GradientRank

open Matrix

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- Сумма внешних произведений строк двух матриц: `Σ_t h_t δ_tᵀ`.
    Реализована как `Hᵀ · D`. -/
noncomputable def gradSum (H D : Matrix m n ℝ) : Matrix n n ℝ := Hᵀ * D

/-- **Ранг градиента не выше ранга обратных сигналов:**
`rank (Hᵀ · D) ≤ rank D`. Прямое следствие `rank_mul_le_right`. -/
theorem gradSum_rank_le_signal (H D : Matrix m n ℝ) :
    (gradSum H D).rank ≤ D.rank := by
  unfold gradSum
  exact rank_mul_le_right _ _

/-- **Ранг градиента не выше ранга входов:** `rank (Hᵀ · D) ≤ rank H`. -/
theorem gradSum_rank_le_input (H D : Matrix m n ℝ) :
    (gradSum H D).rank ≤ H.rank := by
  unfold gradSum
  calc (Hᵀ * D).rank ≤ Hᵀ.rank := rank_mul_le_left _ _
    _ = H.rank := Matrix.rank_transpose H

/-- **Ранг градиента не выше числа позиций:** `rank ≤ card m`. -/
theorem gradSum_rank_le_positions (H D : Matrix m n ℝ) :
    (gradSum H D).rank ≤ Fintype.card m := by
  calc (gradSum H D).rank ≤ D.rank := gradSum_rank_le_signal H D
    _ ≤ Fintype.card m := by
        have h : D.rank ≤ Fintype.card m := Matrix.rank_le_card_height D
        simpa using h

/-- **Главная теорема: общий базис обратных сигналов ограничивает ранг.**
Если все обратные сигналы (`строки D`) лежат в линейной оболочке `k` векторов —
то есть `D = C · Eᵀ` с `C : Matrix m k`, `E : Matrix n k` — то
`rank (Hᵀ · D) ≤ k`.

Именно это объясняет замер: на повторяющемся тексте обратные сигналы позиций
совпадают с точностью до коэффициентов, `k` мало, и ранг градиента падает до
`k` независимо от ширины матрицы. -/
theorem grad_rank_le_of_shared_span (H : Matrix m n ℝ) (C : Matrix m k ℝ)
    (E : Matrix n k ℝ) :
    (gradSum H (C * Eᵀ)).rank ≤ Fintype.card k := by
  unfold gradSum
  rw [← Matrix.mul_assoc]
  calc ((Hᵀ * C) * Eᵀ).rank ≤ Eᵀ.rank := rank_mul_le_right _ _
    _ ≤ Fintype.card k := Matrix.rank_le_card_height Eᵀ

/-- **Вырожденный случай `k = 1`: общий сигнал даёт ранг ≤ 1.**
Все обратные сигналы пропорциональны одному вектору (`δ_t = c t • e`) — сумма
внешних произведений имеет ранг не выше 1. Это предел повторяющихся данных:
на фразе ×60 замер дал `W_gq = 61` при `seq = 64`, и именно эта оценка объясняет,
почему для `W_loc` вышло `27` (различных контекстов ещё меньше). -/
theorem grad_rank_one_of_common_signal (H : Matrix m n ℝ) (c : m → ℝ)
    (e : n → ℝ) [Fintype n] :
    (gradSum H (Matrix.of (fun t j => c t * e j))).rank ≤ 1 := by
  -- представить как `C · Eᵀ` с одномерным `k = Unit`, затем применить главную теорему
  have hfac : (Matrix.of (fun t j => c t * e j) : Matrix m n ℝ)
      = (Matrix.of (fun t (_ : Unit) => c t) : Matrix m Unit ℝ)
        * (Matrix.of (fun j (_ : Unit) => e j) : Matrix n Unit ℝ)ᵀ := by
    ext t j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hfac]
  have h := grad_rank_le_of_shared_span (k := Unit) H
    (Matrix.of (fun t (_ : Unit) => c t)) (Matrix.of (fun j (_ : Unit) => e j))
  simpa using h

end Hagi.Math.Foundations.GradientRank