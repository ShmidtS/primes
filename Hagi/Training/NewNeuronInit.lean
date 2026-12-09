/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Model.SoftmaxPerturb
/-!
# Инициализация новых нейронов при росте ширины: асимметрия вход/выход

Нейтрон `j` FFN-блока — это строка входных весов `Win j` и столбец выходных
`Wout · j`. При росте ширины `d0 → d0 + k` (`grow_width_optimal` в HAGI_v2):

* **Нулевые выходные столбцы новых нейронов сохраняют функцию точно при любых
  (даже случайных) входных строках** — `newOut_zero_identity`.
* **Нулевые только входные строки НЕ сохраняют функцию**, если `φ 0 ≠ 0`:
  добавляется смещение `Σ_j Wout_vj·φ 0`, не зависящее от входа
  (`newIn_zero_adds_bias`, `newIn_zero_bias_visible`).
* Если `φ 0 = 0` (ReLU/GELU/произведение без bias), нулевые входные строки
  тоже сохраняют функцию — `newIn_zero_identity_of_phi0`.

Практическое правило: обнулять ВЫХОДНЫЕ столбцы (`W_down[:, d0:]`, `W_go[:, d0:]`,
`W_ho[:, d0:]`) — это достаточное условие; обнуление только входных строк
защищает лишь при `φ 0 = 0`.
-/

namespace Hagi.Training.NewNeuronInit

open scoped BigOperators
open Hagi.Model.SoftmaxPerturb (softmax)


variable {ι o : Type} [Fintype ι] [Fintype o] {d0 k : ℕ}

/-- FFN-блок: `f x = Σ_j Woutᵀ · φ(Win_j x)` по `d0 + k` нейронам. -/
noncomputable def mlpOut (Win : Fin (d0 + k) → ι → ℝ) (Wout : o → Fin (d0 + k) → ℝ)
    (φ : ℝ → ℝ) (x : ι → ℝ) : o → ℝ :=
  fun v => ∑ j, Wout v j * φ (∑ i, Win j i * x i)

/-- Сумма только по старым нейронам. -/
noncomputable def mlpOld (Win : Fin (d0 + k) → ι → ℝ) (Wout : o → Fin (d0 + k) → ℝ)
    (φ : ℝ → ℝ) (x : ι → ℝ) : o → ℝ :=
  fun v => ∑ j : Fin d0, Wout v (Fin.castAdd k j) * φ (∑ i, Win (Fin.castAdd k j) i * x i)

omit [Fintype o] in
theorem mlp_split (Win : Fin (d0 + k) → ι → ℝ) (Wout : o → Fin (d0 + k) → ℝ)
    (φ : ℝ → ℝ) (x : ι → ℝ) (v : o) :
    mlpOut Win Wout φ x v = mlpOld Win Wout φ x v +
      ∑ j : Fin k, Wout v (Fin.natAdd d0 j) * φ (∑ i, Win (Fin.natAdd d0 j) i * x i) := by
  rw [mlpOut, mlpOld, Fin.sum_univ_add]

omit [Fintype o] in
/-- **Нулевые ВЫХОДНЫЕ столбцы новых нейронов сохраняют функцию точно — при любых
входных строках** (даже случайных). -/
theorem newOut_zero_identity (Win : Fin (d0 + k) → ι → ℝ) (Wout : o → Fin (d0 + k) → ℝ)
    (φ : ℝ → ℝ) (x : ι → ℝ) (hout : ∀ v (j : Fin k), Wout v (Fin.natAdd d0 j) = 0) :
    mlpOut Win Wout φ x = mlpOld Win Wout φ x := by
  funext v
  rw [mlp_split]
  simp [hout]

omit [Fintype o] in
/-- **Нулевые только ВХОДНЫЕ строки не сохраняют функцию**: при ненулевых выходных
столбцах добавляется смещение `Σ_j Wout_vj · φ(0)` — сдвиг, не зависящий от `x`. -/
theorem newIn_zero_adds_bias (Win : Fin (d0 + k) → ι → ℝ) (Wout : o → Fin (d0 + k) → ℝ)
    (φ : ℝ → ℝ) (x : ι → ℝ) (hin : ∀ (j : Fin k) (i : ι), Win (Fin.natAdd d0 j) i = 0) :
    mlpOut Win Wout φ x = fun v => mlpOld Win Wout φ x v +
      ∑ j : Fin k, Wout v (Fin.natAdd d0 j) * φ 0 := by
  funext v
  rw [mlp_split]
  simp [hin]

omit [Fintype o] in
/-- **Если `φ 0 = 0` (ReLU, GELU, unbiased SiLU-произведение), нулевые входные
строки новых нейронов тоже сохраняют функцию точно.** -/
theorem newIn_zero_identity_of_phi0 (Win : Fin (d0 + k) → ι → ℝ)
    (Wout : o → Fin (d0 + k) → ℝ) (φ : ℝ → ℝ) (x : ι → ℝ)
    (hin : ∀ (j : Fin k) (i : ι), Win (Fin.natAdd d0 j) i = 0) (hφ : φ 0 = 0) :
    mlpOut Win Wout φ x = mlpOld Win Wout φ x := by
  rw [newIn_zero_adds_bias Win Wout φ x hin]
  simp [hφ]

omit [Fintype o] in
/-- **Ненулевое смещение видно**: если `c = Σ_j Wout_vj ≠ 0` и `φ 0 ≠ 0`, логит `v`
сдвигается на `c·φ 0` — рост ширины со случайными выходными столбцами меняет
функцию даже при нулевых входных строках. -/
theorem newIn_zero_bias_visible (Win : Fin (d0 + k) → ι → ℝ)
    (Wout : o → Fin (d0 + k) → ℝ) (φ : ℝ → ℝ) (x : ι → ℝ)
    (hin : ∀ (j : Fin k) (i : ι), Win (Fin.natAdd d0 j) i = 0)
    (v : o) (hφ : φ 0 ≠ 0) (hc : ∑ j : Fin k, Wout v (Fin.natAdd d0 j) ≠ 0) :
    mlpOut Win Wout φ x v ≠ mlpOld Win Wout φ x v := by
  have h := newIn_zero_adds_bias Win Wout φ x hin
  rw [h]
  intro heq
  have hz : ∑ j : Fin k, Wout v (Fin.natAdd d0 j) * φ 0 = 0 := by linarith
  have hs : (∑ j : Fin k, Wout v (Fin.natAdd d0 j)) * φ 0 = 0 := by rw [Finset.sum_mul]; exact hz
  exact hc (mul_eq_zero.mp hs |>.resolve_right hφ)

/-- **Сдвиг выхода внимания при возмущении только query.** Оценки `z j` сдвигаются на
`h j = Δq · k j` (`|h j| ≤ b`); значения ограничены `|v j| ≤ B`. Тогда
`|Σ p'_j v_j − Σ p_j v_j| ≤ n · B · (e^{2b} − 1)`. -/
theorem attn_query_eps_shift {n : ℕ} [Ne : Nonempty (Fin n)] (z h v : Fin n → ℝ) (b B : ℝ)
    (hb0 : 0 ≤ b) (hb : ∀ j, |h j| ≤ b) (hv : ∀ j, |v j| ≤ B) :
    |∑ j, softmax (fun k => z k + h k) j * v j - ∑ j, softmax z j * v j| ≤
      n * B * (Real.exp (2 * b) - 1) := by
  have hterm : ∀ j : Fin n,
      |softmax (fun k => z k + h k) j * v j - softmax z j * v j| ≤
        B * (Real.exp (2 * b) - 1) := by
    intro j
    have hs := Hagi.Model.SoftmaxPerturb.softmax_sub_le z h b hb0 hb j
    rw [← sub_mul]
    calc |(softmax (fun k => z k + h k) j - softmax z j) * v j|
        = |softmax (fun k => z k + h k) j - softmax z j| * |v j| := abs_mul _ _
      _ ≤ (Real.exp (2 * b) - 1) * B := by
          have hnn : (0 : ℝ) ≤ Real.exp (2 * b) - 1 := by
            have h1 : (1 : ℝ) ≤ Real.exp (2 * b) := by
              calc (1 : ℝ) = Real.exp 0 := by rw [Real.exp_zero]
                _ ≤ Real.exp (2 * b) := Real.exp_monotone (by linarith)
            linarith
          exact mul_le_mul hs (hv j) (abs_nonneg _) hnn
      _ = B * (Real.exp (2 * b) - 1) := mul_comm _ _
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, (softmax (fun k => z k + h k) j * v j - softmax z j * v j)|
      ≤ ∑ j, |softmax (fun k => z k + h k) j * v j - softmax z j * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, B * (Real.exp (2 * b) - 1) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = n * B * (Real.exp (2 * b) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring

end Hagi.Training.NewNeuronInit

/-! ### Запрос внимания: ε-старт новых строк НЕ сохраняет функцию

Правило `newOut_zero_identity` относится к FFN-нейронам (строка входных весов +
столбец выходных). У **query-проекции внимания** «выходного столбца» нет: новая
строка `q` напрямую меняет все оценки `qᵀk` и, через softmax, вероятности
внимания. Даже скалярный случай показывает: функция меняется. -/

/-- Скалярный softmax по двум оценкам `(0, x)`: вторая вероятность отлична от `1/2`
при любом `x ≠ 0`. -/
theorem softmax2_second_ne_half (x : ℝ) (hx : x ≠ 0) :
    Real.exp x / (1 + Real.exp x) ≠ 1 / 2 := by
  intro h
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have e : Real.exp x = 1 := by
    have hd : Real.exp x / (1 + Real.exp x) * (1 + Real.exp x) = Real.exp x :=
      div_mul_cancel₀ _ (by linarith : (1 : ℝ) + Real.exp x ≠ 0)
    rw [h] at hd
    field_simp at hd
    linarith
  apply hx
  rw [← Real.log_exp x, e]
  norm_num
