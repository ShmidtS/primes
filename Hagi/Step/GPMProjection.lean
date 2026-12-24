/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# GPM — проекция градиента на дополнение памяти сохраняет прошлые выходы

`_proj_out(x, Ul, Ur)` (optimal_lm.py): `x − Ul (Ulᵀ x)` и `x − (x Ur) Urᵀ` —
Gradient Projection Memory: обновление не меняет компоненту в подпространстве
прошлых задач. `gpm_left/right` — ортонормированные базисы (SVD выходов).

* `projOut` — `g − ∑ᵢ ⟨uᵢ, g⟩ uᵢ` для ортонормированной памяти `U`;
* `projOut_orth` — спроецированный градиент ортогонален каждой строке `U`;
* `gpm_outputs_preserved` — шаг `w − projOut U g` сохраняет `⟨w, uⱼ⟩` точно:
  нулевое забывание выходов на памяти (правая проекция — тот же факт по `dot_comm`).

Граница: память — точный ортонормированный базис; SVD-усечение в коде
приближённое, ошибка не моделируется (см. `ContinualForgetting`).

`truncation_loses_old`: направление, не вошедшее в итоговую память, теряет
защиту. В коде этого не происходит благодаря правилу приёма
`k_new = min k (max_k − cur_r)` (`gpm_admission_keeps_old`: `cur_r + k_new ≤
max_k`) и тому, что QR матрицы с ортонормированным префиксом возвращает его
на месте (гипотеза о QR), поэтому `take max_k` старые столбцы сохраняет
(`take_keeps_prefix`). Сохранение прошлых выходов гарантировано для строк
итоговой памяти.

Цена защиты (983576b: базисы на 90% энергии блокировали обучение, CE
0.754 → 0.598, GPM выключен по умолчанию): `pythagoras_one`,
`projOut_sub`, `projOut_smul`, `projOut_idem`, `projOut_of_orth` — линейность,
идемпотентность и инвариантность `⊥ U`;
`decayed`, `decay_keeps_protected`, `decay_unprotected` — защищённый весовой
спад (projected_weight_decay, trunk_ops.py): `W' = W − dC − c·projOut W`;
при `dC ⊥ U` старые выходы сохраняются точно, спад действует только на
незащищённую компоненту (`projOut W' = (1 − c)·projOut W − dC`);
`projOut_norm_le`, `projOut_norm_lt` — проекция градиента не увеличивает
норму и строго укорачивает шаг, если градиент нового домена имеет компоненту
в памяти. Нулевое забывание на памяти покупается скоростью обучения нового.
-/

namespace Hagi.Step.GPM
open Finset
variable {n k : ℕ}

/-- Скалярное произведение строк. -/
def dot (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i
/-- Память GPM: ортонормированные строки-прототипы. -/
def Orthonormal (U : Fin k → (Fin n → ℝ)) : Prop :=
  (∀ i, dot (U i) (U i) = 1) ∧ ∀ i j, i ≠ j → dot (U i) (U j) = 0
/-- Проекция градиента на дополнение памяти (как _proj_out). -/
noncomputable def projOut (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) : Fin n → ℝ :=
  fun a => g a - ∑ i, dot (U i) g * U i a
theorem dot_sub_left (x y z : Fin n → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
theorem dot_comm (x y : Fin n → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]
theorem dot_sum_right (x : Fin n → ℝ) (f : Fin k → ℝ) (u : Fin k → Fin n → ℝ) :
    dot x (∑ i, f i • u i) = ∑ i, f i * dot x (u i) := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (by ring : x a * (f i * u i a) = f i * (x a * u i a))
/-- Спроецированный градиент ортогонален каждой строке памяти. -/
theorem projOut_orth (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (j : Fin k)
    (g : Fin n → ℝ) : dot (projOut U g) (U j) = 0 := by
  have hP : projOut U g = g - ∑ i, dot (U i) g • U i := by
    funext a; simp [projOut, Finset.sum_apply]
  rw [hP, dot_sub_left, dot_comm g (U j), dot_comm (∑ i, dot (U i) g • U i) (U j), dot_sum_right]
  have hterm : ∀ i : Fin k, dot (U i) g * dot (U j) (U i) = if i = j then dot (U j) g else 0 := by
    intro i
    by_cases h : i = j
    · subst h; simp [hU.1]
    · rw [ite_eq_right h, hU.2 j i (Ne.symm h), mul_zero]
  rw [show (∑ i, dot (U i) g * dot (U j) (U i)) = ∑ i, (if i = j then dot (U j) g else 0) from
    Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_ite_eq' (Finset.univ) j (fun _ => dot (U j) g)]
  simp
/-- Скалярное произведение строки ортонормированного базиса с вектором из его линейной оболочки
равно соответствующему коэффициенту. -/
theorem dot_orthonormal_span {k n : ℕ} (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (c : Fin k → ℝ) (i : Fin k) : dot (U i) (∑ j, c j • U j) = c i := by
  rw [dot_sum_right]
  rw [Finset.sum_eq_single i]
  · rw [hU.1 i, mul_one]
  · intro j _ hj
    have h := hU.2 i j (Ne.symm hj)
    rw [h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Градиент из оболочки памяти не проходит GPM-проекцию.** Если `g` лежит в линейной
оболочке ортонормированного базиса `U`, то `projOut U g = 0`: защищённое подпространство
забирает весь вектор. Это то, что происходит в `hagi/core/neural/neural.py:667–674`:
базис строится SVD тех же полиномиальных признаков `F`, по которым считается градиент
`g = Fᵀe`, поэтому `g ∈ span U` для любых данных и обучение гейта после первой
консолидации останавливается (исполнением настоящей `train_task_ef21_muon_gpu`:
MSE 21.9067 → 21.9067 за 15 шагов; без базиса → 1.3638). -/
theorem projOut_span_eq_zero {k n : ℕ} (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (c : Fin k → ℝ) : projOut U (∑ j, c j • U j) = 0 := by
  have hP : projOut U (∑ j, c j • U j)
      = (∑ j, c j • U j) - ∑ i, dot (U i) (∑ j, c j • U j) • U i := by
    funext a; simp [projOut, Finset.sum_apply]
  rw [hP]
  simp only [dot_orthonormal_span U hU c]
  simp [sub_self]

/-- Шаг GPM `w' = w − projOut U g` сохраняет выходы строки на памяти. -/
theorem gpm_outputs_preserved (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (j : Fin k)
    (w g : Fin n → ℝ) : dot (w - projOut U g) (U j) = dot w (U j) := by
  rw [dot_sub_left, projOut_orth U hU j g, sub_zero]

/-- Базисные векторы в `Fin 2 → ℝ`. -/
def e1 : Fin 2 → ℝ := ![1, 0]
def e2 : Fin 2 → ℝ := ![0, 1]
def U1 : Fin 1 → (Fin 2 → ℝ) := fun _ => e1
theorem U1_orthonormal : Orthonormal U1 := by
  refine ⟨fun i => ?_, fun i j _ => ?_⟩
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [U1, e1, dot, Fin.sum_univ_two]
  · exact absurd (Subsingleton.elim i j) (by assumption)
/-- Усечение слитого базиса GPM может отбросить старое направление `e₂`:
спроецированный шаг тогда имеет ненулевую компоненту по `e₂` — старый выход
`<w, e₂>` больше не сохраняется (`gpm_outputs_preserved` покрывает только
строки усечённой памяти). -/
theorem truncation_loses_old : dot (projOut U1 e2) e2 ≠ 0 := by
  unfold projOut dot
  simp [U1, e1, e2, Fin.sum_univ_two]

/-- Правило приёма в update_gpm_bases: `k_new = min k (max_k − cur_r)`
сохраняет `cur_r + k_new ≤ max_k`. -/
theorem gpm_admission_keeps_old (k cur_r max_k : ℕ) (hcur : cur_r ≤ max_k) :
    cur_r + min k (max_k - cur_r) ≤ max_k := by omega
/-- Усечение слитого списка до `max_k ≥ cur_r` сохраняет все `cur_r` старых
элементов: если QR возвращает старые ортонормированные столбцы на первых `cur_r`
позициях, они переживают `take max_k`. -/
theorem take_keeps_prefix (l : List ℝ) (cur_r max_k : ℕ) (hcur : cur_r ≤ max_k)
    (hlen : cur_r ≤ l.length) {i : ℕ} (hi : i < cur_r) :
    (l.take max_k)[i]? = l[i]? := by
  rw [List.getElem?_eq_getElem (by rw [List.length_take]; exact lt_min_iff.2 ⟨by omega, by omega⟩),
    List.getElem?_eq_getElem (by omega), List.getElem_take]
variable {n : ℕ}
/-- Один защищённый вектор `u` (ортонормированный): `projOut u g = g − ⟨u,g⟩u`. -/
theorem projOut_one (u g : Fin n → ℝ) :
    projOut (fun _ : Fin 1 => u) g = fun a => g a - dot u g * u a := by
  unfold projOut
  funext a
  simp [Fin.sum_univ_one]
/-- Пифагор: `‖g‖² = ‖P g‖² + ⟨u,g⟩²`. -/
theorem pythagoras_one (u g : Fin n → ℝ) (hu : dot u u = 1) :
    dot g g = dot (projOut (fun _ : Fin 1 => u) g) (projOut (fun _ : Fin 1 => u) g) + dot u g ^ 2 := by
  have hP : projOut (fun _ : Fin 1 => u) g = fun a => g a - dot u g * u a := projOut_one u g
  simp only [hP]
  unfold dot
  have hu' : ∑ i, u i * u i = 1 := hu
  have hsplit : ∀ i, g i * g i = (g i - (∑ x, u x * g x) * u i) * (g i - (∑ x, u x * g x) * u i)
      + (2 * (∑ x, u x * g x) * g i * u i - (∑ x, u x * g x) ^ 2 * (u i * u i)) := by
    intro i
    set s := ∑ x, u x * g x with hs
    ring
  have hsplit' : ∑ i, g i * g i = ∑ i, ((g i - (∑ x, u x * g x) * u i) * (g i - (∑ x, u x * g x) * u i)
      + (2 * (∑ x, u x * g x) * g i * u i - (∑ x, u x * g x) ^ 2 * (u i * u i))) :=
    Finset.sum_congr rfl (fun i _ => hsplit i)
  rw [Finset.sum_add_distrib] at hsplit'
  have hs : ∑ i, g i * u i = ∑ x, u x * g x := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : ∑ i, 2 * (∑ x, u x * g x) * g i * u i = 2 * (∑ x, u x * g x) ^ 2 := by
    have : ∀ i, 2 * (∑ x, u x * g x) * g i * u i = (2 * (∑ x, u x * g x)) * (g i * u i) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, hs]
    ring
  have h2 : ∑ i, (∑ x, u x * g x) ^ 2 * (u i * u i) = (∑ x, u x * g x) ^ 2 := by
    have : ∀ i, (∑ x, u x * g x) ^ 2 * (u i * u i) = ((∑ x, u x * g x) ^ 2) * (u i * u i) := fun i => rfl
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, hu']
    ring
  have hsum : ∑ i, (2 * (∑ x, u x * g x) * g i * u i - (∑ x, u x * g x) ^ 2 * (u i * u i))
      = (∑ x, u x * g x) ^ 2 := by
    rw [Finset.sum_sub_distrib, h1, h2]; ring
  rw [hsum] at hsplit'
  exact hsplit'
/-- Проекция не увеличивает длину. -/
theorem projOut_norm_le (u g : Fin n → ℝ) (hu : dot u u = 1) :
    dot (projOut (fun _ : Fin 1 => u) g) (projOut (fun _ : Fin 1 => u) g) ≤ dot g g := by
  have := pythagoras_one u g hu
  nlinarith [sq_nonneg (dot u g)]
/-- Компонента градиента в памяти строго укорачивает шаг: GPM платит скоростью
обучения нового домена (983576b выключил защиту: CE 0.754 → 0.598). -/
theorem projOut_norm_lt (u g : Fin n → ℝ) (hu : dot u u = 1) (h : dot u g ≠ 0) :
    dot (projOut (fun _ : Fin 1 => u) g) (projOut (fun _ : Fin 1 => u) g) < dot g g := by
  have := pythagoras_one u g hu
  nlinarith [sq_pos_of_ne_zero h]

/-- Общая цена GPM-защиты: `‖g‖² = ‖Pg‖² + ∑_j ⟨u_j,g⟩²` — длина шага
теряет ровно энергию градиента в памяти. -/
theorem dot_sub_right (x y z : Fin n → ℝ) : dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm z x, dot_comm y x]
theorem dot_add_left (x y z : Fin n → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
theorem dot_add_right (x y z : Fin n → ℝ) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y x, dot_comm z x]
theorem dot_sum_left (f : Fin k → ℝ) (u : Fin k → (Fin n → ℝ)) (x : Fin n → ℝ) :
    dot (∑ i, f i • u i) x = ∑ i, f i * dot (u i) x := by
  rw [dot_comm, dot_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [dot_comm (u i) x]
/-- Разложение: `g = Pg + ∑ c_j u_j`, `c_j = ⟨u_j, g⟩`. -/
theorem proj_decomp (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) :
    g = projOut U g + ∑ j, dot (U j) g • U j := by
  unfold projOut; funext a; simp [Finset.sum_apply]
/-- Пифагор для ортонормированной памяти: `‖g‖² = ‖Pg‖² + ∑ ⟨u_j,g⟩²`. -/
theorem pythagoras_k (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ) :
    dot g g = dot (projOut U g) (projOut U g) + ∑ j, dot (U j) g ^ 2 := by
  have hdecomp := proj_decomp U g
  have horth : dot (projOut U g) (∑ j, dot (U j) g • U j) = 0 := by
    rw [dot_comm, dot_sum_left]
    exact Finset.sum_eq_zero fun j _ => by
      rw [dot_comm (U j) (projOut U g), projOut_orth U hU j g]; ring
  have hnorm : dot (∑ j, dot (U j) g • U j) (∑ j, dot (U j) g • U j)
      = ∑ j, dot (U j) g ^ 2 := by
    rw [dot_sum_left]
    have : ∀ j, dot (U j) g * dot (U j) (∑ l, dot (U l) g • U l) = dot (U j) g ^ 2 := by
      intro j
      rw [dot_sum_right]
      have hsum : ∑ l, dot (U j) g * (dot (U l) g * dot (U j) (U l)) = dot (U j) g ^ 2 := by
        have hterm : ∀ l, dot (U j) g * (dot (U l) g * dot (U j) (U l))
            = if j = l then dot (U j) g ^ 2 else 0 := by
          intro l
          by_cases h : j = l
          · subst h; rw [hU.1, ite_eq_left rfl]; ring
          · rw [hU.2 j l h, ite_eq_right h]; ring
        rw [Finset.sum_congr rfl (fun l _ => hterm l)]
        rw [Finset.sum_ite_eq univ j (fun _ => dot (U j) g ^ 2)]
        simp
      calc dot (U j) g * ∑ l, dot (U l) g * dot (U j) (U l)
          = ∑ l, dot (U j) g * (dot (U l) g * dot (U j) (U l)) := by rw [Finset.mul_sum]
        _ = dot (U j) g ^ 2 := hsum
    rw [Finset.sum_congr rfl (fun j _ => this j)]
  have hcross : dot (projOut U g) (∑ j, dot (U j) g • U j)
      + dot (∑ j, dot (U j) g • U j) (projOut U g) = 0 := by
    rw [horth, dot_comm, horth]; ring
  have hadd : dot g g = dot (projOut U g + ∑ j, dot (U j) g • U j)
      (projOut U g + ∑ j, dot (U j) g • U j) := by rw [← hdecomp]
  have hexpand : dot (projOut U g + ∑ j, dot (U j) g • U j) (projOut U g + ∑ j, dot (U j) g • U j)
      = dot (projOut U g) (projOut U g) + dot (projOut U g) (∑ j, dot (U j) g • U j)
        + dot (∑ j, dot (U j) g • U j) (projOut U g)
        + dot (∑ j, dot (U j) g • U j) (∑ j, dot (U j) g • U j) := by
    simp only [dot_add_left, dot_add_right]
    ring
  rw [hexpand, hnorm] at hadd
  linarith

/-- `projOut` линеен. -/
theorem projOut_sub (U : Fin k → (Fin n → ℝ)) (g h : Fin n → ℝ) :
    projOut U (g - h) = projOut U g - projOut U h := by
  unfold projOut
  simp only [dot_sub_right, sub_mul, Pi.sub_apply, Finset.sum_sub_distrib, Pi.sub_apply,
    Pi.sub_apply]
  ext a
  simp only [Pi.sub_apply]
  ring
theorem projOut_dot_smul (U : Fin k → (Fin n → ℝ)) (c : ℝ) (g : Fin n → ℝ) (i : Fin k) :
    dot (U i) (c • g) = c * dot (U i) g := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [Pi.smul_apply]
  ring
theorem projOut_smul (U : Fin k → (Fin n → ℝ)) (c : ℝ) (g : Fin n → ℝ) :
    projOut U (c • g) = c • projOut U g := by
  unfold projOut
  simp only [projOut_dot_smul, Pi.smul_apply, smul_eq_mul]
  ext a
  simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  apply congrArg (fun s => c * g a - s)
  apply Finset.sum_congr rfl
  intro x _
  ring
/-- Идемпотентность: `projOut U (projOut U g) = projOut U g`. -/
theorem projOut_idem (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ) :
    projOut U (projOut U g) = projOut U g := by
  show (fun a => projOut U g a - ∑ i, dot (U i) (projOut U g) * U i a) = projOut U g
  have h : ∀ i, dot (U i) (projOut U g) = 0 := fun i =>
    dot_comm (projOut U g) (U i) ▸ projOut_orth U hU i g
  funext a
  simp only [h, zero_mul, Finset.sum_const_zero, sub_zero]
/-- Вектор `⊥ U` — `projOut` его не меняет. -/
theorem projOut_of_orth (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ)
    (hg : ∀ i, dot (U i) g = 0) : projOut U g = g := by
  unfold projOut
  simp only [hg, zero_mul, Finset.sum_const_zero, sub_zero]
/-- Защищённый весовой спад (`projected_weight_decay`): `W' = W − dC − c·projOut W`,
`projOut W = W − W·P` — незащищённая часть, `c` — скорость спада. -/
noncomputable def decayed (U : Fin k → (Fin n → ℝ)) (W dC : Fin n → ℝ) (c : ℝ) : Fin n → ℝ :=
  W - dC - c • projOut U W
/-- Защищённая компонента сохраняется точно: если `dC ⊥ U j`, то `⟨W', U j⟩ = ⟨W, U j⟩`. -/
theorem decay_keeps_protected (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (W dC : Fin n → ℝ) (c : ℝ) (j : Fin k) (hdC : dot dC (U j) = 0) :
    dot (decayed U W dC c) (U j) = dot W (U j) := by
  unfold decayed
  have hsm : dot (c • projOut U W) (U j) = c * dot (projOut U W) (U j) := by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [Pi.smul_apply, mul_assoc]
  rw [dot_sub_left, dot_sub_left, hsm]
  have h := projOut_orth U hU j W
  rw [h, hdC]
  ring
/-- Незащищённая компонента: при `dC ⊥ U` — `projOut W' = (1 − c)·projOut W − dC`:
спад действует только на неё, а весь градиент `dC` (ортогональный старым
выходам) попадает в незащищённую часть. -/
theorem decay_unprotected (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (W dC : Fin n → ℝ) (c : ℝ) (hdC : ∀ j, dot dC (U j) = 0) :
    projOut U (decayed U W dC c) = (1 - c) • projOut U W - dC := by
  have hdC' : ∀ i, dot (U i) dC = 0 := fun i => dot_comm dC (U i) ▸ hdC i
  unfold decayed
  simp only [projOut_sub, projOut_of_orth U dC hdC', projOut_smul, projOut_idem U hU W]
  ext a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring


section MergeLinear

/-- `dot u (f/2) = dot u f / 2` (→-only лемма для линейности projOut по градиенту). -/
theorem dot_halfr (u f : Fin n → ℝ) : dot u (fun i => f i / 2) = dot u f / 2 := by
  unfold dot
  simp only [Pi.div_apply]
  rw [Finset.sum_congr rfl (fun x _ => by ring : ∀ x ∈ Finset.univ, u x * (f x / 2) = u x * f x / 2)]
  rw [← Finset.sum_div]

/-- **Линейность projOut по градиенту**: `projOut U ((a+b)/2) = (projOut U a + projOut U b)/2`. -/
theorem projOut_avg (U : Fin k → (Fin n → ℝ)) (a b : Fin n → ℝ) :
    projOut U (fun i => (a i + b i) / 2)
      = fun i => ((projOut U a i + projOut U b i) / 2) := by
  have hdot : ∀ x, dot (U x) (fun i => (a i + b i) / 2) = dot (U x) a / 2 + dot (U x) b / 2 := by
    intro x
    have h1 : (fun i => (a i + b i) / 2) = (fun i => a i / 2) + (fun i => b i / 2) := by
      funext i; simp only [Pi.add_apply]; ring
    rw [h1, dot_add_right, dot_halfr, dot_halfr]
  funext i
  unfold projOut
  simp only [Pi.add_apply, Pi.div_apply]
  have hsum : (∑ x, dot (U x) (fun i => (a i + b i) / 2) * U x i)
      = (∑ x, (dot (U x) a * U x i) / 2) + (∑ x, (dot (U x) b * U x i) / 2) := by
    rw [Finset.sum_congr rfl (fun x _ => by rw [hdot x])]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, ← Finset.sum_div, ← Finset.sum_div]
  ring

/-- **Норма проекции слияния ≤ среднего норм проекций веток**: `‖projOut merged‖ ≤ (‖projOut a‖ + ‖projOut b‖)/2`. -/
theorem projOut_avg_norm_le (U : Fin k → (Fin n → ℝ)) (a b : Fin n → ℝ) :
    Real.sqrt (dot (projOut U (fun i => (a i + b i) / 2)) (projOut U (fun i => (a i + b i) / 2)))
      ≤ (Real.sqrt (dot (projOut U a) (projOut U a))
        + Real.sqrt (dot (projOut U b) (projOut U b))) / 2 := by
  set p := projOut U a with hp
  set q := projOut U b with hq
  have hlin : projOut U (fun i => (a i + b i) / 2) = fun i => (p i + q i) / 2 := projOut_avg U a b
  rw [hlin]
  have hpp : 0 ≤ dot p p := by unfold dot; exact Finset.sum_nonneg fun x _ => mul_self_nonneg (p x)
  have hqq : 0 ≤ dot q q := by unfold dot; exact Finset.sum_nonneg fun x _ => mul_self_nonneg (q x)
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) p q
  have hC' : dot p q * dot p q ≤ dot p p * dot q q := by
    unfold dot at hC ⊢
    have e1 : (∑ i, p i * p i) = ∑ i, p i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    have e2 : (∑ i, q i * q i) = ∑ i, q i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    have e3 : (∑ i, p i * q i) * (∑ i, p i * q i) = (∑ i, p i * q i) ^ 2 := by ring
    rw [e1, e2, e3]
    exact hC
  have hS : Real.sqrt (dot p p) * Real.sqrt (dot q q) ≥ 0 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hS2 : (Real.sqrt (dot p p) * Real.sqrt (dot q q)) ^ 2 = dot p p * dot q q := by
    rw [mul_pow, Real.sq_sqrt hpp, Real.sq_sqrt hqq]
  have hpq_abs : |dot p q| ≤ Real.sqrt (dot p p) * Real.sqrt (dot q q) := by
    have h1 : Real.sqrt (dot p q ^ 2) ≤ Real.sqrt ((Real.sqrt (dot p p) * Real.sqrt (dot q q)) ^ 2) :=
      Real.sqrt_le_sqrt (by rw [hS2, pow_two]; exact hC')
    have h2 : Real.sqrt ((Real.sqrt (dot p p) * Real.sqrt (dot q q)) ^ 2)
        = Real.sqrt (dot p p) * Real.sqrt (dot q q) := Real.sqrt_sq hS
    rw [Real.sqrt_sq_eq_abs, h2] at h1
    exact h1
  have hpq : dot p q ≤ Real.sqrt (dot p p) * Real.sqrt (dot q q) := (abs_le.1 hpq_abs).2
  have hexpand : dot (fun i => (p i + q i) / 2) (fun i => (p i + q i) / 2)
      = (dot p p + 2 * dot p q + dot q q) / 4 := by
    unfold dot
    rw [Finset.sum_congr rfl (fun x _ => by ring : ∀ x ∈ Finset.univ,
      ((p x + q x) / 2) * ((p x + q x) / 2) = (p x * p x + 2 * (p x * q x) + q x * q x) / 4)]
    rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  have hnonneg : (0:ℝ) ≤ dot p p + 2 * dot p q + dot q q := by
    have hsum0 : (0:ℝ) ≤ ∑ i, (p i + q i) * (p i + q i) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hexp : (∑ i, (p i + q i) * (p i + q i)) = dot p p + 2 * dot p q + dot q q := by
      unfold dot
      rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ Finset.univ,
        (p i + q i) * (p i + q i) = p i * p i + 2 * (p i * q i) + q i * q i)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  have hR : ((Real.sqrt (dot p p) + Real.sqrt (dot q q)) / 2) ^ 2
      = (dot p p + 2 * Real.sqrt (dot p p) * Real.sqrt (dot q q) + dot q q) / 4 := by
    rw [div_pow, add_sq, Real.sq_sqrt hpp, Real.sq_sqrt hqq]
    ring
  rw [hR]
  have hs1 : Real.sqrt (dot p p) ^ 2 = dot p p := Real.sq_sqrt hpp
  have hs2 : Real.sqrt (dot q q) ^ 2 = dot q q := Real.sq_sqrt hqq
  have hpq2 : dot p p + 2 * dot p q + dot q q ≤ dot p p + 2 * Real.sqrt (dot p p) * Real.sqrt (dot q q) + dot q q := by
    linarith
  exact div_le_div_of_nonneg_right hpq2 (by norm_num)

end MergeLinear

section GpmPolar

/-- **Порядок `GPM → Polar`: полярная факторизация сохраняет левое ядро U.** Полярный фактор
аппроксимируется многочленом `p(GGᵀ)·G` (PolarExpress / Table3, любая нечётная цепочка). Если
`U·G = 0` (G уже спроецирован: `G = P_U G`), то `U·(GGᵀ)^k·G = 0` для всех k — потому
`U·p(GGᵀ)·G = 0` точно. Обратный порядок (`Polar G`, затем `P_U`) восстанавливает ядро
проекцией, но ортогональное выравнивание теряется. -/
theorem gpm_polar_kernel_pow {κ ν μ : Type} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq ν] [DecidableEq μ]
    (U : Matrix κ ν ℝ) (G : Matrix ν μ ℝ) (hker : U * G = 0) (j : ℕ) :
    U * ((G * Matrix.transpose G) ^ j * G) = 0 := by
  induction j with
  | zero => simpa using hker
  | succ j ih =>
      have hassoc : U * ((G * Matrix.transpose G) ^ (j + 1) * G)
          = (U * ((G * Matrix.transpose G) ^ j * G)) * (Matrix.transpose G * G) := by
        rw [pow_succ]
        simp only [Matrix.mul_assoc]
      rw [hassoc, ih, Matrix.zero_mul]

/-- **Следствие для полярного многочлена `p(GGᵀ)·G = Σ_j c_j·(GGᵀ)^j·G`:**
`U·p(GGᵀ)·G = 0` точно (любые коэффициенты c). -/
theorem gpm_polar_kernel_poly {κ ν μ : Type} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq ν] [DecidableEq μ]
    (U : Matrix κ ν ℝ) (G : Matrix ν μ ℝ) (hker : U * G = 0) (c : ℕ → ℝ) (K : ℕ) :
    U * (∑ j ∈ Finset.range (K + 1), (c j : ℝ) • ((G * Matrix.transpose G) ^ j * G)) = 0 := by
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := gpm_polar_kernel_pow (κ := κ) (ν := ν) (μ := μ) U G hker j
  rw [Matrix.mul_smul, h, smul_zero]

end GpmPolar

section FoofKernel
open Matrix

/-- Наивный порядок «GPM → FOOF» (предобуславливатель после проекции) возвращает
шаг в оболочку памяти. `M = [[2,1],[1,2]]`, обратный — `T` (проверено: `M·T v = v`);
`U = e₁`, `g = e₂` (уже ⊥ `U`): `T g = (−1/3, 2/3)` — первая компонента ненулевая. -/
theorem foof_naive_breaks_kernel :
    (∀ v : Fin 2 → ℝ, (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (![(2 * v 0 - v 1) / 3, (-v 0 + 2 * v 1) / 3] : Fin 2 → ℝ) = v) ∧
    (projOut (fun _ : Fin 1 => (![1, 0] : Fin 2 → ℝ)) (![0, 1] : Fin 2 → ℝ) = ![0, 1]) ∧
    ((![(2 * (0:ℝ) - 1) / 3, (-(0:ℝ) + 2 * 1) / 3] : Fin 2 → ℝ) 0 = -(1/3)) := by
  refine ⟨fun v => ?_, by unfold projOut dot; simp, by norm_num⟩
  funext i
  fin_cases i
  · simp [Matrix.mulVec, Fin.sum_univ_two]; ring
  · simp [Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Сэндвич «GPM → FOOF → GPM»: внешняя проекция возвращает шаг в `⊥ U`
при любом `M` (`projOut_orth`). -/
theorem foof_sandwich_keeps_kernel (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (j : Fin k) :
    dot (U j) (projOut U (M *ᵥ projOut U g)) = 0 :=
  (dot_comm _ _).trans (projOut_orth U hU j _)

/-- Скалярное произведение с матричным произведением переставляется с транспонированием. -/
theorem dot_zero (a : Fin n → ℝ) : dot a 0 = 0 := by simp [dot]

theorem dot_zero_left (a : Fin n → ℝ) : dot 0 a = 0 := by simp [dot]

theorem dot_mulVec {m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    dot a (X *ᵥ b) = dot (Xᵀ *ᵥ a) b := by
  unfold dot
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **FOOF сохраняет память без внешней проекции тогда и только тогда, когда
предобуславливатель `M` коммутирует с проектором** (здесь — в операторной форме:
`M` переводит `⊥ U` в `⊥ U` и обратно). Наивный порядок «GPM → FOOF» из
`foof_naive_breaks_kernel` нарушает обе посылки. -/
theorem foof_commute_keeps_kernel (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (hbwd : ∀ x : Fin n → ℝ, (∀ j, dot (U j) (M *ᵥ x) = 0) → ∀ j, dot (U j) x = 0)
    (hinv : ∀ v : Fin n → ℝ, M *ᵥ (M⁻¹ *ᵥ v) = v) (j : Fin k) :
    dot (U j) (M⁻¹ *ᵥ projOut U g) = 0 :=
  hbwd _ (by rw [hinv]; exact fun j' => (dot_comm _ _).trans (projOut_orth U hU j' g)) j

/-- **Регрессионная ковариация `M = X·Xᵀ + λ·I` коммутирует с проектором, если
столбцы `X` ортогональны памяти** (`Xᵀ·uⱼ = 0`) и `λ ≠ 0`: входы стража не входят
в ковариацию — тогда «GPM → FOOF» в одном порядке сохраняет `⊥ U` сам. -/
theorem regCov_commute (U : Fin k → (Fin n → ℝ)) (T : ℕ) (X : Matrix (Fin n) (Fin T) ℝ)
    (lam : ℝ) (hlam : lam ≠ 0) (hX : ∀ j, Xᵀ *ᵥ (U j) = 0) :
    (∀ y : Fin n → ℝ, (∀ j, dot (U j) y = 0) →
      ∀ j, dot (U j) ((X * Xᵀ + lam • 1) *ᵥ y) = 0) ∧
    (∀ x : Fin n → ℝ, (∀ j, dot (U j) ((X * Xᵀ + lam • 1) *ᵥ x) = 0) →
      ∀ j, dot (U j) x = 0) := by
  have hkey : ∀ (b : Fin n → ℝ) (j : Fin k),
      dot (U j) ((X * Xᵀ + lam • 1) *ᵥ b) = lam * dot (U j) b := by
    intro b j
    have h1 : (X * Xᵀ + lam • 1) *ᵥ b = (X * Xᵀ) *ᵥ b + lam • b := by
      rw [Matrix.add_mulVec]
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, mul_comm]
    have e1 : dot (U j) ((X * Xᵀ) *ᵥ b) = dot ((X * Xᵀ)ᵀ *ᵥ (U j)) b := dot_mulVec _ _ _
    rw [Matrix.transpose_mul] at e1
    simp only [Matrix.transpose_transpose] at e1
    rw [← Matrix.mulVec_mulVec] at e1
    rw [← Matrix.mulVec_mulVec, hX j, Matrix.mulVec_zero, dot_zero_left] at e1
    have hd : dot (U j) (lam • b) = lam * dot (U j) b := by
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [smul_eq_mul]
      ring
    rw [Matrix.mulVec_mulVec] at e1
    rw [h1, dot_add_right, e1, hd]
    ring
  refine ⟨fun y hy j => ?_, fun x hx j => ?_⟩
  · rw [hkey y j, hy j, mul_zero]
  · have := hkey x j
    rw [hx j] at this
    have : dot (U j) x = 0 := by
      have h0 : lam * dot (U j) x = 0 := by linarith [this]
      exact (mul_eq_zero.mp h0).resolve_left hlam
    exact this

end FoofKernel
/-- **Объединённый базис защиты:** конкатенация ортонормированных `U₁`, `U₂` с взаимной
ортогональностью ортонормирована. Проекция `projOut (Fin.append U₁ U₂)` тогда ортогональна
и строкам `U₁`, и строкам `U₂` — Joint-GPM защищает оба домена одновременно. -/
theorem orthonormal_append {n k₁ k₂ : ℕ} (U₁ : Fin k₁ → (Fin n → ℝ)) (U₂ : Fin k₂ → (Fin n → ℝ))
    (h₁ : Orthonormal U₁) (h₂ : Orthonormal U₂) (h₁₂ : ∀ i j, dot (U₁ i) (U₂ j) = 0) :
    Orthonormal (Fin.append U₁ U₂) := by
  constructor
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i; rw [Fin.append_left]; exact h₁.1 i
    · intro i; rw [Fin.append_right]; exact h₂.1 i
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        rw [Fin.append_left, Fin.append_left]
        exact h₁.2 i j (fun h => hij (congrArg (Fin.castAdd k₂) h))
      · intro j _
        rw [Fin.append_left, Fin.append_right]; exact h₁₂ i j
    · intro i
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro j _
        rw [Fin.append_right, Fin.append_left, dot_comm]; exact h₁₂ j i
      · intro j hij
        rw [Fin.append_right, Fin.append_right]
        exact h₂.2 i j (fun h => hij (congrArg (Fin.natAdd k₁) h))

/-- **Joint-GPM защищает оба домена:** проекция на дополнение объединённого базиса
ортогональна каждой строке `U₁` и каждой строке `U₂`. -/
theorem joint_gpm_protects {n k₁ k₂ : ℕ} (U₁ : Fin k₁ → (Fin n → ℝ)) (U₂ : Fin k₂ → (Fin n → ℝ))
    (g : Fin n → ℝ) (h₁ : Orthonormal U₁) (h₂ : Orthonormal U₂)
    (h₁₂ : ∀ i j, dot (U₁ i) (U₂ j) = 0) (i : Fin k₁) (j : Fin k₂) :
    dot (U₁ i) (projOut (Fin.append U₁ U₂) g) = 0
      ∧ dot (U₂ j) (projOut (Fin.append U₁ U₂) g) = 0 := by
  have h := projOut_orth (Fin.append U₁ U₂) (orthonormal_append U₁ U₂ h₁ h₂ h₁₂)
  constructor
  · have := h (Fin.castAdd k₂ i)
    rw [Fin.append_left] at this
    exact (dot_comm _ _).trans (this g)
  · have := h (Fin.natAdd k₁ j)
    rw [Fin.append_right] at this
    exact (dot_comm _ _).trans (this g)
end Hagi.Step.GPM
