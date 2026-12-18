/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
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

/-- **Условие пробуждения нового нейрона.** Производная потери `ℓ(f x v)` по весу
`Wout v j` (выходной столбец нейрона `j`) равна `c · φ(∑ i Win j i · x i)`, где `c` —
производная `ℓ` в текущем выходе. Нейрон «мёртв» на примере `x` ⇔ его активация
`φ(∑ Win j i x i)` равна нулю или `c = 0`. -/
theorem newOut_grad_eq (ι o : Type) [Fintype ι] [DecidableEq o] {d0 k : ℕ}
    (Win : Fin (d0 + k) → ι → ℝ) (Wout : o → Fin (d0 + k) → ℝ) (φ : ℝ → ℝ) (x : ι → ℝ)
    (ℓ : ℝ → ℝ) (v : o) (j : Fin (d0 + k)) (c : ℝ)
    (hℓ : HasDerivAt ℓ c (mlpOut Win Wout φ x v)) :
    HasDerivAt (fun t => ℓ (mlpOut Win (fun w u => if w = v ∧ u = j then Wout w u + t else Wout w u) φ x v))
      (c * φ (∑ i, Win j i * x i)) 0 := by
  have hout : ∀ t : ℝ, mlpOut Win (fun w u => if w = v ∧ u = j then Wout w u + t else Wout w u) φ x v =
      mlpOut Win Wout φ x v + t * φ (∑ i, Win j i * x i) := by
    intro t
    unfold mlpOut
    simp only [eq_self_iff_true, true_and]
    have e : ∀ u : Fin (d0 + k), (if u = j then Wout v u + t else Wout v u) * φ (∑ i, Win u i * x i) =
        Wout v u * φ (∑ i, Win u i * x i) + (if u = j then t else 0) * φ (∑ i, Win u i * x i) := by
      intro u; by_cases h : u = j <;> simp [h, add_mul]
    rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_add_distrib,
      Finset.sum_eq_single j (f := fun u => (if u = j then t else 0) * φ (∑ i, Win u i * x i))]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 := (hasDerivAt_const (0 : ℝ) (mlpOut Win Wout φ x v)).add
    ((hasDerivAt_id 0).const_mul (φ (∑ i, Win j i * x i)))
  have h1' : HasDerivAt (fun t : ℝ => mlpOut Win Wout φ x v + t * φ (∑ i, Win j i * x i))
      (φ (∑ i, Win j i * x i)) 0 := by
    refine h1.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · exact Filter.Eventually.of_forall (fun t => by simp only [Pi.add_apply, id_eq]; ring)
    · simp
  have hc := (HasDerivAt.comp_hasFDerivAt_of_eq 0 hℓ h1'.hasFDerivAt (by ring)).hasDerivAt
  have step1 : HasDerivAt (fun t => ℓ (mlpOut Win Wout φ x v + t * φ (∑ i, Win j i * x i)))
      (c * φ (∑ i, Win j i * x i)) 0 := by
    simpa only [smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_def, one_mul] using hc
  convert step1 using 1 ; ext t ; rw [hout t]

/-- **Мёртвый нейрон.** Если активация нового нейрона на примере `x` нулевая, градиент
по его выходному столбцу нулевой — при любой потере. -/
theorem newOut_grad_zero_of_inactive (ι o : Type) [Fintype ι] [DecidableEq o] {d0 k : ℕ}
    (Win : Fin (d0 + k) → ι → ℝ) (Wout : o → Fin (d0 + k) → ℝ) (φ : ℝ → ℝ) (x : ι → ℝ)
    (ℓ : ℝ → ℝ) (v : o) (j : Fin (d0 + k)) (c : ℝ)
    (hℓ : HasDerivAt ℓ c (mlpOut Win Wout φ x v))
    (hin : ∀ i, Win j i = 0) (hφ : φ 0 = 0) :
    HasDerivAt (fun t => ℓ (mlpOut Win (fun w u => if w = v ∧ u = j then Wout w u + t else Wout w u) φ x v))
      0 0 := by
  have ha : φ (∑ i, Win j i * x i) = 0 := by
    have hz : ∑ i, Win j i * x i = 0 := Finset.sum_eq_zero (fun i _ => by rw [hin i]; ring)
    rw [hz]
    exact hφ
  simpa [ha, mul_zero] using newOut_grad_eq ι o Win Wout φ x ℓ v j c hℓ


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

/-- **Антиномическая пара новых нейронов сохраняет функцию точно (аудит HAGI-L1, узел 1).**
Два новых нейрона с одинаковыми входными строками и противоположными выходными
столбцами дают вклад `w·φ(z) − w·φ(z) = 0`. В отличие от нулевой инициализации
(`newOut_zero_identity`), выходные веса пары **ненулевые**, поэтому градиент по общим
входным весам `2w·φ'(z)·x` не обращается в нуль — нет седла второго порядка. -/
theorem new_pair_identity {ι o : Type} [Fintype ι] [Fintype o] {d0 : ℕ} (Win : Fin (d0 + 2) → ι → ℝ) (Wout : o → Fin (d0 + 2) → ℝ)
    (φ : ℝ → ℝ) (x : ι → ℝ) (v : o)
    (hin : Win (Fin.natAdd d0 0) = Win (Fin.natAdd d0 1))
    (hout : Wout v (Fin.natAdd d0 1) = -Wout v (Fin.natAdd d0 0)) :
    mlpOut Win Wout φ x v = mlpOld Win Wout φ x v := by
  rw [mlp_split]
  have h0 : (0 : Fin 2) = 0 := rfl
  have h1 : (1 : Fin 2) = 1 := rfl
  rw [Fin.sum_univ_two]
  rw [hin, hout]
  ring


/-- FFN с парной нелинейностью (SwiGLU / билинейная): нейрон `j` имеет две входные строки
`Wg j`, `Wu j`; вклад `Wout v j · φ (Wg j · x, Wu j · x)`. -/
noncomputable def mlp2Out {ι o : Type} [Fintype ι] [Fintype o] {d : ℕ}
    (Wg Wu : Fin d → ι → ℝ) (Wout : o → Fin d → ℝ) (φ : ℝ → ℝ → ℝ) (x : ι → ℝ) : o → ℝ :=
  fun v => ∑ j, Wout v j * φ (∑ i, Wg j i * x i) (∑ i, Wu j i * x i)

/-- **Антиномическая пара при парной нелинейности сохраняет функцию точно — для любой
маски нелинейностей.** Два новых нейрона с равными входными строками (обе: `Wg` и `Wu`)
и противоположными выходными столбцами дают `w·φ(z_g, z_u) − w·φ(z_g, z_u) = 0` независимо
от `φ`: SwiGLU и билинейная доли (`(j & 7) >= 6`) сокращаются одной и той же теоремой.
Выходные веса ненулевые ⇒ градиент по общим входным строкам `w·(φ_g' x, φ_u' x)` не
обнуляется (ср. `new_out_zero_kills_input_grad`). -/
theorem new_pair_identity_two_input {ι o : Type} [Fintype ι] [Fintype o] {d0 : ℕ}
    (Wg Wu : Fin (d0 + 2) → ι → ℝ) (Wout : o → Fin (d0 + 2) → ℝ) (φ : ℝ → ℝ → ℝ)
    (x : ι → ℝ) (v : o)
    (hing : Wg (Fin.natAdd d0 0) = Wg (Fin.natAdd d0 1))
    (hinu : Wu (Fin.natAdd d0 0) = Wu (Fin.natAdd d0 1))
    (hout : Wout v (Fin.natAdd d0 1) = -Wout v (Fin.natAdd d0 0)) :
    mlp2Out Wg Wu Wout φ x v = mlp2Out (fun j => Wg (Fin.castAdd 2 j))
      (fun j => Wu (Fin.castAdd 2 j)) (fun v j => Wout v (Fin.castAdd 2 j)) φ x v := by
  unfold mlp2Out
  rw [Fin.sum_univ_add]
  have hold : (∑ j : Fin d0, Wout v (Fin.castAdd 2 j) * φ (∑ i, Wg (Fin.castAdd 2 j) i * x i)
      (∑ i, Wu (Fin.castAdd 2 j) i * x i))
      = ∑ j, (fun v j => Wout v (Fin.castAdd 2 j)) v j
        * φ (∑ i, (fun j => Wg (Fin.castAdd 2 j)) j i * x i) (∑ i, (fun j => Wu (Fin.castAdd 2 j)) j i * x i) := rfl
  rw [hold]
  rw [Fin.sum_univ_two, hing, hinu, hout]
  ring
/-- **Нулевая инициализация нового нейрона — мёртвый градиент по входным весам.**
Если выходной столбец нового нейрона нулевой (`Wout v j = 0`), выход **не зависит** от
входной строки этого нейрона: для любых `Win j`, `Win' j` значения совпадают. Значит
градиент по `Win j` тождественно нулевой, пока `Wout v j = 0`: нулевая инициализация
ставит новый нейрон в состояние, из которого входные веса не обучаются, — седло второго
порядка на задачах без линейной компоненты. -/
theorem new_out_zero_kills_input_grad {ι o : Type} [Fintype ι] [Fintype o] {d0 k : ℕ} (Win : Fin (d0 + k) → ι → ℝ)
    (Wout : o → Fin (d0 + k) → ℝ) (φ : ℝ → ℝ) (x : ι → ℝ) (v : o) (j : Fin k)
    (hout : Wout v (Fin.natAdd d0 j) = 0) (row : ι → ℝ) :
    mlpOut (fun jj => if jj = Fin.natAdd d0 j then row else Win jj) Wout φ x v
      = mlpOut Win Wout φ x v := by
  unfold mlpOut
  apply Finset.sum_congr rfl
  intro jj _
  by_cases hjj : jj = Fin.natAdd d0 j
  · subst hjj
    simp [hout]
  · simp [hjj]

end Hagi.Training.NewNeuronInit
