/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

open scoped Matrix



/-!
# Гашение ошибки с softmax-весами

Для весов `p i ≥ 0` отклонение взвешенного выхода
`∑ i, p i • (v i + e i)` от точного выхода `∑ i, p i • v i`
ограничено взвешенным средним `∑ i, p i * ‖e i‖` норм
ошибок (`attention_error_damped_sum`), а когда `p` —
распределение вероятностей, их максимумом (`attention_error_damped`).
-/

namespace Hagi.Core

/-- Гашение ошибки, взвешенная форма: отклонение выхода с softmax-весами
`∑ i, p i • (v i + e i)` от точного выхода `∑ i, p i • v i`
ограничено взвешенным средним `∑ i, p i * ‖e i‖` норм ошибок. -/
theorem attention_error_damped_sum {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → ℝ) (v e : ι → E)
    (hp : ∀ i, 0 ≤ p i) :
    ‖(∑ i, p i • (v i + e i)) - ∑ i, p i • v i‖ ≤ ∑ i, p i * ‖e i‖ := by
  have key : (∑ i, p i • (v i + e i)) - ∑ i, p i • v i = ∑ i, p i • e i := by
    rw [← Finset.sum_sub_distrib]
    simp [add_sub_cancel_left]
  rw [key]
  calc ‖∑ i, p i • e i‖ ≤ ∑ i, ‖p i • e i‖ := norm_sum_le Finset.univ (fun i => p i • e i)
    _ ≤ ∑ i, p i * ‖e i‖ :=
        Finset.sum_le_sum fun i _ =>
          le_of_eq (by rw [norm_smul, Real.norm_of_nonneg (hp i)])

/-- Гашение ошибки, максимальная форма: если p — распределение
вероятностей, отклонение выхода с softmax-весами от точного выхода
не превосходит наибольшей индивидуальной нормы ошибки `‖e i‖`. -/
theorem attention_error_damped {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → ℝ) (v e : ι → E)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖(∑ i, p i • (v i + e i)) - ∑ i, p i • v i‖ ≤
      Finset.univ.sup'
        (by
          by_contra h
          have h0 : ∑ i, p i = 0 :=
            Finset.sum_eq_zero fun i _ => (h ⟨i, Finset.mem_univ i⟩).elim
          rw [h0] at hp1
          exact zero_ne_one hp1)
        fun i => ‖e i‖ := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    have h0 : ∑ i, p i = 0 :=
      Finset.sum_eq_zero fun i _ => (h ⟨i, Finset.mem_univ i⟩).elim
    rw [h0] at hp1
    exact zero_ne_one hp1
  calc ‖(∑ i, p i • (v i + e i)) - ∑ i, p i • v i‖ ≤ ∑ i, p i * ‖e i‖ :=
        attention_error_damped_sum p v e hp
    _ ≤ ∑ i, p i * Finset.univ.sup' hne (fun i => ‖e i‖) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => ‖e i‖) (Finset.mem_univ i)) (hp i)
    _ = Finset.univ.sup' hne (fun i => ‖e i‖) := by
        rw [← Finset.sum_mul, hp1, one_mul]

/-- **Скалярное внимание не усиливает** (посылка `P1`): при
весах-распределении `p` норма взвешенного выхода не превосходит
максимума норм значений. Это свойство ВЫПУКЛОЙ комбинации. -/
theorem attention_scalar_norm_le_max {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ι → ℝ) (v : ι → E) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖∑ i, p i • v i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖) with hM
  have hle : ∀ i, ‖v i‖ ≤ M := fun i =>
    Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ i)
  calc ‖∑ i, p i • v i‖ ≤ ∑ i, ‖p i • v i‖ := norm_sum_le _ _
    _ = ∑ i, p i * ‖v i‖ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hp i)]
    _ ≤ ∑ i, p i * M :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hp i))
    _ = M := by rw [← Finset.sum_mul, hp1, one_mul]

/-! ### Матричное (POVM) внимание: `P1` НЕ переносится

`SU(2)`-внимание заменяет скаляры `p_j` на положительно определённые
матрицы `A_j` с `∑ A_j = I_2`. Сумма неотрицательных **матриц** не даёт
сжатия: линейная комбинация может **усиливать** вектор значений.
Ниже -- явный свидетель усиления; в Lean норма на `Fin 2 → ℝ` --
супремум, поэтому усиление фиксируется по квадрату евклидовой нормы. -/

/-- Канал 1 POVM: проектор на первую ось. -/
def povmA1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Канал 2 POVM: проектор на вторую ось. -/
def povmA2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

/-- Значение канала 1: первая ось. -/
def povmv1 : Fin 2 → ℝ := ![1, 0]

/-- Значение канала 2: вторая ось (ортогональна первому). -/
def povmv2 : Fin 2 → ℝ := ![0, 1]

/-- POVM-условие: матрицы каналов суммируются в единичную. -/
theorem povm_channels_sum_one : povmA1 + povmA2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [povmA1, povmA2]

/-- Выход пары каналов: `A₁v₁ + A₂v₂ = (1, 1)`. -/
theorem povm_out_pair :
    (fun i => (povmA1 *ᵥ povmv1) i + (povmA2 *ᵥ povmv2) i)
      = ![1, (1:ℝ)] := by
  ext i
  fin_cases i <;> simp [povmA1, povmA2, povmv1, povmv2, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- Каждое значение имеет единичный квадрат евклидовой нормы. -/
theorem povm_values_unit :
    (∑ i : Fin 2, (povmv1 i) ^ 2) = 1 ∧
      (∑ i : Fin 2, (povmv2 i) ^ 2) = 1 := by
  constructor <;> · simp [povmv1, povmv2, Fin.sum_univ_two]

/-- **УСИЛЕНИЕ В 2 РАЗА ПО КВАДРАТУ** (`√2` по норме): выход пары
POVM-каналов имеет `∑ o_i² = 2` при `∑ v_i² = 1` у каждого входа.
Значит скалярная оценка `attention_scalar_norm_le_max` в матричном
внимании **неверна**: `√2 · max‖v‖` вместо `max‖v‖`. -/
theorem povm_amplify_sq_two :
    (∑ i : Fin 2, ((fun j => (povmA1 *ᵥ povmv1) j
      + (povmA2 *ᵥ povmv2) j) i) ^ 2) = 2 := by
  rw [povm_out_pair]; norm_num [Fin.sum_univ_two]

/-! ### Общее `d`: закон усиления `√d` и условие его достижения (`P2-311`)

Двухканальный свидетель обобщается на любое конечное число каналов. Пусть `A k` --
проектор на `k`-ю ось, `v k` -- вектор значения канала `k`. Тогда: остаётся только своя
координата (`povmAxisProj_mulVec`); сумма по каналам есть диагональ `fun i => v i i`
(`povm_sum_eq_diag`), потому что оси ортогональны и крестовые члены исчезают; квадрат
нормы равен сумме квадратов диагональных координат (`povm_sum_sq_eq`); при `‖v k‖ = 1`
каждая координата `(v k k)² ≤ 1`, поэтому усиление не превосходит числа каналов
(`povm_amplify_sq_le_card`) -- это и есть закон `√d`. Равенство требует `(v k k)² = 1`
для всех `k`, то есть вектор каждого канала лежит ровно на своей оси.

Для архитектуры: замена скалярных весов `p_j` (с `∑ p_j = 1` они дают сжатие) на
матричные `A_j` сохраняет нормировку, но снимает сжатие -- сумма усиливает вектор
значения, и коэффициент растёт как корень из числа каналов. -/

/-- Проектор на `k`-ю координатную ось (диагональ с единицей в позиции `k`). -/
def povmAxisProj {d : Type*} [DecidableEq d] (k : d) : Matrix d d ℝ :=
  Matrix.diagonal (fun i => if i = k then 1 else 0)

/-- **Действие проектора на ось:** `A k *ᵥ v = fun i => if i = k then v k else 0`. -/
theorem povmAxisProj_mulVec {d : Type*} [Fintype d] [DecidableEq d] (k : d) (v : d → ℝ) :
    (povmAxisProj k *ᵥ v) = fun i => if i = k then v k else 0 := by
  funext i
  rw [povmAxisProj, Matrix.mulVec_diagonal]
  by_cases h : i = k
  · simp [h]
  · simp [h]

/-- **Сумма по каналам -- диагональ:** `∑ k, A k *ᵥ v k = fun i => v i i`. -/
theorem povm_sum_eq_diag {d : Type*} [Fintype d] [DecidableEq d] (v : d → d → ℝ) :
    (∑ k, povmAxisProj k *ᵥ v k) = fun i => v i i := by
  funext i
  rw [Finset.sum_apply]
  have h : ∀ k : d, (povmAxisProj k *ᵥ v k) i = if i = k then v k k else 0 := by
    intro k
    simpa using congrFun (povmAxisProj_mulVec k (v k)) i
  simp only [h]
  rw [Finset.sum_ite_eq]
  simp

/-- **Квадрат нормы суммы = сумма квадратов диагонали.** -/
theorem povm_sum_sq_eq {d : Type*} [Fintype d] [DecidableEq d] (v : d → d → ℝ) :
    (∑ i, ((∑ k, povmAxisProj k *ᵥ v k) i) ^ 2) = ∑ k, (v k k) ^ 2 := by
  rw [povm_sum_eq_diag]

/-- **Закон `√d`: усиление не превосходит числа каналов.** При `‖v k‖ ≤ 1` квадрат нормы
суммы не больше `card d`; равенство требует `(v k k)² = 1` для всех `k`. -/
theorem povm_amplify_sq_le_card {d : Type*} [Fintype d] [DecidableEq d]
    (v : d → d → ℝ) (hv : ∀ k, ∑ i, (v k i) ^ 2 ≤ 1) :
    (∑ i, ((∑ k, povmAxisProj k *ᵥ v k) i) ^ 2) ≤ Fintype.card d := by
  rw [povm_sum_sq_eq]
  calc ∑ k, (v k k) ^ 2 ≤ ∑ k, (∑ i, (v k i) ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact Finset.single_le_sum (f := fun i => (v k i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ _k : d, (1 : ℝ) := Finset.sum_le_sum fun k _ => hv k
    _ = Fintype.card d := by simp

/-- **Равенство `√d` требует единичных диагональных координат.** При `‖v k‖ ≤ 1`, если усиление
    достигает `card d`, то `(v k k)² = 1` для всех `k`: каждое слагаемое `(v k k)² ≤ 1`, а сумма
    равна числу слагаемых. -/
theorem povm_eq_sq_eq_one {d : Type*} [Fintype d] [DecidableEq d] (v : d → d → ℝ)
    (hv : ∀ k, ∑ i, (v k i) ^ 2 ≤ 1)
    (heq : (∑ i, ((∑ k, povmAxisProj k *ᵥ v k) i) ^ 2) = Fintype.card d) :
    ∀ k, (v k k) ^ 2 = 1 := by
  rw [povm_sum_sq_eq] at heq
  intro k
  have hbd : ∀ j : d, (v j j) ^ 2 ≤ 1 := fun j =>
    le_trans (Finset.single_le_sum (f := fun i => (v j i) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)) (hv j)
  by_contra hne
  have hlt : (v k k) ^ 2 < 1 := lt_of_le_of_ne (hbd k) hne
  have hsum : ∑ j : d, (v j j) ^ 2 < ∑ _j : d, (1 : ℝ) :=
    Finset.sum_lt_sum (fun j _ => hbd j) ⟨k, Finset.mem_univ k, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- **Обратное:** если каждый канал лежит на своей оси (`(v k k)² = 1`), усиление ровно `card d`. -/
theorem povm_amplify_sq_eq_card_of_diag {d : Type*} [Fintype d] [DecidableEq d] (v : d → d → ℝ)
    (h : ∀ k, (v k k) ^ 2 = 1) :
    (∑ i, ((∑ k, povmAxisProj k *ᵥ v k) i) ^ 2) = Fintype.card d := by
  rw [povm_sum_sq_eq]
  simp [h]

/-- **Равенство ⟺ ортогональный ранг-1.** При `‖v k‖ ≤ 1` достижение `√d` вынуждает каждый
    вектор `v k` лежать **ровно на своей оси**: `v k i = 0` при `i ≠ k`. Это формальная форма
    измеренного в `P2-312` факта (направленный поиск сходится к `d` только на ортогональном
    ранге-1 POVM). -/
theorem povm_eq_forces_support {d : Type*} [Fintype d] [DecidableEq d] (v : d → d → ℝ)
    (hv : ∀ k, ∑ i, (v k i) ^ 2 ≤ 1)
    (heq : (∑ i, ((∑ k, povmAxisProj k *ᵥ v k) i) ^ 2) = Fintype.card d) :
    ∀ k i : d, i ≠ k → v k i = 0 := by
  have hone := povm_eq_sq_eq_one v hv heq
  intro k i hik
  have hsplit : ∑ j, (v k j) ^ 2 = (v k k) ^ 2 + ∑ j ∈ Finset.univ.erase k, (v k j) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hle0 : ∑ j ∈ Finset.univ.erase k, (v k j) ^ 2 ≤ 0 := by
    have h1 := hv k
    rw [hsplit, hone k] at h1
    linarith
  have hz : (v k i) ^ 2 = 0 := by
    have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    have h1 : (v k i) ^ 2 ≤ ∑ j ∈ Finset.univ.erase k, (v k j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) hmem
    have h2 : 0 ≤ (v k i) ^ 2 := sq_nonneg _
    linarith
  have hmul : v k i * v k i = 0 := by rw [← pow_two]; exact hz
  exact mul_self_eq_zero.mp hmul

/-- Взвешенное Коши–Буняковского: `(Σ a v)² ≤ (Σ a)(Σ a v²)` при `a ≥ 0`. -/
theorem weighted_cs {κ : Type*} [Fintype κ] (a v : κ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    (∑ k, a k * v k) ^ 2 ≤ (∑ k, a k) * (∑ k, a k * v k ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ) (fun k => Real.sqrt (a k))
    (fun k => Real.sqrt (a k) * v k)
  have e1 : ∀ k, Real.sqrt (a k) * (Real.sqrt (a k) * v k) = a k * v k := by
    intro k; rw [← mul_assoc, Real.mul_self_sqrt (ha k)]
  have e2 : ∀ k, (Real.sqrt (a k)) ^ 2 = a k := fun k => Real.sq_sqrt (ha k)
  have e3 : ∀ k, (Real.sqrt (a k) * v k) ^ 2 = a k * v k ^ 2 := by
    intro k; rw [mul_pow, e2 k]
  simp only [e1, e2, e3] at h
  exact h

/-- **Закон `√d` для КОММУТИРУЮЩЕГО (диагонального) POVM.** Если `a k i ≥ 0`, столбцы
    нормированы (`Σ_k a k i = 1`, то есть `Σ_k A_k = I` для диагональных `A_k`), и
    `‖v k‖ ≤ 1`, то усиление не превосходит числа измерений `d` — **независимо от числа
    каналов `κ`**. Осевой ранг-1 POVM (`povm_amplify_sq_le_card`) — частный случай.
    Численно (`d = 2, 3, 4`): максимум `1.998 / 2.495 / 2.620`, то есть граница `d`
    достигается только на осевом ранге-1. -/
theorem diagonal_povm_amplify_sq_le_card {d κ : Type*} [Fintype d] [Fintype κ]
    (a : κ → d → ℝ) (v : κ → d → ℝ)
    (ha0 : ∀ k i, 0 ≤ a k i) (ha1 : ∀ i, ∑ k, a k i = 1)
    (hv : ∀ k, ∑ i, (v k i) ^ 2 ≤ 1) :
    ∑ i, (∑ k, a k i * v k i) ^ 2 ≤ Fintype.card d := by
  have step : ∀ i, (∑ k, a k i * v k i) ^ 2 ≤ ∑ k, a k i * (v k i) ^ 2 := by
    intro i
    have h := weighted_cs (fun k => a k i) (fun k => v k i) (fun k => ha0 k i)
    rw [ha1 i, one_mul] at h
    exact h
  calc ∑ i, (∑ k, a k i * v k i) ^ 2
      ≤ ∑ i, ∑ k, a k i * (v k i) ^ 2 := Finset.sum_le_sum (fun i _ => step i)
    _ ≤ ∑ i, ∑ k, a k i := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        have hv1 : (v k i) ^ 2 ≤ 1 :=
          le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (v k j)) (Finset.mem_univ i)) (hv k)
        nlinarith [ha0 k i]
    _ = ∑ i, (1 : ℝ) := Finset.sum_congr rfl fun i _ => ha1 i
    _ = Fintype.card d := by simp

end Hagi.Core

