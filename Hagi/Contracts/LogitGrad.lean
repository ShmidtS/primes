/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Energy.PoEBound

set_option relaxedAutoImplicit false

/-!
# Носитель градиента логитов и факты о его строках

`logitGrad` — это строка матрицы градиента логитов для одного контекста
в кросс-энтропийной потере: `softmax (z c) − N c`, где `N c` — эмпирическое
распределение следующего токена для контекста `c` (one-hot цель или частоты).
Это обобщает форму остатка для одного контекста из `ceResidual`
(Model/CEDescent) на произвольную субвероятность `N`.

Носитель — обычная функция `C → V → ℝ`; представление квадратной
комплексной матрицы, нужное API SVD Flywheel, строится только в
`Hagi.Contracts.GradientBottleneck`.

Основные результаты (факты о строках, все из существующих лемм `Hagi.Prelude.softDef`):

* `logitGrad_row_sum_zero` — суммы по строкам равны нулю, когда строки `N`
  являются векторами вероятностей.
* `logitGrad_pos_off_target` — вне one-hot цели градиент строго
  положителен.
* `smax_lt_one` — отдельная запись softmax меньше единицы, коль скоро существует
  другой токен (единственная по-настоящему новая лемма уровня строки).
* `logitGrad_neg_at_target` — в one-hot цели градиент строго
  отрицателен при условии, что существует другой токен. Посылка `∃ w ≠ t c`
  — это явная посылка о данных: при словаре из одного элемента
  softmax тождественно равен единице, и запись цели равна нулю, а не
  отрицательна.
* `abs_logitGrad_row_le_two` — каждая строка несёт абсолютную массу не более
  двух для субвероятности `N` (неотрицательные записи, сумма по строке ≤ 1).
-/

open scoped BigOperators

namespace Hagi.Contracts.LogitGrad

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
variable {C : Type} [DecidableEq C]

/-- Сначала softmax, затем вычитание: строка матрицы градиента логитов
для одного контекста, `smax (z c) − N c`, где `N c` — эмпирическое
распределение следующего токена (one-hot или частоты) для контекста `c`. -/
noncomputable def logitGrad (z : C → V → ℝ) (N : C → V → ℝ)
    (c : C) (v : V) : ℝ :=
  Hagi.Prelude.softDef (z c) v - N c v

/-- Суммы по строкам обращаются в нуль, когда строки `N` — векторы вероятностей. -/
theorem logitGrad_row_sum_zero (z : C → V → ℝ) (N : C → V → ℝ)
    (hN : ∀ c, ∑ v, N c v = 1) (c : C) :
    ∑ v, logitGrad z N c v = 0 := by
  simp only [logitGrad]
  rw [Finset.sum_sub_distrib, Hagi.Prelude.softDef_sum_one, hN c]
  ring

/-- Вне эмпирической one-hot цели градиент логитов строго
положителен. -/
theorem logitGrad_pos_off_target (z : C → V → ℝ) (t : C → V)
    (c : C) {v : V} (hvt : v ≠ t c) :
    0 < logitGrad z (fun c' v' => if v' = t c' then 1 else 0) c v := by
  show 0 < Hagi.Prelude.softDef (z c) v
        - (if v = t c then (1:ℝ) else 0)
  rw [ite_eq_right (fun h => hvt h), sub_zero]
  exact Hagi.Prelude.softDef_pos (z c) v

/-- Отдельная запись softmax строго меньше единицы, коль скоро существует
какой-нибудь другой токен. -/
theorem smax_lt_one (x : V → ℝ) {v : V} (hw : ∃ w, w ≠ v) :
    Hagi.Prelude.softDef x v < 1 := by
  obtain ⟨w, hwv⟩ := hw
  have hsum : Hagi.Prelude.softDef x v + Hagi.Prelude.softDef x w
      ≤ ∑ u ∈ Finset.univ, Hagi.Prelude.softDef x u :=
    Finset.add_le_sum
      (fun u _ => Hagi.Prelude.softDef_nonneg x u)
      (Finset.mem_univ v) (Finset.mem_univ w) hwv.symm
  rw [Hagi.Prelude.softDef_sum_one] at hsum
  have : Hagi.Prelude.softDef x w > 0 := Hagi.Prelude.softDef_pos x w
  linarith

/-- В эмпирической one-hot цели градиент логитов строго
отрицателен при условии, что существует другой токен (явная посылка о данных;
при словаре из одного элемента запись равна нулю, а не отрицательна). -/
theorem logitGrad_neg_at_target (z : C → V → ℝ) (t : C → V)
    (c : C) (hw : ∃ w : V, w ≠ t c) :
    logitGrad z (fun c' v' => if v' = t c' then 1 else 0) c (t c) < 0 := by
  show Hagi.Prelude.softDef (z c) (t c)
        - (if (t c) = t c then (1:ℝ) else 0) < 0
  rw [ite_eq_left (rfl : (t c) = t c)]
  have : Hagi.Prelude.softDef (z c) (t c) < 1 := smax_lt_one (z c) hw
  linarith

/-- Каждая строка градиента логитов несёт абсолютную массу не более двух
для субвероятности `N` (неотрицательные записи, сумма по строке не более единицы). -/
theorem abs_logitGrad_row_le_two (z : C → V → ℝ) (N : C → V → ℝ)
    (hN0 : ∀ c v, 0 ≤ N c v) (hN1 : ∀ c, ∑ v, N c v ≤ 1) (c : C) :
    ∑ v, |logitGrad z N c v| ≤ 2 := by
  have h1 : ∀ v : V, |logitGrad z N c v|
      ≤ Hagi.Prelude.softDef (z c) v + N c v := by
    intro v
    exact abs_sub_le_iff.mpr ⟨by
      linarith [Hagi.Prelude.softDef_nonneg (z c) v, hN0 c v],
      by linarith [Hagi.Prelude.softDef_nonneg (z c) v, hN0 c v]⟩
  calc ∑ v, |logitGrad z N c v|
      ≤ ∑ v, (Hagi.Prelude.softDef (z c) v + N c v) :=
        Finset.sum_le_sum fun v _ => h1 v
    _ = 1 + ∑ v, N c v := by
        rw [Finset.sum_add_distrib, Hagi.Prelude.softDef_sum_one]
    _ ≤ 2 := by linarith [hN1 c]

end Hagi.Contracts.LogitGrad
