/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.External.Flywheel.MuonSpectral

/-!
# MuonIsometry — полный шаг Muon оптимален на группе изометрий

Продолжение `Hagi.External.MuonSpectral` (rank-one срез). Полный шаг
Muon — это полярный фактор `U Vᵀ` градиента `G = U Σ Vᵀ`: идеальный
Newton–Schulz (hagi/core.py:1350 @ca52eb4, итерация
`X ← X(3I − XᵀX)/2`, core.py:1363) выдаёт матрицу с ортонормальными
столбцами — изометрию `ΔᵀΔ = 1`. Здесь доказано без неравенства фон
Неймана: среди всех изометрий `Δ` максимум `⟨G, Δ⟩` равен сумме
сингулярных чисел и достигается на `Δ = U Vᵀ`.

Ключ: `⟨G, Δ⟩ = tr(GᵀΔ) = tr(Σ·Q) = Σ_i σ i·Q i i` с `Q = UᵀΔV`; `Q` —
изометрия, поэтому `Q i i ≤ 1`, и `σ i ≥ 0`.

* `ssum G` — сумма сингулярных чисел (ядерная норма `‖G‖_*`).
* `isometry_diag_le_one` — (T1) `ΔᵀΔ = 1 ⇒ Δ i i ≤ 1`.
* `fdot_eq_trace`, `inner_eq_sigma_weighted_diag` — носители:
  `⟨G, Δ⟩ = tr(GᵀΔ) = Σ_i σ i·(UᵀΔV) i i`.
* `isometry_inner_le_ssum` — (T2) `ΔᵀΔ = 1 ⇒ ⟨G, Δ⟩ ≤ ssum G`.
* `uv_transpose_isometry`, `uv_transpose_attains_ssum` — (T3)
  `U Vᵀ` — изометрия и `⟨G, U Vᵀ⟩ = ssum G`.
* `muon_step_optimal_in_isometry_group` — (T4) итог: граница + достижимость.

Честная граница: код нормирует `G` на `‖G‖_F` (`np.linalg.norm`,
core.py:1353) и делает `iters = 3` (core.py:1755), поэтому реальный
выход — приближённая изометрия (нижняя граница `σ_min` за 3 итерации не
формализована); прямоугольный `G` (транспонирование core.py:1358) не
формализован; связь `⟨G, Δ⟩` с фактическим обновлением `W1` (core.py:1755)
— мост lm.py:586, не формализована.
-/


namespace Hagi.External.MuonIsometry

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Изометрия: ортонормальные столбцы `ΔᵀΔ = 1` (для квадратной `Δ` —
ортогональная матрица). -/
def Isometry (Δ : Matrix n n ℝ) : Prop := Δᵀ * Δ = 1

/-- Сумма сингулярных чисел `Σ_i σ i = ‖G‖_*`. -/
noncomputable def ssum (G : Matrix n n ℝ) : ℝ :=
  ∑ i, Hagi.External.Flywheel.Matrix.SVD.Real.realSingularValues G i

lemma ssum_nonneg (G : Matrix n n ℝ) : 0 ≤ ssum G :=
  Finset.sum_nonneg fun _i _ => Real.sqrt_nonneg _

lemma ssum_eq (G : Matrix n n ℝ) (σ : n → ℝ)
    (hσ : σ = Hagi.External.Flywheel.Matrix.SVD.Real.realSingularValues G) :
    ssum G = ∑ i, σ i := by rw [ssum, hσ]

/-- **`isometry_diag_le_one`** (T1): у изометрии диагональный элемент
не превосходит 1 (столбец единичный). -/
theorem isometry_diag_le_one (Q : Matrix n n ℝ) (hQ : Isometry Q) (i : n) :
    Q i i ≤ 1 := by
  have h1 : ∑ j, Q j i ^ 2 = 1 := by
    have h : ∑ j, Q j i * Q j i = 1 := by
      have h' : ∑ j, Q j i * Q j i = (Qᵀ * Q) i i := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [h', hQ, Matrix.one_apply]
      simp
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (sq (Q j i))
  have h2 : Q i i ^ 2 ≤ 1 := by
    calc Q i i ^ 2 ≤ ∑ j, Q j i ^ 2 :=
        Finset.single_le_sum (f := fun j => Q j i ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      _ = 1 := h1
  have h3 : |Q i i| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h2
  exact le_trans (le_abs_self _) h3

omit [DecidableEq n] in
/-- `⟨G, Δ⟩ = tr(GᵀΔ)`. -/
lemma fdot_eq_trace (G Δ : Matrix n n ℝ) :
    Hagi.External.MuonSpectral.fdot G Δ = (Gᵀ * Δ).trace := by
  simp only [Hagi.External.MuonSpectral.fdot, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]


/-- Носитель: `⟨G, Δ⟩ = Σ_i σ i·Q i i`, где `Q = UᵀΔV`. -/
lemma inner_eq_sigma_weighted_diag (U V : Matrix n n ℝ) (σ : n → ℝ)
    (G Δ : Matrix n n ℝ)
    (hG : G = U * Matrix.diagonal σ * Vᵀ) :
    Hagi.External.MuonSpectral.fdot G Δ
      = ∑ i, σ i * (Uᵀ * Δ * V) i i := by
  rw [fdot_eq_trace]
  have h1 : Gᵀ * Δ = V * Matrix.diagonal σ * (Uᵀ * Δ) := by
    rw [hG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    noncomm_ring
  rw [h1, Matrix.mul_assoc, Matrix.trace_mul_comm V, Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have h2 : ∀ (Q : Matrix n n ℝ) (i : n), (Matrix.diagonal σ * Q) i i
      = σ i * Q i i := by
    intro Q i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), zero_mul])]
    simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc, h2]

/-- `UᵀΔV` — изометрия, если `U`, `V` ортогональны, `Δ` — изометрия. -/
lemma isometry_conj (U V Δ : Matrix n n ℝ) (hU : U * Uᵀ = 1)
    (hVt : Vᵀ * V = 1) (hΔ : Isometry Δ) :
    Isometry (Uᵀ * Δ * V) := by
  have h1 : (Uᵀ * Δ * V)ᵀ * (Uᵀ * Δ * V) = Vᵀ * Δᵀ * (U * Uᵀ) * Δ * V := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring
  rw [Isometry, h1]
  have h2 : Vᵀ * Δᵀ * Δ = Vᵀ := by
    rw [Matrix.mul_assoc, hΔ, Matrix.mul_one]
  simp only [Matrix.mul_one, hU, h2, hVt]

/-- **`isometry_inner_le_ssum`** (T2): для всякой изометрии `Δ`
`⟨G, Δ⟩ ≤ ssum G` — без неравенства фон Неймана. -/
theorem isometry_inner_le_ssum (G Δ : Matrix n n ℝ) (hΔ : Isometry Δ) :
    Hagi.External.MuonSpectral.fdot G Δ ≤ ssum G := by
  classical
  obtain ⟨U, V, σ, hUo, hVo, hσdef, hG⟩ := Hagi.External.MuonSpectral.smax_svd G
  have hUt : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).1
    ((mem_orthogonalGroup_iff n ℝ).1 hUo)
  have hU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hUo
  have hVt : Vᵀ * V = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).1
    ((mem_orthogonalGroup_iff n ℝ).1 hVo)
  have hV : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hVo
  rw [inner_eq_sigma_weighted_diag U V σ G Δ hG, ssum_eq G σ hσdef]
  have hs : ∀ i, 0 ≤ σ i := fun i => by rw [hσdef]; exact Real.sqrt_nonneg _
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (isometry_diag_le_one _ (isometry_conj U V Δ hU hVt hΔ) i) (hs i)
  rwa [mul_one] at h

/-- `U Vᵀ` — изометрия для ортогональных `U`, `V`. -/
lemma uv_transpose_isometry (U V : Matrix n n ℝ) (hUt : Uᵀ * U = 1)
    (hV : V * Vᵀ = 1) : Isometry (U * Vᵀ) := by
  have h1 : (U * Vᵀ)ᵀ * (U * Vᵀ) = V * (Uᵀ * U) * Vᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring
  rw [Isometry, h1]
  simp only [Matrix.mul_one, hUt, hV]

/-- **`isometry_diag_ge_neg_one`**: диагональ изометрии не ниже `−1` (двойственно к
`isometry_diag_le_one`). -/
theorem isometry_diag_ge_neg_one (Q : Matrix n n ℝ) (hQ : Isometry Q) (i : n) :
    -1 ≤ Q i i := by
  have h1 : ∑ j, Q j i ^ 2 = 1 := by
    have h : ∑ j, Q j i * Q j i = 1 := by
      have h' : ∑ j, Q j i * Q j i = (Qᵀ * Q) i i := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [h', hQ, Matrix.one_apply]
      simp
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (sq (Q j i))
  have h2 : Q i i ^ 2 ≤ 1 := by
    calc Q i i ^ 2 ≤ ∑ j, Q j i ^ 2 :=
        Finset.single_le_sum (f := fun j => Q j i ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      _ = 1 := h1
  have h3 : |Q i i| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h2
  exact (abs_le.1 h3).1

/-- **`isometry_inner_ge_neg_ssum`** (двойственная к `isometry_inner_le_ssum`):
для всякой изометрии `Δ` имеем `−ssum G ≤ ⟨G, Δ⟩`. -/
theorem isometry_inner_ge_neg_ssum (G Δ : Matrix n n ℝ) (hΔ : Isometry Δ) :
    -ssum G ≤ Hagi.External.MuonSpectral.fdot G Δ := by
  classical
  obtain ⟨U, V, σ, hUo, hVo, hσdef, hG⟩ := Hagi.External.MuonSpectral.smax_svd G
  have hUt : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).1
    ((mem_orthogonalGroup_iff n ℝ).1 hUo)
  have hU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hUo
  have hVt : Vᵀ * V = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).1
    ((mem_orthogonalGroup_iff n ℝ).1 hVo)
  have hV : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hVo
  rw [inner_eq_sigma_weighted_diag U V σ G Δ hG, ssum_eq G σ hσdef]
  have hs : ∀ i, 0 ≤ σ i := fun i => by rw [hσdef]; exact Real.sqrt_nonneg _
  have hstep : ∀ i, -σ i ≤ σ i * (Uᵀ * Δ * V) i i := fun i => by
    have h := mul_le_mul_of_nonneg_left
      (isometry_diag_ge_neg_one _ (isometry_conj U V Δ hU hVt hΔ) i) (hs i)
    simpa using h
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => hstep i

/-- **`uv_transpose_attains_ssum`** (T3): полярный фактор `U Vᵀ` —
изометрия, дающая `⟨G, U Vᵀ⟩ = ssum G`. -/
theorem uv_transpose_attains_ssum (G : Matrix n n ℝ) :
    ∃ Δ : Matrix n n ℝ, Isometry Δ ∧ Hagi.External.MuonSpectral.fdot G Δ = ssum G := by
  classical
  obtain ⟨U, V, σ, hUo, hVo, hσdef, hG⟩ := Hagi.External.MuonSpectral.smax_svd G
  have hUt : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).1
    ((mem_orthogonalGroup_iff n ℝ).1 hUo)
  have hU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hUo
  have hVt : Vᵀ * V = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).1
    ((mem_orthogonalGroup_iff n ℝ).1 hVo)
  have hV : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hVo
  refine ⟨U * Vᵀ, uv_transpose_isometry U V hUt hV, ?_⟩
  have hQ : Uᵀ * (U * Vᵀ) * V = 1 := by
    simp only [Matrix.mul_assoc, hVt, hUt, Matrix.mul_one]
  rw [inner_eq_sigma_weighted_diag U V σ G (U * Vᵀ) hG, ssum_eq G σ hσdef, hQ]
  simp

/-- **`muon_step_optimal_in_isometry_group`** (T4): среди изометрий
`Δ` (`ΔᵀΔ = 1` — то, что выдаёт идеальный Newton–Schulz) максимум
`⟨G, Δ⟩` равен сумме сингулярных чисел `‖G‖_*`, и он достигается. -/
theorem muon_step_optimal_in_isometry_group (G : Matrix n n ℝ) :
    (∀ Δ : Matrix n n ℝ, Isometry Δ →
        Hagi.External.MuonSpectral.fdot G Δ ≤ ssum G) ∧
      ∃ Δ : Matrix n n ℝ, Isometry Δ ∧
        Hagi.External.MuonSpectral.fdot G Δ = ssum G :=
  ⟨fun Δ hΔ => isometry_inner_le_ssum G Δ hΔ, uv_transpose_attains_ssum G⟩


/-- **Граница тяги Muon в ядерной норме (фон Нейман, точная).** Если `O` — изометрия,
достигающая ядерной нормы `m` (`⟨m, O⟩ = ‖m‖_*`, то есть `O` — полярный фактор `m`,
см. `uv_transpose_attains_ssum`), то
`⟨G, O⟩ ≥ ‖m‖_* − ‖G − m‖_*`.

Следствие: `⟨G, O⟩ > 0`, как только `‖G − m‖_* < ‖m‖_*`. Это свободнее фробениусовой
версии `Optimization.MuonVonNeumann.muon_pullback_pos` (`‖G − m‖_F < ‖m‖_*/√n`),
поскольку `‖G − m‖_F ≤ √n·‖G − m‖_*`. -/
theorem nuclear_pullback_lower (G m O : Matrix n n ℝ) (hO : Isometry O)
    (hm : Hagi.External.MuonSpectral.fdot m O = ssum m) :
    ssum m - ssum (G - m) ≤ Hagi.External.MuonSpectral.fdot G O := by
  classical
  have h1 := isometry_inner_ge_neg_ssum (G - m) O hO
  have h2 : Hagi.External.MuonSpectral.fdot G O
      = Hagi.External.MuonSpectral.fdot m O + Hagi.External.MuonSpectral.fdot (G - m) O := by
    unfold Hagi.External.MuonSpectral.fdot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply]
    ring
  rw [h2, hm]
  linarith

/-- Положительность тяги при малом возмущении в ядерной норме. -/
theorem nuclear_pullback_pos (G m O : Matrix n n ℝ) (hO : Isometry O)
    (hm : Hagi.External.MuonSpectral.fdot m O = ssum m)
    (hsmall : ssum (G - m) < ssum m) :
    0 < Hagi.External.MuonSpectral.fdot G O := by
  have h := nuclear_pullback_lower G m O hO hm
  linarith

/-- Неравенство треугольника для ядерной нормы `‖G‖_* ≤ ‖G − m‖_* + ‖m‖_*`
(через оптимальную изометрию `uvᵀ(G)` и `isometry_inner_le_ssum`). -/
theorem ssum_triangle (G m : Matrix n n ℝ) : ssum G ≤ ssum (G - m) + ssum m := by
  classical
  obtain ⟨Δ, hΔ, hG⟩ := uv_transpose_attains_ssum G
  have h1 := isometry_inner_le_ssum (G - m) Δ hΔ
  have h2 := isometry_inner_le_ssum m Δ hΔ
  have hadd : Hagi.External.MuonSpectral.fdot (G - m) Δ + Hagi.External.MuonSpectral.fdot m Δ
      = Hagi.External.MuonSpectral.fdot G Δ := by
    unfold Hagi.External.MuonSpectral.fdot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
  rw [← hG, ← hadd]
  linarith
/-- Двойная граница спуска: `⟨G, O(m)⟩ ≥ ‖G‖_* − 2‖G − m‖_*` для любой изометрии `O`. -/
theorem nuclear_pullback_lower_two (G m O : Matrix n n ℝ) (hO : Isometry O)
    (hm : Hagi.External.MuonSpectral.fdot m O = ssum m) :
    ssum G - 2 * ssum (G - m) ≤ Hagi.External.MuonSpectral.fdot G O := by
  have h := nuclear_pullback_lower G m O hO hm
  have htri := ssum_triangle G m
  linarith

/-! ### Слепота шага Muon к величине градиента (P2-297)

Полярный (ортогонализующий) шаг Muon заменяет градиент `G = U Σ Vᵀ` на `Δ = U Vᵀ`.
У `Δ` все сингулярные числа равны 1, поэтому `ΔᵀΔ = 1` и **квадрат нормы Фробениуса
шага равен числу строк `card n`** -- он не зависит ни от величины `G`, ни от его
спектра. Отсюда `isometry_frobeniusSq` и `muon_step_norm_rank_blind`.

Это не противоречит `muon_step_optimal_in_isometry_group` (оптимальность Muon **при
ограничении** `ΔᵀΔ = 1`): здесь утверждается, что само ограничение стирает
информацию о спектре. Замер на живом корпусе `C:\HAGI_v2`
(`training/literacy/bits_corpus.txt`, `dim = 304`, `B = 16`, `S = 64`):

| вес | ранг (1e-8) | эффективный ранг | доля нормы шага при `σ < 0.01 σ_max` |
| --- | --- | --- | --- |
| `W_loc` | 38/304 | 9.1 | **96.8 %** |
| `W_gq/gk/gv` | 82/304 | 18-20 | **93-94 %** |
| `W_hq/hk/hv` | 217-234/304 | 30-33 | **89-90 %** |
| `W_go` | 255/304 | 42 | 86.2 % |
| `W_ho` | 293/304 | 44 | 85.5 % |

На случайных байтах те же матрицы имеют эффективный ранг 155-240 из 304 (51-79 %) --
то есть неполнота ранга есть свойство КОРПУСА, а не архитектуры. Следствие для
алгоритма: применимость ортогонализующего шага должна решаться по эффективному
рану прогradиента на самом батче, а не константой. -/

/-- **Слепота изометрии к величине градиента:** у любой изометрии
квадрат нормы Фробениуса равен `card n`, независимо от того, из какого
градиента она получена. Доказательство: `‖Δ‖_F² = trace (Δᵀ Δ) = trace 1`. -/
theorem isometry_frobeniusSq (Δ : Matrix n n ℝ) (hΔ : Isometry Δ) :
    ∑ i, ∑ j, Δ i j * Δ i j = (Fintype.card n : ℝ) := by
  have hdiag : ∀ i, ∑ k, Δ k i * Δ k i = 1 := by
    intro i
    have h := congrFun (congrFun hΔ i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using h
  calc ∑ i, ∑ j, Δ i j * Δ i j = ∑ i, ∑ k, Δ k i * Δ k i := by
        rw [Finset.sum_comm]
    _ = ∑ i, (1:ℝ) := Finset.sum_congr rfl fun i _ => hdiag i
    _ = (Fintype.card n : ℝ) := by simp

/-- **Норма шага Muon зависит только от размера, не от градиента:** для изометрии
`Δ` (то есть для шага, полученного полярным разложением любого градиента)
`∑_{ij} Δ i j² = card n`. Два градиента с одинаковым спектральным ПОРЯДКОМ, но
разной величиной дают шаг одной и той же нормы. -/
theorem muon_step_norm_rank_blind (Δ : Matrix n n ℝ) (hΔ : Isometry Δ) :
    ∑ i, ∑ j, Δ i j ^ 2 = (Fintype.card n : ℝ) := by
  have h := isometry_frobeniusSq Δ hΔ
  simpa [sq] using h

/-! ### Масштабная инвариантность шага Muon (P2-298)

`muon_step_optimal_in_isometry_group` характеризует шаг Muon как **аргмаксимум**
функционала `⟨G, Δ⟩` по изометриям. Функционал линеен, поэтому при `c > 0`
`⟨c·G, Δ⟩ = c·⟨G, Δ⟩`: умножение на положительную константу **не меняет**
аргмаксимум. Значит шаг Muon **не зависит от величины градиента** --
в отличие от AdamW, который делит на скользящий второй момент `√v` и потому
к величине чувствителен.

Замер (`C:\HAGI_v2`, живой чекпоинт `dim = 304`, корпус
`training/literacy/bits_corpus.txt`): норма шага Muon равна `√304 = 17.4`
на каждом из трёх разных батчей (не зависит ни от шага обучения, ни от
конкретного окна), тогда как норма поэлементно-нормированного шага равна
`304` -- ровно `√304` раз больше. Отсюда `isometry_frobeniusSq` выше и
`muon_step_scale_invariant` ниже. -/

/-- **Масштабная инвариантность шага Muon:** если изометрия `Δ` максимизирует
`⟨G, ·⟩` по изометриям, то она максимизирует и `⟨c·G, ·⟩` при любом `c > 0`.
То есть шаг Muon не зависит от величины градиента, только от его направлений. -/
theorem muon_step_scale_invariant (G Δ : Matrix n n ℝ) (hΔ : Isometry Δ)
    (hopt : ∀ Δ' : Matrix n n ℝ, Isometry Δ' →
      Hagi.External.MuonSpectral.fdot G Δ' ≤ Hagi.External.MuonSpectral.fdot G Δ)
    (c : ℝ) (hc : 0 < c) :
    ∀ Δ' : Matrix n n ℝ, Isometry Δ' →
      Hagi.External.MuonSpectral.fdot (c • G) Δ' ≤ Hagi.External.MuonSpectral.fdot (c • G) Δ := by
  intro Δ' hΔ'
  have h := hopt Δ' hΔ'
  simp only [Hagi.External.MuonSpectral.fdot, Matrix.smul_apply, smul_eq_mul]
  have : ∀ C : Matrix n n ℝ, ∑ i, ∑ j, c * G i j * C i j = c * ∑ i, ∑ j, G i j * C i j := by
    intro C
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, this]
  exact mul_le_mul_of_nonneg_left h hc.le


end Hagi.External.MuonIsometry
