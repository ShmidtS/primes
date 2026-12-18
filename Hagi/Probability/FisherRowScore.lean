/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# FisherRowScore — эмпирический Fisher-балл ошибки строки матрицы

HAWQ-V2 / cmix-neif-2.0 §4.3: цена ошибки квантования `e` строки слоя `y = W x`
— не `‖e‖²`, а средний квадрат `(e · x)²` по батчу: ошибка в направлении,
которое вход не возбуждает, бесплатна. PROPOSAL 29c сделал это для emb (строки =
классы, веса `p_i(1 − p_i)` — `ceShift`); здесь общая форма для любой матрицы.

* `rowFisherScore` — `(1/B)·Σ_b (e · x_b)²`, по battчу `X` строк-примеров;
* `rowFisherScore_nonneg` — неотрицателен;
* `rowFisherScore_diag` — при некоррелированных входах равен `Σ_j G_jj·e_j²`:
  взвешенная норма, веса — мощности входов;
* `rowFisherScore_eq_zero` — ошибка вдоль направления, которого батч не
  возбуждает (`X e = 0`), имеет нулевую цену.
-/

namespace Hagi.Probability.FisherRowScore

variable {B n : ℕ}

/-- Эмпирический Fisher-балл ошибки `e` по батчу `X` (строки — примеры). -/
noncomputable def rowFisherScore (X : Matrix (Fin B) (Fin n) ℝ) (e : Fin n → ℝ) : ℝ :=
  (∑ b, (∑ j, e j * X b j) ^ 2) / (B : ℝ)

theorem rowFisherScore_nonneg (X : Matrix (Fin B) (Fin n) ℝ) (e : Fin n → ℝ) :
    0 ≤ rowFisherScore X e := by
  unfold rowFisherScore; positivity

/-- Ошибка вдоль невыбуждаемого направления бесплатна. -/
theorem rowFisherScore_eq_zero (X : Matrix (Fin B) (Fin n) ℝ) (e : Fin n → ℝ)
    (h : ∀ b, ∑ j, e j * X b j = 0) : rowFisherScore X e = 0 := by
  unfold rowFisherScore; simp [h]

/-- Диагональная форма: если входы некоррелированы по батчу
(`Σ_b X b i X b j = 0` при `i ≠ j`), балл равен взвешенной норме ошибки
`Σ_j G_jj·e_j²`, `G_jj = Σ_b X b j² / B`. -/
theorem rowFisherScore_diag (X : Matrix (Fin B) (Fin n) ℝ) (e : Fin n → ℝ)
    (hunc : ∀ i j, i ≠ j → ∑ b, X b i * X b j = 0) :
    rowFisherScore X e = ∑ j, ((∑ b, X b j ^ 2) / (B : ℝ)) * e j ^ 2 := by
  by_cases hB : B = 0
  · subst hB; simp [rowFisherScore]
  · have expand : ∀ b, (∑ j, e j * X b j) ^ 2 = ∑ i, ∑ j, (e i * X b i) * (e j * X b j) := by
      intro b; rw [sq, Finset.sum_mul_sum]
    have key : ∑ b, (∑ j, e j * X b j) ^ 2 = ∑ i, ∑ j, e i * e j * (∑ b, X b i * X b j) := by
      rw [Finset.sum_congr rfl (fun b _ => expand b), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    unfold rowFisherScore
    have hB' : (0:ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
    rw [key]
    have eR : ∑ j, (∑ b, X b j ^ 2) / (B:ℝ) * e j ^ 2 = (∑ j, (∑ b, X b j ^ 2) * e j ^ 2) / (B:ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
    rw [eR, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    have hcol : ∑ j, e i * e j * (∑ b, X b i * X b j) = e i * e i * (∑ b, X b i * X b i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hunc i j (Ne.symm hj)]; ring) (fun h => absurd (Finset.mem_univ i) h)]
    rw [hcol]
    have e2 : e i * e i * (∑ b, X b i * X b i) = (∑ b, X b i ^ 2) * e i ^ 2 := by
      rw [sq, mul_comm, Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring
    rw [e2]
/-- Изотропный вход (`XᵀX = σ²·B·I`): Fisher-балл пропорционален норме ошибки,
`rowFisherScore = σ²·‖e‖²` — ранжирование строк по Фишеру совпадает с ранжированием
по норме, выигрыша нет. Измерено (scripts/ab_fisher_rows.py): внутренние матрицы
HAGI_v2 с RMS-нормированным входом дают −0.035 nat при равных байтах, словарь emb
с анизотропной ковариацией `p_i(1 − p_i)` — −0.55 nat (29c). Выигрыш живёт там,
где ковариация входа анизотропна. -/
theorem rowFisherScore_isotropic (X : Matrix (Fin B) (Fin n) ℝ) (e : Fin n → ℝ) (σ : ℝ) (hB : 0 < B)
    (hiso : ∀ i j, (∑ b, X b i * X b j) = if i = j then σ ^ 2 * B else 0) :
    rowFisherScore X e = σ ^ 2 * ∑ j, e j ^ 2 := by
  have hunc : ∀ i j, i ≠ j → ∑ b, X b i * X b j = 0 := by intro i j h; rw [hiso i j, ite_eq_right h]
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hB)
  rw [rowFisherScore_diag X e hunc]
  have hdiag : ∀ j, (∑ b, X b j ^ 2) = σ ^ 2 * B := by
    intro j; have := hiso j j; rw [ite_eq_left rfl] at this
    calc (∑ b, X b j ^ 2) = ∑ b, X b j * X b j := by apply Finset.sum_congr rfl; intro b _; rw [sq]
      _ = σ ^ 2 * B := this
  rw [Finset.sum_congr rfl (fun j _ => by rw [hdiag j])]
  have hn : ∀ j, (σ ^ 2 * (B : ℝ)) / (B : ℝ) * e j ^ 2 = σ ^ 2 * e j ^ 2 := by
    intro j; field_simp
  rw [Finset.sum_congr rfl (fun j _ => hn j), ← Finset.mul_sum]

section FisherEqRotate

open Matrix

/-- **Эквилибрование выравнивает энергию каналов**: при `d_j² = (1/B) Σ_b X_bj²` диагональ
грамма `X D⁻¹` равна `B` для каждого канала (все каналы — одна энергия), поэтому если
грамм `X` диагонален (некоррелированные каналы), `rowFisherScore (X D⁻¹) e = ‖e‖²` —
Фишер-выигрыша между строками нет и поворот Адамара на `X D⁻¹` не смешивает каналы
с разной энергией. -/
theorem rowFisherScore_eq_rotate (B n : ℕ) (X : Matrix (Fin B) (Fin n) ℝ) (_hB : 0 < B)
    (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) (hdeq : ∀ j, d j ^ 2 = (∑ b, X b j ^ 2) / (B : ℝ))
    (hunc : ∀ i j, i ≠ j → ∑ b, X b i * X b j = 0) :
    ∀ e : Fin n → ℝ, rowFisherScore (X * Matrix.diagonal (fun j => (d j)⁻¹)) e = ∑ j, e j ^ 2 := by
  intro e
  have hmul : ∀ b j, (X * Matrix.diagonal (fun j => (d j)⁻¹)) b j = X b j * (d j)⁻¹ := by
    intro b j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']
  have hcol : ∀ i j, ∑ b, (X * Matrix.diagonal (fun j => (d j)⁻¹)) b i * (X * Matrix.diagonal (fun j => (d j)⁻¹)) b j =
      (∑ b, X b i * X b j) * ((d i)⁻¹ * (d j)⁻¹) := by
    intro i j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hmul, hmul]
    ring
  have hunc' : ∀ i j, i ≠ j → ∑ b, (X * Matrix.diagonal (fun j => (d j)⁻¹)) b i * (X * Matrix.diagonal (fun j => (d j)⁻¹)) b j = 0 := by
    intro i j hij
    rw [hcol, hunc i j hij, zero_mul]
  rw [rowFisherScore_diag _ e hunc']
  have hdiag : ∀ j, (∑ b, (X * Matrix.diagonal (fun j => (d j)⁻¹)) b j ^ 2) / (B : ℝ) = 1 := by
    intro j
    have h1 : ∑ b, (X * Matrix.diagonal (fun j => (d j)⁻¹)) b j ^ 2 = (∑ b, X b j ^ 2) * ((d j)⁻¹) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hmul]
      ring
    rw [h1, show (∑ b, X b j ^ 2) * (d j)⁻¹ ^ 2 / (B : ℝ) = ((∑ b, X b j ^ 2) / (B : ℝ)) * ((d j)⁻¹) ^ 2 from by ring,
      ← hdeq j, inv_pow]
    exact mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos (hd j)))
  exact Finset.sum_congr rfl (fun j _ => by rw [hdiag j, one_mul])

end FisherEqRotate


section PreLayerFisher

/-- **Линейный слой `y = D x` (диагональный):** Fisher-балл, вычисленный на **выходах**
`Y = X Dᵀ`, равен Fisher-баллу входов с весами `s_j²` — то есть искажает важность каналов. -/
theorem rowFisherScore_output_scaled (B n : ℕ) (X : Matrix (Fin B) (Fin n) ℝ)
    (s : Fin n → ℝ) (e : Fin n → ℝ) (_hB : 0 < B) :
    rowFisherScore (X * Matrix.diagonal s) e
      = rowFisherScore X (fun j => s j * e j) := by
  unfold rowFisherScore
  have hmul : ∀ b j, (X * Matrix.diagonal s) b j = X b j * s j := by
    intro b j; simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hs : (∑ j, e j * (X * Matrix.diagonal s) b j) = ∑ j, (s j * e j) * X b j := by
    refine Finset.sum_congr rfl fun j _ => ?_; rw [hmul b j]; ring
  rw [hs]

/-- **Входы, а не выходы, дают истинную цену возмущения строки:** `E_b (δw · x_b)²`
— это в точности `rowFisherScore X δw`; на выходах `Y = X Dᵀ` та же формула даёт цену
возмущения **после** масштаба, т.е. `δw' = D δw` — другую величину. -/
theorem perturbation_cost_is_input_fisher (B n : ℕ) (X : Matrix (Fin B) (Fin n) ℝ)
    (dw : Fin n → ℝ) :
    (∑ b, (∑ j, dw j * X b j) ^ 2) / (B : ℝ) = rowFisherScore X dw := rfl

/-- **Ранг важности каналов инвертируется.** Канал 1: мощность входа `P₁ = 4`, масштаб слоя
`s₁ = 1/4`; канал 2: `P₂ = 1`, `s₂ = 1`. Истинная важность (pre-layer) `P₁ > P₂`; оценка на
выходах (`rowFisherScore_output_scaled`) даёт `s₁²·P₁ = 1/4 < 1 = s₂²·P₂` — инверсия. -/
theorem importance_rank_flip_example :
    (4:ℝ) > 1 ∧ (1 / 4) ^ 2 * 4 < (1:ℝ) ^ 2 * 1 := by
  constructor <;> norm_num

end PreLayerFisher

section CauchySchwarzGauge

/-! **Коши–Шварцев оптимум диагонального калибра.** Ошибка квантования после вращения
`(X D⁻¹)(W D)ᵀ = X Wᵀ` мажорируется произведением `J(D) = (Σ_j x_j/d_j²)·(Σ_j w_j·d_j²)`,
где `x_j = ‖X_{:,j}‖²`, `w_j = Σ_i c_i W_{ij}²`. Минимум по `D` равен `(Σ_j √(x_j·w_j))²`
и достигается при `d_j² = √(x_j/w_j)`. Чистый Фишер `d_j² = x_j/B` — частный случай
`w_j ≡ const`; при выбросах в `W` он проигрывает (численно в 4–5× по `J`). -/

theorem gauge_term {x w dd : ℝ} (hx : 0 ≤ x) (_hw : 0 ≤ w) (hd : dd ≠ 0) :
    Real.sqrt x / dd * (Real.sqrt w * dd) = Real.sqrt (x * w) := by
  rw [show Real.sqrt x / dd * (Real.sqrt w * dd) =
    (Real.sqrt x * Real.sqrt w) * (dd / dd) by field_simp]
  rw [div_self hd, mul_one, Real.sqrt_mul hx w]

theorem gauge_term_A {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    x / (Real.sqrt x / Real.sqrt w) = Real.sqrt x * Real.sqrt w := by
  have hsw : Real.sqrt w ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hw)
  have hsx : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
  have e1 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have e2 : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw.le
  field_simp
  nlinarith

theorem gauge_term_B {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    w * (Real.sqrt x / Real.sqrt w) = Real.sqrt x * Real.sqrt w := by
  have hsw : Real.sqrt w ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hw)
  have e2 : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw.le
  field_simp
  nlinarith

/-- Нижняя граница: `(Σ √(x_j·w_j))² ≤ (Σ x_j/d_j²)·(Σ w_j·d_j²)` для любых `d_j > 0`. -/
theorem gauge_cost_lower {n : Type*} [Fintype n] (x w d : n → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hw : ∀ j, 0 ≤ w j) (hd : ∀ j, 0 < d j) :
    (∑ j, Real.sqrt (x j * w j)) ^ 2 ≤ (∑ j, x j / d j ^ 2) * (∑ j, w j * d j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun j => Real.sqrt (x j) / d j) (fun j => Real.sqrt (w j) * d j)
  have ha : ∀ j, (Real.sqrt (x j) / d j) ^ 2 = x j / d j ^ 2 := fun j => by
    rw [div_pow, Real.sq_sqrt (hx j)]
  have hb : ∀ j, (Real.sqrt (w j) * d j) ^ 2 = w j * d j ^ 2 := fun j => by
    rw [mul_pow, Real.sq_sqrt (hw j)]
  have hab : ∀ j, Real.sqrt (x j) / d j * (Real.sqrt (w j) * d j) = Real.sqrt (x j * w j) :=
    fun j => gauge_term (hx j) (hw j) (ne_of_gt (hd j))
  simp only [ha, hb, hab] at hcs
  exact hcs

/-- **Оптимум калибра:** `d_j = (x_j / w_j)^(1/4)` (т.е. `d_j² = √(x_j/w_j)`) даёт
`J = (Σ √(x_j·w_j))²`. -/
theorem gauge_opt_exists {n : Type*} [Fintype n] (x w : n → ℝ)
    (hx : ∀ j, 0 < x j) (hw : ∀ j, 0 < w j) :
    ∃ d : n → ℝ, (∀ j, 0 < d j) ∧
      (∑ j, x j / d j ^ 2) * (∑ j, w j * d j ^ 2) = (∑ j, Real.sqrt (x j * w j)) ^ 2 := by
  have hsx : ∀ j, 0 < Real.sqrt (x j) := fun j => Real.sqrt_pos.2 (hx j)
  have hsw : ∀ j, 0 < Real.sqrt (w j) := fun j => Real.sqrt_pos.2 (hw j)
  refine ⟨fun j => Real.sqrt (Real.sqrt (x j) / Real.sqrt (w j)),
    fun j => Real.sqrt_pos.2 (div_pos (hsx j) (hsw j)), ?_⟩
  have hd2 : ∀ j, (Real.sqrt (Real.sqrt (x j) / Real.sqrt (w j))) ^ 2 =
      Real.sqrt (x j) / Real.sqrt (w j) := fun j =>
    Real.sq_sqrt (div_nonneg (hsx j).le (hsw j).le)
  have hA : (∑ j, x j / (Real.sqrt (Real.sqrt (x j) / Real.sqrt (w j))) ^ 2) =
      ∑ j, Real.sqrt (x j) * Real.sqrt (w j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd2 j]
    exact gauge_term_A (hx j) (hw j)
  have hB : (∑ j, w j * (Real.sqrt (Real.sqrt (x j) / Real.sqrt (w j))) ^ 2) =
      ∑ j, Real.sqrt (x j) * Real.sqrt (w j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd2 j]
    exact gauge_term_B (hx j) (hw j)
  have hprod : (∑ j, Real.sqrt (x j) * Real.sqrt (w j)) = ∑ j, Real.sqrt (x j * w j) :=
    Finset.sum_congr rfl fun j _ => (Real.sqrt_mul (hx j).le (w j)).symm
  rw [hA, hB, hprod, sq]

/-- Разложение ошибки строки по масштабу (бином). -/
theorem row_err_expand {n : Type*} [Fintype n] (W u : n → ℝ) (t : ℝ) :
    ∑ j, (W j - t * u j) ^ 2 = ∑ j, W j ^ 2 - 2 * t * (∑ j, W j * u j) + t ^ 2 * (∑ j, u j ^ 2) := by
  rw [Finset.sum_congr rfl (fun j _ => show (W j - t * u j) ^ 2 =
    W j ^ 2 - 2 * t * (W j * u j) + t ^ 2 * u j ^ 2 by ring)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **Построчный масштаб подстраивается под калибр** (почему диагональный калибр нейтрален
при построчном квантовании): ошибка `‖W − s·u‖²` минимальна по `s` ровно в
`s* = ⟨W,u⟩/‖u‖²`, где равна `‖W‖² − ⟨W,u⟩²/‖u‖²` (проекция `W` на кодовое слово `u`).
Калибр меняет только направление `u = q/D`; оптимальный масштаб компенсирует его длину.
Численно (HAGI_v2 §24.20) разница ≤ 0.02 ната. -/
theorem row_scale_optimal {n : Type*} [Fintype n] (W u : n → ℝ) (hpos : 0 < ∑ j, u j ^ 2)
    (s : ℝ) :
    ∑ j, (W j - ((∑ k, W k * u k) / (∑ k, u k ^ 2)) * u j) ^ 2 ≤ ∑ j, (W j - s * u j) ^ 2 := by
  rw [row_err_expand, row_err_expand]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) W u
  have hne : (∑ k, u k ^ 2) ≠ 0 := ne_of_gt hpos
  have hid : (∑ j, u j ^ 2) * ((∑ j, W j ^ 2) - 2 * ((∑ k, W k * u k) / (∑ k, u k ^ 2)) * (∑ j, W j * u j) +
      ((∑ k, W k * u k) / (∑ k, u k ^ 2)) ^ 2 * (∑ j, u j ^ 2)) =
      (∑ j, u j ^ 2) * (∑ j, W j ^ 2) - (∑ j, W j * u j) ^ 2 := by
    field_simp
    ring
  -- цель ×‖u‖²: Q·‖W − s*u‖² − Q·‖W − s*u*‖² = (sQ − P)² ≥ 0
  have hid2 : (∑ j, u j ^ 2) * ((∑ j, W j ^ 2) - 2 * s * (∑ j, W j * u j) + s ^ 2 * (∑ j, u j ^ 2)) -
      ((∑ j, u j ^ 2) * (∑ j, W j ^ 2) - (∑ j, W j * u j) ^ 2) =
      (s * (∑ j, u j ^ 2) - ∑ j, W j * u j) ^ 2 := by ring
  have hs := sq_nonneg (s * (∑ j, u j ^ 2) - ∑ j, W j * u j)
  nlinarith [hid, hid2, hs]

theorem row_scale_opt_eq {n : Type*} [Fintype n] (W u : n → ℝ) (hpos : 0 < ∑ j, u j ^ 2) :
    ∑ j, (W j - ((∑ k, W k * u k) / (∑ k, u k ^ 2)) * u j) ^ 2 =
      (∑ j, W j ^ 2) - (∑ j, W j * u j) ^ 2 / (∑ j, u j ^ 2) := by
  rw [row_err_expand]
  field_simp
  ring

/-- **Нижняя граница когерентности (`HadamardIncoherence.cohSq` в ℝ).** Если
`M` — верхняя граница модулей (`|v j| ≤ M`), то средний квадрат модуля не выше
`M²`: `cohSq(v) = ‖v‖∞²/‖v‖₂² ≥ 1/n`. -/
theorem coh_bound_lower (v : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M) (hle : ∀ j, |v j| ≤ M)
    (hn : 0 < n) : (∑ j, v j ^ 2) / n ≤ M ^ 2 := by
  have h : ∀ j : Fin n, v j ^ 2 ≤ M ^ 2 := by
    intro j
    exact (sq_abs (v j)).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) hM).mpr (hle j))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc (∑ j, v j ^ 2) / n ≤ (∑ _j : Fin n, M ^ 2) / n := div_le_div_of_nonneg_right hs hn'.le
    _ = M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hn')]

/-- **Калибр выравнивания минимизирует когерентность.** При `d_j = c/|w_j|` все модули
`|d_j·w_j|` равны `c`: `‖diag(d)·w‖∞ = c` (точная верхняя граница) и
`‖diag(d)·w‖₂² = n·c²`, то есть `cohSq = 1/n` — нижняя граница достигается.
Калибр Коши–Шварца `d_j² = √(x_j/w_j)` минимизирует другое — произведение `J(D)`
(`gauge_cost_lower`); два калибра совпадают, когда веса `w_j` строки равны
(чистый Фишер), и расходятся при выбросах в `W`. -/
theorem coh_flat_bound (w : Fin n → ℝ) (c : ℝ) (hc : 0 < c) (j : Fin n)
    (hw : w j ≠ 0) : |(c / |w j|) * w j| = c := by
  simp only [abs_mul, abs_div, abs_of_pos hc, abs_abs]
  exact div_mul_cancel₀ _ (abs_ne_zero.mpr hw)

theorem coh_flat_energy (w : Fin n → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : ∀ j, w j ≠ 0) : (∑ j, ((c / |w j|) * w j) ^ 2) = n * c ^ 2 := by
  calc (∑ j, ((c / |w j|) * w j) ^ 2) = ∑ j : Fin n, c ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sq_abs, coh_flat_bound w c hc j (hw j)]
    _ = n * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Когерентность выровненного столбца: `c²/(n·c²) = 1/n`. -/
theorem coh_flat_ratio (c : ℝ) (hc : 0 < c) (hn : 0 < n) : c ^ 2 / ((n : ℝ) * c ^ 2) = 1 / n := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  field_simp



end CauchySchwarzGauge











section FisherGauge

/-- **Калибровка Фишера для квантования (отчёт v10: `d_j = (x_j / w_j)^{1/4}`).** При
масштабе `d` ошибка веса растёт как `x / d²` (чувствительность выхода `x` к шагу сетки
`1/d`), ошибка входа — как `w · d²` (вход, умноженный на масштаб). Сумма
`f d = x / d² + w · d²` минимальна в `d* = (x / w)^{1/4}`, и `f d* = 2·√(x·w)`. -/
theorem fisher_gauge_min {x w : ℝ} (hx : 0 < x) (hw : 0 < w) (d : ℝ) (hd : 0 < d) :
    x / d ^ 2 + w * d ^ 2 ≥ 2 * Real.sqrt (x * w) := by
  have h := sq_nonneg (Real.sqrt (x / d ^ 2) - Real.sqrt (w * d ^ 2))
  have hs1 : (Real.sqrt (x / d ^ 2)) ^ 2 = x / d ^ 2 :=
    Real.sq_sqrt (div_nonneg hx.le (sq_nonneg d))
  have hs2 : (Real.sqrt (w * d ^ 2)) ^ 2 = w * d ^ 2 :=
    Real.sq_sqrt (mul_nonneg hw.le (sq_nonneg d))
  have hprod : Real.sqrt (x / d ^ 2) * Real.sqrt (w * d ^ 2) = Real.sqrt (x * w) := by
    rw [← Real.sqrt_mul (div_nonneg hx.le (sq_nonneg d))]
    congr 1
    field_simp
  nlinarith

/-- **Оптимальный масштаб достигает границы:** `f ((x/w)^{1/4}) = 2·√(x·w)`. -/
theorem fisher_gauge_opt {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    let d := (x / w) ^ (1 / 4 : ℝ)
    x / d ^ 2 + w * d ^ 2 = 2 * Real.sqrt (x * w) := by
  intro d
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos hx hw) _
  have hd2 : d ^ 2 = Real.sqrt (x / w) := by
    dsimp [d]
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (1 / 4 : ℝ) * 2 by norm_num,
      Real.rpow_mul (div_pos hx hw).le]
    norm_num
  have hsqrt : Real.sqrt (x / w) = Real.sqrt x / Real.sqrt w := Real.sqrt_div hx.le w
  have hw' : w * Real.sqrt (x / w) = Real.sqrt x * Real.sqrt w := by
    rw [hsqrt]
    have hs := Real.sq_sqrt hw.le
    field_simp
    nlinarith
  have hx' : x / Real.sqrt (x / w) = Real.sqrt x * Real.sqrt w := by
    rw [hsqrt]
    have hs := Real.sq_sqrt hx.le
    have ht := Real.sq_sqrt hw.le
    field_simp
    nlinarith
  rw [hd2, hx', hw', Real.sqrt_mul hx.le]
  ring

end FisherGauge


end Hagi.Probability.FisherRowScore
