/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Hagi.Core.Hadamard

open scoped Matrix
set_option linter.style.header false

/-!
# Speedrun — точные тождества кредита считывания в бустинге только вперёд (forward-only)

Интеграция рецепта speedrun (qlabs-eng/noise,
`train/speedrun/run.py`, Track 2: поэтапное обучение только вперёд
residual-потока; каждый обучающий сигнал — ИЗМЕРЕННОЕ изменение
loss, вызванное возмущением в том месте, которое оно обучает).

Что здесь формализовано (чистые тождества конечных сумм, без
аппроксимации):

* `cePartition_move` — сдвиг ОДНОГО логита `j` на `δ` меняет
  softmax-разбиение ровно на один член
  (`Z + exp(z_j + δ) − exp(z_j)`) — run.py:
  «сдвиг одного логита меняет функцию разбиения на один член»;
* `ceLogit_move_change` — ЗАМКНУТАЯ ФОРМУЛА RUN.PY: изменение CE-loss
  от сдвига одного логита равно сдвигу цели (только если
  `j` — цель) плюс
  `log (1 + w_j * (exp δ − 1))` с `w_j = exp(z_j)/Z` от
  ЧИСТОГО прямого прохода — «ничего не дифференцируется»: возмущённый loss
  вычисляется точно из чистых вероятностей;
* `head_probe_linear` — тождество считывающего зонда: линейная голова
  на зондируемом потоке — это чистые логиты плюс заранее вычисленное
  направление, так что каждый зонд стоит ОДНО вычисление головы (точность
  «кредита считывания»).

Честная граница: рантайм применяет мягкое ограничение `15 * tanh(z/15)`
к логитам; эти тождества сформулированы для неограниченных логитов
(ограничение — гипотеза моста с ограниченным диапазоном, территория `h_emp_`).
-/

namespace Hagi.Pretraining

open Finset

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Loss перекрёстной энтропии считывания для логитов `z` при цели `y`:
`-z_y + log ∑ exp z_i` (без ограничения). -/
noncomputable def ceLogit (z : k → ℝ) (y : k) : ℝ :=
  -z y + Real.log (∑ i, Real.exp (z i))

/-- **Тождество разбиения для сдвига одного логита** (run.py):
сдвиг координаты `j` на `δ` меняет softmax-разбиение ровно
на один член. -/
theorem cePartition_move (z : k → ℝ) (j : k) (δ : ℝ) :
    (∑ i, Real.exp (Function.update z j (z j + δ) i))
      = (∑ i, Real.exp (z i)) + Real.exp (z j + δ) - Real.exp (z j) := by
  classical
  have hsplit : ∑ i, Real.exp (Function.update z j (z j + δ) i)
      = Real.exp (Function.update z j (z j + δ) j)
        + ∑ i ∈ Finset.univ.erase j,
          Real.exp (Function.update z j (z j + δ) i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hbase : ∑ i, Real.exp (z i)
      = Real.exp (z j) + ∑ i ∈ Finset.univ.erase j, Real.exp (z i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hsame : ∑ i ∈ Finset.univ.erase j,
      Real.exp (Function.update z j (z j + δ) i)
      = ∑ i ∈ Finset.univ.erase j, Real.exp (z i) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (by simpa using Finset.ne_of_mem_erase hi)]
  rw [Function.update_self] at hsplit
  rw [hsplit, hsame, hbase]
  ring

/-- **Разложение сдвинутого разбиения**: сдвинутое разбиение —
это чистое разбиение, умноженное на множитель из замкнутой формы
`1 + w_j (exp δ − 1)`. -/
theorem cePartition_factor (z : k → ℝ) (j : k) (δ : ℝ)
    (hW : 0 < ∑ i, Real.exp (z i)) :
    (∑ i, Real.exp (Function.update z j (z j + δ) i))
      = (∑ i, Real.exp (z i))
        * (1 + Real.exp (z j) / (∑ i, Real.exp (z i))
          * (Real.exp δ - 1)) := by
  have hmove := cePartition_move z j δ
  have hZn : (∑ i, Real.exp (z i)) ≠ 0 := ne_of_gt hW
  have hrw2 : Real.exp (z j + δ) = Real.exp (z j) * Real.exp δ :=
    Real.exp_add _ _
  have h := hmove
  rw [hrw2] at h
  have : (∑ i, Real.exp (z i)) + Real.exp (z j) * Real.exp δ
        - Real.exp (z j)
      = (∑ i, Real.exp (z i))
        * (1 + Real.exp (z j) / (∑ i, Real.exp (z i))
          * (Real.exp δ - 1)) := by
    field_simp
    ring
  rw [h]
  exact this

/-- **Замкнутая форма run.py** (кредит считывания через разности
координат): изменение CE-loss от сдвига одного логита `z_j ↦ z_j + δ`
— в точности сдвиг цели (только если `j = y`) плюс
`log (1 + w_j (exp δ − 1))` — вычисленный только из вероятностей
чистого прямого прохода. Два вычисления по замкнутой форме на координату;
без обратного распространения, без численного дифференцирования. -/
theorem ceLogit_move_change (z : k → ℝ) (y j : k) (δ : ℝ)
    (hW : 0 < ∑ i, Real.exp (z i)) :
    ceLogit (Function.update z j (z j + δ)) y - ceLogit z y
      = -(if j = y then δ else 0)
        + Real.log (1 + Real.exp (z j) / (∑ i, Real.exp (z i))
          * (Real.exp δ - 1)) := by
  classical
  have hty : Function.update z j (z j + δ) y
      = z y + (if j = y then δ else 0) := by
    by_cases hjy : j = y
    · subst hjy; simp
    · have hyj : y ≠ j := fun h => hjy h.symm
      rw [Function.update_of_ne hyj]
      simp [hjy]
  have hfac := cePartition_factor z j δ hW
  have hZn : (∑ i, Real.exp (z i)) ≠ 0 := ne_of_gt hW
  have hnonnegR : (0:ℝ) < 1 + Real.exp (z j) / (∑ i, Real.exp (z i))
      * (Real.exp δ - 1) := by
    have hratio : (∑ i, Real.exp (Function.update z j (z j + δ) i))
        / (∑ i, Real.exp (z i))
        = 1 + Real.exp (z j) / (∑ i, Real.exp (z i))
          * (Real.exp δ - 1) := by
      rw [hfac]
      field_simp
    have hpos' : (0:ℝ) < ∑ i, Real.exp (Function.update z j (z j + δ) i) :=
      Finset.sum_pos' (fun i _ => Real.exp_nonneg _)
        ⟨j, Finset.mem_univ j, Real.exp_pos _⟩
    rw [← hratio]
    exact div_pos hpos' hW
  have hstep : Real.log ((∑ i, Real.exp (z i))
        * (1 + Real.exp (z j) / (∑ i, Real.exp (z i))
          * (Real.exp δ - 1)))
      = Real.log (∑ i, Real.exp (z i))
        + Real.log (1 + Real.exp (z j) / (∑ i, Real.exp (z i))
          * (Real.exp δ - 1)) :=
    Real.log_mul hZn (ne_of_gt hnonnegR)
  unfold ceLogit
  rw [hty, hfac, hstep]
  ring

/-- **Линейность считывающего зонда** (run.py: «голова линейна по
потоку, поэтому логиты зонда — это чистые логиты плюс заранее
вычисленное направление»): линейная голова на зондируемом потоке
`x + σ • d` равна `h x + σ • (h d)` — каждый зонд стоит ОДНО вычисление
головы с заранее вычисленным направлением. -/
theorem head_probe_linear {X : Type*} [AddCommGroup X] [Module ℝ X]
    (h : X →ₗ[ℝ] X) (x d : X) (σ : ℝ) :
    h (x + σ • d) = h x + σ • (h d) := by
  rw [map_add, map_smul]


/-! ### Обращение зондов Адамара (run.py: прямые разности вдоль
всех строк знаковой матрицы дают кредит каждой координаты полностью) -/

/-- **Обращение зондов Адамара**: с ортогональными по строкам зондами
(`H * Hᵀ = c • 1`, `c ≠ 0`) измерения знаковыми зондами в полном батче
`g r = ⟨H r, Δ⟩` (одно прямое вычисление на строку) восстанавливают
вектор кредитов координат `Δ` ТОЧНО: `Δ = c⁻¹ • (Hᵀ *ᵥ g)`.

Экономика run.py: k прямых вычислений (k строк Адамара) дают
ВСЕ k координат кредита — против 2k вычислений конечных разностей
по одной координате за раз — и восстановление — это тождество,
а не метод оценивания. -/
theorem hadamard_probe_inversion {m : Type*} [Fintype m]
    [DecidableEq m] (H : Matrix m m ℝ) (Δ g : m → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hmul : H * Hᵀ = c • 1)
    (hg : ∀ r, g r = ∑ k, H r k * Δ k) :
    Δ = (c⁻¹) • (Hᵀ *ᵥ g) := by
  classical
  have hHB : H * ((c⁻¹ : ℝ) • Hᵀ) = 1 := by
    rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hdet : H.det ≠ 0 := by
    intro h0
    have h2 : (H * ((c⁻¹:ℝ) • Hᵀ)).det = 1 := by rw [hHB]; simp
    rw [Matrix.det_mul, h0, zero_mul] at h2
    norm_num at h2
  have hUd : IsUnit H.det := IsUnit.mk0 H.det hdet
  have hU : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr hUd
  have hBinv : (c⁻¹ : ℝ) • Hᵀ = H⁻¹ := by
    rw [← Matrix.mul_one H⁻¹, ← hHB, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul H hUd, Matrix.one_mul]
  have hTH : Hᵀ * H = c • 1 := by
    have h2 : ((c⁻¹ : ℝ) • Hᵀ) * H = 1 := by
      rw [hBinv, Matrix.nonsing_inv_mul H hUd]
    rw [Matrix.smul_mul] at h2
    have h3 := congrArg (fun X : Matrix m m ℝ => c • X) h2
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul] at h3
    exact h3
  have hgv : g = H *ᵥ Δ := funext fun r => hg r
  have key : Hᵀ *ᵥ g = c • Δ := by
    rw [hgv, Matrix.mulVec_mulVec, hTH, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  rw [key, smul_smul, inv_mul_cancel₀ hc, one_smul]


/-! ### Нижняя граница для зондов (слепые зоны слишком малого числа измерений) -/

/-- **Нижняя граница для зондов** (термодинамический нижний предел
полного кредита считывания): при числе линейных зондовых строк меньше
`k` НЕКОТОРЫЙ ненулевой вектор кредита даёт полностью нулевые
измерения — точное восстановление `Δ =
c⁻¹ • Hᵀ g` тогда невозможно для любого `Δ`. Нижний предел в
k измерений означает, что минимальная цена в энергии ПОЛНОГО кредита —
`k` прямых вычислений на итерацию (каждое оценено мостом Ландауэра из `Hagi.Energy.Landauer`). -/
theorem probe_lower_bound {k n : ℕ}
    (f : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hnk : n < k) :
    ∃ v : Fin k → ℝ, v ≠ 0 ∧ f v = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact hcon x (fun h => hx0 h) (by simpa [LinearMap.mem_ker] using hx)
  have h1 : Module.finrank ℝ (Fin k → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp at h1
  omega

end Hagi.Pretraining
