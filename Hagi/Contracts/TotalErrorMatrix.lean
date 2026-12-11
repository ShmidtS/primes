import Hagi.Contracts.TotalError
import Hagi.Contracts.TruncatedSVDTail
import Hagi.External.Flywheel.NormSupport

/-!
# Мосты для `ε_total`: весовые сертификаты → операторная норма головы

`Hagi.Contracts.TotalError` фиксирует четыре разрыва. Здесь закрыты два:

* FROBENIUS → OPNORM: `opNorm_toEuclideanCLM_le_frobenius` — операторная норма
  `Matrix.toEuclideanCLM` не превосходит `√(∑ᵢⱼ |aᵢⱼ|²)`; `svd_stage_opNorm`
  разряжает посылку стадии усечённого SVD из равенства
  `truncated_svd_error_eq_tail` (хвост — сумма квадратов сингулярных чисел);
* SCALAR → OPNORM: `entrywise_error_opNorm` — поточечная ошибка `|Δaᵢⱼ| ≤ ε`
  даёт `‖Δ‖op ≤ ε·√(card m · card n)`; `quant_stage_opNorm` разряжает посылку
  стадии квантования из скалярного сертификата вида `qTern_error_in`.

Итог — `compressed_head_logit_error`: полная ошибка логитов сжатой головы,
где обе посылки стадий выведены из весовых сертификатов.
-/

open ContinuousLinearMap Matrix

namespace Hagi.Contracts.TotalErrorMatrix

/-- **FROBENIUS → OPNORM.** Операторная норма матрицы как `ContinuousLinearMap`
на евклидовом пространстве не превосходит нормы Фробениуса `√(∑ᵢⱼ |aᵢⱼ|²)`. -/
theorem opNorm_toEuclideanCLM_le_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
  intro x
  have h := Hagi.External.Flywheel.mulVec_eucl_norm_le A x
  have heq : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) x
      = (EuclideanSpace.equiv n ℂ).symm (A *ᵥ (x.ofLp : n → ℂ)) := by
    ext i; rfl
  rw [heq]
  exact h

/-- Матрица как ВЕЩЕСТВЕННЫЙ ограниченный оператор на евклидовом пространстве
(такой тип головы принят в `Hagi.Contracts.TotalError`). -/
noncomputable def toRealCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).restrictScalars ℝ

theorem toRealCLM_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    toRealCLM A x = (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) x := rfl

theorem toRealCLM_le_frobenius {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖toRealCLM A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) :=
  le_trans (by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    have := le_opNorm (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) x
    rw [toRealCLM_apply]
    exact this)
    (opNorm_toEuclideanCLM_le_frobenius A)

theorem toRealCLM_sub {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    toRealCLM (A - B) = toRealCLM A - toRealCLM B := by
  ext x i; simp [toRealCLM_apply]

/-- **Стадия SVD в операторной норме.** Если `‖A − Aq‖_F ≤ e_svd` (корень из суммы
квадратов элементов разности), то посылка стадии усечённого SVD в
`Hagi.Contracts.TotalError.logit_head_total_error` выполнена. -/
theorem svd_stage_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A Aq : Matrix n n ℂ) (e_svd : ℝ)
    (hF : Real.sqrt (∑ i, ∑ j, ‖(A - Aq) i j‖ ^ 2) ≤ e_svd) :
    ‖toRealCLM A - toRealCLM Aq‖ ≤ e_svd := by
  rw [← toRealCLM_sub]
  exact le_trans (toRealCLM_le_frobenius (A - Aq)) hF

/-- **SCALAR → OPNORM.** Поточечная ошибка `|aᵢⱼ − bᵢⱼ| ≤ ε` даёт норму Фробениуса
разности не выше `ε·√(card m · card n)`. -/
theorem entrywise_error_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    Real.sqrt (∑ i, ∑ j, ‖(A - B) i j‖ ^ 2) ≤ ε * Real.sqrt (Fintype.card m * Fintype.card n) := by
  have hsq : ∀ i j, ‖(A - B) i j‖ ^ 2 ≤ ε ^ 2 := fun i j =>
    (sq_le_sq₀ (norm_nonneg _) hε).2 (h i j)
  have hsum : (∑ i, ∑ j, ‖(A - B) i j‖ ^ 2) ≤ (Fintype.card m * Fintype.card n) * ε ^ 2 := by
    calc (∑ i, ∑ j, ‖(A - B) i j‖ ^ 2)
        ≤ ∑ i, ∑ j, ε ^ 2 := Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_sum (fun j _ => hsq i j))
      _ = (Fintype.card m * Fintype.card n) * ε ^ 2 := by
          rw [Finset.sum_const, Finset.sum_const]
          simp
          ring
  have hprod : ε * Real.sqrt (Fintype.card m * Fintype.card n)
      = Real.sqrt ((Fintype.card m * Fintype.card n) * ε ^ 2) := by
    rw [← Real.sqrt_sq hε, ← Real.sqrt_mul (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [hprod]
  exact Real.sqrt_le_sqrt hsum

/-- **Стадия квантования в операторной норме:** из поточечной ошибки `≤ ε`
следует `‖Wq − Wqq‖op ≤ ε·√(n·n)`. -/
theorem quant_stage_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Aq Aqq : Matrix n n ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, ‖Aq i j - Aqq i j‖ ≤ ε) :
    ‖toRealCLM Aq - toRealCLM Aqq‖ ≤ ε * Real.sqrt (Fintype.card n * Fintype.card n) := by
  rw [← toRealCLM_sub]
  exact le_trans (toRealCLM_le_frobenius (Aq - Aqq)) (entrywise_error_frobenius Aq Aqq ε hε h)

/-- **ε_total сжатой головы логитов с разряженными посылками стадий.**
Усечение `A → Aq` с `‖A − Aq‖_F ≤ e_svd`, квантование `Aq → Aqq` с поточечной
ошибкой `≤ ε`, вход `‖x‖ ≤ B`, `L`-липшиев декодер `D` с ошибкой `e_dec`:
`‖D (A x) − D' (Aqq x)‖ ≤ L·((e_svd + ε·√(n·n))·B) + e_dec`. -/
theorem compressed_head_logit_error {n : Type*} [Fintype n] [DecidableEq n]
    (A Aq Aqq : Matrix n n ℂ) (D D' : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (L : NNReal)
    (x : EuclideanSpace ℂ n) (B e_svd ε e_dec : ℝ) (hε : 0 ≤ ε)
    (hB : ‖x‖ ≤ B)
    (hF : Real.sqrt (∑ i, ∑ j, ‖(A - Aq) i j‖ ^ 2) ≤ e_svd)
    (h : ∀ i j, ‖Aq i j - Aqq i j‖ ≤ ε)
    (hL : LipschitzWith L D)
    (h3 : ∀ y, ‖D y - D' y‖ ≤ e_dec) :
    ‖D (toRealCLM A x) - D' (toRealCLM Aqq x)‖
      ≤ (L : ℝ) * ((e_svd + ε * Real.sqrt (Fintype.card n * Fintype.card n)) * B) + e_dec :=
  Hagi.Contracts.TotalError.logit_head_total_error (toRealCLM A) (toRealCLM Aq) (toRealCLM Aqq) D D' L
    x B e_svd (ε * Real.sqrt (Fintype.card n * Fintype.card n)) e_dec hB
    (svd_stage_opNorm A Aq e_svd hF) (quant_stage_opNorm Aq Aqq ε hε h) hL h3

end Hagi.Contracts.TotalErrorMatrix
