import Hagi.Contracts.TotalError
import Hagi.Model.SoftmaxPerturb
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

/-! ## Хвост усечённого SVD → операторная норма головы -/

section Tail
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup
open Hagi.Contracts.GradientBottleneckIdentification (rectangularTail)

/-- **Евклидова норма ⇒ равномерная поточечная.** В `EuclideanSpace 𝕜 n` (ортонормальный
базис) каждая координата не превосходит нормы: `‖x − y‖ ≤ ε ⇒ ∀ i, ‖y i − x i‖ ≤ ε`.
Мост от `compressed_head_logit_error` (евклидова ошибка логитов) к
`SoftmaxPerturb.ce_lipschitz_inf_two` (равномерная). -/
theorem euclid_pointwise_inf {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (x y : EuclideanSpace 𝕜 n) (ε : ℝ)
    (h : ‖x - y‖ ≤ ε) (i : n) : ‖y i - x i‖ ≤ ε := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) h
  have hcoord : ‖(y - x) i‖ ^ 2 ≤ ∑ j, ‖(y - x) j‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j => ‖(y - x) j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hn : ‖y - x‖ ^ 2 = ∑ j, ‖(y - x) j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← hn] at hcoord
  have hyx : ‖y - x‖ ≤ ε := (norm_sub_rev x y) ▸ h
  have hsq : ‖(y - x) i‖ ^ 2 ≤ ε ^ 2 :=
    hcoord.trans ((sq_le_sq₀ (norm_nonneg _) hε).mpr hyx)
  have hi : ‖(y - x) i‖ = ‖y i - x i‖ := by simp
  exact (sq_le_sq₀ (norm_nonneg _) hε).mp (hi ▸ hsq)

/-- Норма Фробениуса как корень из двойной суммы квадратов модулей. -/
theorem frobenius_norm_eq_sqrt_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  norm_num

/-- **Хвост усечённого SVD в операторной норме.** Если `truncated_svd_error_eq_tail`
даёт `‖A − Aₖ‖² = ∑ σ_tail²` и эта сумма ≤ e², `e ≥ 0`, то стадия усечённого SVD
удовлетворяет посылке `logit_head_total_error`: `‖A − Aₖ‖op ≤ e`. -/
theorem svd_tail_stage_opNorm (n : Type) [Fintype n] [DecidableEq n]
    (A Aq : Matrix n n ℂ) (k : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hsum : ∑ i, (Hagi.Contracts.GradientBottleneckIdentification.rectangularTail A k i) ^ 2 ≤ e ^ 2)
    (h : ‖A - Aq‖ ^ 2
      = ∑ i, (Hagi.Contracts.GradientBottleneckIdentification.rectangularTail A k i) ^ 2) :
    ‖toRealCLM A - toRealCLM Aq‖ ≤ e := by
  refine svd_stage_opNorm A Aq e ?_
  rw [← Real.sqrt_sq he]
  apply Real.sqrt_le_sqrt
  rw [frobenius_norm_eq_sqrt_sum, Real.sq_sqrt (by positivity)] at h
  linarith
/-- **ε_total логитов: усечение по сингулярным числам + квантование.** Обе посылки
стадий выведены из сертификатов в пространстве весов: SVD — из
`truncated_svd_error_eq_tail` (сумма квадратов хвоста ≤ e_svd²), квантование — из
поточечной ошибки `≤ ε`. -/
theorem compressed_head_svd_quant_error (n : Type) [Fintype n] [DecidableEq n]
    (A Aq Aqq : Matrix n n ℂ) (D D' : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (L : NNReal)
    (x : EuclideanSpace ℂ n) (k : ℕ) (B e_svd ε e_dec : ℝ) (he : 0 ≤ e_svd) (hε : 0 ≤ ε)
    (hB : ‖x‖ ≤ B)
    (hsum : ∑ i, (rectangularTail A k i) ^ 2 ≤ e_svd ^ 2)
    (h : ‖A - Aq‖ ^ 2 = ∑ i, (rectangularTail A k i) ^ 2)
    (hq : ∀ i j, ‖Aq i j - Aqq i j‖ ≤ ε)
    (hL : LipschitzWith L D) (h3 : ∀ y, ‖D y - D' y‖ ≤ e_dec) :
    ‖D (toRealCLM A x) - D' (toRealCLM Aqq x)‖
      ≤ (L : ℝ) * ((e_svd + ε * Real.sqrt (Fintype.card n * Fintype.card n)) * B) + e_dec :=
  Hagi.Contracts.TotalError.logit_head_total_error (toRealCLM A) (toRealCLM Aq) (toRealCLM Aqq) D D' L
    x B e_svd (ε * Real.sqrt (Fintype.card n * Fintype.card n)) e_dec hB
    (svd_tail_stage_opNorm n A Aq k e_svd he hsum h) (quant_stage_opNorm Aq Aqq ε hε hq) hL h3

end Tail

end Hagi.Contracts.TotalErrorMatrix

namespace Hagi.Contracts.TotalErrorMatrix
open Hagi.Model.SoftmaxPerturb

variable {n : Type} [Fintype n] [Nonempty n]

open scoped Classical in
/-- **Сертификат CE сжатой головы.** Если евклидова ошибка логитов `‖x − y‖₂ ≤ ε`, то
`CE(y) ≤ CE(x) + 2ε`: мост `euclid_pointwise_inf` → `SoftmaxPerturb.ce_lipschitz_inf_two`. -/
theorem ce_packed_le_of_logit_err (r : n) (x y : EuclideanSpace ℝ n) (ε : ℝ)
    (h : ‖x - y‖ ≤ ε) :
    Hagi.Model.SoftmaxPerturb.ceOneHot r (fun i => y i)
      ≤ Hagi.Model.SoftmaxPerturb.ceOneHot r (fun i => x i) + 2 * ε := by
  have hp : ∀ i, |(fun i => y i) i - (fun i => x i) i| ≤ ε := fun i =>
    (by simpa using euclid_pointwise_inf x y ε h i)
  have hh := Hagi.Model.SoftmaxPerturb.ce_lipschitz_inf_two (V := n) r (fun i => x i)
    (fun i => y i - x i) ε hp
  have hb : Hagi.Model.SoftmaxPerturb.ceOneHot r (fun i => x i + (y i - x i))
      = Hagi.Model.SoftmaxPerturb.ceOneHot r (fun i => y i) := by
    congr 1; funext i; simp
  rw [hb, abs_le] at hh
  linarith [hh.2]

end Hagi.Contracts.TotalErrorMatrix
