/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Contracts.TruncatedSVDTail
import Hagi.Architecture.FactorizedMerge

set_option linter.style.header false

/-!
# ε_total: суммарная ошибка сжатия в выходном пространстве

Аудит 4.3: «суммарную ошибку сжатия и слияния экспертов считать
совместно (ε_total) по выходу/логитам, а не только по весам».

Сертификаты ошибок отдельных стадий в репозитории в основном относятся к
ПРОСТРАНСТВУ ВЕСОВ: хвост усечённого SVD (`Hagi.Contracts.TruncatedSVDTail`,
`truncated_svd_error_eq_tail` — РАВЕНСТВО по Фробениусу с прямоугольным
хвостом), тернарный квантователь (`Hagi.Runtime.TernaryExact`,
`qTern_error_in` — скалярный) и слияние экспертов (`Hagi.Architecture.FactorizedMerge`,
`unified_error_budget` — пятичленный
треугольник в пространстве весов `‖W − S‖ ≤ e_shared + e_spectral +
e_rank + e_quant + e_routing`).
Механизм переноса на выходную сторону
(`Hagi.Model.BackboneTransfer`, `resStack_lipschitz` — ∏(1+μᵢ)
как композиция) компонует только эндо-отображения `X → X`.

Этот модуль поставляет недостающий мост — ошибки стадий, перенесённые
в пространство ВЫХОДА/ЛОГИТОВ через ограниченный вход и сцепленные через
липшицеву голову downstream:

* `two_stage_output_error` — абстрактный двухстадийный треугольник:
  поточечная ошибка выхода стадии 1 `‖f x − g x‖ ≤ e₁` распространяется
  через `L`-липшицево отображение downstream `F`, и к ней добавляется
  собственная поточечная ошибка отображения downstream `‖F y − G y‖ ≤ e₂`;
  вместе получается `‖F (f x) − G (g x)‖ ≤ L·e₁ + e₂` (треугольник через
  липшицеву композицию);
* `linear_pair_output_error` — две стадии в пространстве ВЕСОВ на
  линейной голове (`‖W − Wq‖ ≤ e₁`, `‖Wq − Wqq‖ ≤ e₂`, операторная норма),
  перенесённые в пространство выхода оценкой входа `‖x‖ ≤ B`:
  `‖W x − Wqq x‖ ≤ (e₁ + e₂)·B`;
* `logit_head_total_error` — **ГЛАВНОЕ**: конкретный ε_total для сжатой
  головы логитов — усечение низкого ранга (стадия 1, `e_svd`: на стороне
  Фробениуса посылка разряжена теоремой вида
  `sparse_premise_discharged`), затем квантование (стадия 2, `e_quant`),
  оба — через ограниченный вход и `L`-липшиев декодер с собственной
  ошибкой `e_dec`:
  `‖D (W x) − D' (Wqq x)‖ ≤ L·((e_svd + e_quant)·B) + e_dec`.

Честная область действия (зафиксированные разрывы — комбинации стадий ПОКА
не компонуются):
* FROBENIUS → OPNORM: `truncated_svd_error_eq_tail` даёт оценку по
  Фробениусу; посылка стадии `‖W − Wq‖op ≤ e_svd` требует
  `‖·‖op ≤ ‖·‖F`, чего в репозитории нет (стена спектральной идентификации
  `External/Flywheel/MatrixNormRelations` — тот же корневой пробел сортировки).
  При инстанцировании этот мост остаётся в форме посылки.
* SCALAR → VECTOR QUANT: `qTern_error_in` скалярный, по координатам;
  подъём к оценке стадии типа `ContinuousLinearMap` (`‖Wq − Wqq‖op ≤
  e_quant` from a `Fin n` coordinate sum) пока не сформулирован.
* MERGE CARRIER: `factorized_error_bound` оценивает ошибку слияния в
  пространстве ВЕСОВ ЭКСПЕРТОВ `X`; для компоновки её с цепочкой логитов
  нужен переносчик от слияния к голове, которого в репозитории пока нет.
* ЧАСТИЧНО ЗАКРЫТО (`Hagi.Contracts.TotalErrorMatrix`): FROBENIUS → OPNORM — `opNorm_toEuclideanCLM_le_frobenius`, `svd_stage_opNorm`; SCALAR → OPNORM — `entrywise_error_frobenius` (граница `ε·√(card m · card n)`), `quant_stage_opNorm`; обе стадии в одном экземпляре — `compressed_head_logit_error`.
* STACK CARRIER: `resStack_lipschitz` (∏(1+μᵢ)) is endo `X → X`;
  головы с переносом между носителями используют общую форму `LipschitzWith`
  выше; для инстанцирования `D` конкретным стеком нужна эндо-голова `Y → Y`.
-/

open ContinuousLinearMap

namespace Hagi.Contracts.TotalError

/-! ## Абстрактный двухстадийный треугольник -/

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

omit [NormedAddCommGroup X] in
/-- Ошибки выхода двух сцепленных стадий СКЛАДЫВАЮТСЯ: поточечная ошибка
выхода `e₁` стадии 1 распространяется через `L`-липшицево отображение
downstream `F`, и сверху добавляется ошибка аппроксимации downstream
`e₂` (поточечная, между `F` и обслуживаемой заменой `G`) —
`‖F (f x) − G (g x)‖ ≤ L·e₁ + e₂`. -/
theorem two_stage_output_error
    (f g : X → Y) (F G : Y → Y) (L : NNReal) (e₁ e₂ : ℝ) (x : X)
    (h1 : ‖f x - g x‖ ≤ e₁)
    (hL : LipschitzWith L F)
    (h2 : ∀ y, ‖F y - G y‖ ≤ e₂) :
    ‖F (f x) - G (g x)‖ ≤ (L : ℝ) * e₁ + e₂ := by
  have hsplit : F (f x) - G (g x)
      = (F (f x) - F (g x)) + (F (g x) - G (g x)) := by abel
  calc ‖F (f x) - G (g x)‖
      = ‖F (f x) - F (g x) + (F (g x) - G (g x))‖ := by rw [hsplit]
    _ ≤ ‖F (f x) - F (g x)‖ + ‖F (g x) - G (g x)‖ :=
          norm_add_le _ _
    _ ≤ (L : ℝ) * ‖f x - g x‖ + e₂ :=
          add_le_add (hL.norm_sub_le (f x) (g x)) (h2 (g x))
    _ ≤ (L : ℝ) * e₁ + e₂ :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left h1 (by positivity)) e₂

end Abstract

/-! ## Две стадии в пространстве весов на линейной голове, перенесённые на выход -/

section Linear

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- Две стадии в операторной норме в пространстве весов на одной линейной голове
(например, усечение низкого ранга, затем квантование), перенесённые в пространство
выхода оценкой входа: `‖W x − Wqq x‖ ≤ (e₁ + e₂)·B` при `‖x‖ ≤ B`,
`‖W − Wq‖op ≤ e₁`, `‖Wq − Wqq‖op ≤ e₂`. -/
theorem linear_pair_output_error
    (W Wq Wqq : X →L[ℝ] Y) (x : X) (B e₁ e₂ : ℝ)
    (hB : ‖x‖ ≤ B)
    (h1 : ‖(W - Wq : X →L[ℝ] Y)‖ ≤ e₁)
    (h2 : ‖(Wq - Wqq : X →L[ℝ] Y)‖ ≤ e₂) :
    ‖W x - Wqq x‖ ≤ (e₁ + e₂) * B := by
  have hsplit : W x - Wqq x = (W x - Wq x) + (Wq x - Wqq x) := by abel
  have hleg1 : ‖W x - Wq x‖ ≤ e₁ * B :=
    calc ‖W x - Wq x‖ = ‖(W - Wq : X →L[ℝ] Y) x‖ := by
          rw [sub_apply]
    _ ≤ ‖(W - Wq : X →L[ℝ] Y)‖ * ‖x‖ := le_opNorm (W - Wq : X →L[ℝ] Y) x
    _ ≤ e₁ * B := mul_le_mul h1 hB (norm_nonneg x)
      (le_trans (norm_nonneg (W - Wq : X →L[ℝ] Y)) h1)
  have hleg2 : ‖Wq x - Wqq x‖ ≤ e₂ * B :=
    calc ‖Wq x - Wqq x‖ = ‖(Wq - Wqq : X →L[ℝ] Y) x‖ := by
          rw [sub_apply]
    _ ≤ ‖(Wq - Wqq : X →L[ℝ] Y)‖ * ‖x‖ :=
          le_opNorm (Wq - Wqq : X →L[ℝ] Y) x
    _ ≤ e₂ * B := mul_le_mul h2 hB (norm_nonneg x)
      (le_trans (norm_nonneg (Wq - Wqq : X →L[ℝ] Y)) h2)
  rw [hsplit]
  calc ‖(W x - Wq x) + (Wq x - Wqq x)‖
      ≤ ‖W x - Wq x‖ + ‖Wq x - Wqq x‖ := norm_add_le _ _
    _ ≤ e₁ * B + e₂ * B := add_le_add hleg1 hleg2
    _ = (e₁ + e₂) * B := by ring

/-- **ε_total для сжатой головы логитов** (ГЛАВНОЕ): стадия 1 = усечение
низкого ранга (`e_svd`; на стороне Фробениуса стоит `sparse_premise_discharged`),
стадия 2 = квантование (`e_quant`), обе перенесены в пространство выхода оценкой
входа `B`, затем сцеплены через `L`-липшиев декодер `D`, собственная
обслуживаемая ошибка которого равна `e_dec`:
`‖D (W x) − D' (Wqq x)‖ ≤ L·((e_svd + e_quant)·B) + e_dec`. -/
theorem logit_head_total_error
    (W Wq Wqq : X →L[ℝ] Y) (D D' : Y → Y) (L : NNReal)
    (x : X) (B e_svd e_quant e_dec : ℝ)
    (hB : ‖x‖ ≤ B)
    (h1 : ‖(W - Wq : X →L[ℝ] Y)‖ ≤ e_svd)
    (h2 : ‖(Wq - Wqq : X →L[ℝ] Y)‖ ≤ e_quant)
    (hL : LipschitzWith L D)
    (h3 : ∀ y, ‖D y - D' y‖ ≤ e_dec) :
    ‖D (W x) - D' (Wqq x)‖
      ≤ (L : ℝ) * ((e_svd + e_quant) * B) + e_dec := by
  refine two_stage_output_error (f := W) (g := Wqq)
    (F := D) (G := D') L ((e_svd + e_quant) * B) e_dec x ?_ hL h3
  exact linear_pair_output_error W Wq Wqq x B e_svd e_quant hB h1 h2

end Linear

end Hagi.Contracts.TotalError
