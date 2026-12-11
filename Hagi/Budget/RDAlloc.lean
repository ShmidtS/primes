/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Budget.ResidualVQ
import Hagi.Cert.StepGen
import Mathlib.Tactic

set_option linter.style.header false

/-!
# RDAlloc: сертификат шага rate-distortion сжатия

Композиция RD-сжатия медленного контура: постадийное
битовое распределение, постадийный закон ошибки квантования,
изо-Frobenius чувствительность и ядро сертифицированного перехода,
собранные в ОДИН сертификат шага. Каждый ингредиент цитируется
из своего носителя; новой является только КОМПОЗИЦИЯ:

* распределение в форме посылок УДОВЛЕТВОРЯЕТ БЮДЖЕТУ (`RDAlloc`);
  ОПТИМАЛЬНОСТЬ water-filling цитируется
  (`Hagi.Budget.rankResidual_equalized`,
  `rankResidual_allocation`, и взвешенная изо-Frobenius
  `weightedExpAllocation_isoFrob_optimal` из
`Hagi.Budget.IsoFrobAlloc`), заново НЕ доказывается;
* постадийный закон ошибки цитируется
(`Hagi.Budget.residualTwoStage_error_le_add`: двухстадийное
остаточное квантование композируется аддитивно, ε₁ + ε₂) и
постадийный закон произведения
(`quantProd_relError_sq`: закон с перекрёстным членом (e + f + e·f)²) —
рецепт εᵢ для факторизованных (в стиле LoRA) стадий — это тот же закон
рецепт εᵢ для факторизованных стадий;
* масштабирование по чувствительности — каскадная калибровка
изо-Frobenius (`Hagi.Budget.isoFrobSensitivity`:
c_j = isoFrobEnergy(J_{>j})·hScale_j) — посылка Липшица
`|phi X − phi Y| ≤ sens·‖X−Y‖_F` из `rd_step_error_bound` есть
её реализация в форме посылок на составном пайплайне;
* сертифицированный переход — это ядро
(`Hagi.Cert.CertStepGen`): `rd_step_certified` упаковывает шаг
сжатия с учётом байтового бюджета
(`budget' = budget − bytes(alloc)`, неотрицательность) и стоимостью
качества `rdAllocError alloc` в канале риска, остаток свободный
(урок о не-прибивании к нулю). Посылка спуска — в форме
падения `obj s' ≤ obj s − drop` — в точности полярность
  полярность LossCeiling
  (`Hagi.Model.EnergyReasoning.MetricDirection.improves_lossCeiling_intro`
из CramContracts: меньше целевое значение — лучше; docstring-сцепка,
без импорта — дисциплина слоёв).

Блоки с обёрткой Hadamard: оценка разброса
  оценка разброса `Hagi.Contracts.hadamard_ternary_error_bound_of_spread`
(ε = n·(s/2)² + ρ·‖x‖², ρ — посылка детерминированного разброса
энергии) — это постадийная константа для блоков, квантованных через
ортогональное вращение Hadamard — инстанцируйте там `RDAlloc.eps`,
когда стадия оборачивает блок Hadamard; для этой сцепки новая теорема
не нужна.

Честная область действия: двухстадийная композиция; закона для n стадий
нет); индукции по n стадиям нет; вероятности нет; эмпирических
констант в формулировках теорем нет.
 -/

open Finset Hagi.Core

namespace Hagi.Budget

variable {m r n : Type} [Fintype m] [Fintype r] [Fintype n]
variable {ι : Type*} [Fintype ι]

/-! ## Аллокация (форма посылок: с выполнением бюджета) -/

/-- **RDAlloc**: постадийное битовое распределение с постадийными
константами ошибок. ФОРМА ПОСЫЛОК: распределение лишь УДОВЛЕТВОРЯЕТ
битовому бюджету (`hbudget`); оптимальность water-filling цитируется
(`rankResidual_equalized` / `rankResidual_allocation`), здесь заново не доказывается.
Постадийный `eps i` — константа ошибки
εᵢ(bᵢ) стадии i на выделенной ширине (оценка
  hadamard_ternary_error_bound_of_spread` — рецепт для стадий
с обёрткой Hadamard; `Hagi.Budget.quantProd_relError_sq` — рецепт
для факторизованных стадий). -/
structure RDAlloc (ι : Type*) [Fintype ι] where
  /-- Постадийные битовые ширины bᵢ. -/
  bits : ι → ℝ
  hbits : ∀ i, 0 ≤ bits i
  /-- Постадийные константы ошибок εᵢ(bᵢ). -/
  eps : ι → ℝ
  heps : ∀ i, 0 ≤ eps i
  /-- Суммарный битовый бюджет. -/
  bitBudget : ℝ
  hbudget : ∑ i, bits i ≤ bitBudget

/-- Байтовая стоимость распределения: ∑ bᵢ/8. -/
noncomputable def rdAllocBytes (alloc : RDAlloc ι) : ℝ := ∑ i, alloc.bits i / 8

theorem rdAllocBytes_nonneg (alloc : RDAlloc ι) : 0 ≤ rdAllocBytes alloc :=
  sum_nonneg fun i _ => div_nonneg (alloc.hbits i) (by norm_num)

/-- Суммарная стоимость качества распределения: ∑ εᵢ. -/
def rdAllocError (alloc : RDAlloc ι) : ℝ := ∑ i, alloc.eps i

theorem rdAllocError_nonneg (alloc : RDAlloc ι) : 0 ≤ rdAllocError alloc :=
  sum_nonneg fun i _ => alloc.heps i

/-! ## Постадийный закон ошибки (точная композиция) -/

/-- Квадраты убивают знак: frobSq(−X) = frobSq X (связка, нужна для
совпадения с направлением посылки о чувствительности). -/
theorem frobSq_neg (X : Matrix m n ℝ) : frobSq (-X) = frobSq X := by
  unfold frobSq
  simp [Matrix.neg_apply]

/-- **ГЛАВНОЕ — композиционная ошибка медленного контура**: двухстадийный
остаточный пайплайн Ŵ = R1 + R2 с аддитивным законом ошибки
(ε₁ как посылка о знаке, ε₂ ограничивает второй остаток — в точности
гипотезы `residualTwoStage_error_le_add`), считанный через функцию
чувствительности `sens` `phi` (чувствительность в форме посылок
изо-Frobenius, считывание липшицево по метрике Фробениуса), имеет
возмущение функционального уровня, ограниченное `sens · (ε₁ + ε₂)` —
ошибка весов переходит в ошибку функции через чувствительность, а
ошибка весов композируется по стадийному аддитивному закону. -/

theorem rd_step_error_bound (W R1 R2 : Matrix m n ℝ) (e1 e2 : ℝ)
    (he1 : 0 ≤ e1)
    (h2 : (frobSq ((W - R1) - R2)).sqrt ≤ e2)
    (phi : Matrix m n ℝ → ℝ) (sens : ℝ)
    (hsens : 0 ≤ sens)
    (hlip : ∀ X Y : Matrix m n ℝ,
      |phi X - phi Y| ≤ sens * (frobSq (X - Y)).sqrt) :
    |phi (R1 + R2) - phi W| ≤ sens * (e1 + e2) := by
  have hlip2 := hlip (R1 + R2) W
  have hconv : frobSq (R1 + R2 - W) = frobSq (W - (R1 + R2)) := by
    have hneg : W - (R1 + R2) = -(R1 + R2 - W) := by
      funext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
    rw [hneg, frobSq_neg]
  rw [hconv] at hlip2
  have hadd := residualTwoStage_error_le_add W R1 R2 e1 e2 he1 h2
  calc |phi (R1 + R2) - phi W|
      ≤ sens * (frobSq (W - (R1 + R2))).sqrt := hlip2
    _ ≤ sens * (e1 + e2) := mul_le_mul_of_nonneg_left hadd hsens

/-- Численный якорь для 2 стадий: ε₁ = 1/10, ε₂ = 1/20, чувствительность
sens = 2 ⟹ оценка ошибки на уровне функции равна арифметическому
выражению 2 · (1/10 + 1/20) = 3/10 — главная теорема на конкретных
данных, а не голое вычисление. -/
theorem rd_step_anchor (W R1 R2 : Matrix m n ℝ)
    (h2 : (frobSq ((W - R1) - R2)).sqrt ≤ 1 / 20)
    (phi : Matrix m n ℝ → ℝ)
    (hlip : ∀ X Y : Matrix m n ℝ,
      |phi X - phi Y| ≤ 2 * (frobSq (X - Y)).sqrt) :
    |phi (R1 + R2) - phi W| ≤ 3 / 10 := by
  have h := rd_step_error_bound W R1 R2 (1 / 10) (1 / 20)
    (by norm_num) h2 phi 2 (by norm_num) hlip
  linarith

/-! ## Сертифицированный переход (упаковка в ядро) -/

/-- **Шаг сжатия ЯВЛЯЕТСЯ сертифицированным переходом**: шаг
RD-сжатия, упакованный как `Hagi.Cert.CertStepGen`
(в форме посылки (premise-form), паттерн `StepCertificate.toCertStepGen`): учёт
байтового бюджета `budget' = budget − bytes(alloc)` с неотрицательным
остатком в виде посылок, стоимость качества `rdAllocError alloc`
в канале РИСКА (бюджет ошибки) со СВОБОДНЫМ остатком (урок о
не-прибивании к нулю), канал дельты ложного коммита в форме посылок,
а спуск в форме падения `obj s' ≤ obj s − drop` — в точности
полярность LossCeiling (`MetricDirection.improves_lossCeiling_intro`:
меньше целевое значение — лучше). -/

noncomputable def rd_step_certified {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (alloc : RDAlloc ι) (s s' : S)
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - rdAllocBytes alloc)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = rdAllocError alloc + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    Hagi.Cert.CertStepGen M obl deltaLevel s s' where
  drop := drop
  drop_pos := hdrop
  descent := hdesc
  budgetSpend := rdAllocBytes alloc
  budget_next := hbud
  budget_nonneg := hbudnn
  riskSpend := rdAllocError alloc
  riskRem := riskRem
  risk_next := hrisk'
  risk_split := hrisk
  risk_nonneg := hrem
  delta := delta
  delta_next := hdelta
  delta_nonneg := hdeltaNN
  floorsKept := hfloors

/-- Учёт байтов — это байтовая стоимость распределения. -/
theorem rd_step_certified_budgetSpend {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (alloc : RDAlloc ι) {s s' : S}
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - rdAllocBytes alloc)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = rdAllocError alloc + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    (rd_step_certified M obl deltaLevel alloc s s' drop hdrop hdesc
      hbud hbudnn riskRem hrisk hrisk' hrem delta hdelta hdeltaNN
      hfloors).budgetSpend = rdAllocBytes alloc := rfl

/-- Расход в канале риска — это суммарная стоимость качества
распределения ∑ εᵢ. -/
theorem rd_step_certified_errorSpend {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (alloc : RDAlloc ι) {s s' : S}
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - rdAllocBytes alloc)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = rdAllocError alloc + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    (rd_step_certified M obl deltaLevel alloc s s' drop hdrop hdesc
      hbud hbudnn riskRem hrisk hrisk' hrem delta hdelta hdeltaNN
      hfloors).riskSpend = rdAllocError alloc := rfl

end Hagi.Budget
