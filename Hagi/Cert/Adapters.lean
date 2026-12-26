/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Cert.Core

/-!
# Общие адаптеры сертификационного ядра

Адаптеры между конкретными сертификатами спуска и каноническим ядром
`Hagi.Cert`. Этот файл импортирует ТОЛЬКО `Hagi.Cert.Core`: он
обобщён над любым носителем `SystemMetrics`; конкретные реализации
находятся на слое Contracts.

`zeroFloorObligations` — тривиальное семейство обязательств, сохраняемое любым
состоянием с неотрицательной целевой функцией. `descentCertStep` собирает
положительный сертифицированный спад, реальное неравенство спуска и
сохранённые уровни бюджета/риска в канонический `CertStep` с нулевым расходом
бюджета/риска. `holdTransition` — тождественный `TransitionStep`.
`protectedRisk_le_of_riskRem` — срез полярности риска: когда уровень риска
ядра — это оставшийся риск `riskTotalLimit - protectedRisk`, неотрицательный
остаток риска ядра превращается в оценку «защищённый риск под пределом»,
сформулированную относительно канонического ядра
только с явными посылками.
-/


namespace Hagi.Cert.Adapters

/-- Обязательства нулевого пола: каждый тег задачи несёт тривиальный пол 0. -/
def zeroFloorObligations (T : Type*) : StepObligations T where
  floor := fun _ => 0

/-- Контракт нулевого пола выполняется ровно там, где целевая функция
неотрицательна. -/
theorem floorsKept_zeroFloor {S : Type*} {TaskId : Type*}
    {M : SystemMetrics S TaskId} {s : S} (h : 0 ≤ M.objective s) :
    FloorsKept M (zeroFloorObligations TaskId) s := fun _ => h

/-- Общий адаптер прогресса: положительный сертифицированный спад, реальное
неравенство спуска из исполнения, сохранённые уровни бюджета/риска (нулевой
расход) с неотрицательными остатками и сохранённые полы собираются в
канонический `CertStep`. -/
def descentCertStep {S : Type*} {TaskId : Type*} {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId} {s s' : S} (drop : ℝ) (hdrop : 0 < drop)
    (hdescent : M.objective s' ≤ M.objective s - drop)
    (hbudget : M.budget s' = M.budget s) (hbudgetnn : 0 ≤ M.budget s')
    (hrisk : M.risk s' = M.risk s) (hrisknn : 0 ≤ M.risk s')
    (hfloors : FloorsKept M obl s') : CertStep M obl s s' where
  drop := drop
  drop_pos := hdrop
  descent := hdescent
  budgetSpend := 0
  budget_next := by rw [hbudget]; ring
  budget_nonneg := hbudgetnn
  riskSpend := 0
  risk_next := by rw [hrisk]; ring
  risk_nonneg := hrisknn
  floorsKept := hfloors

/-- Адаптер удержания: состояние, сохраняющее пол, всегда допускает
тождественный `TransitionStep` через `HoldStep.id`, без утверждения о прогрессе. -/
def holdTransition {S : Type*} {TaskId : Type*} {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId} {s : S}
    (hfloors : FloorsKept M obl s) : TransitionStep M obl s s :=
  TransitionStep.hold (HoldStep.id M obl s hfloors)

/-- Срез полярности риска: если канонический уровень риска в
предсостоянии — это оставшийся риск `riskTotalLimit - protectedRisk`, то
неотрицательный остаток риска сертифицированного шага превращается после
расходования в оценку «защищённый риск под пределом». -/
theorem protectedRisk_le_of_riskRem {S : Type*} {TaskId : Type*}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId} {s s' : S}
    {c : CertStep M obl s s'} {riskTotalLimit protectedRisk : ℝ}
    (hpolarity : M.risk s = riskTotalLimit - protectedRisk) :
    protectedRisk + c.riskSpend ≤ riskTotalLimit := by
  have h1 := c.risk_nonneg
  rw [c.risk_next, hpolarity] at h1
  linarith

/-- **Минимальное сужение.** Адаптер проходит гейт при радиусе, умноженном на `s`,
⟺ `s < (gain − θ)/radius` (доля радиуса — порог). Среди адаптеров с `gain > θ` доля `q` проходит гейт
после умножения радиуса на `s` ⟺ `q` — доля тех, у кого `s < (gain − θ) / radius`.
Критический масштаб для медианы (`q = 1/2`) — медиана отношения `(gain − θ)/radius`.
Прогон: чтобы прошли 1 / 8 / 16 из 32, радиус можно оставить не более
`0.480 / 0.209 / 0.045` доли — сужение в `2.1 / 4.8 / 22` раза. -/
theorem adapter_pass_count_of_scale (gain θ r s : ℝ) (hr : 0 < r) :
    θ < gain - s * r ↔ s < (gain - θ) / r := by
  rw [lt_div_iff₀ hr]
  constructor <;> intro h <;> nlinarith [mul_pos hr hr]

end Hagi.Cert.Adapters
