/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Foundations.Potential

/-!
# Сертификаты — типизированные сертификаты по стадиям

Измеренные структуры по стадиям (h_emp_-contract):
`StageDropCertificate` (grow/merge), `JointCertificate`
(согласованность SafeQP + квадратичный запас), `CompressionCertificate`
(энергия растёт не более чем на `kappa * qerr`),
`GeneralizationCertificate` (падение на probe `epsQ ≥ 0`) и сцепленный
набор `StageCycleCertChain` (предсостояние каждой стадии есть
послесостояние предыдущей стадии).

`cycle_certificate_sound`: один сертифицированный цикл уменьшает
потенциал Φ = E + λR + ν·max(0, Q_target − Q), когда
`λ·(total risk) + ν·ε_Q ≤ dec`, где
`dec = gap + η·⟪g,d⟫ − (L/2)η²‖d‖² − κ·qerr`.
-/

open scoped BigOperators

namespace Hagi.System

/-! ## Сертификаты по стадиям -/

/-- Сертификат падения на стадии (одна форма для стадий grow и merge; ранее
два сертификата-дубликата по структуре полей): стадия
входит с `preEnergy` и выходит с `energy`, уменьшая её НА
сертифицированную неотрицательную величину `drop`.
Для стадии grow `drop` — это прирост возможности; для стадии
merge `drop` — неотрицательный зазор Дженсена. Физический риск
неотрицателен. -/
structure StageDropCertificate where
  preEnergy : ℝ
  energy : ℝ
  drop : ℝ
  risk : ℝ
  hdrop : 0 ≤ drop
  hdesc : energy ≤ preEnergy - drop
  hrisk : 0 ≤ risk

/-- Сертификат безопасного совместного шага: согласованность
спуска SafeQP и запас квадратичной модели. -/
structure JointCertificate where
  preEnergy : ℝ
  energy : ℝ
  inner : ℝ
  dnorm2 : ℝ
  eta : ℝ
  lip : ℝ
  risk : ℝ
  spend : ℝ
  halign : dnorm2 ≤ inner
  hquad : energy ≤ preEnergy - eta * inner
      + lip * eta * eta * dnorm2 / 2
  hetapt : 0 < eta
  hlip : 0 ≤ lip
  hrisk : 0 ≤ risk
  hspend : 0 ≤ spend

/-- Сертификат стадии сжатия: ошибка квантования
с κ-запасом (сжатие добавляет ≤ κ·qerr энергии). -/
structure CompressionCertificate where
  preEnergy : ℝ
  energy : ℝ
  qerr : ℝ
  kappa : ℝ
  hkappa : 0 ≤ kappa
  hslack : energy ≤ preEnergy + kappa * qerr

/-- Сертификат обобщения: падение на probe ε_Q ≥ 0. -/
structure GeneralizationCertificate where
  epsQ : ℝ
  q : ℝ
  q' : ℝ
  heps : 0 ≤ epsQ
  hdrop : q - epsQ ≤ q'

/-- Сертификат полного цикла: набор + сцепление стадий
(каждое предсостояние ЕСТЬ предыдущее послесостояние). -/
structure StageCycleCertChain where
  grow : StageDropCertificate
  merge : StageDropCertificate
  joint : JointCertificate
  compress : CompressionCertificate
  generalization : GeneralizationCertificate
  chain_gm : merge.preEnergy = grow.energy
  chain_mj : joint.preEnergy = merge.energy
  chain_jc : compress.preEnergy = joint.energy

/-! ## Корректность: один сертифицированный цикл уменьшает Φ -/


/-- Штрафной член растёт не более чем на падение на probe
(делегируется в
`Hagi.Foundations.hagiPotential_penalty_drop`). -/
alias penalty_drop_bound := _root_.Hagi.Foundations.hagiPotential_penalty_drop

/-- Для сцепленного `StageCycleCertChain` с `lam, nu ≥ 0` и
покрытием цены `lam·(grow.risk + merge.risk + joint.risk) +
nu·epsQ ≤ dec` (dec как в утверждении) потенциал после цикла
удовлетворяет Φ' ≤ Φ для
`hagiPotential E R nu qTarget q lam`. -/
theorem cycle_certificate_sound
    (cert : StageCycleCertChain)
    (lam nu qTarget _q R : ℝ)
    (_hlam : 0 ≤ lam) (hnu : 0 ≤ nu)
    (hprice : lam * (cert.grow.risk + cert.merge.risk
        + cert.joint.risk) + nu * cert.generalization.epsQ
      ≤ cert.merge.drop + cert.joint.eta * cert.joint.inner
        - cert.joint.lip * cert.joint.eta
          * cert.joint.eta * cert.joint.dnorm2 / 2
        - cert.compress.kappa * cert.compress.qerr) :
    Hagi.Foundations.hagiPotential cert.compress.energy
        (R + cert.grow.risk + cert.merge.risk
          + cert.joint.risk) nu qTarget
        cert.generalization.q' lam
      ≤ Hagi.Foundations.hagiPotential cert.grow.preEnergy R nu qTarget
        cert.generalization.q lam := by
  -- сертифицированное чистое убывание
  set dec : ℝ := cert.merge.drop + cert.joint.eta
      * cert.joint.inner - cert.joint.lip * cert.joint.eta
      * cert.joint.eta * cert.joint.dnorm2 / 2
      - cert.compress.kappa * cert.compress.qerr with hdec
  -- баланс энергии: E' <= E0 - dec
  have hE : cert.compress.energy ≤ cert.grow.preEnergy - dec := by
    have h1 := cert.compress.hslack
    have h2 := cert.joint.hquad
    have h3 := cert.merge.hdesc
    have h4 := cert.grow.hdesc
    rw [cert.chain_jc] at h1
    rw [cert.chain_mj] at h2
    rw [cert.chain_gm] at h3
    linarith [cert.grow.hdrop]
  -- баланс штрафа (мультипликативная упаковка: nu*M'
  -- атом, поэтому поднимаем оценку через nu >= 0)
  have hpen := penalty_drop_bound qTarget
    cert.generalization.q cert.generalization.q'
    cert.generalization.epsQ cert.generalization.heps
    cert.generalization.hdrop
  have hnuM : nu * max 0 (qTarget - cert.generalization.q')
      ≤ nu * max 0 (qTarget - cert.generalization.q)
        + nu * cert.generalization.epsQ :=
    calc nu * max 0 (qTarget - cert.generalization.q')
        ≤ nu * (max 0 (qTarget - cert.generalization.q)
          + cert.generalization.epsQ) :=
          mul_le_mul_of_nonneg_left hpen hnu
    _ = nu * max 0 (qTarget - cert.generalization.q)
        + nu * cert.generalization.epsQ := by ring
  -- собираем (все произведения теперь атомы; чистая линейная алгебра)
  unfold Hagi.Foundations.hagiPotential
  have hs : lam * (R + cert.grow.risk + cert.merge.risk
      + cert.joint.risk) = lam * R
      + lam * (cert.grow.risk + cert.merge.risk
        + cert.joint.risk) := by ring
  rw [hs]
  linarith [hE, hnuM, hprice, hdec]

end Hagi.System
