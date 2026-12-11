/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Unified.PsiStorm
import Hagi.Unified.EnergySemantics
import Hagi.Unified.Psi5Composition

/-!
# PsiBridge — мост Ψ₅ (DualTrust) ↔ Ψ_S (STORM) и пределы DualTrust

Синтез V12 (п. II.1, P0). Потенциал `Psi5Composition.psi5` параметризован
абстрактной осью момента `mNorm`; в документации `Psi4Composition` она
описана как `‖m‖²` (DualTrust). Доказано:

* `psi5_eq_psiS` — при `mNorm s = √(gap s)` потенциал `Ψ₅` совпадает со
  STORM-потенциалом `PsiStorm.psiS` (ось = невязка `‖m − g‖²`); все теоремы
  `Psi5Composition` (телескоп, окно) переносится на невязку заменой `mNorm`;
* `EnergySemantics.dualTrustRel_forces_zero_drop` — `UnifiedCapstone.dualTrustRel`
  допускает только `ΔE = 0`: слот `ce_ledger_rel` в форме DualTrust не несёт
  убывания энергии (переиспользуется, дубликата нет);
* `opt_event_growth_costs_energy` — в DualTrust-`OptEvent` рост `mNorm`
  оплачивается из `dE/2`, т.е. из снижения энергии (цель `E + λ‖m‖²`
  не является целью спуска — `LyapunovBuffer.fullObjective_not_descent_target`).

Вывод для теории и реализации: ось момента должна быть невязкой
`‖m − g‖²` (STORM, `storm_step_gen`), а не `‖m‖²`.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Unified

/-- **Мост Ψ₅ ↔ Ψ_S:** при `mNorm s = √(gap s)` потенциал `Ψ₅` — это в точности
STORM-потенциал `Ψ_S` (ось момента = невязка `‖m − g‖²`, а не `‖m‖²`). -/
theorem psi5_eq_psiS {S : Type*} (E gap B F R : S → ℝ) (lam lamB lamF lamR : ℝ)
    (hgap : ∀ s, 0 ≤ gap s) (s : S) :
    Psi5Composition.psi5 E (fun s => Real.sqrt (gap s)) B F R lam lamB lamF lamR s
      = PsiStorm.psiS E gap B F R lam lamB lamF lamR s := by
  simp only [Psi5Composition.psi5, Psi4Composition.psi4, PsiStorm.psiS, Real.sq_sqrt (hgap s)]
open Hagi.State
/-- **DualTrust оплачивает буфер энергией:** в `OptEvent` любой рост `mNorm`
оплачивается из запаса `dE/2`, т.е. из снижения энергии; при `mNorm = ‖m‖`
это в точности неубывание целевой `E + λ‖m‖²` из
`LyapunovBuffer.fullObjective_not_descent_target`. -/
theorem opt_event_growth_costs_energy {S : Type*} (E mNorm B F : S → ℝ) (lamM dE : ℝ)
    (_hlam : 0 ≤ lamM) (s s' : S) (hev : Psi4Composition.OptEvent E mNorm B F lamM dE s s') :
    lamM * ((mNorm s') ^ 2 - (mNorm s) ^ 2) ≤ dE / 2 := by
  linarith [hev.hm]

end Hagi.Unified
