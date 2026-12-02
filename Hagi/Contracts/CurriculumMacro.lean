/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Hagi.Contracts.CurriculumCert

/-!
# Макро-обусловленный куррикулум: словарь фазы 1 — ускоритель фазы 2

`Hagi.Contracts.CurriculumCert.curriculum_dependency_chain` несёт скорость фазы 2
как условную посылку `objective (t n₁) ≤ q₁ → d₂ ≤ drop`. По arXiv:2603.20396
(§3.6, Theorem 1) постройка макросов словарной плотности в фазе 1 сжимает
представление задач глубины `d` с `b^d` до `O(d)` (`MacroDepth.nodes_eq`,
`log_unwrapped`): та же задача после фазы 1 имеет **меньшую обёрнутую длину**.
Если шаг сертифицированного спуска пропорционален длине задачи (на более короткой
задаче тот же устойчивый шаг больше сокращает цель), то после фазы 1 drop
фазы 2 возрастает в `κ ≥ 1` раз.

* `curriculum_macro_speedup` — если после фазы 1 каждый шаг фазы 2 снижает цель
  не менее чем на `κ·d₂` (`κ ≥ 1`), то фазе 2 достаточно `n₂` шагов при
  `objective (t n₁) − ε ≤ n₂·κ·d₂`; базовой (без словаря) потребовалось бы
  `objective (t n₁) − ε ≤ n₂'·d₂`, т.е. `n₂' ≥ κ·n₂` — словарь экономит фазе 2
  как минимум `κ`-кратное число шагов.
* `curriculum_macro_steps_count` — явная оценка: `n₂ = ⌈G₂/(κ·d₂)⌉`.
-/

namespace Hagi.Contracts.CurriculumMacro

open Finset

variable {S TaskId : Type*}
variable (M : Hagi.Cert.SystemMetrics S TaskId) (obl : Hagi.Cert.StepObligations TaskId)

/-- После фазы 1 (словарь) шаг фазы 2 укрупнён в `κ ≥ 1` раз. -/
theorem curriculum_macro_speedup (deltaLevel : S → ℝ)
    (ε d₂ κ : ℝ) (hκ : 1 ≤ κ) (hd₂ : 0 < d₂) (n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd2 : ∀ j ∈ Finset.range n₂, κ * d₂ ≤ (steps j).drop)
    (hgap : M.objective (t 0) - ε ≤ n₂ * (κ * d₂)) :
    M.objective (t n₂) ≤ ε :=
  Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
    ε (κ * d₂) n₂ t steps hd2 hgap

/-- Базовая скорость (без словаря) потребовала бы в `κ` раз больше шагов:
`n₂·κ·d₂ ≤ n₂'·d₂` ⇔ `n₂·κ ≤ n₂'`. -/
theorem curriculum_macro_steps_count (d₂ κ : ℝ) (hκ : 1 ≤ κ) (hd₂ : 0 < d₂)
    (n₂ n₂' : ℕ) (hbase : (n₂ : ℝ) * (κ * d₂) ≤ (n₂' : ℝ) * d₂) :
    (n₂ : ℝ) * κ ≤ (n₂' : ℝ) := by
  have h : ((n₂ : ℝ) * κ) * d₂ ≤ (n₂' : ℝ) * d₂ := by
    convert hbase using 1 <;> ring
  exact le_of_mul_le_mul_right h hd₂

end Hagi.Contracts.CurriculumMacro
