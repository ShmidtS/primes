/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic


/-!
# PathNoise — сертификат CE не переносится между путями вычисления

Модуль формализует ровно одну вещь: **сертификат выигрыша по
cross-entropy, посчитанный на одном пути вычисления (gate-path),
не переносится на другой путь (live-path) автоматически**.

Контекст: в HAGI гейт может считать потери на одном пути вычисления, а
после принятия решения модель работает на другом — например, компоненты
обхода, волокна и относительный клип могут применяться в разном порядке.
Поэтому сертификат выигрыша, посчитанный на gate-path, не переносится на
live-path автоматически. Числа конкретного аудита не являются посылками
модуля; ниже доказывается общая граница для любого заданного расхождения
путей.

## Что именно доказывается

* `reportedGain` / `deployedGain` — выигрыш (снижение потери),
  посчитанный на gate-path и на live-path соответственно;
* `deployedGain_error_bound` — если расхождение каждого из двух
  измерений между путями не превосходит `δ`, то расхождение
  выигрышей не превосходит `2δ`;
* `threshold_below_path_mismatch_no_certificate` — если `τ ≤ 2δ`, то
  существуют четыре потери, согласующиеся с обеими границами путей,
  для которых наблюдаемый выигрыш равен `τ`, а развёрнутый выигрыш
  равен нулю (свидетель построен явно: `p = -δ`, `q = τ - δ`);
* `zero_margin_at_path_mismatch` — частный случай `τ = 2δ`: нулевой
  развёрнутый выигрыш при наблюдаемом выигрыше `2δ`;
* `reportedGain_certified` — сертификат `τ` переносится на
  live-path **только** при запасе `τ + 2δ ≤ reportedGain`.

## Чего модуль НЕ утверждает

Модуль **не** утверждает, что измеренное среднее (mean signed ΔCE)
является равномерной границей на расхождение путей. `δ` здесь —
**посылка**: равномерная граница `|live − gate| ≤ δ` должна быть
предъявлена отдельно (например, из p95/максимума по позициям), и
именно она, а не среднее, входит в условие сертификации.
-/

namespace Hagi.Cert.PathNoise

/-- Выигрыш (снижение потери), посчитанный на **gate-path** —
оценочном пути, на котором работает сертификат: `base − cand`. -/
def reportedGain (baseGate candGate : ℝ) : ℝ := baseGate - candGate

/-- Выигрыш, который реально получается на **live-path** — боевом
пути вычисления: `base − cand`, но по живым потерям. -/
def deployedGain (baseLive candLive : ℝ) : ℝ := baseLive - candLive

/-! ## Перенос ошибки с путей на выигрыш -/

/-- Ошибка сертификации: если каждое из двух измерений расходится
между путями не более чем на `δ`, то и выигрыши расходятся не более
чем на `2δ`.

Здесь `δ` — равномерная граница на расхождение путей (посылка), а не
среднее наблюдаемое расхождение. -/
theorem deployedGain_error_bound {δ baseGate candGate baseLive candLive : ℝ}
    (hbase : |baseLive - baseGate| ≤ δ) (hcand : |candLive - candGate| ≤ δ) :
    |deployedGain baseLive candLive - reportedGain baseGate candGate| ≤ 2 * δ := by
  have hsplit : deployedGain baseLive candLive - reportedGain baseGate candGate
      = (baseLive - baseGate) + (candGate - candLive) := by
    unfold deployedGain reportedGain
    ring
  rw [hsplit]
  have htri := abs_add_le (baseLive - baseGate) (candGate - candLive)
  rw [abs_sub_comm candGate candLive] at htri
  linarith

/-! ## Отсутствие сертификата при пороге не выше `2δ` -/

/-- Если порог `τ` не превосходит удвоенной границы расхождения путей `2δ`, то
сертификат невозможен в принципе: существуют четыре потери,
удовлетворяющие обеим границам путей, для которых наблюдаемый
выигрыш равен `τ`, а развёрнутый выигрыш равен нулю.

Явный свидетель: `baseGate = τ`, `candGate = 0`, `baseLive = τ − δ`,
`candLive = τ − δ`, то есть смещения `p = baseLive − baseGate = −δ` и
`q = candLive − candGate = τ − δ`. -/
theorem threshold_below_path_mismatch_no_certificate {τ δ : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hsmall : τ ≤ 2 * δ) :
    ∃ baseGate candGate baseLive candLive : ℝ,
      |baseLive - baseGate| ≤ δ ∧
      |candLive - candGate| ≤ δ ∧
      reportedGain baseGate candGate = τ ∧
      deployedGain baseLive candLive = 0 := by
  refine ⟨τ, 0, τ - δ, τ - δ, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  · unfold reportedGain
    linarith
  · unfold deployedGain
    ring

/-- Частный случай на границе `τ = 2δ`: наблюдаемый на gate-path выигрыш `τ`
может иметь нулевой развёрнутый выигрыш. -/
theorem zero_margin_at_path_mismatch {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ baseGate candGate baseLive candLive : ℝ,
      |baseLive - baseGate| ≤ δ ∧
      |candLive - candGate| ≤ δ ∧
      reportedGain baseGate candGate = 2 * δ ∧
      deployedGain baseLive candLive = 0 := by
  obtain ⟨b, c, bl, cl, hb, hc, hr, hd⟩ :=
    threshold_below_path_mismatch_no_certificate (τ := 2 * δ) (δ := δ)
      (by linarith) hδ (by linarith)
  exact ⟨b, c, bl, cl, hb, hc, hr, hd⟩

/-! ## Главный результат: сертификат с запасом `2δ` -/

/-- Сертификат переносится на live-path только с запасом `2δ`: если наблюдаемый
на gate-path выигрыш не меньше `τ + 2δ`, то на live-path выигрыш не меньше `τ`.
Здесь `δ` — равномерная граница на расхождение путей (посылка), а не измеренное
среднее расхождение. -/
theorem reportedGain_certified {τ δ baseGate candGate baseLive candLive : ℝ}
    (hbase : |baseLive - baseGate| ≤ δ) (hcand : |candLive - candGate| ≤ δ)
    (hmargin : τ + 2 * δ ≤ reportedGain baseGate candGate) :
    τ ≤ deployedGain baseLive candLive := by
  have herr := deployedGain_error_bound hbase hcand
  have hlow := (abs_le.mp herr).1
  linarith

end Hagi.Cert.PathNoise
