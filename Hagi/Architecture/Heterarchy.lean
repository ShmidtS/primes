/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic


/-!
# Heterarchy — управление как спектр, а не цепочка командования

Модель: зависящее от контекста отношение влияния `R : C → M → M → ℝ`
(`dominatesIn`: `0 < R c i j` означает, что модуль `i` ограничивает модуль
`j` в контексте `c`) и гипотеза «цепочки командования»
`RankingConsistent`. (источник: arXiv:2610.04643)

* `no_global_ranking` — если доминирование обращается в двух
  контекстах (`a → b` в `c₁`, `b → a` в `c₂`), ни одно линейное
  ранжирование не согласуется со всеми отношениями доминирования.
* `cycle_breaks_ranking` — 3-цикл доминирования (возможно, в разных
  контекстах) ломает любое ранжирование.
* `disagreement_survives_configs` — для `d ≠ 0` пара
  `(d, -d)` даёт в сумме ровно ноль, а `‖d‖ * ‖d‖ + ‖-d‖ * ‖-d‖`
  строго положительно.
-/

namespace Hagi.Architecture

open Finset

/-! ## Контекстно-зависимое отношение доминирования -/

variable {C M : Type}

/-- `dominatesIn R c i j`: в контексте c модуль i ограничивает
модуль j (положительное влияние). -/
def dominatesIn (R : C → M → M → ℝ) (c : C) (i j : M) : Prop :=
  0 < R c i j

/-- Линейное ранжирование r согласовано с отношением
доминирования, если каждое положительное доминирование влечёт строгое
понижение ранга: гипотеза «цепочки командования». -/
def RankingConsistent (R : C → M → M → ℝ) (r : M → ℝ) : Prop :=
  ∀ c i j, dominatesIn R c i j → r i > r j

/-- Обращённое доминирование в двух контекстах (`hab`, `hba`)
убивает любое линейное ранжирование: `¬ RankingConsistent R r`. -/
theorem no_global_ranking (R : C → M → M → ℝ) (c₁ c₂ : C) (a b : M)
    (hab : dominatesIn R c₁ a b) (hba : dominatesIn R c₂ b a)
    (r : M → ℝ) : ¬ RankingConsistent R r := by
  intro hcons
  have h1 : r a > r b := hcons c₁ a b hab
  have h2 : r b > r a := hcons c₂ b a hba
  exact absurd h1 (not_lt.2 (le_of_lt h2))

/-- 3-цикл доминирования (возможно, в разных контекстах)
ломает любое ранжирование. -/
theorem cycle_breaks_ranking (R : C → M → M → ℝ)
    (c₁ c₂ c₃ : C) (a b c : M)
    (hab : dominatesIn R c₁ a b)
    (hbc : dominatesIn R c₂ b c)
    (hca : dominatesIn R c₃ c a)
    (r : M → ℝ) : ¬ RankingConsistent R r := by
  intro hcons
  have h1 : r a > r b := hcons c₁ a b hab
  have h2 : r b > r c := hcons c₂ b c hbc
  have h3 : r c > r a := hcons c₃ c a hca
  linarith

/-! ## Ответ о слиянии: разногласие как переключаемый ресурс -/

variable {X : Type} [NormedAddCommGroup X]

/-- Для `d ≠ 0`: `d + -d = 0`, а
`0 < ‖d‖ * ‖d‖ + ‖-d‖ * ‖-d‖` — пара сокращается в среднем,
но сохраняет положительную энергию. -/
theorem disagreement_survives_configs (d : X) (hd : d ≠ 0) :
    (d + -d = 0)
      ∧ 0 < ‖d‖ * ‖d‖ + ‖-d‖ * ‖-d‖ := by
  constructor
  · simp
  · have h1 : (0:ℝ) < ‖d‖ * ‖d‖ := by
      have h0 : (0:ℝ) < ‖d‖ := norm_pos_iff.mpr hd
      exact mul_pos h0 h0
    have h2 : ‖-d‖ * ‖-d‖ = ‖d‖ * ‖d‖ := by
      rw [norm_neg]
    rw [h2]
    linarith

end Hagi.Architecture

