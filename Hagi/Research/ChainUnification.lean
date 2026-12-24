/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Research.GainDecomposition

/-!
Карантин (происхождение): архивный исследовательский код вне сборки по умолчанию.
# ChainUnification — связь двух словарей конвейера усиления

* `training_core_is_measurement_tail`: если `s.G_cap` выражено
  и через измерительную цепочку `disagreement_chain`, и через
  обучающие множители `η_p * η_o * η_s * E_dev`, где
  `E_dev = s.E_aligned`, `s.E_aligned ≠ 0` и `s.α_align ≠ 0`,
  то `η_p * η_o * η_s = s.α_trunc * s.α_safe * s.α_cap`.
* `deficit_factorizes`: если все семь измеренных множителей ненулевые,
  отношение требуемого произведения к измеренному равно
  произведению отношений по стадиям.
-/

open scoped BigOperators

namespace Hagi.Growth

/-- Если `s.G_cap = η_p * η_o * η_s * E_dev`, `E_dev = s.E_aligned`,
`s.E_aligned ≠ 0` и `s.α_align ≠ 0`, то
`η_p * η_o * η_s = s.α_trunc * s.α_safe * s.α_cap`. -/
theorem training_core_is_measurement_tail (s : DisagreementStages)
    (η_p η_o η_s E_dev : ℝ)
    (hdev : E_dev = s.E_aligned)
    (hp : s.G_cap = η_p * η_o * η_s * E_dev)
    (hE : s.E_aligned ≠ 0)
    (_ha : s.α_align ≠ 0) :
    η_p * η_o * η_s = s.α_trunc * s.α_safe * s.α_cap := by
  have hchain := disagreement_chain s
  have h1 : s.E_aligned = s.α_align * s.E_raw := s.h1
  -- подставляем оба выражения для G_cap
  rw [hp, hdev, h1] at hchain
  -- посылка hchain : ηηη · (αa · E_raw) = αa·αt·αs·αc · E_raw
  have hkey : (η_p * η_o * η_s) * (s.α_align * s.E_raw)
      = (s.α_trunc * s.α_safe * s.α_cap)
        * (s.α_align * s.E_raw) := by
    linarith [hchain]
  -- сокращаем ненулевой множитель
  have hnz : s.α_align * s.E_raw ≠ 0 := by
    intro hcon
    apply hE
    rw [h1, hcon]
  exact mul_right_cancel₀ hnz hkey

/-- Если все семь множителей `m_*` ненулевые, отношение
произведения множителей `r_*` к произведению множителей `m_*`
равно произведению отношений по стадиям `r_i / m_i`. -/
theorem deficit_factorizes
    (r_align r_trunc r_safe r_cap r_p r_o r_s : ℝ)
    (m_align m_trunc m_safe m_cap m_p m_o m_s : ℝ)
    (hne : m_align ≠ 0 ∧ m_trunc ≠ 0 ∧ m_safe ≠ 0
      ∧ m_cap ≠ 0 ∧ m_p ≠ 0 ∧ m_o ≠ 0 ∧ m_s ≠ 0) :
    (r_align * r_trunc * r_safe * r_cap * r_p * r_o * r_s)
      / (m_align * m_trunc * m_safe * m_cap * m_p * m_o * m_s)
    = (r_align / m_align) * (r_trunc / m_trunc)
      * (r_safe / m_safe) * (r_cap / m_cap)
      * (r_p / m_p) * (r_o / m_o) * (r_s / m_s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hne
  field_simp

end Hagi.Growth
