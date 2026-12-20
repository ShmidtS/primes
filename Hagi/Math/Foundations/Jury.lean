import Mathlib.Tactic

namespace Hagi.Math.Foundations.Jury

/-- Произведение-форма условий Жюри: из одного соотношения — два. -/
theorem jury_prod_form (r1 r2 : ℝ) :
    |r1 + r2| < 1 + r1 * r2 ↔ (1 - r1) * (1 - r2) > 0 ∧ (1 + r1) * (1 + r2) > 0 := by
  rw [abs_lt]
  have e1 : 1 + r1 * r2 - (r1 + r2) = (1 - r1) * (1 - r2) := by ring
  have e2 : 1 + r1 * r2 + (r1 + r2) = (1 + r1) * (1 + r2) := by ring
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by linarith, by linarith⟩

theorem unit_of_jury (r1 r2 : ℝ) (hq : r1 * r2 < 1) (hm : (1 - r1) * (1 - r2) > 0) (hp : (1 + r1) * (1 + r2) > 0) :
    |r1| < 1 := by
  rw [abs_lt]
  constructor
  · rcases lt_or_ge (-1) r1 with h | h
    · linarith
    · exfalso
      have hnn : 1 + r2 < 0 := by
        by_contra hc
        have : (1 + r1) * (1 + r2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 + r1 ≤ 0) (not_lt.1 hc)
        linarith [hp]
      have h2 : r2 < -1 := by linarith
      have hle : 1 ≤ r1 * r2 := by
        calc 1 = 1 * 1 := by norm_num
          _ ≤ 1 * r2 := by nlinarith
          _ ≤ r1 * r2 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ r1) (by linarith)
      linarith [hp]
  · rcases lt_or_ge r1 1 with h | h
    · linarith
    · exfalso
      have hnn : 1 - r2 < 0 := by
        by_contra hc
        have : (1 - r1) * (1 - r2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - r1 ≤ 0) (not_lt.1 hc)
        linarith [hm]
      have h2 : r2 > 1 := by linarith
      have hge : r1 * r2 ≥ 1 := by
        calc 1 = 1 * 1 := by norm_num
          _ ≤ 1 * r2 := by nlinarith
          _ ≤ r1 * r2 := mul_le_mul_of_nonneg_right h (by linarith)
      linarith [hm]

/-- **Критерий Жюри (вещественный, степень 2).** -/
theorem jury_two (r1 r2 : ℝ) :
    |r1| < 1 ∧ |r2| < 1 ↔ |r1 * r2| < 1 ∧ |r1 + r2| < 1 + r1 * r2 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨lo1, hi1⟩ := abs_lt.1 h1
    obtain ⟨lo2, hi2⟩ := abs_lt.1 h2
    have a1 : (1 - r1) * (1 - r2) > 0 := mul_pos (by linarith) (by linarith)
    have a2 : (1 + r1) * (1 + r2) > 0 := mul_pos (by linarith) (by linarith)
    have a3 : (1 + r1) * (1 - r2) > 0 := mul_pos (by linarith) (by linarith)
    have a4 : (1 - r1) * (1 + r2) > 0 := mul_pos (by linarith) (by linarith)
    rw [abs_lt]
    constructor
    · constructor
      · nlinarith
      · nlinarith
    · exact jury_prod_form r1 r2 |>.2 ⟨a1, a2⟩
  · intro h
    obtain ⟨hq, hp⟩ := h
    rw [jury_prod_form] at hp
    obtain ⟨hm, hp'⟩ := hp
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hq
    refine ⟨unit_of_jury r1 r2 (by linarith) hm hp', unit_of_jury r2 r1 (by nlinarith) ?_ ?_⟩
    · nlinarith [hm]
    · nlinarith [hp']

end Hagi.Math.Foundations.Jury
