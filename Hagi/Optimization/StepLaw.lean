import Mathlib.Tactic

/-!
# StepLaw — правила пересчёта гиперпараметров (Step Law, arXiv:2503.04715; recalibration 2609.27581)

Step Law (3 700 LLM, 100T токенов): `η*(N, D) = a·N^{−α}·D^{β}`, `B*(D) = b·D^{γ}` —
`B*` не зависит от `N`. Для малых моделей (`N < 59M`): `a = 0.0985, α = 0.508, β = 0.238`,
`b = 3.6e−4, γ = 0.931` (R² = 0.83/0.95). Прямой перенос коэффициентов больших моделей
завышает `η*` (median 4×, range 2.4–6.6×).

* `stepLawEta`, `stepLawB` — определения.
* `stepLaw_eta_rescale_N`, `stepLaw_eta_rescale_D`, `stepLaw_B_rescale_D` — правила
  пересчёта при масштабировании `N` или `D` (степенные законы).
* `stepLaw_eta_dec_N`, `stepLaw_eta_inc_D` — монотонность.
* `stepLaw_transfer_overestimates` — перенос с `α_big < α_small` завышает `η*`.
-/

namespace Hagi.Optimization.StepLaw

/-- Оптимальный LR: `a·N^{−α}·D^{β}`. -/
noncomputable def stepLawEta (a α β N D : ℝ) : ℝ := a * N ^ (-α) * D ^ β

/-- Оптимальный batch: `b·D^{γ}` (только от `D` — структурное утверждение Step Law). -/
noncomputable def stepLawB (b γ D : ℝ) : ℝ := b * D ^ γ

variable {a α β b γ : ℝ} {N D k α_b α_s : ℝ}

theorem stepLaw_eta_rescale_N (hk : 0 < k) (hN : 0 < N) :
    stepLawEta a α β (k * N) D = stepLawEta a α β N D * k ^ (-α) := by
  unfold stepLawEta
  rw [Real.mul_rpow hk.le hN.le]
  ring

theorem stepLaw_eta_rescale_D (hk : 0 < k) (hD : 0 < D) :
    stepLawEta a α β N (k * D) = stepLawEta a α β N D * k ^ β := by
  unfold stepLawEta
  rw [Real.mul_rpow hk.le hD.le]
  ring

theorem stepLaw_B_rescale_D (hk : 0 < k) (hD : 0 < D) :
    stepLawB b γ (k * D) = stepLawB b γ D * k ^ γ := by
  unfold stepLawB
  rw [Real.mul_rpow hk.le hD.le]
  ring

/-- **`η*` убывает по `N`** при `a, α > 0`. -/
theorem stepLaw_eta_dec_N (ha : 0 < a) (hα : 0 < α) (hN : 0 < N) (hk : 1 < k) (hD : 0 < D) :
    stepLawEta a α β (k * N) D < stepLawEta a α β N D := by
  have hk0 : 0 < k := lt_trans zero_lt_one hk
  rw [stepLaw_eta_rescale_N hk0 hN]
  have hka : 1 < k ^ α := Real.one_lt_rpow hk hα
  have hk' : k ^ (-α) < 1 := by
    have hkpos : 0 < k ^ α := by positivity
    have hinv : k ^ (-α) = 1 / k ^ α := by
      rw [Real.rpow_neg hk0.le, one_div]
    rw [hinv]
    exact (div_lt_one hkpos).mpr (by linarith)
  have hpos : 0 < stepLawEta a α β N D := by
    unfold stepLawEta
    positivity
  simpa [mul_one] using mul_lt_mul_of_pos_left hk' hpos

/-- **`η*` растёт по `D`** при `a, β > 0`. -/
theorem stepLaw_eta_inc_D (ha : 0 < a) (hβ : 0 < β) (hN : 0 < N) (hk : 1 < k) (hD : 0 < D) :
    stepLawEta a α β N D < stepLawEta a α β N (k * D) := by
  have hk0 : 0 < k := lt_trans zero_lt_one hk
  rw [stepLaw_eta_rescale_D hk0 hD]
  have hk' : 1 < k ^ β := Real.one_lt_rpow hk hβ
  have hpos : 0 < stepLawEta a α β N D := by
    unfold stepLawEta
    positivity
  simpa [mul_one] using mul_lt_mul_of_pos_left hk' hpos

/-- **Перенос коэффициентов больших моделей завышает `η*`.** Истинная зависимость
`η* ∝ N^{−α_s}`, перенесённая — `N^{−α_b}` с `α_b < α_s` (недооценка спада по `N`).
Отношение `η_transfer/η* = N^{α_s − α_b} > 1` при `N > 1` и растёт с `N`; для малых моделей
прямой перенос завышает `η*` (median 4×, range 2.4–6.6×, 2609.27581). -/
theorem stepLaw_transfer_overestimates (ha : 0 < a) (hab : α_b < α_s) (hN : 1 < N) (hD : 0 < D) :
    stepLawEta a α_s β N D < stepLawEta a α_b β N D := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hpos : 0 < stepLawEta a α_s β N D := by unfold stepLawEta; positivity
  have hgt : 1 < N ^ (α_s - α_b) := Real.one_lt_rpow hN (sub_pos.2 hab)
  have hD1 : D ^ β ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hNa : N ^ (-α_b) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  have hNas : N ^ (-α_s) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  have h1 : N ^ (-α_b) / N ^ (-α_s) = N ^ (α_s - α_b) := by
    rw [← Real.rpow_sub hN0]
    congr 1
    ring
  have hratio : stepLawEta a α_b β N D / stepLawEta a α_s β N D = N ^ (α_s - α_b) := by
    unfold stepLawEta
    rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ ha.ne',
      mul_comm (N ^ (-α_b)) (D ^ β), mul_comm (N ^ (-α_s)) (D ^ β), mul_div_mul_left _ _ hD1, h1]
  have hgt' : 1 < stepLawEta a α_b β N D / stepLawEta a α_s β N D := hratio ▸ hgt
  simpa using (lt_div_iff₀ hpos).mp hgt'

end Hagi.Optimization.StepLaw
