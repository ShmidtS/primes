import Mathlib.Tactic

/-!
# BennettBatchPerSample — сумма per-sample мажорант по batch

Рантайм `certified_step` (HAGI_v2, `HAGI_BENNETT_MIX`) считает Jacobian-ветку
мажоранты на образец как `η·a_b + η²·(R²_sum/8/B)`, а затем суммирует по `B`
образцам. Это ровно `η·Σ a_b + η²·(Σ R_b²)/8` — сумма per-sample мажорант
`η²R_b²/8` (`ce_bennett_jacobian_le`), без усреднения `R`.
-/

namespace Hagi.Theory.BennettBatchPerSample

/-- Каждая per-sample потеря ограничена своей квадратичной мажорантой. -/
theorem majorant_sum {B : ℕ} (L : Fin B → ℝ → ℝ) (a R : Fin B → ℝ) (η : ℝ)
    (h : ∀ b, L b η ≤ -(η * a b) + η ^ 2 * (R b ^ 2 / 8)) :
    (∑ b, L b η) ≤ -(η * ∑ b, a b) + η ^ 2 * ((∑ b, R b ^ 2) / 8) := by
  calc (∑ b, L b η) ≤ ∑ b, (-(η * a b) + η ^ 2 * (R b ^ 2 / 8)) :=
      Finset.sum_le_sum (s := Finset.univ) (fun b _ => h b)
    _ = -(η * ∑ b, a b) + η ^ 2 * ((∑ b, R b ^ 2) / 8) := by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum,
        Finset.sum_div]

/-- Рантайм-форма: на образец `R²_sum/B`, сумма по `B` образцам равна `R²_sum`. -/
theorem runtime_eq_per_sample {B : ℕ} (R : Fin B → ℝ) (hB : 0 < B) :
    (∑ _b : Fin B, ((∑ b, R b ^ 2) / 8 / (B : ℝ))) = (∑ b, R b ^ 2) / 8 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp
  simp [Fintype.card_fin, mul_comm]

end Hagi.Theory.BennettBatchPerSample
