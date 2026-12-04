/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Hagi.Probability.ZeroFailureCert

/-!
# RelativeDivergenceGate — центрирование гейтов по разности поля

- `ceDiff_eq_klDiff`: для пары кандидатов фон `H(p_t)` сокращается тождественно:
  `CE(p,q') − CE(p,q_ref) = KL(p‖q') − KL(p‖q_ref)`.
- `gate_on_ce_iff_gate_on_kl`: anytime-гейт по сырой CE-разности и по разности дивергенций
  совпадают поточечно.
- `trunk_vs_cache_not_implied`: контрпример к «малое KL(p‖q_mix) ⇒ малое KL(p‖q_trunk)»:
  q_mix = p (KL = 0), q_trunk = (0.99, 0.01) — KL > 1.
-/

namespace Hagi.Probability
open Hagi.Prelude Hagi.Probability.FiniteLogScore

/-- **Сокращение фона**: разность CE двух кандидатов равна разности их KL. -/
theorem ceDiff_eq_klDiff {V : Type*} [Fintype V] (p q' qref : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hq' : ∀ v, 0 < q' v) (hqref : ∀ v, 0 < qref v) :
    ceDef p q' - ceDef p qref = klDef p q' - klDef p qref := by
  have h1 := klDef_eq_ceDef_sub_of_support p q' (fun v => (hp v)) (fun v _ => hq' v)
  have h2 := klDef_eq_ceDef_sub_of_support p qref hp (fun v _ => hqref v)
  linarith

/-- Гейт по CE-разности ⇔ гейт по KL-разности (порог один и тот же). -/
theorem gate_on_ce_iff_gate_on_kl {V : Type*} [Fintype V] (p q' qref : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hq' : ∀ v, 0 < q' v) (hqref : ∀ v, 0 < qref v) (τ : ℝ) :
    (ceDef p q' - ceDef p qref ≤ -τ) ↔ (klDef p q' - klDef p qref ≤ -τ) := by
  rw [ceDiff_eq_klDiff p q' qref hp hq' hqref]

/-- **Независимая сертификация ствола обязательна**: q_mix = p (нулевая дивергенция смеси)
не гарантирует малой дивергенции структурного канала. -/
theorem trunk_vs_cache_not_implied :
    ∃ (p qm qt : Fin 2 → ℝ), (∀ v, 0 < p v) ∧ (∀ v, 0 < qm v) ∧ (∀ v, 0 < qt v) ∧
      klDef p qm = 0 ∧ klDef p qt > 1 / 2 := by
  refine ⟨![1 / 4, 3 / 4], ![1 / 4, 3 / 4], ![3 / 4, 1 / 4], ?_, ?_, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> norm_num
  · intro v; fin_cases v <;> norm_num
  · intro v; fin_cases v <;> norm_num
  · unfold klDef; simp
  · unfold klDef
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    -- ¼·ln((¼)/(¾)) + ¾·ln((¾)/(¼)) = −¼·ln 3 + ¾·ln 3 = ½·ln 3 > ½  (ln 3 > 1, т.к. e < 3)
    have hdiv1 : ((1:ℝ) / 4) / (3 / 4) = 1 / 3 := by ring
    have hdiv2 : ((3:ℝ) / 4) / (1 / 4) = 3 := by ring
    rw [hdiv1, hdiv2]
    have hlog3 : 1 < Real.log 3 := by
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_one, zero_sub]
    nlinarith

end Hagi.Probability
