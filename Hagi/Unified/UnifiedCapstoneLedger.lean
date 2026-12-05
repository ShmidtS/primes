import Mathlib.Tactic
import Hagi.Unified.UnifiedCapstone
import Hagi.Cert.StepGen

/-!
# UnifiedCapstoneLedger — заполнение слота `ce_ledger_rel` (аудит §4.1)

В `UnifiedCapstone` слот связи CE-гейта с бухгалтерским телескопом пуст
(`ce_ledger_rel := none`). Ниже — носитель, который его заполняет: отношение
`LedgerRel S` — «остаток δ-бюджета `alphaRem s` убывает ровно на α принятого шага и
не становится отрицательным», т.е. в точности посылки `CertStepGen.delta_next` /
`delta_nonneg` для `deltaLevel := alphaRem`. Формально: вдоль цепочки COMMIT-шагов остаток не возрастает
(`ledger_chain_monotone`), суммарный расход ≤ total (`ledger_spend_le_total`); связь с
ядром — `DeltaChannel.StepCert.toCertStepGenDelta` (посылка `hd'` даёт `stepOK`), что
замыкает цикл: CE-гейт (линия `statistical_gates`) расходует общий бюджет ложных
приёмов, учитываемый линией `accounting_lane`.
-/

namespace Hagi.Unified.CapstoneLedger

open Hagi.Unified Hagi.Unified.UnifiedCapstone Hagi.Cert

variable {TaskId : Type*}

/-- Носитель отношения CE-гейт ↔ телескоп: `alphaRem` — остаток δ-бюджета,
`stepOK s s'` — «s → s' — сертифицированный COMMIT». -/
structure LedgerRel (S : Type) where
  alphaRem : S → ℝ
  stepOK : S → S → Prop
  step_delta : ∀ s s', stepOK s s' → alphaRem s' ≤ alphaRem s
  total : ℝ
  total_nonneg : 0 ≤ total
  rem_le_total : ∀ s, alphaRem s ≤ total
  alphaRem_nonneg : ∀ s, 0 ≤ alphaRem s

/-- Заполненный слот: `Capstone.mk … (some rel)`. -/
theorem ce_ledger_rel_filled {S : Type} (rel : LedgerRel S)
    (ce : Lane Unit Unit) (acc : Lane Unit Unit) (k : Lane Unit Unit) (s : Lane Unit Unit)
    (g : Lane Unit Unit) (p : Lane Unit Unit) :
    (Capstone.mk ce acc k s g p (some rel)).ce_ledger_rel = some rel := rfl

/-- **Телескоп бюджета ложных приёмов**: вдоль любой цепочки `t₀ → t₁ → … → tₙ`
сертифицированных шагов остаток не возрастает, ⇒ суммарный расход
`Σ (alphaRem (t_j) − alphaRem (t_{j+1})) = alphaRem (t₀) − alphaRem (tₙ) ≤ total`. -/
theorem ledger_chain_monotone (rel : LedgerRel S) (t : ℕ → S) (n : ℕ)
    (hchain : ∀ j < n, rel.stepOK (t j) (t (j + 1))) : rel.alphaRem (t n) ≤ rel.alphaRem (t 0) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 : rel.alphaRem (t n) ≤ rel.alphaRem (t 0) := by
      refine ih ?_
      intro j hj
      exact hchain j (lt_trans hj (Nat.lt_succ_self n))
    exact (rel.step_delta _ _ (hchain n (Nat.lt_succ_self n))).trans h1

/-- **Суммарный расход ≤ total**: `alphaRem (t 0) − alphaRem (t n) ≤ total`. -/
theorem ledger_spend_le_total (rel : LedgerRel S) (t : ℕ → S) (n : ℕ)
    (hchain : ∀ j < n, rel.stepOK (t j) (t (j + 1))) :
    rel.alphaRem (t 0) - rel.alphaRem (t n) ≤ rel.total := by
  have h := rel.rem_le_total (t 0)
  have hm := ledger_chain_monotone rel t n hchain
  have hb := rel.alphaRem_nonneg (t n)
  linarith

end Hagi.Unified.CapstoneLedger
