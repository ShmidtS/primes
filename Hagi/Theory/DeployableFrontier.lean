import Mathlib.Tactic

/-!
# DeployableFrontier: сравнение архитектур только по развёртываемым величинам

Качество модели в развёртывании измеряется **на том артефакте, который хранится** (после упаковки и
квантования), а не на теневых `FP32`-весах. Отсюда:

* `dominates` — архитектура `a` доминирует `b`, если она не хуже по **каждой** оси и строго лучше
  хотя бы по одной;
* `dominates_iff` — рабочая форма: `ceₐ ≤ ce_b ∧ sizeₐ ≤ size_b` и хотя бы одно строго;
* `not_dominated_by_self` — доминирование **иррефлексивно**: нельзя доминировать себя;
* `trans` — доминирование транзитивно, поэтому «лучшая» не определяется без выбора оси;
* `no_total_order` — **доминирование не является полным порядком**: существуют несравнимые пары —
  отсюда необходимость явного выбора между качеством и объёмом (Парето-фронт).

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-174): из пяти конфигураций внешнего стенда по
**развёртываемым** числам `5_TF3_BlkGDN_QAT` (`Q2_CE = 0.874`, `Tot_KB = 6.83`) **доминирует**
`1_TF1_Full_NoQAT` (`1.088`, `8.08`): лучше по обеим осям сразу. `4_TF2_BilinHad_QAT`
(`1.170`, `5.65`) — **не сравнима** (меньше, но хуже), и вместе с `5_` образует Парето-фронт из двух
точек. Метрика `FP_CE` для решения **не годится**: у `3_` она `1.341` при развёртываемой `1.035`.
-/

namespace Hagi.Theory.DeployableFrontier

/-- `a` доминирует `b` по двум осям (CE и размер), где меньше — лучше. -/
def dominates (ceA szA ceB szB : ℝ) : Prop :=
  ceA ≤ ceB ∧ szA ≤ szB ∧ (ceA < ceB ∨ szA < szB)

/-- **Рабочая форма**: покомпонентное «не хуже» плюс строгость хотя бы в одной. -/
theorem dominates_iff {ceA szA ceB szB : ℝ} :
    dominates ceA szA ceB szB ↔
      ceA ≤ ceB ∧ szA ≤ szB ∧ (ceA < ceB ∨ szA < szB) := Iff.rfl

/-- **Доминирование иррефлексивно**: `a` не доминирует сам себя. -/
theorem not_dominated_by_self {ce sz : ℝ} : ¬ dominates ce sz ce sz := by
  unfold dominates
  intro h
  rcases h with ⟨_, _, hlt⟩
  rcases hlt with h | h <;> linarith

/-- **Доминирование транзитивно.** -/
theorem trans {ce1 sz1 ce2 sz2 ce3 sz3 : ℝ}
    (h1 : dominates ce1 sz1 ce2 sz2) (h2 : dominates ce2 sz2 ce3 sz3) :
    dominates ce1 sz1 ce3 sz3 := by
  unfold dominates at *
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨le_trans a1 a2, le_trans b1 b2, ?_⟩
  rcases c1 with c1 | c1
  · exact Or.inl (lt_of_lt_of_le c1 a2)
  · rcases c2 with c2 | c2
    · exact Or.inl (lt_of_le_of_lt a1 c2)
    · exact Or.inr (lt_of_le_of_lt b1 c2)

/-- **Существуют несравнимые пары**: меньшая по размеру модель может быть хуже по качеству, и
    наоборот. Значит выбор между качеством и объёмом — **решение**, а не следствие. -/
theorem no_total_order :
    ∃ (ce1 sz1 ce2 sz2 : ℝ),
      ¬ dominates ce1 sz1 ce2 sz2 ∧ ¬ dominates ce2 sz2 ce1 sz1 := by
  refine ⟨1, 1, 0, 2, ?_, ?_⟩
  · unfold dominates; intro h; obtain ⟨h1, _, _⟩ := h; linarith
  · unfold dominates; intro h; obtain ⟨_, h2, _⟩ := h; linarith

end Hagi.Theory.DeployableFrontier
