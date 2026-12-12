/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.EnergyReasoning.Pseudolikelihood.Mixing
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# LawSpace: пространство законов, семантическая эквивалентность и различимость

Пространство законов `L` (конечное), данные — предсказания `obs L i` закона `L`
на входе `i`. Закон — не описание (программа), а отображение: два описания
эквивалентны, когда совпадают на всём домене. Постerior `w : L → ℝ` над
описаниями; после схлопывания классов — над законами.

* `lawEquiv` — семантическая эквивалентность (`∀ i, obs · i` равны); отношение
  эквивалентности; классов (законов) не больше, чем описаний.
* `lawClass` — класс описания; классы либо совпадают, либо не пересекаются.
* `law_distinct_on_input` — если законы различаются на `i`, то ответ на `i`
  исключает хотя бы одного из них.
* `collapsed_posterior_unique` — если весь носитель posterior семантически
  эквивалентен, то posterior над классами — точечная масса.
* `active_query_zero_info` — тогда любой запрос не даёт информации о законе.
-/

open Finset Set

namespace Hagi.Model

variable {L ι α : Type} [Fintype L] [Fintype ι] [DecidableEq L] [DecidableEq α]


/-- Семантическая эквивалентность законов: одинаковые предсказания на всём домене. -/
def lawEquiv (obs : L → ι → α) : L → L → Prop :=
  fun L₁ L₂ => ∀ i, obs L₁ i = obs L₂ i

/-- Семантическая эквивалентность — отношение эквивалентности. -/
instance lawEquiv_decidableRel (obs : L → ι → α) : DecidableRel (lawEquiv obs) :=
  fun _ _ => Fintype.decidableForallFintype

theorem lawEquiv_equivalence (obs : L → ι → α) : Equivalence (lawEquiv obs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ i; rfl
  · intro L₁ L₂ h i; exact (h i).symm
  · intro L₁ L₂ L₃ h₁ h₂ i; exact (h₁ i).trans (h₂ i)

/-- Закон = класс эквивалентности описаний. -/
def lawSetoid (obs : L → ι → α) : Setoid L := ⟨lawEquiv obs, lawEquiv_equivalence obs⟩

instance lawSetoid_fintype (obs : L → ι → α) : Fintype (Quotient (lawSetoid obs)) :=
  @Quotient.fintype L _ (lawSetoid obs) (fun a b => lawEquiv_decidableRel obs a b)

/-- Законов (классов) не больше, чем описаний. -/
theorem law_quotient_card_le (obs : L → ι → α) :
    Fintype.card (Quotient (lawSetoid obs)) ≤ Fintype.card L :=
  Fintype.card_le_of_surjective (Quotient.mk (lawSetoid obs)) Quotient.mk_surjective

/-- Сигнатура закона — его предсказания; постоянна на классе. -/
def lawSignature (obs : L → ι → α) (L₁ : L) : ι → α := obs L₁

theorem lawSignature_const_on_class (obs : L → ι → α) {L₁ L₂ : L}
    (h : lawEquiv obs L₁ L₂) : lawSignature obs L₁ = lawSignature obs L₂ := funext h

/-- Класс описания `L₁` — множество описаний того же закона. -/
def lawClass (obs : L → ι → α) (L₁ : L) : Set L :=
  { L₂ | lawEquiv obs L₁ L₂ }

theorem mem_lawClass_iff (obs : L → ι → α) (L₁ L₂ : L) :
    L₂ ∈ lawClass obs L₁ ↔ lawEquiv obs L₁ L₂ := Iff.rfl

/-- Классы — разбиение: классы либо совпадают, либо не пересекаются. -/
theorem lawClass_eq_or_disjoint (obs : L → ι → α) (L₁ L₂ : L) :
    lawClass obs L₁ = lawClass obs L₂ ∨ Disjoint (lawClass obs L₁) (lawClass obs L₂) := by
  by_cases h : lawEquiv obs L₁ L₂
  · left
    ext L₃
    exact ⟨fun h₃ i => ((h i).symm.trans (h₃ i)), fun h₃ i => ((h i).trans (h₃ i))⟩
  · right
    exact Set.disjoint_left.2 fun a ha hb =>
    h (fun i => ((mem_lawClass_iff obs L₁ a).1 ha i).trans
      (((mem_lawClass_iff obs L₂ a).1 hb i).symm))

/-- **Различимость.** Если законы различаются на входе `i`, то наблюдение ответа
`obs L₁ i` на `i` исключает `L₂` (и наоборот). Формально: множества описаний,
дающих тот же ответ, что `L₁`, не содержат `L₂`. -/
theorem law_distinct_on_input (obs : L → ι → α) (L₁ L₂ : L) (i : ι)
    (h : obs L₁ i ≠ obs L₂ i) : L₂ ∉ lawClass obs L₁ := by
  intro hc
  exact h (((mem_lawClass_iff obs L₁ L₂).1 hc) i)

/-- **Схлопывание.** Posterior `w` по описаниям; если весь его носитель лежит
в одном классе, то posterior по классам — точечная масса на этом классе. -/
theorem collapsed_posterior_unique (obs : L → ι → α) (w : L → ℝ)
    (hsupp : ∀ L₁ L₂, 0 < w L₁ → 0 < w L₂ → lawEquiv obs L₁ L₂) (L₀ : L) (h₀ : 0 < w L₀) :
    ∀ L₁, 0 < w L₁ → L₁ = L₀ ∨ Quotient.mk (lawSetoid obs) L₁ = Quotient.mk (lawSetoid obs) L₀ := by
  intro L₁ h₁
  right
  exact Quotient.eq.2 (hsupp L₁ L₀ h₁ h₀)

/-- **Активный запрос после схлопывания бесполезен.** Если весь носитель — один
закон, то любой вход `i` даёт один и тот же ответ на всём носителе: запрос не
различает гипотез, информация о законе нулевая. -/
theorem active_query_zero_info (obs : L → ι → α) (w : L → ℝ)
    (hsupp : ∀ L₁ L₂, 0 < w L₁ → 0 < w L₂ → lawEquiv obs L₁ L₂) (i : ι)
    (L₁ L₂ : L) (h₁ : 0 < w L₁) (h₂ : 0 < w L₂) : obs L₁ i = obs L₂ i :=
  hsupp L₁ L₂ h₁ h₂ i

/-- **Запрос различает.** Пока в носителе есть закон, расходящийся с `L₂` на `i`,
ответ `obs L₂ i` на `i` обнуляет (правдоподобие) всякое описание с иным ответом. -/
theorem query_eliminating (obs : L → ι → α) (L₁ L₂ : L) (i : ι) (h : obs L₁ i ≠ obs L₂ i) :
    ¬ lawEquiv obs L₁ L₂ := fun hE => h (hE i)

end Hagi.Model
