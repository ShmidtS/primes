import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# AdmissibleFractionCeiling: доля допустимых элементов ограничена средним

Вопрос «какие волокна/адаптеры оставить» требует замера каждой доли. Здесь берётся **верхняя
граница без замера**: если известно только **среднее** выигрыша по всем элементам и порог
допустимости `θ`, то доля элементов выше порога ограничена сверху неравенством Маркова.

* `goodSet g θ` — множество элементов с выигрышем не ниже `θ`.
* `card_good_mul_le` — `|good|·θ ≤ Σ g`: сумма по «хорошим» не меньше `|good|·θ`, а она не
  больше полной суммы.
* `card_good_le` — `|good| ≤ (Σ g)/θ`.
* `fraction_le_mean_over_threshold` — **доля** хороших не больше отношения среднего к порогу:
  `|good|/m ≤ mean/θ`.
* `exists_not_good_of_mean_lt` — если среднее строго ниже порога, то **хотя бы один** элемент
  не проходит: `Σ g < m·θ ⇒ ∃ i, g i < θ`. Именно «хотя бы один», а не «ни одного»: при `m`
  элементах `m−1` могут быть выше порога, и среднее всё равно ниже. Утверждение «ни один» было
  бы ложно, поэтому формулировка ослаблена до верной.

Практическое следствие (числа и отзывы — `docs/PRIORITY-FIXES.md` P2-134, P2-136). Порог берётся
из **локального** закона (`Hagi.Theory.VolumeMDL.local_admissible_iff`), а не из нормировки на
весь корпус: доменно-локальное волокно платит за свои байты целиком, а зарабатывает лишь на
символах своего домена.

> **Прежняя версия этого абзаца отозвана (P2-136).** Там порог `0.00513` считался при
> `N = 1.5·10⁷` (неверный знаменатель: это размер хвостового среза, а не книги) и волокно
> нормировалось на **весь** корпус. При измеренном `N = 1.2152·10⁸` такая нормировка даёт
> `θ = 0.000634`, `mean/θ = 3.33 ≥ 1`, то есть потолок Маркова равен `1` и **ничего не
> ограничивает**. Вывод «по среднему нельзя заключить, сколько волокон проходит» — правильный:
> граница здесь информативна только при локальной нормировке, а она даёт дефицит `138×` на одно
> волокно (`P2-136`), из которого отбор не выводится вовсе — не проходит и одно.

Граница достижима только вырожденно (двухточечное распределение `θ` и `0`), поэтому реальная
доля ниже. `exists_not_good_of_mean_lt` даёт конструктивное следствие: отбор обязателен, но он
не может убрать всё — только `1 − mean/θ` долю в лучшем случае.
-/

namespace Hagi.Theory.AdmissibleFraction

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Множество элементов, выигрыш которых не ниже порога `θ`. -/
noncomputable def goodSet (g : ι → ℝ) (θ : ℝ) : Finset ι := @Finset.filter ι (fun i => θ ≤ g i)
  (fun i => Classical.propDecidable (θ ≤ g i)) univ

/-- Сумма по «хорошим» элементам не меньше `|good|·θ`. -/
theorem card_good_mul_le {g : ι → ℝ} {θ : ℝ} :
    ((goodSet g θ).card : ℝ) * θ ≤ ∑ i ∈ (goodSet g θ), g i := by
  have h : ∀ i ∈ goodSet g θ, θ ≤ g i := by
    intro i hi
    unfold goodSet at hi
    exact (Finset.mem_filter.mp hi).2
  calc ((goodSet g θ).card : ℝ) * θ = ∑ _i ∈ (goodSet g θ), θ := by simp
    _ ≤ ∑ i ∈ (goodSet g θ), g i := Finset.sum_le_sum h

/-- Число «хороших» ограничено сверху отношением полной суммы к порогу (Марков). -/
theorem card_good_le {g : ι → ℝ} {θ : ℝ} (hθ : 0 < θ) (hg : ∀ i, 0 ≤ g i) :
    ((goodSet g θ).card : ℝ) ≤ (∑ i, g i) / θ := by
  have h1 := card_good_mul_le (g := g) (θ := θ)
  have h2 : ∑ i ∈ (goodSet g θ), g i ≤ ∑ i, g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => hg i)
  rw [le_div_iff₀ hθ]
  calc ((goodSet g θ).card : ℝ) * θ ≤ ∑ i ∈ (goodSet g θ), g i := h1
    _ ≤ ∑ i, g i := h2

/-- **Доля** «хороших» не больше отношения среднего к порогу. -/
theorem fraction_le_mean_over_threshold {g : ι → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hg : ∀ i, 0 ≤ g i) (hm : 0 < (Fintype.card ι : ℝ)) :
    ((goodSet g θ).card : ℝ) / (Fintype.card ι : ℝ) ≤
      ((∑ i, g i) / (Fintype.card ι : ℝ)) / θ := by
  have hc := card_good_le (g := g) (θ := θ) hθ hg
  have hme : 0 < (Fintype.card ι : ℝ) := hm
  calc ((goodSet g θ).card : ℝ) / (Fintype.card ι : ℝ)
      ≤ ((∑ i, g i) / θ) / (Fintype.card ι : ℝ) := by
        exact div_le_div_of_nonneg_right hc (le_of_lt hme)
    _ = ((∑ i, g i) / (Fintype.card ι : ℝ)) / θ := by field_simp

/-- Если среднее строго ниже порога, то **хотя бы один** элемент не проходит: отбор обязателен. -/
theorem exists_not_good_of_mean_lt {g : ι → ℝ} {θ : ℝ} (hθ : 0 < θ) (hg : ∀ i, 0 ≤ g i)
    (hm : 0 < (Fintype.card ι : ℝ))
    (hmean : (∑ i, g i) / (Fintype.card ι : ℝ) < θ) : ∃ i, g i < θ := by
  by_contra hall
  push Not at hall
  have hgood : goodSet g θ = (univ : Finset ι) := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i⟩
  have hcard : (goodSet g θ).card = Fintype.card ι := by
    rw [hgood]
    simp
  have hfrac := fraction_le_mean_over_threshold (g := g) (θ := θ) hθ hg hm
  rw [hcard] at hfrac
  have hone : ((Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) = 1 := div_self (ne_of_gt hm)
  rw [hone] at hfrac
  have hlt : (∑ i, g i) / (Fintype.card ι : ℝ) / θ < 1 := by
    rw [div_lt_one hθ]; exact hmean
  linarith

end Hagi.Theory.AdmissibleFraction

