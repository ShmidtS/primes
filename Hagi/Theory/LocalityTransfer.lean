import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# LocalityTransfer: глобализация не амортизирует локальный компонент, а требует покрытия

`Hagi.Theory.VolumeMDL.locality_penalty` показывает: доменно-локальный компонент требует
выигрыша в `N/n` раз больше, чем «глобальный». Отсюда возникает соблазн «сделать компонент
глобальным» и получить этот множитель даром. Здесь показано, что даром его не получить: средний по
корпусу выигрыш ограничен **покрытием**, а не бухгалтерией.

* `mdlPrice`/`mdlPrice`-порог здесь не переписываются: важно только, что требуется **средний по
  всем символам** выигрыш не ниже `θ`.
* `sum_le_support`: если функция равна нулю вне носителя `S` и не выше `gmax` всюду, то её полная
  сумма не больше `gmax·|S|`.
* `mean_le_support`: среднее по всем элементам не больше `gmax·|S|/|ι|`.
* `support_ge_of_mean_ge` — **основное**: если средний выигрыш не ниже `θ`, то носитель не меньше
  `θ·|ι|/gmax`. То есть порог по среднему превращается в порог по **числу символов, где компонент
  реально помогает**.

Практическое следствие (числа — `docs/PRIORITY-FIXES.md` P2-137). Волокно при своих `13 888`
байтах требует среднего по корпусу выигрыша `θ = 8·ln2·13 888/1.2152·10⁸ = 6.34·10⁻⁴`
ната/символ. Его измеренная польза на своём домене `0.00211`; значит носитель должен покрывать
`θ·N/gmax = 6.34·10⁻⁴·1.2152·10⁸/0.00211 = 3.65·10⁷` символов — это **138 доменов**, а не один.
«Сделать волокно глобальным» означает не переклассифицировать его, а заставить его помогать на
138 доменах — то есть доказать перенос, которого нет.
-/

namespace Hagi.Theory.LocalityTransfer

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Полная сумма функции, равной нулю вне носителя `S` и не выше `gmax`, не больше `gmax·|S|`. -/
theorem sum_le_support {g : ι → ℝ} {S : Finset ι} {gmax : ℝ}
    (hzero : ∀ i, i ∉ S → g i = 0) (hbound : ∀ i, g i ≤ gmax) :
    ∑ i, g i ≤ gmax * (S.card : ℝ) := by
  have hEq : ∑ i ∈ S, g i = ∑ i, g i :=
    Finset.sum_subset (Finset.subset_univ S) (by
      intro x _ hx
      exact hzero x hx)
  rw [← hEq]
  calc ∑ i ∈ S, g i ≤ ∑ _i ∈ S, gmax := Finset.sum_le_sum (fun i _ => hbound i)
    _ = gmax * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Среднее по всем элементам не больше `gmax·|S|/|ι|`. -/
theorem mean_le_support {g : ι → ℝ} {S : Finset ι} {gmax : ℝ}
    (hzero : ∀ i, i ∉ S → g i = 0) (hbound : ∀ i, g i ≤ gmax)
    (hι : 0 < (Fintype.card ι : ℝ)) :
    (∑ i, g i) / (Fintype.card ι : ℝ) ≤ gmax * (S.card : ℝ) / (Fintype.card ι : ℝ) := by
  have h := sum_le_support (g := g) (S := S) (gmax := gmax) hzero hbound
  exact div_le_div_of_nonneg_right h (le_of_lt hι)

/-- **Требование покрытия**: если средний выигрыш не ниже `θ`, то носитель не меньше
    `θ·|ι|/gmax`. Глобальная амортизация невозможна без реального покрытия. -/
theorem support_ge_of_mean_ge {g : ι → ℝ} {S : Finset ι} {gmax θ : ℝ}
    (hzero : ∀ i, i ∉ S → g i = 0) (hbound : ∀ i, g i ≤ gmax) (hgmax : 0 < gmax)
    (hι : 0 < (Fintype.card ι : ℝ)) (hθ : θ ≤ (∑ i, g i) / (Fintype.card ι : ℝ)) :
    θ * (Fintype.card ι : ℝ) / gmax ≤ (S.card : ℝ) := by
  have hmean := mean_le_support (g := g) (S := S) (gmax := gmax) hzero hbound hι
  have hchain : θ ≤ gmax * (S.card : ℝ) / (Fintype.card ι : ℝ) := le_trans hθ hmean
  rw [le_div_iff₀ hι] at hchain
  rw [div_le_iff₀ hgmax]
  nlinarith

end Hagi.Theory.LocalityTransfer
