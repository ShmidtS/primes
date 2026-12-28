/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic

/-!
# PathNoiseAggregate — агрегат расхождений путей: среднее суммы модулей

Модуль обобщает `Hagi.Cert.PathNoise` со скалярной границы `2δ` на
агрегат по произвольному непустому `Finset` позиций с независимыми
профилями `δb` (base) и `δc` (cand). Это чистая теория: ни одно число
здесь не является измерением.

## Что считается валидным агрегатом

Валидный агрегат — **среднее суммы модулей** расхождений двух
измерений: если для каждой позиции `|bl − bg| ≤ δb` и `|cl − cg| ≤ δc`,
то средний выигрыш `meanGain` переносится с границей
`(∑ i ∈ S, (δb i + δc i)) / |S|`.

## Почему не максимум и не signed-среднее

* **Максимум даёт вакуумный сертификат при редких больших выбросах:**
  если хотя бы одна позиция строго меньше максимума, среднее строго
  меньше максимума (`mean_lt_of_strict_max`), то есть граница «по
  максимуму» систематически завышает расхождение и запас `τ + max`
  уходит в отрицательную зону.
* **Signed-среднее недействительно:** смещения разных знаков
  взаимно уничтожаются в среднем, а выигрыш при этом растёт
  (`signed_mean_mismatch_invalid`).
* Константа `2` в скалярной границе точна (`mean_gain_bound_tight`).

## Чего модуль НЕ утверждает

Теорема **не** утверждает, что измеренное среднее является
равномерной границей для каждой позиции. `δb`, `δc` — **посылки**:
равномерные границы `|live − gate| ≤ δ` должны быть предъявлены
отдельно, и именно они, а не среднее наблюдаемое расхождение, входят
в условие сертификации.
-/

namespace Hagi.Cert.PathNoiseAggregate

/-- Средний выигрыш (снижение потери) по непустому множеству позиций
`S`: среднее разности `f − g` по `S`. -/
noncomputable def meanGain {ι : Type} (S : Finset ι) (f g : ι → ℝ) : ℝ :=
  (∑ i ∈ S, (f i - g i)) / (S.card : ℝ)

/-! ## Перенос ошибки с путей на средний выигрыш -/

/-- Граница ошибки агрегата: для непустого `S`, если каждое из двух
измерений расходитcя между путями не более чем на свой профиль `δb` / `δc`,
то средние выигрыши расходятся не более чем на среднее суммы профилей.

Здесь `δb`, `δc` — равномерные границы на расхождение путей (посылки),
а не средние наблюдаемых расхождений. -/
theorem mean_gain_error_bound {ι : Type} {S : Finset ι} (hS : S.Nonempty)
    {bl bg cl cg δb δc : ι → ℝ}
    (hb : ∀ i ∈ S, |bl i - bg i| ≤ δb i) (hc : ∀ i ∈ S, |cl i - cg i| ≤ δc i) :
    |meanGain S bl cl - meanGain S bg cg|
      ≤ (∑ i ∈ S, (δb i + δc i)) / (S.card : ℝ) := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hnum : |∑ i ∈ S, ((bl i - cl i) - (bg i - cg i))|
      ≤ ∑ i ∈ S, (δb i + δc i) := by
    calc
      |∑ i ∈ S, ((bl i - cl i) - (bg i - cg i))|
          ≤ ∑ i ∈ S, |(bl i - cl i) - (bg i - cg i)| :=
        Finset.abs_sum_le_sum_abs _ S
      _ ≤ ∑ i ∈ S, (δb i + δc i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hrew : (bl i - cl i) - (bg i - cg i) = (bl i - bg i) - (cl i - cg i) := by
          ring
        rw [hrew]
        calc
          |bl i - bg i - (cl i - cg i)| ≤ |bl i - bg i| + |cl i - cg i| := abs_sub _ _
          _ ≤ δb i + δc i := add_le_add (hb i hi) (hc i hi)
  have heq : meanGain S bl cl - meanGain S bg cg
      = (∑ i ∈ S, ((bl i - cl i) - (bg i - cg i))) / (S.card : ℝ) := by
    unfold meanGain
    rw [← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
  rw [heq, abs_div, abs_of_pos hcard]
  exact div_le_div_of_nonneg_right hnum hcard.le

/-- Граница `mean_gain_error_bound` точна: для непустого `S` и
неотрицательных `δ` существуют четыре профиля потерь, удовлетворяющие
обеим границам с профилем `δ`, для которых разность средних выигрышей
равна в точности удвоенному среднему `δ`.

Явный свидетель: `bg = cg = 0`, `bl = δ`, `cl = −δ`. -/
theorem mean_gain_bound_tight {ι : Type} {S : Finset ι} (_hS : S.Nonempty)
    {δ : ι → ℝ} (hδ : ∀ i ∈ S, 0 ≤ δ i) :
    ∃ bl bg cl cg : ι → ℝ,
      (∀ i ∈ S, |bl i - bg i| ≤ δ i) ∧
      (∀ i ∈ S, |cl i - cg i| ≤ δ i) ∧
      meanGain S bl cl - meanGain S bg cg = 2 * (∑ i ∈ S, δ i) / (S.card : ℝ) := by
  have hsum : ∑ i ∈ S, (δ i - -δ i) = 2 * ∑ i ∈ S, δ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨δ, 0, fun i => -δ i, 0, ?_, ?_, ?_⟩
  · intro i hi
    simpa using (abs_of_nonneg (hδ i hi)).le
  · intro i hi
    simpa using (abs_of_nonneg (hδ i hi)).le
  · unfold meanGain
    simp only [Pi.zero_apply, sub_zero, Finset.sum_const_zero, zero_div, sub_zero]
    rw [hsum]

/-! ## Недействительность signed-среднего -/

/-- Signed-среднее смещений недействительно как граница: при любом
`d > 0` существуют две позиции, для которых каждое смещение не
превосходит `2d`, signed-среднее смещения base равно нулю (смещения
разных знаков взаимно уничтожаются), а средний выигрыш отличается на
`d`.

Явный свидетель: `bg = cg = 0`, `bl 0 = d`, `bl 1 = −d`,
`cl 0 = 0`, `cl 1 = −2d`. -/
theorem signed_mean_mismatch_invalid (d : ℝ) (hd : 0 < d) :
    ∃ bl bg cl cg : Fin 2 → ℝ,
      (∀ i, |bl i - bg i| ≤ 2 * d) ∧
      (∀ i, |cl i - cg i| ≤ 2 * d) ∧
      meanGain Finset.univ bl bg = 0 ∧
      meanGain Finset.univ bl cl - meanGain Finset.univ bg cg = d := by
  have hd0 : 0 ≤ d := le_of_lt hd
  refine ⟨fun i => if i = 0 then d else -d, 0,
    fun i => if i = 0 then 0 else -2 * d, 0, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    all_goals simp [abs_of_nonneg hd0]
    all_goals linarith
  · intro i
    fin_cases i
    all_goals simp [abs_of_nonneg hd0]
    linarith
  · unfold meanGain
    simp [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
  · unfold meanGain
    simp [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]

/-! ## Слабость границы по максимуму -/

/-- Среднее строго меньше максимума, если хотя бы одна позиция строго
меньше: граница «по максимуму» завышает среднее расхождение при редких
больших выбросах, и сертификат `τ + max` становится вакуумным. -/
theorem mean_lt_of_strict_max {ι : Type} {S : Finset ι} (hS : S.Nonempty)
    {δ : ι → ℝ} {M : ℝ} (hle : ∀ i ∈ S, δ i ≤ M) (hlt : ∃ i ∈ S, δ i < M) :
    (∑ i ∈ S, δ i) / (S.card : ℝ) < M := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hsum : (∑ i ∈ S, δ i) < M * (S.card : ℝ) := by
    calc
      (∑ i ∈ S, δ i) < ∑ i ∈ S, M := Finset.sum_lt_sum hle hlt
      _ = M * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [div_lt_iff₀ hcard]
  exact hsum

/-! ## Главный результат: сертификат со запасом по агрегату -/

/-- Сертификат переносится на live-path с запасом по агрегату: если
наблюдаемый на gate-path средний выигрыш не меньше `τ` плюс среднее
суммы профилей расхождения, то на live-path средний выигрыш не меньше `τ`.
Здесь `δb`, `δc` — равномерные границы на расхождение путей (посылки),
а не измеренные средние расхождения. -/
theorem mean_reported_certified {ι : Type} {S : Finset ι} (hS : S.Nonempty)
    {τ : ℝ} {bl bg cl cg δb δc : ι → ℝ}
    (hb : ∀ i ∈ S, |bl i - bg i| ≤ δb i) (hc : ∀ i ∈ S, |cl i - cg i| ≤ δc i)
    (hmargin : τ + (∑ i ∈ S, (δb i + δc i)) / (S.card : ℝ) ≤ meanGain S bg cg) :
    τ ≤ meanGain S bl cl := by
  have herr := mean_gain_error_bound hS hb hc
  have hlow := (abs_le.mp herr).1
  linarith

end Hagi.Cert.PathNoiseAggregate
