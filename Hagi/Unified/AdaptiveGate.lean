/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Math.Info.InfoCore

/-!
# AdaptiveGate — адаптивный гейт ExactBypass по условной энтропии (P1.2)

Фиксированный порог `CP > 0.82` — прокси; корректный критерий тот же, но по
**вкладу контекста**: пусть в контексте `c` эмпирический (trie) закон даёт
распределение `q_c`, параметрическая модель — `p_c`. Модель платит `CE(q_c, p_c)`,
точный закон — `H(q_c) + τ` (энтропия + цена извлечения и проверки). Разница
`CE(q_c,p_c) − H(q_c) = KL(q_c‖p_c)` (тождество `klDef_eq_ceDef_sub`), поэтому

    байпас выгоден ⟺ KL(q_c ‖ p_c) > τ.

* `bypass_gate_iff` — точный критерий: `CE > H + τ ↔ KL > τ`.
* `gateGain` — ожидаемый выигрыш гейта, выбирающего множество контекстов `S`:
  `Σ_{c∈S} w_c·(KL_c − τ)`.
* `gateGain_le_positive_part` — никакой выбор `S` не бьёт сумму положительных частей.
* `threshold_set_gain_eq` — пороговое множество `S* = {c : KL_c > τ}` достигает
  этого максимума: **адаптивный порог по KL оптимален** среди всех гейтов.

В этом и разница с фиксированным `CP`: порог по CP ровно один на всех, а порог по KL
приплачивает τ только там, где точный закон реально обгоняет модель.
-/

namespace Hagi.Unified.AdaptiveGate

open Finset

/-- **Точный критерий гейта**: выигрыш байпаса в контексте `(q,p)` равен
    `KL(q‖p) − τ`; байпас выгоден ⟺ `KL > τ`. -/
theorem bypass_gate_iff {V : Type*} [Fintype V] (q p : V → ℝ)
    (hp : ∀ v, 0 < p v) (τ : ℝ) :
    Hagi.Prelude.ceDef q p > Hagi.Prelude.ceDef q q + τ
      ↔ Hagi.Prelude.klDef q p > τ := by
  have h := Hagi.Prelude.klDef_eq_ceDef_sub q p (fun v => (hp v).ne')
  constructor <;> intro hc <;> linarith

/-- **Ожидаемый выигрыш гейта**: множество контекстов `S`, веса `w`, разрывы `KL`,
    цена байпаса `τ`. -/
noncomputable def gateGain {C : Type*} [Fintype C] (w kl : C → ℝ) (τ : ℝ)
    (S : Finset C) : ℝ :=
  ∑ c ∈ S, w c * (kl c - τ)

/-- **Никакой гейт не бьёт сумму положительных частей.** -/
theorem gateGain_le_positive_part {C : Type*} [Fintype C] (w kl : C → ℝ)
    (τ : ℝ) (S : Finset C) :
    gateGain w kl τ S ≤ ∑ c ∈ Finset.univ, max 0 (w c * (kl c - τ)) := by
  unfold gateGain
  calc ∑ c ∈ S, w c * (kl c - τ)
      ≤ ∑ c ∈ S, max 0 (w c * (kl c - τ)) := by
        exact Finset.sum_le_sum (fun c _ => le_max_right _ _)
    _ ≤ ∑ c ∈ Finset.univ, max 0 (w c * (kl c - τ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => le_max_left _ _)

/-- **Пороговое множество `S* = {c : τ < kl c}` достигает максимума** —
    адаптивный гейт по KL оптимален среди всех гейтов. -/
theorem threshold_set_gain_eq {C : Type*} [Fintype C] (w kl : C → ℝ)
    (hw : ∀ c, 0 ≤ w c) (τ : ℝ) :
    gateGain w kl τ (Finset.univ.filter (fun c => τ < kl c))
      = ∑ c ∈ Finset.univ, max 0 (w c * (kl c - τ)) := by
  unfold gateGain
  -- разложим univ на filter и его дополнение
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset C))
    (p := fun c => τ < kl c) (f := fun c => max 0 (w c * (kl c - τ)))
  rw [← hsplit]
  have hzero : ∑ c ∈ Finset.univ.filter (fun c => ¬ τ < kl c),
      max 0 (w c * (kl c - τ)) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    simp only [Finset.mem_filter] at hc
    have hle : kl c - τ ≤ 0 := by linarith [hc.2]
    have : w c * (kl c - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw c) hle
    exact max_eq_left this
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Finset.mem_filter] at hc
  have hpos : 0 < kl c - τ := by linarith [hc.2]
  have hw0 : 0 ≤ w c := hw c
  have : 0 ≤ w c * (kl c - τ) := mul_nonneg hw0 hpos.le
  exact (max_eq_right this).symm

/-- **Выигрыш оптимального гейта неотрицателен**: `Σ_c max 0 (w_c (KL_c − τ)) ≥ 0`. -/
theorem optimal_gate_gain_nonneg {C : Type*} [Fintype C] (w kl : C → ℝ) (τ : ℝ) :
    0 ≤ ∑ c ∈ Finset.univ, max 0 (w c * (kl c - τ)) :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- **Сравнение с фиксированным CP-гейтом**: если какой-то гейт `S` включается
    там, где `KL_c ≤ τ`, его вклад не больше оптимального; если же он, наоборот,
    пропускает контексты с `KL_c > τ`, он теряет положительный вклад. -/
theorem gate_not_better_than_threshold {C : Type*} [Fintype C] (w kl : C → ℝ)
    (hw : ∀ c, 0 ≤ w c) (τ : ℝ) (S : Finset C) :
    gateGain w kl τ S
      ≤ gateGain w kl τ (Finset.univ.filter (fun c => τ < kl c)) := by
  have h := gateGain_le_positive_part w kl τ S
  rw [← threshold_set_gain_eq w kl hw τ] at h
  exact h

end Hagi.Unified.AdaptiveGate
