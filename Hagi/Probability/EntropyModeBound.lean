/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
open Finset Real
namespace Hagi.Probability.EntropyModeBound
/-!
# Энтропия и мода: почему на источнике с положительной энтропией нет точных законов

Символьная ветка HAGI ищет **точные** байтовые законы — предиктор следующего байта
без единой ошибки (гейт `pm["f"] == 0`, P2-95). Здесь доказано, что точное
предсказание возможно только при нулевой энтропии источника, а при полной опоре на
двух и более значениях энтропия строго положительна.

* `entropy_ge_neg_log_mode` — для распределения `p` с модой `m = max_v p_v`
  выполнено `H(p) ≥ −log m`, то есть `m ≥ exp(−H)`. Это количественная связь
  точности лучшего предсказателя с энтропией.
* `entropy_pos_of_two_points` — если `p_v > 0` для всех `v`, `Σ p = 1` и точек
  хотя бы две, то `H(p) > 0`. Следовательно, **детерминированного предсказателя не
  существует**: мода строго меньше единицы.

Связь с измерением (P2-98): на текстовых данных HAGI ни один из 48 признаков не
даёт точного закона, лучшая точность 0.4115. Это согласуется с теорией: у текста
условная энтропия следующего байта положительна (иначе текст был бы
детерминированным), поэтому точных байтовых законов нет ни в одном семействе
признаков. Гейт `f == 0` недостижим в принципе, а не из-за объёма данных.
-/

/-- Энтропия распределения `p` (натуральный логарифм): `H = −Σ p_v · log p_v`. -/
noncomputable def entropy {V : Type*} [Fintype V] (p : V → ℝ) : ℝ := -∑ v, p v * Real.log (p v)

/-- **Энтропия не меньше логарифма обратной моды.** Для распределения `p` с
`Σ p = 1`, `p_v > 0` и модой `m = max_v p_v` выполнено `H(p) ≥ −log m`, то есть
`m ≥ exp(−H)`. Доказательство: `p_v ≤ m` даёт `−log p_v ≥ −log m`, поэтому
`H = Σ p_v·(−log p_v) ≥ Σ p_v·(−log m) = −log m · Σ p_v = −log m`. -/
theorem entropy_ge_neg_log_mode {V : Type*} [Fintype V] [Nonempty V] (p : V → ℝ)
    (hp : ∀ v, 0 < p v) (hsum : ∑ v, p v = 1) :
    -Real.log (Finset.univ.sup' Finset.univ_nonempty p) ≤ entropy p := by
  set m : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  have hent : entropy p = ∑ v, p v * (-Real.log (p v)) := by
    unfold entropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hent]
  have hle : ∀ v, p v * (-Real.log m) ≤ p v * (-Real.log (p v)) := by
    intro v
    have hvm : p v ≤ m := Finset.le_sup' p (Finset.mem_univ v)
    have hlog : Real.log (p v) ≤ Real.log m := Real.log_le_log (hp v) hvm
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hp v))
  have h1 : ∑ v, p v * (-Real.log m) ≤ ∑ v, p v * (-Real.log (p v)) :=
    Finset.sum_le_sum fun v _ => hle v
  have h2 : ∑ v, p v * (-Real.log m) = -Real.log m := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

/-- **Полная опора на ≥2 точках даёт положительную энтропию.** Если `p_v > 0` для
всех `v`, `Σ p = 1` и точек хотя бы две, то `H(p) > 0`: детерминированного
предсказателя не существует. Доказательство: при двух и более положительных
членах каждый `p_v < 1`, поэтому `log p_v < 0`, каждый член `p_v·log p_v < 0`, и
их сумма отрицательна, то есть `H = −Σ p_v·log p_v > 0`. -/
theorem entropy_pos_of_two_points {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : V → ℝ) (hp : ∀ v, 0 < p v) (hsum : ∑ v, p v = 1)
    (h2 : ∃ u w : V, u ≠ w) : 0 < entropy p := by
  have hlt1 : ∀ v, p v < 1 := by
    intro v
    have hne : (Finset.univ.erase v).Nonempty := by
      obtain ⟨u, w, huw⟩ := h2
      by_cases huv : u = v
      · refine ⟨w, Finset.mem_erase.mpr ⟨fun hwv => huw (huv.trans hwv.symm), Finset.mem_univ w⟩⟩
      · exact ⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩⟩
    have hother : 0 < ∑ x ∈ Finset.univ.erase v, p x :=
      Finset.sum_pos (fun x _ => hp x) hne
    have hsplit : p v + ∑ x ∈ Finset.univ.erase v, p x = 1 := by
      rw [add_comm, Finset.sum_erase_add Finset.univ p (Finset.mem_univ v), hsum]
    linarith
  have hterm : ∀ v, p v * Real.log (p v) < 0 := by
    intro v
    have hlog : Real.log (p v) < 0 := Real.log_neg (hp v) (hlt1 v)
    exact mul_neg_of_pos_of_neg (hp v) hlog
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum_neg : ∑ v, p v * Real.log (p v) < 0 :=
    Finset.sum_neg (fun v _ => hterm v) ⟨v₀, Finset.mem_univ v₀⟩
  unfold entropy
  linarith

end Hagi.Probability.EntropyModeBound
