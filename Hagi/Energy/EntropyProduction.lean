/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic


set_option linter.style.header false

/-!
# EntropyProduction: интегральная теорема о флуктуациях и второй закон

Первый модуль термодинамического слоя (§8.8 из
FORMALIZATION_PLAN.md). Порт ядра стохастической
термодинамики — интегральная теорема о флуктуациях Сейферта,
arXiv:2607.13391 Thm 12.9 — как ЧИСТАЯ МАТЕМАТИКА: без посылок
`h_emp_`, без рантайма.

**Физический словарь (конечная версия).** Ансамбль траекторий —
конечный тип `α`; «процесс» и его обращённый по времени «эталон» —
строго положительные функции вероятностной массы
`p p†: α → ℝ`. Производство энтропии траектории
`x` равно

`Σ x = log (p x / p† x) = log (dP/dP†)(x)` (Def 12.8).

**Две теоремы.**

* `ift_normalization` — ИНТЕГРАЛЬНАЯ ТЕОРЕМА о флуктуациях
  (Thm 12.9, первая половина): `E_p[exp(−Σ)] = 1`. Экспоненциальный
  момент производства энтропии с минусом РАВЕН РОВНО единице —
  веса траекторий обращённого процесса перенормируют
  прямую меру. Тождество, а не неравенство.

* `second_law` — ВТОРОЙ ЗАКОН (Thm 12.9, вторая половина):
  `E_p[Σ] ≥ 0`. Среднее производство энтропии неотрицательно
  и выводится из `ift_normalization` через оценку касательной
  `log u ≤ u − 1` (неравенство Йенсена для вогнутого log). Интерпретация
  через неравновесную свободную энергию — `KL = E[W] − ΔF`,
  второй закон как Йенсен — это мост Джарзинского/Крукса
  из arXiv:2607.15682 (там — пространство путей; здесь — оконечная форма).

**Честная граница.** На конечном ансамбле со строго
положительным эталоном это классическое `KL(p ‖ p†) ≥ 0`,
переодетое в одежду теоремы о флуктуациях:
`E_p[Σ] = KL(p ‖ p†)` (см. `entropyProduction`).
Теоремы доказывают экспоненциальное тождество, а не
термодинамическую интерпретацию; соответствие шум SGD ↔
температура резервуара не входит в этот модуль
и не несёт никакого утверждения в Lean.

Источники: arXiv:2607.13391 (Def 12.8, Thm 12.9);
arXiv:2607.15682 (оконечный мост Джарзинского/Крукса);
arXiv:2607.14527 (диссипация ⟹ сходимость — применение
через Ляпунова — дело будущего).
-/

namespace Hagi.Energy

variable {α : Type*} [Fintype α] {p q : α → ℝ}

/-- **Def 12.8 (конечная форма): производство энтропии
траектории.** `Σ x = log (p x / q x)` — логарифм отношения меры
процесса `p` к её обращённому во времени эталону `q`, т.е.
конечная логарифмическая производная Радона–Никодима `log (dP/dP†)`.
Читается только там, где обе плотности положительны (гипотезы
`FluctuationSetup` держат `entropyProduction`
тотальной). -/
noncomputable def entropyProduction (p q : α → ℝ) : α → ℝ :=
    fun x => Real.log (p x / q x)

/-- Гипотезы конечной теоремы о флуктуациях: `p` (прямой
процесс) и `q` (обращённый эталон) — строго положительные
векторы вероятностей на ансамбле траекторий. -/
structure FluctuationSetup (p q : α → ℝ) : Prop where
  /-- прямой процесс суммируется в единицу -/
  hp_sum : ∑ x, p x = 1
  /-- каждая прямая траектория имеет массу -/
  hp_pos : ∀ x, 0 < p x
  /-- обращённый эталон суммируется в единицу -/
  hq_sum : ∑ x, q x = 1
  /-- каждая обращённая траектория имеет массу -/
  hq_pos : ∀ x, 0 < q x

omit [Fintype α] in
theorem exp_neg_entropyProduction (hp : 0 < p x) (hq : 0 < q x) :
    Real.exp (-entropyProduction p q x) = q x / p x := by
  simp only [entropyProduction, Real.exp_neg]
  rw [Real.exp_log (by positivity)]
  field_simp

/-- **Thm 12.9, первая половина — интегральная теорема о
флуктуациях.** Экспоненциальный момент производства энтропии
с МИНУСОМ равен РОВНО единице: `E_p[exp(−Σ)] = 1`. Обращённый вес
каждой траектории `q x / p x` сокращает прямой вес, и обращённый
процесс перенормирует меру.
Тождество, а не неравенство: без аппроксимации. -/
theorem ift_normalization (p q : α → ℝ) (S : FluctuationSetup p q) :
    ∑ x, p x * Real.exp (-entropyProduction p q x) = 1 := by
  have hterm : ∀ x ∈ Finset.univ,
      p x * Real.exp (-entropyProduction p q x) = q x := by
    intro x _
    rw [exp_neg_entropyProduction (S.hp_pos x) (S.hq_pos x), mul_div_cancel₀ _ (S.hp_pos x).ne']
  rw [Finset.sum_congr rfl hterm]
  exact S.hq_sum

/-- **Thm 12.9, вторая половина — второй закон.** Среднее
производство энтропии неотрицательно: `E_p[Σ] ≥ 0`.

Доказательство: касательная к вогнутому `log` в точке `1` оценивает
его сверху, `log u ≤ u − 1`; применённая к обращённому весу
`u = q x / p x = exp(−Σ x)`, она даёт
`−Σ x ≤ exp(−Σ x) − 1` для каждой траектории, а суммирование с
нормировкой IFT `E_p[exp(−Σ)] = 1` даёт
`E_p[−Σ] ≤ 0`. (Это неравенство Йенсена для вогнутого
log; мост к неравновесной свободной энергии
`KL = E[W] − ΔF` из arXiv:2607.15682 — ровно такая форма.) -/
theorem second_law (p q : α → ℝ) (S : FluctuationSetup p q) :
    0 ≤ ∑ x, p x * entropyProduction p q x := by
  set W : α → ℝ := fun x => Real.exp (-entropyProduction p q x)
  have hWpos : ∀ x, 0 < W x := fun x => Real.exp_pos _
  have hift := ift_normalization p q S
  have hlog : ∀ x, -entropyProduction p q x
      ≤ W x - 1 := by
    intro x
    have := Real.log_le_sub_one_of_pos (hWpos x)
    simpa [W] using this
  have hsum : ∑ x, p x * (-entropyProduction p q x)
      ≤ ∑ x, p x * (W x - 1) := by
    exact Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (hlog x) (le_of_lt (S.hp_pos x)))
  have hrewrite : ∑ x, p x * (W x - 1)
      = ∑ x, p x * W x - ∑ x, p x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [hrewrite, hift, S.hp_sum] at hsum
  have hneg : ∑ x, p x * entropyProduction p q x
      = -∑ x, p x * (-entropyProduction p q x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [hneg]
  linarith

end Hagi.Energy
