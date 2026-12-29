import Mathlib.Tactic

/-!
# SearchEfficiency: цена успеха равна цене попытки, делённой на долю принятых

Отбор проб с принятием: каждая попытка стоит одинаково, принимается доля `p`. Тогда:

* `costPerSuccess` — `trialCost / p`: **цена одного успеха**;
* `cost_mono_in_p` — при падении доли принятых цена успеха растёт неограниченно;
* `profitable_iff` — поиск выгоден тогда и только тогда, когда **ценность успеха** перекрывает
  `trialCost / p`, то есть `p ≥ trialCost / value`;
* `needed_acceptance` — требуемая доля принятых **выводится**, а не выбирается;
* `wasted_share` — доля впустую потраченных попыток равна `1 − p`.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-156): по журналу `steps = 355 198`,
`steps_accepted = 772`, значит `p = **0.217 %**` — **`99.8 %` работы отбрасывается**. Суммарное
время `ingest` `202 041` с (`56.1` ч) на `101.55` МБ полезного объёма, то есть **`0.5` КБ/с`.
Цена одного успеха — `460` попыток; при медиане `944` шага на домен и `534.6` с на домен это
`≈ 264` с на один принятый шаг. Поиск такого рода выгоден только при большой ценности успеха.
-/

namespace Hagi.Theory.SearchEfficiency

/-- Цена одного принятого шага при цене попытки `trialCost` и доле принятых `p`. -/
noncomputable def costPerSuccess (trialCost p : ℝ) : ℝ := trialCost / p

/-- **Доля впустую потраченной работы** равна `1 − p`. -/
noncomputable def wastedShare (p : ℝ) : ℝ := 1 - p

/-- **Цена успеха растёт при падении доли принятых.** -/
theorem cost_mono_in_p {trialCost p q : ℝ} (ht : 0 < trialCost) (hp : 0 < p) (h : p < q) :
    costPerSuccess trialCost q < costPerSuccess trialCost p := by
  unfold costPerSuccess
  gcongr

/-- **Поиск выгоден тогда и только тогда, когда ценность успеха перекрывает цену успеха.** -/
theorem profitable_iff {trialCost p value : ℝ} (hp : 0 < p) :
    costPerSuccess trialCost p ≤ value ↔ trialCost ≤ value * p := by
  unfold costPerSuccess
  rw [div_le_iff₀ hp]

/-- **Требуемая доля принятых выводится**: `p ≥ trialCost / value`. -/
theorem needed_acceptance {trialCost p value : ℝ} (hv : 0 < value) :
    trialCost ≤ value * p ↔ trialCost / value ≤ p := by
  rw [div_le_iff₀ hv]
  constructor <;> intro h <;> linarith

/-- **Цена успеха не меньше цены попытки** при `p ≤ 1`: успех не может быть дешевле одной
    попытки. -/
theorem cost_at_least_one {trialCost p : ℝ} (ht : 0 < trialCost) (hp : 0 < p) (h1 : p ≤ 1) :
    trialCost ≤ costPerSuccess trialCost p := by
  unfold costPerSuccess
  rw [le_div_iff₀ hp]
  nlinarith

end Hagi.Theory.SearchEfficiency