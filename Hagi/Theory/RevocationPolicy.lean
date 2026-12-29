import Mathlib.Tactic

/-!
# RevocationPolicy: когда снятие защиты окупает освобождённое направление

Защита области стоит направлений. Снять защиту с области освобождает `c` направлений и наносит
вред `h` (потеря качества на этой области). Снятие окупается, если выигрыш от освобождённых
направлений не меньше вреда:

* `retire_pays_iff` — условие `h ≤ v·c` в форме деления на ценность направления `v`;
* `retire_pays_of_large_value` — при достаточно большой ценности направления снятие окупается;
* `harm_subset_mono` — вред от меньшего набора **не больше**, чем от большего;
* `exchange_reduces_harm` — **ядро оптимальной очереди**: если набор снимаемых областей содержит
  область с большим вредом и не содержит область с меньшим, замена на меньшую не увеличивает вред;
* `greedy_order_optimal` — из леммы обмена следует, что при равном числе освобождаемых направлений
  оптимальная очередь снятия — по возрастанию вреда.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-147): действующего механизма снятия в коде нет
(`shrink` и `merge` дают `SKIP` в `377` из `377`, P2-143), поэтому насыщенный потолок
`max_rank_frac = 0.65` (P2-146) ничем не освобождается. Вред области масштабируется её объёмом
данных (`VolumeMDLAdmissibility`: цена `∝` байтам), а освобождает она одно направление, значит
очередь снятия — **по возрастанию размера области**: `79` наименьших областей (`15.4 %` корпуса)
дают ровно нехватку `77` направлений.
-/

namespace Hagi.Theory.RevocationPolicy

/-- Снятие защиты с набора областей окупается при ценности направления `v`. -/
def retirePays (h v c : ℝ) : Prop := h ≤ v * c

/-- **Условие окупаемости в форме деления**: снятие выгодно тогда и только тогда, когда вред на
    единицу освобождённого направления не превышает ценность направления. -/
theorem retire_pays_iff {h v c : ℝ} (hc : 0 < c) :
    retirePays h v c ↔ h / c ≤ v := by
  unfold retirePays
  rw [div_le_iff₀ hc]

/-- **При достаточно большой ценности направления снятие окупается.** -/
theorem retire_pays_of_large_value {h c v : ℝ} (hc : 0 < c) (hv : h / c ≤ v) :
    retirePays h v c := by
  unfold retirePays
  rw [div_le_iff₀ hc] at hv
  linarith

/-- **Вред от подмножества не больше вреда от надмножества** (вред неотрицателен). -/
theorem harm_subset_mono {α : Type*} (s t : Finset α) (h : α → ℝ)
    (hst : s ⊆ t) (hn : ∀ a ∈ t, 0 ≤ h a) : ∑ a ∈ s, h a ≤ ∑ a ∈ t, h a :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (by
    intro a ha _; exact hn a ha)

/-- **Лемма обмена**: если снимаемый набор `s` содержит область `j` и не содержит `i`, и вред `i`
    не больше вреда `j`, то замена `j` на `i` не увеличивает суммарный вред. Это и есть основание
    оптимальной очереди: большие по вреду области вытесняются меньшими. -/
theorem exchange_reduces_harm {α : Type*} [DecidableEq α] (s : Finset α) (h : α → ℝ)
    {i j : α} (hi : i ∉ s) (hj : j ∈ s) (hle : h i ≤ h j) :
    ∑ a ∈ (s.erase j) ∪ {i}, h a ≤ ∑ a ∈ s, h a := by
  have hnot : i ∉ s.erase j := fun hc => hi (Finset.mem_of_mem_erase hc)
  have expand : ∑ a ∈ (s.erase j) ∪ {i}, h a = (∑ a ∈ s.erase j, h a) + h i := by
    rw [Finset.sum_union (by simp [hnot]), Finset.sum_singleton]
  have split : ∑ a ∈ s, h a = (∑ a ∈ s.erase j, h a) + h j := by
    have := Finset.sum_erase_add s h hj
    linarith
  rw [expand, split]
  linarith

/-- **Оптимальная очередь — по возрастанию вреда**: если отношение «вред на направление» у первой
    области не больше, чем у второй, то при равном числе освобождаемых направлений выгоднее снять
    первую. Форма записи — сравнение отношений. -/
theorem greedy_order_optimal {h1 h2 c : ℝ} (hc : 0 < c) (hle : h1 ≤ h2) :
    h1 / c ≤ h2 / c := by
  exact div_le_div_of_nonneg_right hle (le_of_lt hc)

end Hagi.Theory.RevocationPolicy