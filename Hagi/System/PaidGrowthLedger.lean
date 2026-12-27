import Mathlib
/-! Журнал платного роста - форма порога расширения в HAGI_v2 (`hagi/selfdev/unified.py`, блок
`widen_paid`): предложенный прирост `g t` сохраняется, только если его подтверждение `dE t`
проходит порог, иначе он сбрасывается в 0 (неплатный рост откатывается). Три факта: сохранённые
приросты не превосходят предложенные; каждый положительный сохранённый прирост прошёл свой порог;
а если порог пропорционален приросту (`thr t = κ · g t`), суммарный рост не превосходит сумму
подтверждений, делённую на `κ` - объём растёт не больше, чем было оплачено. -/
namespace Hagi.System
open Classical

/-- Сохранённая часть предложенного прироста: `g`, если подтверждение `dE`
прошло порог `thr`, иначе `0`. -/
noncomputable def keptGain (g dE thr : ℝ) : ℝ := if dE ≥ thr then g else 0

/-- Суммарный рост после `n` шагов: сумма сохранённых приростов. -/
noncomputable def totalGrowth (g dE thr : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((List.range n).map (fun t => keptGain (g t) (dE t) (thr t))).sum

theorem keptGain_le (g dE thr : ℝ) (hg : 0 ≤ g) : keptGain g dE thr ≤ g := by
  unfold keptGain
  split
  · exact le_rfl
  · linarith

/-- Рост никогда не больше предложенного. -/
theorem totalGrowth_le_sum (g dE thr : ℕ → ℝ) (n : ℕ) (hg : ∀ t, 0 ≤ g t) :
    totalGrowth g dE thr n ≤ ((List.range n).map g).sum :=
  List.sum_le_sum (fun t _ => keptGain_le _ _ _ (hg t))

/-- Каждая единица роста оплачена: сохранённый шаг прошёл свой порог. -/
theorem kept_implies_paid (g dE thr : ℕ → ℝ) (t : ℕ) (h : 0 < keptGain (g t) (dE t) (thr t)) :
    dE t ≥ thr t := by
  unfold keptGain at h
  split at h
  · assumption
  · linarith

theorem list_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Порог пропорционален приросту: объём растёт не больше, чем было оплачено.
Нужно неотрицательное подтверждение: отрицательное `dE` (рост, который повредил) в зачёт не идёт. -/
theorem totalGrowth_le_totalEvidence (g dE : ℕ → ℝ) (κ : ℝ) (n : ℕ) (hκ : 0 < κ)
    (hg : ∀ t, 0 ≤ g t) (hdE : ∀ t, 0 ≤ dE t) :
    totalGrowth g dE (fun t => κ * g t) n ≤ (∑ t ∈ Finset.range n, dE t) / κ := by
  unfold totalGrowth
  rw [list_sum_range, Finset.sum_div]
  refine Finset.sum_le_sum (fun t _ => ?_)
  unfold keptGain
  split
  · exact (le_div_iff₀' hκ).2 (by simpa using ‹dE t ≥ (fun t => κ * g t) t ›)
  · exact (le_div_iff₀' hκ).2 (by linarith [hdE t])
/-! Недооценённый рост. Цена объёма в HAGI_v2 - это `numel` весов, а веса занимают 87 KB из
26.1 MB модели (P2-21): истинная цена хранимой модели примерно в 300 раз выше учтённой.
`underpriced_admits_r_times_more`: при том же подтверждении недооценённый тест пропускает
прирост в `r` раз больше, чем тест по истинной цене. `true_price_bound_smaller`: оценка, которую
dанное подтверждение даёт сохранённому приросту, при истинной цене меньше в `r` раз. -/

theorem underpriced_admits_r_times_more (dE κ r g : ℝ) (hκ : 0 < κ) (hr : 1 ≤ r)
    (hg : 0 ≤ g) (htrue : r * κ * g ≤ dE) :
    keptGain (r * g) dE (κ * (r * g)) = r * g := by
  unfold keptGain
  split
  · rfl
  · have : κ * (r * g) = r * κ * g := by ring
    linarith
/-- Подтверждение `dE ≥ 0` ограничивает сохранённый прирост величиной `dE / κ` при учтённой цене
и `dE / (r·κ)` при истинной; вторая оценка меньше. -/
theorem true_price_bound_smaller (dE κ r : ℝ) (hκ : 0 < κ) (hr : 1 ≤ r) (hdE : 0 ≤ dE) :
    dE / (r * κ) ≤ dE / κ := by
  have hpos : 0 < r * κ := by nlinarith
  rw [div_le_div_iff₀ hpos hκ]
  nlinarith [mul_nonneg hdE (sub_nonneg.mpr hr)]

/-!
## Что заполняет файл модели (P2-21.2, закрыт кодовым агентом иначе, чем предлагалось)

Мой P2-21.2 винил текстовый протокол pickle (~3.3 KB на объект) и предлагал бинарный протокол
или один слитый тензор, "до 3.5 MB". HAGI_v2 ec2d048 нашёл настоящий источник: `law_registry` -
84 записи, все опровергнуты, каждая несёт 256 свидетелей по ~160 байт (41 KB на запись; 3.5 MB =
72 % от unified.pt). Свидетели опровергнутых законов теперь хранятся усечёнными до
`LAW_EVIDENCE_REFUTED = 16` (unified.py:149, 3237): unified.pt 6.21 -> 2.51 MB (-60 %), pickle
4.16 -> 0.46 MB; записи и веса после загрузки равны. Рычагом было СОДЕРЖИМОЕ, а не кодировка.
`evidence_trim_keeps_head`: усечение списка свидетельств до `k >= 1` сохраняет его головного
свидетеля. `evidence_trim_length`: хранимое подтверждение ограничено `k`. Что именно усечение
сохраняет для самого опровержения, зависит от того, какой свидетель несёт контрпример - здесь
не утверждается. -/

/-- Опровергнутому закону нужен ОДИН контрпример, чтобы оставаться опровергнутым. Усечение его
списка свидетельств до первых `k` сохраняет головного свидетеля при любом `k ≥ 1` и ограничивает
хранимое подтверждение `k` записями - именно этот рычаг стоимости применён в HAGI_v2
(LAW_EVIDENCE_REFUTED = 16 вместо 256; свидетели опровергнутых законов были 72 % от unified.pt).
Теорема говорит, что усечение сохраняет и что оно ограничивает; она не говорит, что головной
свидетель - это и есть контрпример. -/
theorem evidence_trim_keeps_head {α : Type*} (e : List α) (k : ℕ) (hk : 1 ≤ k) :
    (e.take k).head? = e.head? := by
  cases e with
  | nil => simp
  | cons a t => cases k with
    | zero => simp at hk
    | succ k => simp
theorem evidence_trim_length {α : Type*} (e : List α) (k : ℕ) :
    (e.take k).length ≤ k := List.length_take_le k e

/-- **При нулевой цене параметров порог приёма не зависит от размера.** Порог
`thr = g₀ + lam·P` (минимальный выигрыш плюс цена параметров), подтверждение —
чистый выигрыш `g − g₀`. При `lam = 0` приём равносилен `2·g₀ ≤ g` при любом
числе параметров `P`. Следствие: волокно на 3472 параметров и блок на миллион
проходят один и тот же тест (при `g > 0`; P2-63: у волокна цена нулевая, банк 216 → 235). -/
theorem zero_price_admit_iff {g g₀ P : ℝ} (hg : 0 < g) :
    keptGain g (g - g₀) (g₀ + 0 * P) = g ↔ 2 * g₀ ≤ g := by
  unfold keptGain
  constructor
  · intro h
    split at h
    · linarith
    · linarith
  · intro h
    split
    · rfl
    · linarith

/-- **С положительной ценой приём ограничивает цену сверху.** Если волокно
принято при цене `lam·P`, то `lam·P ≤ g − 2·g₀`: цена параметров не превосходит
чистого выигрыша за вычетом ещё одного минимального выигрыша. При `g₀ > 0`
случай `g = 0` исключён посылкой `0 < g` (минимальный выигрыш не нужен): нулевой выигрыш даёт `keptGain = 0 = g`
и при отказе порога. -/
theorem paid_admit_le {g g₀ lam P : ℝ} (hg : 0 < g)
    (h : keptGain g (g - g₀) (g₀ + lam * P) = g) : lam * P ≤ g - 2 * g₀ := by
  unfold keptGain at h
  split at h
  · linarith
  · linarith

end Hagi.System
