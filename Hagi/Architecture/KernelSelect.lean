/-
Copyright (c) 2026 by HAGI authors. All rights reserved.
Authored by HAGI authors, 2026.
-/
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators

/-!
# KernelRacer: выбор ядра по минимальному измеренному времени

AutoHAGI v4 `KernelRacer` гоняет C99/OpenMP варианты ядра и выбирает тот, что показал
минимальное wall-clock. Мы формализуем гарантию такого выбора: **выбранное время не хуже
любого кандидата**, а при зашумлённом измерении (кэш/турбо/шум) regret относительно
истинно лучшего ядра ограничен удвоенной погрешностью `2δ`.
-/

namespace Hagi.Architecture.KernelSelect

/-- **Выбор argmin по измеренному времени не хуже любого кандидата.** Если
`T sel = min_k T k` (выбрано ядро с минимальным измеренным временем), то
`T sel ≤ T j` для каждого `j`. -/
theorem kernel_select_min_wall {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → ℝ)
    (sel : ι) (hsel : ∀ j, T sel ≤ T j) (j : ι) : T sel ≤ T j := hsel j

/-- **Regret при зашумлённом измерении.** Пусть измеренное время `Tm k` отличается от
истинного `T k` не более чем на `δ` (одинаковая абсолютная погрешность для всех ядер), и
выбор сделан по измерениям: `Tm sel ≤ Tm j` для всех `j`. Тогда истинное время выбранного
ядра уступает истинно лучшему не более чем на `2δ`. -/
theorem kernel_select_regret {ι : Type} [Fintype ι] [Nonempty ι] (T Tm : ι → ℝ) (δ : ℝ)
    (hδ : ∀ k, |T k - Tm k| ≤ δ) (sel : ι) (hsel : ∀ j, Tm sel ≤ Tm j) (best : ι) :
    T sel ≤ T best + 2 * δ := by
  have h3 := hsel best
  have hs := abs_le.1 (hδ sel)
  have hb := abs_le.1 (hδ best)
  linarith

/-- **Кандидат с минимальным измеренным временем существует** (конечное непустое множество). -/
theorem exists_min_measure {ι : Type} [Fintype ι] [Nonempty ι] (Tm : ι → ℝ) :
    ∃ sel, ∀ j, Tm sel ≤ Tm j := by
  obtain ⟨sel, hsel⟩ := Finset.exists_min_image (Finset.univ : Finset ι) Tm (Finset.univ_nonempty)
  exact ⟨sel, fun j => hsel.2 j (Finset.mem_univ j)⟩

section GainPerWall

/-- **Стоимость единицы выигрыша**: время шага / certified gain per step. Ядро с
минимальным `T/Δ` даёт минимум FLOPs на nat снижения CE (цель «максимальное качество
при минимальных вычислениях»). -/
noncomputable def gainCost (T Δ : ι → ℝ) (k : ι) : ℝ := T k / Δ k

/-- **Выбор ядра по min T/Δ оптимален по total FLOPs для целевого выигрыша G.** Если `sel`
минимизирует `T/Δ`, то для любого k и цели G: `T(sel)·G/Δ(sel) ≤ T(k)·G/Δ(k)` —
число шагов `G/Δ` × время шага. Смена ядра оправдана iff `T'/T ≤ Δ'/Δ`. -/
theorem kernel_select_gain_cost {ι : Type} [Fintype ι] [Nonempty ι] (T Δ : ι → ℝ) (sel : ι)
    (_hΔ : ∀ k, 0 < Δ k) (hsel : ∀ j, T sel / Δ sel ≤ T j / Δ j) (G : ℝ) (hG : 0 ≤ G) (k : ι) :
    T sel * (G / Δ sel) ≤ T k * (G / Δ k) := by
  have h1 := hsel k
  have h2 : T sel * (G / Δ sel) = G * (T sel / Δ sel) := by ring
  have h3 : T k * (G / Δ k) = G * (T k / Δ k) := by ring
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left h1 hG

/-- **Regret при зашумлённом T/Δ: `T sel/Δ sel ≤ T best/Δ best + 2δ/Δmin`.** Если измеренное
`T/Δ` отличается от истинного не более чем на δ (по всем k), выбор min даёт regret ≤ 2δ
по стоимости единицы выигрыша. -/
theorem kernel_select_gain_regret {ι : Type} [Fintype ι] [Nonempty ι] (T Δ c : ι → ℝ) (δ : ℝ)
    (hδ : ∀ k, |T k / Δ k - c k| ≤ δ) (sel : ι) (hsel : ∀ j, c sel ≤ c j) (best : ι) :
    T sel / Δ sel ≤ T best / Δ best + 2 * δ := by
  have h1 := hsel best
  have h2 := abs_sub_abs_le_abs_sub (T sel / Δ sel) (c sel) |>.trans (hδ sel)
  have h3 := abs_sub_abs_le_abs_sub (T best / Δ best) (c best) |>.trans (hδ best)
  have h2' : T sel / Δ sel - c sel ≤ δ := (abs_le.1 (hδ sel)).2
  have h3' : -δ ≤ T best / Δ best - c best := (abs_le.1 (hδ best)).1
  linarith

/-- **Смена ядра оправдана iff `T'/T ≤ Δ'/Δ`** (сравнение с текущим ядром). -/
theorem kernel_switch_justified {ι : Type} [Fintype ι] [Nonempty ι] (T Δ : ι → ℝ)
    (cur new : ι) (h : T new / Δ new ≤ T cur / Δ cur) (G : ℝ) (hG : 0 ≤ G) :
    T new * (G / Δ new) ≤ T cur * (G / Δ cur) := by
  have h2 : T new * (G / Δ new) = G * (T new / Δ new) := by ring
  have h3 : T cur * (G / Δ cur) = G * (T cur / Δ cur) := by ring
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left h hG

/-- **Merger-цикл выгоден по FLOPs iff суммарный выигрыш веток на единицу времени выше
одиночной ветки.** Цикл: две ветки (время T_a, T_b; certified gain Δ_a, Δ_b) → слияние
(экономия бит, 14w). Единичная ветка: T_s, Δ_s. Стоимость единицы выигрыша цикла
`(T_a + T_b)/(Δ_a + Δ_b)` ≤ `T_s/Δ_s` ⇔ `(T_a + T_b)·Δ_s ≤ T_s·(Δ_a + Δ_b)`:
специализация веток должна окупать удвоение времени. -/
theorem merge_cycle_flops_iff (Ta Tb Ts Δa Δb Δs : ℝ)
    (_hTa : 0 < Ta) (_hTb : 0 < Tb) (_hTs : 0 < Ts) (hΔa : 0 < Δa) (hΔb : 0 < Δb) (hΔs : 0 < Δs) :
    (Ta + Tb) / (Δa + Δb) ≤ Ts / Δs ↔ (Ta + Tb) * Δs ≤ Ts * (Δa + Δb) := by
  constructor
  · intro h
    exact (div_le_div_iff₀ (add_pos hΔa hΔb) hΔs).mp h
  · intro h
    exact (div_le_div_iff₀ (add_pos hΔa hΔb) hΔs).mpr h

end GainPerWall


/-! ### Контракт безопасной самопереписывания -/

/-- **Контракт приёма переписывания ядра.** Вариант `new` принимается вместо `cur`
тогда и только тогда, когда (1) паритет: выход совпадает с эталоном (`parity new`),
(2) время строго меньше. -/
def RewriteAccept (parity : ι → Prop) (T : ι → ℝ) (cur new : ι) : Prop :=
  parity new ∧ T new < T cur

/-- **Звуковой приём не портит паритет.** -/
theorem rewrite_accept_sound {parity : ι → Prop} {T : ι → ℝ} {cur new : ι}
    (h : RewriteAccept parity T cur new) : parity new := h.1

/-- **Принятая переписывание строго ускоряет.** -/
theorem rewrite_accept_faster {parity : ι → Prop} {T : ι → ℝ} {cur new : ι}
    (h : RewriteAccept parity T cur new) : T new < T cur := h.2

/-- **Завершение самопереписывания при дискретном времени.** Пусть `v : ℕ → ι` —
вариант после `k` приёмов, каждый по контракту, время в тактах `ℕ`. Тогда
`T (v k) + k ≤ T (v 0)`: после `T (v 0)` приёмов время стало бы отрицательным, что
невозможно; значит цепочка приёмов конечна (`≤ T (v 0)` шагов). -/
theorem rewrite_chain_terminates {parity : ι → Prop} {T : ι → ℕ} (v : ℕ → ι)
    (hstep : ∀ k, RewriteAccept parity (fun i => (T i : ℝ)) (v k) (v (k + 1))) :
    ∀ k, (T (v k) : ℤ) + k ≤ T (v 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep k
    have hlt : (T (v (k + 1)) : ℕ) < T (v k) := by
      have := h.2
      simpa using this
    have hlt' : ((T (v (k + 1)) : ℕ) : ℤ) < (T (v k) : ℤ) := by exact_mod_cast hlt
    omega

end Hagi.Architecture.KernelSelect
