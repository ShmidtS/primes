import Mathlib.Tactic

/-!
# Траектории забывания: три различимых класса

Пусть приём длится `T` шагов, `c t d` — CE домена `d` после `t` шагов, `c 0 d` — до приёма.
«Вред» домена — `Δ t d = c t d − c 0 d`. Единственное необъяснённое число во всех A/B
HAGI_v2 — `worst +0.17 nat` при 400 шагах (21zz-X/Z). Траектория `t ↦ Δ t d` на `[0, T]`
относится к одному из трёх классов, и лечение у них разное:

* **Монотонное забывание**: `Δ` не убывает по `t` ⇒ максимум в конце (`Δ T d`);
  лечение — per-domain replay.
* **Переходный процесс**: внутри есть точка выше обоих концов
  (`∃ t ∈ (0, T), max (Δ 0 d) (Δ T d) < Δ t d`); лечение — ничего не делать (heat).
* **Burst**: максимум достигается до конца, но не монотонно; лечение — гашение буфера
  при переключении домена.

Формализованы: импликации «монотонность ⇒ максимум в конце» и «немонотонность при
положительном конце ⇒ внутренняя точка выше конца», а также критерий различения.
-/

namespace Hagi.State.ForgetTrajectory

/-- Монотонное забывание домена `d` на `[0, T]`. -/
def MonotoneForget (c : ℕ → D → ℝ) (T : ℕ) (d : D) : Prop :=
  MonotoneOn (fun t => c t d - c 0 d) (Set.Icc 0 T)

/-- Переходный процесс: внутренняя точка строго выше концов. -/
def Transient (c : ℕ → D → ℝ) (T : ℕ) (d : D) : Prop :=
  ∃ t, 0 < t ∧ t < T ∧ max (c 0 d - c 0 d) (c T d - c 0 d) < c t d - c 0 d

/-- Burst: максимум не в конце. -/
def Burst (c : ℕ → D → ℝ) (T : ℕ) (d : D) : Prop :=
  ∃ t, t < T ∧ c T d - c 0 d < c t d - c 0 d

/-- Монотонное забывание ⇒ максимум вреда в конце шага `T`. -/
theorem monotoneForget_max_at_T (c : ℕ → D → ℝ) (T : ℕ) (d : D)
    (h : MonotoneForget c T d) : ∀ t, t ≤ T → c t d - c 0 d ≤ c T d - c 0 d := by
  intro t ht
  exact h (Set.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩) (Set.mem_Icc.mpr ⟨Nat.zero_le T, le_refl T⟩)
    ht

/-- Положительный вред в конце и отсутствие burst ⇒ монотонный максимум в конце
(то есть для «положительного конца» остаётся различить монотонность и burst). -/
theorem pos_end_not_burst (c : ℕ → D → ℝ) (T : ℕ) (d : D)
    (hT : 0 < c T d - c 0 d) (hnb : ¬ Burst c T d) :
    ∀ t, t ≤ T → c t d - c 0 d ≤ c T d - c 0 d := by
  intro t ht
  by_contra hcon
  apply hnb
  refine ⟨t, ?_, ?_⟩
  · exact lt_of_le_of_ne ht (fun h => hcon (by rw [h] at hcon; linarith))
  · exact lt_of_not_ge hcon

/-- Переходный процесс — не монотонное забывание. -/
theorem transient_not_monotone (c : ℕ → D → ℝ) (T : ℕ) (d : D)
    (h : Transient c T d) : ¬ MonotoneForget c T d := by
  intro hm
  obtain ⟨t, ht0, htT, hlt⟩ := h
  have h1 := hm (Set.mem_Icc.mpr ⟨Nat.zero_le t, Nat.le_of_lt htT⟩)
    (Set.mem_Icc.mpr ⟨Nat.zero_le T, le_refl T⟩) (Nat.le_of_lt htT)
  rw [sub_self] at hlt
  have h2 : c 0 d - c 0 d ≤ c t d - c 0 d :=
    hm (Set.mem_Icc.mpr ⟨Nat.zero_le 0, Nat.zero_le T⟩)
      (Set.mem_Icc.mpr ⟨Nat.zero_le t, Nat.le_of_lt htT⟩) (Nat.zero_le t)
  rw [sub_self] at h2
  have hT : c 0 d - c 0 d ≤ c T d - c 0 d :=
    hm (Set.mem_Icc.mpr ⟨Nat.zero_le 0, Nat.zero_le T⟩)
      (Set.mem_Icc.mpr ⟨Nat.zero_le T, le_refl T⟩) (Nat.zero_le T)
  rw [sub_self] at hT
  rw [max_eq_right hT] at hlt
  linarith

/-- **Ложноположительность метрики «worst за всё время».** Если траектория домена —
переходный процесс (`Transient`) и конечный вред отрицателен (домен в итоге улучшился),
то внутри траектории есть шаг с положительным вредом: метрика `max_t Δ_t` (worst по
времени) сигнализирует о «забывании», которого нет. Именно это произошло в A/B HAGI_v2
(21zz-Z): worst `+0.166` только на шаге 41, к шагу 123 все домены ниже исходного.
Для решения «что лечить» нужен worst по плато, а не по времени. -/
theorem transient_final_neg_has_pos (c : ℕ → D → ℝ) (T : ℕ) (d : D)
    (h : Transient c T d) (hT : c T d - c 0 d < 0) :
    ∃ t, t ≤ T ∧ 0 < c t d - c 0 d := by
  obtain ⟨t, ht0, htT, hlt⟩ := h
  rw [max_lt_iff, sub_self] at hlt
  exact ⟨t, Nat.le_of_lt htT, hlt.1⟩

/-- **Все домены улучшились ⇒ ни один не забывает монотонно.** Если после приёма
каждый домен имеет `Δ_T < 0`, то ни для одного домена траектория не является
монотонным забыванием: монотонность требует `Δ_T ≥ Δ_0 = 0`. Это точное описание
таблицы 21zz-Z (к шагу 123 все девять ниже исходного): положительный worst на
промежуточном шаге не может быть монотонным забыванием. -/
theorem all_improved_no_monotone_forget (c : ℕ → D → ℝ) (T : ℕ)
    (h : ∀ d, c T d - c 0 d < 0) : ∀ d, ¬ MonotoneForget c T d := by
  intro d hd
  have := monotoneForget_max_at_T c T d hd 0 (Nat.zero_le T)
  simp only [sub_self] at this
  linarith [h d]

/-- Для конечного множества доменов: если хотя бы один улучшается строго, а никто
не ухудшается, то суммарный вред отрицателен. -/
theorem sum_neg_of_one_improved_none_worse {D : Type*} [Fintype D] (c : ℕ → D → ℝ) (T : ℕ)
    (hone : ∃ d, c T d - c 0 d < 0) (hnone : ∀ d, c T d - c 0 d ≤ 0) :
    ∑ d, (c T d - c 0 d) < 0 := by
  have h : ∑ d, (c T d - c 0 d) < ∑ d : D, (0 : ℝ) :=
    Finset.sum_lt_sum (fun d _ => hnone d) (by
      obtain ⟨d0, h0⟩ := hone
      exact ⟨d0, Finset.mem_univ d0, h0⟩)
  simpa using h

end Hagi.State.ForgetTrajectory
