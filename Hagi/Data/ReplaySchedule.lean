/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# ReplaySchedule — расписание повторов старых доменов и возраст домена

`_interleave_replay` (selfdev/unified.py): доля повторов `ρ` старых доменов
чередуется с новым. Модель: каждый `p = 1/ρ`-й блок — повтор, домены идут
по кругу по `D`.

* `schedule_at` — в периоде `k` домен `d` повторяется в блоке `k·p·D + d·p`.
* `schedule_hits_window` — возраст домена ≤ `2·p·D` блоков: в любом окне этой
  длины есть повтор каждого домена. Забывание контролируется audit-ledger'ом
  (`continual_forgetting_bound`), здесь — только частота повторов.

Литература: Evron et al. 2025 (arXiv 2504.04579) — случайный порядок задач
с повторениями даёт универсальную скорость забывания
`O(min(T^{-1/4}, (d-r)/T))`; детерминированный round-robin здесь — его
конструктивный аналог с гарантированным возрастом. Zheng et al. 2026
(arXiv 2610.31551) — перезапуск затухания lr на границах задач усиливает
распространение старых возмущений: свежий оптимизатор на домен
(optimal_lm.py) относится к тому же классу расписаний.
Replay × repair (`_repair_forgetting`, `REPLAY_FRAC`): `ForgetModel` — the
forgetting `f` grows by at most `δ` per step and every replay hit (`t % p = 0`)
brings it back to `f₀`; `replay_repair_bounded`: `f t ≤ f₀ + p·δ` for all `t`.
This is the bridge ReplaySchedule × RepairLoop × ContinualForgetting: bounded
forgetting is a theorem as soon as the repair gate holds at the hits.
-/

namespace Hagi.Data.ReplaySchedule

/-- Round-robin повторов: каждый `p`-й блок — повтор, домены идут по кругу по `D`. -/
noncomputable def schedule (p D : ℕ) (t : ℕ) : ℕ := (t / p) % D
/-- В периоде `k` домен `d` повторяется в блоке `k·p·D + d·p`. -/
theorem schedule_at (p D k d : ℕ) (hp : 0 < p) (hd : d < D) :
    schedule p D (k * (p * D) + d * p) = d := by
  unfold schedule
  have heq : k * (p * D) + d * p = (k * D + d) * p := by ring
  rw [heq, Nat.mul_div_cancel _ hp, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
/-- Возраст домена: в любом окне длины `2·p·D` есть повтор домена `d`. -/
theorem schedule_hits_window (p D : ℕ) (hp : 0 < p) (hD : 0 < D) (d : ℕ) (hd : d < D)
    (t : ℕ) : ∃ s, t ≤ s ∧ s < t + 2 * p * D ∧ schedule p D s = d := by
  have hpos : 0 < p * D := mul_pos hp hD
  have hlt : t % (p * D) < p * D := Nat.mod_lt _ hpos
  have hd' : d * p < p * D := by rw [mul_comm p]; exact Nat.mul_lt_mul_of_pos_right hd hp
  have hq := Nat.div_add_mod t (p * D)
  have h1 : (t / (p * D) + 1) * (p * D) = t / (p * D) * (p * D) + p * D := by ring
  have h2 : t / (p * D) * (p * D) = t - t % (p * D) := by
    have hq' := Nat.div_add_mod t (p * D)
    rw [mul_comm]; omega
  have hlo : t ≤ (t / (p * D) + 1) * (p * D) + d * p := by rw [h1, h2]; omega
  have hhi : (t / (p * D) + 1) * (p * D) + d * p < t + 2 * p * D := by
    rw [h1, h2]
    have : 2 * p * D = p * D + p * D := by ring
    rw [this]
    omega
  exact ⟨(t / (p * D) + 1) * (p * D) + d * p, hlo, hhi, schedule_at p D _ d hp hd⟩

/-- Забывание `f : ℕ → ℝ` (CE старого домена): за шаг без ремонта растёт не
более чем на `δ`; в моменты попадания replay (`t % p = 0`, `t > 0`) ремонт
возвращает `f t ≤ f₀`. -/
structure ForgetModel (p : ℕ) (f : ℕ → ℝ) (f₀ δ : ℝ) : Prop where
  step : ∀ t, f (t + 1) ≤ f t + δ
  repair : ∀ t, 0 < t → t % p = 0 → f t ≤ f₀
/-- Replay + repair ограничивают забывание: `f t ≤ f₀ + p·δ` для всех `t`. -/
theorem replay_repair_bounded (p : ℕ) (hp : 0 < p) (f : ℕ → ℝ) (f₀ δ : ℝ)
    (h : ForgetModel p f f₀ δ) (ht0 : f 0 ≤ f₀) (hδ : 0 ≤ δ) (t : ℕ) :
    f t ≤ f₀ + p * δ := by
  -- индукция по блокам длины p
  have key : ∀ n r : ℕ, r < p → f (n * p + r) ≤ f₀ + r * δ := by
    -- общий факт: r шагов от точки s с f s ≤ B дают f (s + r) ≤ B + r·δ
    have climb : ∀ (s r : ℕ) (B : ℝ), f s ≤ B → f (s + r) ≤ B + r * δ := by
      intro s r B hB
      induction r generalizing B with
      | zero => simpa using hB
      | succ r ihr =>
        have h1 : f (s + r) ≤ B + r * δ := ihr B hB
        have h2 : f (s + r + 1) ≤ f (s + r) + δ := h.step _
        have hs : s + (r + 1) = s + r + 1 := by ring
        rw [hs]
        push_cast
        linarith
    intro n
    induction n with
    | zero =>
      intro r hr
      have : f (0 + r) ≤ f₀ + r * δ := climb 0 r f₀ (by simpa using ht0)
      simpa [Nat.zero_mul, Nat.zero_add] using this
    | succ n ih =>
      intro r hr
      have hrep : f ((n + 1) * p) ≤ f₀ := by
        apply h.repair
        · exact Nat.mul_pos (Nat.succ_pos n) hp
        · simp
      have hs : (n + 1) * p + r = ((n + 1) * p) + r := by ring
      rw [hs]
      exact (climb ((n + 1) * p) r f₀ hrep).trans (by nlinarith [hr, hδ])
  obtain ⟨n, r, ht, hr⟩ : ∃ n r, t = n * p + r ∧ r < p := ⟨t / p, t % p, by rw [Nat.mul_comm (t / p) p]; exact (Nat.div_add_mod t p).symm, Nat.mod_lt _ hp⟩
  rw [ht]
  calc f (n * p + r) ≤ f₀ + r * δ := key n r hr
    _ ≤ f₀ + p * δ := by
      have hrR : (r : ℝ) ≤ p := by exact_mod_cast hr.le
      nlinarith [hrR, hδ]

/-- **Та же граница на переменной доли реплея `ρ`** (REPLAY_FRAC в коде): если повтор идёт
    каждый `p`-й блок и `p·ρ = 1`, то забывание ограничено `f₀ + δ/ρ`.

    Это переводит `replay_repair_bounded` в форму, которой пользуется решение: `ρ` — то, что
    код задаёт, и граница **обратно пропорциональна** `ρ`. То есть теорема даёт **потолок**, а
    не предсказание: при `ρ -> 0` потолок уходит в бесконечность, что и означает
    катастрофическое забывание без реплея. Насколько потолок тесен, решает замер
    (`docs/THEORY-BOOK.md` P2-341): фактическое забывание имеет **пол**, то есть растёт
    медленнее `1/ρ` — граница верна как сертификат, но не как формула для выбора `ρ`. -/
theorem replay_bound_share (p : ℕ) (_hp : 0 < p) (f : ℕ → ℝ) (f₀ δ ρ : ℝ)
    (hpmol : (p : ℝ) * ρ = 1) (h : ForgetModel p f f₀ δ) (ht0 : f 0 ≤ f₀) (hδ : 0 ≤ δ)
    (t : ℕ) : f t ≤ f₀ + δ / ρ := by
  have hb := replay_repair_bounded p _hp f f₀ δ h ht0 hδ t
  have hρ : ρ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpmol; exact (by norm_num : (1:ℝ) ≠ 0) hpmol.symm
  have hconv : (p : ℝ) * δ = δ / ρ := by
    field_simp
    calc (p : ℝ) * δ * ρ = δ * ((p : ℝ) * ρ) := by ring
      _ = δ * 1 := by rw [hpmol]
      _ = δ := by ring
  linarith

/-- **Равная раскладка покрывает все домены.** `per_domain = replay_budget / n_past`
    (`unified.py:626`): при `n_past ≤ B` каждая доля не меньше байта (`1 ≤ B / n_past`). -/
theorem equal_split_covers (B n : ℕ) (hn : 0 < n) (hB : n ≤ B) :
    1 ≤ B / n := by
  rw [Nat.le_div_iff_mul_le hn]
  simpa using hB

/-- **Сумма равных квот не превышает бюджет**: `n·(B/n) ≤ B`. -/
theorem equal_split_total_le (B n : ℕ) :
    n * (B / n) ≤ B := by
  have h := Nat.div_mul_le_self B n
  rw [mul_comm]
  exact h

/-- **Остаток равной раскладки меньше числа доменов**: `B − n·(B/n) < n`. -/
theorem equal_split_leftover_lt (B n : ℕ) (hn : 0 < n) :
    B - n * (B / n) < n := by
  have h := Nat.div_add_mod B n
  have hmod := Nat.mod_lt B hn
  omega

/-- **Порог на домен обрекает хвост.** Если каждому домену дать пол `F` и усечь
    конкатенацию до бюджета `B`, то при `n > B/F + 1` некоторый домен начинается не
    раньше `B` — после усечения он получает НОЛЬ байт (`∃ i < n, B ≤ i·F`).
    `unified.py:621-627`: прежний порог 8 КБ на домен суммарно превышал бюджет, и
    усечение `[:total_cap]` оставляло только первые домены — «расслоение незаметно
    вырождалось в повтор домена №1»; порог снят, раскладка равная (`equal_split_*`). -/
theorem floor_split_starves (B n F : ℕ) (hF : 0 < F) (hn : B / F + 1 < n) :
    ∃ i, i < n ∧ B ≤ i * F := by
  refine ⟨B / F + 1, hn, ?_⟩
  have h := Nat.div_add_mod B F
  have hmod := Nat.mod_lt B hF
  nlinarith



variable {α : Type}

/-- Недостающие куски повтора до `want` (внутренний `while used_r < want`). -/
def goReplay (replay : List α) (nr : ℕ) (want : ℕ) : ℕ → List (List α) → List (List α)
  | u, acc =>
    if u < want then
      goReplay replay nr want (u + 1) (acc ++ [(replay.drop (u * replay.length / nr)).take
        ((u + 1) * replay.length / nr - u * replay.length / nr)])
    else acc
termination_by u _ => want - u

/-- Один проход цикла по кускам `head`. -/
def step (head replay : List α) (nf nr : ℕ) (st : ℕ × List (List α)) (i : ℕ) :
    ℕ × List (List α) :=
  let want := min nr ((i + 1) * nr / nf)
  let hchunk := (head.drop (i * head.length / nf)).take
    ((i + 1) * head.length / nf - i * head.length / nf)
  let acc := st.2 ++ [hchunk]
  (max st.1 want, goReplay replay nr want st.1 acc)

/-- Модель _interleave_replay (unified.py) без float-арифметики (`want = (i+1)·nr/nf`). -/
def interleaveReplay (fresh replay : List α) (block : ℕ) : List α :=
  let n := fresh.length
  let k := 4 * n / 5
  let head := fresh.take k
  let tail := fresh.drop k
  if replay.isEmpty then fresh ++ replay
  else if n < block then fresh ++ replay
  else if n < 5 * block then head ++ replay ++ tail
  else
    let nf := max 1 (head.length / block)
    let nr := max 1 (replay.length / block)
    let st := (List.range nf).foldl (step head replay nf nr) (0, [])
    let rest := if st.1 < nr then
        (replay.drop (st.1 * replay.length / nr)).take
          (replay.length - st.1 * replay.length / nr)
      else []
    st.2.flatten ++ rest ++ tail

/-- **Хвост — чистый новый домен**: при `block ≤ |fresh|` результат чередования
    оканчивается ровно на `fresh.drop (4·|fresh|/5)` — последние 20 % нового домена
    не перемешаны с повтором (контроль остаётся контролем НОВОГО материала). -/
theorem interleave_tail_pure (fresh replay : List α) (block : ℕ) (h : block ≤ fresh.length) :
    ∃ pre, interleaveReplay fresh replay block = pre ++ fresh.drop (4 * fresh.length / 5) := by
  unfold interleaveReplay
  by_cases hre : replay.isEmpty
  · have hrep : replay = [] := List.isEmpty_iff.mp hre
    subst hrep
    simp only [List.isEmpty_nil, ↓reduceIte, List.append_nil]
    exact ⟨fresh.take (4 * fresh.length / 5),
      (List.take_append_drop (4 * fresh.length / 5) fresh).symm⟩
  · simp only [hre]
    by_cases hb : fresh.length < block
    · exact absurd hb (not_lt.2 h)
    · simp only [hb, ite_false]
      by_cases h5 : fresh.length < 5 * block
      · simp only [h5, ite_true]
        refine ⟨fresh.take (4 * fresh.length / 5) ++ replay, ?_⟩
        simp [List.append_assoc]
      · simp only [h5, ite_false]
        exact ⟨_, rfl⟩

end Hagi.Data.ReplaySchedule
