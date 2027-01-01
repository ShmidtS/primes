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

/-- Недостающие куски повтора до `want` (внутренний `while used_r < want`): куски
    с номерами `u, u+1, …, want−1` в порядке возрастания. -/
def goReplay (replay : List α) (nr : ℕ) (want : ℕ) (u : ℕ) (acc : List (List α)) :
    List (List α) :=
  acc ++ (List.range (want - u)).map (fun j =>
    (replay.drop ((u + j) * replay.length / nr)).take
      (((u + j) + 1) * replay.length / nr - (u + j) * replay.length / nr))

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

lemma slice_length {L : List α} {a b : ℕ} (ha : a ≤ b) (hb : b ≤ L.length) :
    ((L.drop a).take (b - a)).length = b - a := by
  rw [List.length_take, List.length_drop]
  have : b - a ≤ L.length - a := by omega
  exact min_eq_left this

/-- Срез-граница монотонна: `i ≤ j ⇒ i·L/n ≤ j·L/n`. -/
lemma mono_slice (L n : ℕ) {i j : ℕ} (h : i ≤ j) : i * L / n ≤ j * L / n :=
  Nat.div_le_div_right (Nat.mul_le_mul_right L h)

/-- Телескоп разностей срезов: `Σ_{j<d} (((u+j)+1)·L/nr − (u+j)·L/nr) = (u+d)·L/nr − u·L/nr`. -/
lemma telesc (L nr u d : ℕ) :
    ∑ j ∈ Finset.range d, (((u + j) + 1) * L / nr - (u + j) * L / nr)
      = (u + d) * L / nr - u * L / nr := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : (u + d) * L / nr ≤ (u + d + 1) * L / nr :=
      mono_slice L nr (Nat.le_succ (u + d))
    have hc : u * L / nr ≤ (u + d) * L / nr := mono_slice L nr (by omega)
    have hud : u + d + 1 = u + (d + 1) := by omega
    rw [← hud]
    omega

/-- Сумма по `List.range` равна `Finset.sum` по `range`. -/
lemma map_range_sum (g : ℕ → ℕ) (d : ℕ) :
    ((List.range d).map g).sum = ∑ j ∈ Finset.range d, g j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Finset.sum_range_succ]


/-- **Длина flatten-а кусков повтора** `goReplay` равна сумме разностей срезов (телескоп). -/
lemma goReplay_flatten_length {replay : List α} {nr want u : ℕ} (hnr : 0 < nr)
    (hw : want ≤ nr) (hu : u ≤ want) :
    ((goReplay replay nr want u ([] : List (List α))).flatten).length
      = want * replay.length / nr - u * replay.length / nr := by
  have hL : replay.length = replay.length := rfl
  unfold goReplay
  rw [List.nil_append, List.length_flatten, List.map_map]
  rw [show (List.length ∘ fun j => (replay.drop ((u + j) * replay.length / nr)).take
      (((u + j) + 1) * replay.length / nr - (u + j) * replay.length / nr))
      = (fun j => ((replay.drop ((u + j) * replay.length / nr)).take
      (((u + j) + 1) * replay.length / nr - (u + j) * replay.length / nr)).length) from rfl]
  have hmr := map_range_sum (fun j => (((replay.drop ((u + j) * replay.length / nr)).take
      (((u + j) + 1) * replay.length / nr - (u + j) * replay.length / nr))).length) (want - u)
  rw [hmr]
  have hpoint : ∀ j ∈ Finset.range (want - u),
      ((replay.drop ((u + j) * replay.length / nr)).take
        (((u + j) + 1) * replay.length / nr - (u + j) * replay.length / nr)).length
      = ((u + j) + 1) * replay.length / nr - (u + j) * replay.length / nr := by
    intro j hj
    simp only [Finset.mem_range] at hj
    apply slice_length
    · exact mono_slice replay.length nr (Nat.le_succ (u + j))
    · have h1 : u + j + 1 ≤ nr := by omega
      have hle : (u + j + 1) * replay.length / nr ≤ nr * replay.length / nr :=
        Nat.div_le_div_right (Nat.mul_le_mul_right replay.length h1)
      have heq : nr * replay.length / nr = replay.length := by
        rw [mul_comm, Nat.mul_div_cancel _ hnr]
      omega
  rw [Finset.sum_congr rfl hpoint, telesc replay.length nr u (want - u)]
  have huw : u + (want - u) = want := by omega
  rw [huw]

/-- Первая компонента шага: счётчик `used` = максимум из `want`-ов. -/
lemma step_fst (head replay : List α) (nf nr : ℕ) (st : ℕ × List (List α)) (i : ℕ) :
    (step head replay nf nr st i).1 = max st.1 (min nr ((i + 1) * nr / nf)) := rfl

/-- Вторая компонента шага: кусок `head` + недостающие куски `replay`. -/
lemma step_snd (head replay : List α) (nf nr : ℕ) (st : ℕ × List (List α)) (i : ℕ) :
    (step head replay nf nr st i).2
      = (st.2 ++ [(head.drop (i * head.length / nf)).take
          ((i + 1) * head.length / nf - i * head.length / nf)])
        ++ ((List.range (min nr ((i + 1) * nr / nf) - st.1)).map (fun j =>
            (replay.drop ((st.1 + j) * replay.length / nr)).take
              (((st.1 + j) + 1) * replay.length / nr - (st.1 + j) * replay.length / nr))) := by
  unfold step goReplay
  rfl

/-- **Инвариант foldl**: `st.1 ≤ nr` и длина flatten равна сумме длин кусков `head`
    плюс `st.1·|replay|/nr`. -/
lemma fold_len (head replay : List α) (nf nr : ℕ) (hnr : 0 < nr) :
    ∀ i ≤ nf,
      let st := (List.range i).foldl (step head replay nf nr) (0, [])
      st.1 ≤ nr ∧
      st.2.flatten.length
        = (∑ j ∈ Finset.range i, ((head.drop (j * head.length / nf)).take
              ((j + 1) * head.length / nf - j * head.length / nf)).length)
          + st.1 * replay.length / nr := by
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hile : i ≤ nf := by omega
    have hi_nf : i < nf := by omega
    set st := (List.range i).foldl (step head replay nf nr) (0, []) with hstdef
    have hstep : (List.range (i + 1)).foldl (step head replay nf nr) (0, [])
        = step head replay nf nr st i := by
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hstep]
    set want := min nr ((i + 1) * nr / nf) with hwant
    have hwant_le : want ≤ nr := min_le_left _ _
    have hlen_i : ((head.drop (i * head.length / nf)).take
        ((i + 1) * head.length / nf - i * head.length / nf)).length
        = (i + 1) * head.length / nf - i * head.length / nf := by
      apply slice_length
      · exact mono_slice head.length nf (Nat.le_succ i)
      · have h1' : i + 1 ≤ nf := by omega
        have hle : (i + 1) * head.length / nf ≤ nf * head.length / nf :=
          Nat.div_le_div_right (Nat.mul_le_mul_right head.length h1')
        have heq : nf * head.length / nf = head.length := by
          rw [mul_comm, Nat.mul_div_cancel _ (by omega : 0 < nf)]
        omega
    constructor
    · rw [step_fst]
      exact max_le h1 hwant_le
    · have he : (step head replay nf nr st i).2.flatten.length
          = (st.2.flatten.length + ((head.drop (i * head.length / nf)).take
              ((i + 1) * head.length / nf - i * head.length / nf)).length)
            + (goReplay replay nr want st.1 []).flatten.length := by
        rw [step_snd]
        simp only [List.flatten_append, List.length_append, List.flatten_singleton]
        unfold goReplay
        simp only [List.nil_append]
        rw [← hwant]
      rw [he, Finset.sum_range_succ, step_fst, hlen_i]
      by_cases hle : st.1 ≤ want
      · rw [goReplay_flatten_length (replay := replay) hnr hwant_le hle]
        rw [max_eq_right hle]
        have hmono : st.1 * replay.length / nr ≤ want * replay.length / nr :=
          Nat.div_le_div_right (Nat.mul_le_mul_right replay.length hle)
        rw [h2]
        omega
      · have hgt : want ≤ st.1 := by omega
        have hzero : (goReplay replay nr want st.1 []).flatten.length = 0 := by
          unfold goReplay
          rw [List.nil_append, Nat.sub_eq_zero_of_le hgt]
          simp
        rw [hzero, max_eq_left hgt]
        omega

/-- Длины `head` и `tail` в сумме дают длину свежего домена. -/
lemma head_tail_length (fresh : List α) :
    (fresh.take (4 * fresh.length / 5)).length + (fresh.drop (4 * fresh.length / 5)).length
      = fresh.length := by
  rw [List.length_take, List.length_drop]
  have h : 4 * fresh.length / 5 ≤ fresh.length := by
    have h1 : 4 * fresh.length ≤ 5 * fresh.length := by nlinarith
    have h2 := Nat.div_le_div_right (c := 5) h1
    have h3 : 5 * fresh.length / 5 = fresh.length := by
      rw [mul_comm, Nat.mul_div_cancel _ (by norm_num)]
    omega
  omega

/-- **Чередование не теряет и не дублирует байты**: при `block ≤ |fresh|` (и `block > 0`)
    длина результата равна `|fresh| + |replay|`. Значит, `_interleave_replay` — чистая
    перестановка: ни один байт нового домена и ни один байт повтора не теряется. -/
lemma interleaveReplay_length (fresh replay : List α) (block : ℕ)
    (h : block ≤ fresh.length) (hblock : 0 < block) :
    (interleaveReplay fresh replay block).length = fresh.length + replay.length := by
  unfold interleaveReplay
  by_cases hre : replay.isEmpty
  · simp [hre]
  · rw [if_neg hre]
    rw [if_neg (not_lt.2 h)]
    set k := 4 * fresh.length / 5 with hk
    set head := fresh.take k with hhead
    set tail := fresh.drop k with htail
    have hht : head.length + tail.length = fresh.length := head_tail_length fresh
    by_cases h5 : fresh.length < 5 * block
    · rw [if_pos h5]
      simp only [List.length_append]
      omega
    · rw [if_neg h5]
      set nf := max 1 (head.length / block) with hnf
      set nr := max 1 (replay.length / block) with hnrdef
      have hnf1 : 0 < nf := by rw [hnf]; omega
      have hnr1 : 0 < nr := by rw [hnrdef]; omega
      set st := (List.range nf).foldl (step head replay nf nr) (0, []) with hstdef
      obtain ⟨hst1, hst2⟩ := fold_len head replay nf nr hnr1 nf (le_refl nf)
      have hsum_head : (∑ j ∈ Finset.range nf, ((head.drop (j * head.length / nf)).take
            ((j + 1) * head.length / nf - j * head.length / nf)).length) = head.length := by
        have hpts : ∀ j ∈ Finset.range nf, ((head.drop (j * head.length / nf)).take
            ((j + 1) * head.length / nf - j * head.length / nf)).length
            = (j + 1) * head.length / nf - j * head.length / nf := by
          intro j hj
          simp only [Finset.mem_range] at hj
          apply slice_length
          · exact mono_slice head.length nf (Nat.le_succ j)
          · have h1 : j + 1 ≤ nf := by omega
            have hle : (j + 1) * head.length / nf ≤ nf * head.length / nf :=
              Nat.div_le_div_right (Nat.mul_le_mul_right head.length h1)
            have heq : nf * head.length / nf = head.length := by
              rw [mul_comm, Nat.mul_div_cancel _ hnf1]
            omega
        rw [Finset.sum_congr rfl hpts]
        have ht := telesc head.length nf 0 nf
        simp only [Nat.zero_add] at ht
        have hlast : nf * head.length / nf = head.length := by
          rw [mul_comm, Nat.mul_div_cancel _ hnf1]
        rw [hlast] at ht
        simpa using ht
      have hrest : (if st.1 < nr then (replay.drop (st.1 * replay.length / nr)).take
            (replay.length - st.1 * replay.length / nr) else [ ]).length
          + st.1 * replay.length / nr = replay.length := by
        by_cases hlt : st.1 < nr
        · rw [if_pos hlt]
          have ha : st.1 * replay.length / nr ≤ replay.length := by
            have hle : st.1 * replay.length / nr ≤ nr * replay.length / nr :=
              Nat.div_le_div_right (Nat.mul_le_mul_right replay.length hst1)
            have heq : nr * replay.length / nr = replay.length := by
              rw [mul_comm, Nat.mul_div_cancel _ hnr1]
            rw [heq] at hle
            exact hle
          have hs := slice_length (L := replay) (a := st.1 * replay.length / nr)
            (b := replay.length) ha (le_refl _)
          rw [hs]
          exact Nat.sub_add_cancel ha
        · rw [if_neg hlt, List.length_nil, zero_add]
          have heq : st.1 = nr := le_antisymm hst1 (not_lt.1 hlt)
          rw [heq, mul_comm, Nat.mul_div_cancel _ hnr1]
      simp only [List.length_append]
      rw [hst2, hsum_head, ← hstdef]
      omega

/-- Два соседних среза склеиваются в один: (`[a,b)`) ++ (`[b,c)`) = `[a,c)`. -/
lemma slice_intervals (L : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (_hc : c ≤ L.length) :
    (L.drop a).take (b - a) ++ (L.drop b).take (c - b) = (L.drop a).take (c - a) := by
  have h1 : c - a = (b - a) + (c - b) := by omega
  rw [h1]
  conv_rhs => rw [List.take_add (i := b - a) (j := c - b)]
  congr 1
  have hd : L.drop b = (L.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hd]

/-- **Склейка кусков по границам `b i`**: flatten кусков `[b i, b i+1)` равен срезу `[b 0, b n)`. -/
lemma chunks_append (L : List α) (b : ℕ → ℕ) :
    ∀ n, (∀ i < n, b i ≤ b (i + 1)) → b n ≤ L.length →
      (((List.range n).map (fun i => (L.drop (b i)).take (b (i + 1) - b i))).flatten)
        = (L.drop (b 0)).take (b n - b 0) := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro hmono hbn
    rw [List.range_succ, List.map_append, List.flatten_append]
    have hb0 : b 0 ≤ b n := by
      have chain : ∀ k, k ≤ n → b 0 ≤ b k := by
        intro k
        induction k with
        | zero => intro _; exact le_refl _
        | succ k ih =>
          intro hk
          exact le_trans (ih (by omega)) (hmono k (by omega))
      exact chain n (le_refl n)
    have hbn' : b n ≤ L.length := le_trans (hmono n (by omega)) hbn
    have ih' := ih (fun i hi => hmono i (by omega)) hbn'
    rw [ih']
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have := slice_intervals L hb0 (hmono n (by omega)) hbn
    exact this
/-- **Куски `head` склеиваются обратно ровно в `head`**: при `nf > 0` границы `i·|head|/nf`
    дают в сумме исходный `head` — ни один элемент не теряется и не дублируется. -/
lemma chunks_head_flatten (head : List α) (nf : ℕ) (hnf : 0 < nf) :
    (((List.range nf).map (fun i => (head.drop (i * head.length / nf)).take
      ((i + 1) * head.length / nf - i * head.length / nf))).flatten) = head := by
  have hmono : ∀ i < nf, (i * head.length / nf) ≤ ((i + 1) * head.length / nf) := by
    intro i _; exact mono_slice head.length nf (Nat.le_succ i)
  have hbn : nf * head.length / nf ≤ head.length := by
    rw [mul_comm, Nat.mul_div_cancel _ hnf]
  have h := chunks_append head (fun i => i * head.length / nf) nf hmono hbn
  rw [h]
  have hn : nf * head.length / nf = head.length := by
    rw [mul_comm, Nat.mul_div_cancel _ hnf]
  simp [hn]

end Hagi.Data.ReplaySchedule
