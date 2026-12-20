import Mathlib.Tactic

/-!
# Разделение `F₂`-чтения и `Dyck`: почему 16 байт `SU(2)` мало, а 20 хватает

HAGI v15: `SU(2)`-состояние (16 байт) решает слово-проблему свободной группы `F₂/F₃`
(`L = 4096`, `100%`), но не различает `")("` и `"()"`; связка с 4-байтовым
`min_prefix_depth` решает `Dyck-2`. Здесь — точная причина: чтение, зависящее только от
итоговой глубины (проекция в `F₂`), неразличает эти два слова; их разделяет минимальная
глубина префикса. Формулировка — в терминах однобуквенного алфавита скобок; для `Dyck-2`
нужно два независимых счётчика (то же рассуждение на каждую пару).
Граница состояния: один счётчик до глубины `n` — `≥ n+1` значений (`states_lower_bound`),
два независимых — `≥ (n+1)²` (`states_lower_bound_two`).
**Достаточность (сканер)**: один проход с состоянием из двух чисел `(глубина, минимум)`
точно вычисляет `(depth, minPrefix)` (`scanStep`, `scan_eq`) — отдельный счётчик `min_prefix`
не нужен, достаточно читать минимум из той же динамики.
**Корректность**: `w` — слово Дика ⟺ сканер заканчивает в `(0,0)` (`isDyck_iff_scan`).
**Зазор**: у любого отклонённого слова `|depth| + |minPrefix| ≥ 1` (`gap_one_of_not_isDyck`):
чтение `(итог, минимум)` с ошибкой `< 1/2` в каждой координате сохраняет решение,
если правило покоординатное: `принять ⟺ |d̂| < 1/2 ∧ |m̂| < 1/2` (`readout_robust`).
Порог по сумме `|d̂| + |m̂|` с такими ошибками НЕ корректен (численно: 315 ошибок на 10220).
-/

namespace Hagi.Model.DyckProductDecomposition

inductive Tok | L | R deriving DecidableEq
/-- Согласованная пара: `(` даёт `+1`, `)` даёт `−1`. -/
def step : Tok → ℤ | Tok.L => 1 | Tok.R => -1
/-- Итоговая глубина — сумма шагов: всё, что видит «свободногрупповое» чтение. -/
def depth (w : List Tok) : ℤ := (w.map step).sum
/-- Минимальная глубина по префиксам (включая пустой). -/
def minPrefix (w : List Tok) : ℤ :=
  ((List.range (w.length + 1)).map (fun k => depth (w.take k))).foldl min 0
/-- `Dyck`: каждый префикс неотрицателен и итог 0. -/
def isDyck (w : List Tok) : Prop := 0 ≤ minPrefix w ∧ depth w = 0
/-- **`")("` и `"()"` неразличимы для `F₂`-чтения** (итоговая глубина 0 у обоих),
но различаются минимальной глубиной префикса. Поэтому 16-байтного `SU(2)`-состояния,
читающего только итог, недостаточно для `Dyck`: нужен ещё порядок минимальная глубина префикса. -/
theorem same_depth_diff_minPrefix :
    depth [Tok.R, Tok.L] = depth [Tok.L, Tok.R] ∧
    minPrefix [Tok.R, Tok.L] = -1 ∧ minPrefix [Tok.L, Tok.R] = 0 := by
  decide
/-- `"()"` — слово Дика, `")("` — нет. -/
theorem paren_is_dyck_rparen_is_not : isDyck [Tok.L, Tok.R] ∧ ¬ isDyck [Tok.R, Tok.L] := by
  refine ⟨⟨?_, by decide⟩, fun h => ?_⟩
  · have := same_depth_diff_minPrefix.2.2
    omega
  · have := same_depth_diff_minPrefix.2.1
    have := h.1
    omega
/-- **Ключевая лемма разделения.** Состояние, зависящее только от итоговой глубины
(«`F₂`-проекция»), не может различать `")("` и `"()"`. -/
theorem cannot_separate {α : Type} (f : ℤ → α) : f (depth [Tok.R, Tok.L]) = f (depth [Tok.L, Tok.R]) := by
  rw [same_depth_diff_minPrefix.1]

/-- **Нижняя граница состояния (pigeonhole).** Если `S` различает `'('^k` и `'('^j`
для всех `k, j ≤ n`, то у `S` не менее `n+1` значений. Эквивалентно: состояние,
распознающее вложенность до глубины `n`, требует `≥ log₂(n+1)` бит. -/
theorem states_lower_bound (n : ℕ) {α : Type} [DecidableEq α] (S : List Tok → α)
    (hS : ∀ k ≤ n, ∀ j ≤ n, S (List.replicate k Tok.L) = S (List.replicate j Tok.L) → k = j) :
    n + 1 ≤ ((List.range (n+1)).map (fun k => S (List.replicate k Tok.L))).toFinset.card := by
  classical
  calc n + 1 = (List.range (n+1)).toFinset.card := by
        rw [List.toFinset_card_of_nodup (List.nodup_range (n := n+1)), List.length_range]
    _ ≤ ((List.range (n+1)).map (fun k => S (List.replicate k Tok.L))).toFinset.card :=
      Finset.card_le_card_of_injOn (fun k => S (List.replicate k Tok.L))
        (fun k hk => List.mem_toFinset.2 (List.mem_map.2 ⟨k, List.mem_toFinset.mp hk, rfl⟩))
        (fun a ha b hb h => hS a (by have := List.mem_range.mp (List.mem_toFinset.mp ha); omega)
          b (by have := List.mem_range.mp (List.mem_toFinset.mp hb); omega) h)

/-- **Нижняя граница состояния для двух независимых счётчиков (Dyck-2).** Если `S` различает
все пары глубин `(k₁, k₂)` с `k₁, k₂ ≤ n`, то у `S` не менее `(n+1)²` значений:
`≥ 2·log₂(n+1)` бит состояния. -/
theorem states_lower_bound_two (n : ℕ) {α : Type} [DecidableEq α] (S : List Tok × List Tok → α)
    (hS : ∀ k1 ≤ n, ∀ k2 ≤ n, ∀ j1 ≤ n, ∀ j2 ≤ n,
      S (List.replicate k1 Tok.L, List.replicate k2 Tok.L)
        = S (List.replicate j1 Tok.L, List.replicate j2 Tok.L) → k1 = j1 ∧ k2 = j2) :
    (n + 1) ^ 2 ≤ (((List.range (n+1)).product (List.range (n+1))).map
      (fun p : ℕ × ℕ => S (List.replicate p.1 Tok.L, List.replicate p.2 Tok.L))).toFinset.card := by
  classical
  have htoset : ∀ p ∈ (Finset.range (n+1) ×ˢ Finset.range (n+1)), p.1 ≤ n ∧ p.2 ≤ n := by
    intro p hp
    have h := Finset.mem_product.1 hp
    exact ⟨by have := Finset.mem_range.1 h.1; omega, by have := Finset.mem_range.1 h.2; omega⟩
  have key := Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ => S (List.replicate p.1 Tok.L, List.replicate p.2 Tok.L))
    (fun p hp => List.mem_toFinset.2 (List.mem_map.2 ⟨p, List.mem_product.2
      ⟨List.mem_range.2 (Finset.mem_range.1 (Finset.mem_product.1 hp).1),
       List.mem_range.2 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)⟩, rfl⟩))
    (fun a ha b hb h => by
      have ha' := htoset a ha
      have hb' := htoset b hb
      have := hS a.1 ha'.1 a.2 ha'.2 b.1 hb'.1 b.2 hb'.2 h
      exact Prod.ext this.1 this.2)
  rw [Finset.card_product, Finset.card_range] at key
  rw [Nat.pow_succ, pow_one]
  convert key using 1

/-- **Контрапозиция: если у `S` меньше `(n+1)²` значений, то две разные пары глубин
`(k₁,k₂) ≠ (j₁,j₂)` с `k₁,k₂,j₁,j₂ ≤ n` склеиваются.** -/
theorem two_counters_confused_of_card_lt (n : ℕ) {α : Type} [DecidableEq α] [Fintype α]
    (S : List Tok × List Tok → α) (hcard : Fintype.card α < (n + 1) ^ 2) :
    ∃ k1 k2 j1 j2 : ℕ, k1 ≤ n ∧ k2 ≤ n ∧ j1 ≤ n ∧ j2 ≤ n ∧ (k1, k2) ≠ (j1, j2) ∧
      S (List.replicate k1 Tok.L, List.replicate k2 Tok.L)
        = S (List.replicate j1 Tok.L, List.replicate j2 Tok.L) := by
  classical
  obtain ⟨p, hp, q, hq, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (Finset.univ : Finset α))
    (s := Finset.range (n+1) ×ˢ Finset.range (n+1))
    (f := fun p : ℕ × ℕ => S (List.replicate p.1 Tok.L, List.replicate p.2 Tok.L))
    (by rw [Finset.card_univ, Finset.card_product, Finset.card_range]; linarith)
    (fun p _ => Finset.mem_univ _)
  have hpa := Finset.mem_product.1 hp
  have hqa := Finset.mem_product.1 hq
  refine ⟨p.1, p.2, q.1, q.2, ?_, ?_, ?_, ?_, hne, heq⟩
  · have := Finset.mem_range.1 hpa.1; omega
  · have := Finset.mem_range.1 hpa.2; omega
  · have := Finset.mem_range.1 hqa.1; omega
  · have := Finset.mem_range.1 hqa.2; omega

/-- Сдвиг минимума: `min (s + a) (s + b) = s + min a b`. -/
theorem min_add_shift (s a b : ℤ) : min (s + a) (s + b) = s + min a b := by
  rw [min_def, min_def]
  split <;> split <;> omega
/-- Сдвиг списка: минимум списка сдвигов равен сдвигу минимума. -/
theorem minq_shift (s : ℤ) (l : List ℤ) :
    (l.map (fun x => s + x)).min? = l.min?.map (fun x => s + x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.min?_cons, List.min?_cons, ih]; cases l.min? <;> simp [min_add_shift]

/-- Чистый сдвиг: `foldl min (s + c) (map (·+s) L) = s + foldl min c L`. -/
theorem foldl_min_add_shift (s c : ℤ) (L : List ℤ) :
    List.foldl min (s + c) (List.map (fun x => s + x) L) = s + List.foldl min c L := by
  induction L generalizing c with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, min_add_shift, ih]
/-- Сдвиг под `foldl min 0`, когда первый элемент списка — `0`:
`foldl min 0 (map (·+s) (0 :: L')) = min 0 (s + foldl min 0 L')`. -/
theorem foldl_min_shift_zero (s : ℤ) (L' : List ℤ) :
    List.foldl min 0 (List.map (fun x => s + x) (0 :: L')) = min 0 (s + List.foldl min 0 L') := by
  rw [List.map_cons, List.foldl_cons, List.foldl_min, List.foldl_min, minq_shift]
  cases L'.min? with
  | none => simp
  | some v =>
      simp only [Option.map_some, Option.getD_some]
      simp only [min_def]
      repeat' split <;> omega

/-- `range (n+1) = 0 :: map (·+1) (range n)`. -/
theorem range_succ_map (n : ℕ) : List.range (n + 1) = 0 :: (List.range n).map (fun k => k + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ]
      conv_lhs => rw [ih]
      congr 1
      rw [List.range_succ, List.map_append, List.map_singleton]
      rfl

/-- Карта глубин префиксов слова `t::w` — это `0` и сдвиги глубин префиксов `w`. -/
theorem prefix_map_cons (t : Tok) (w : List Tok) :
    List.map (fun k => depth (List.take k (t :: w))) (List.range (w.length + 2))
      = 0 :: List.map (fun k => step t + depth (List.take k w)) (List.range (w.length + 1)) := by
  rw [range_succ_map, List.map_cons, List.map_map]
  have h0 : depth (List.take 0 (t :: w)) = 0 := by simp [depth]
  congr 1

/-- **Рекуррентность минимума глубины по голове списка:**
`minPrefix (t::w) = min 0 (step t + minPrefix w)`. -/
theorem minPrefix_cons (t : Tok) (w : List Tok) :
    minPrefix (t :: w) = min 0 (step t + minPrefix w) := by
  unfold minPrefix
  rw [List.length_cons, prefix_map_cons, List.foldl_cons, min_self]
  rw [range_succ_map, List.map_cons, List.map_map, List.foldl_min, List.foldl_min, Function.comp_def]
  have hz : depth (List.take 0 w) = 0 := by simp [depth]
  rw [hz, add_zero, List.min?_cons, List.map_cons, List.min?_cons]
  have e' : (fun (x : ℕ) => step t + depth (List.take (x + 1) w))
      = (fun x : ℤ => step t + x) ∘ (fun x : ℕ => depth (List.take (x + 1) w)) := by
    funext x; rfl
  rw [e', ← List.map_map, minq_shift, List.map_map, Function.comp_def]
  generalize hM : (List.map (fun (x : ℕ) => depth (List.take (x + 1) w)) (List.range w.length)).min? = M at *
  cases M with
  | none => simp [depth]
  | some v =>
      simp only [Option.map_some, Option.getD_some, Option.elim]
      simp only [min_def]
      repeat' split <;> omega

/-- Минимум глубины не положителен (пустой префикс имеет глубину `0`). -/
theorem minPrefix_nonpos (w : List Tok) : minPrefix w ≤ 0 := by
  unfold minPrefix
  rw [List.foldl_min]
  exact min_le_left _ _

/-- Сканирующее состояние из двух чисел: `(глубина, минимум глубины)`. -/
def scanStep (s : ℤ × ℤ) (t : Tok) : ℤ × ℤ :=
  let d := s.1 + step t
  (d, min s.2 d)
/-- **Линейный проход с состоянием из двух чисел точно вычисляет `(глубина, минимум)`**:
`foldl scanStep (d₀,m₀) w = (d₀ + depth w, min m₀ (d₀ + minPrefix w))` при `m₀ ≤ d₀`. -/
theorem scan_eq (w : List Tok) (d0 m0 : ℤ) (hm : m0 ≤ d0) :
    List.foldl scanStep (d0, m0) w = (d0 + depth w, min m0 (d0 + minPrefix w)) := by
  induction w generalizing d0 m0 with
  | nil => simp [minPrefix, depth, hm]
  | cons t w ih =>
      have hmn := minPrefix_nonpos w
      rw [List.foldl_cons]
      have hstep : scanStep (d0, m0) t = (d0 + step t, min m0 (d0 + step t)) := rfl
      rw [hstep, ih (d0 + step t) (min m0 (d0 + step t)) (by simp), minPrefix_cons]
      have hd : depth (t :: w) = step t + depth w := by
        unfold depth; simp only [List.map_cons, List.sum_cons]
      rw [hd]
      apply Prod.ext
      · ring
      · simp only [min_def]
        repeat' split <;> omega

/-- **Распознаватель Дика**: слово `w` принадлежит языку тогда и только тогда, когда
однопроходный сканер с состоянием из двух чисел заканчивает в `(0, 0)`. -/
theorem isDyck_iff_scan (w : List Tok) :
    isDyck w ↔ List.foldl scanStep (0, 0) w = (0, 0) := by
  have h := scan_eq w 0 0 (le_refl 0)
  have hmn := minPrefix_nonpos w
  simp only [zero_add] at h
  rw [min_eq_right hmn] at h
  rw [h]
  unfold isDyck
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, le_antisymm hmn h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [hmn], h1⟩

/-- **Зазор между классами равен 1.** Для слова, не являющегося словом Дика,
`1 ≤ |depth w| + |minPrefix w|`: в `ℓ¹`-норме пара `(глубина, минимум)` любого
«отклонённого» слова отстоит от `(0, 0)` не меньше чем на `1`. Поэтому чтение с ошибкой
меньше `1/2` в каждой координате сохраняет решение. -/
theorem gap_one_of_not_isDyck (w : List Tok) (h : ¬ isDyck w) :
    1 ≤ |depth w| + |minPrefix w| := by
  have hmn : minPrefix w ≤ 0 := minPrefix_nonpos w
  unfold isDyck at h
  push Not at h
  rcases lt_or_eq_of_le hmn with hm | hm
  · rw [abs_of_nonpos (by omega : minPrefix w ≤ 0)]
    have hd : (0:ℤ) ≤ |depth w| := abs_nonneg _
    omega
  · rw [hm, abs_zero]
    have hd : |depth w| > (0:ℤ) := abs_pos.2 (h hm.symm.le)
    omega

/-- Целое `k` однозначно восстанавливается по вещественному `x` с ошибкой `< 1/2`:
`|x| < 1/2 ⟺ k = 0`. -/
theorem int_eq_zero_of_abs_lt_half {k : ℤ} {x : ℝ} (h : |x - k| < 1 / 2) : |x| < 1 / 2 ↔ k = 0 := by
  constructor
  · intro hx
    have h1 : |(k:ℝ)| - |x| ≤ |(k:ℝ) - x| := abs_sub_abs_le_abs_sub _ _
    have h2 : |(k:ℝ) - x| < 1 / 2 := by simpa [abs_sub_comm] using h
    have hk : (|(k:ℝ)| : ℝ) < 1 := by linarith
    rw [← Int.cast_abs] at hk
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
  · rintro rfl
    simpa using h
namespace Hagi.Model.DyckProductDecomposition
/-- **Устойчивость к ошибке чтения (покоординатно).** Если чтение `(d̂, m̂)` пары
`(depth w, minPrefix w)` ошибается меньше чем на `1/2` в каждой координате, то правило
«принять ⟺ `|d̂| < 1/2 ∧ |m̂| < 1/2`» совпадает с истинным `isDyck w`. -/
theorem readout_robust (w : List Tok) (d m : ℝ) (hd : |d - depth w| < 1 / 2)
    (hm : |m - minPrefix w| < 1 / 2) :
    (|d| < 1 / 2 ∧ |m| < 1 / 2) ↔ isDyck w := by
  rw [int_eq_zero_of_abs_lt_half hd, int_eq_zero_of_abs_lt_half hm]
  unfold isDyck
  have hmn : minPrefix w ≤ 0 := minPrefix_nonpos w
  constructor
  · intro h
    rw [h.1]
    exact ⟨by rw [h.2], rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, le_antisymm hmn h1⟩

end Hagi.Model.DyckProductDecomposition
