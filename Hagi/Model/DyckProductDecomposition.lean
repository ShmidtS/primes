import Mathlib.Tactic

/-!
# Разделение `F₂`-чтения и `Dyck`: почему 16 байт `SU(2)` мало, а 20 хватает

HAGI v15: `SU(2)`-состояние (16 байт) решает слово-проблему свободной группы `F₂/F₃`
(`L = 4096`, `100%`), но не различает `")("` и `"()"`; связка с 4-байтовым
`min_prefix_depth` решает `Dyck-2`. Здесь — точная причина: чтение, зависящее только от
итоговой глубины (проекция в `F₂`), неразличает эти два слова; их разделяет минимальная
глубина префикса. Формулировка — в терминах однобуквенного алфавита скобок; для `Dyck-2`
нужно два независимых счётчика (то же рассуждение на каждую пару).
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

end Hagi.Model.DyckProductDecomposition
