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

end Hagi.Model.DyckProductDecomposition
