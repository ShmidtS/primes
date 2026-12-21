/-
Spiral: префикс-стабильность роста базиса «изнутри наружу».

Кольца спирального базиса (HAGI v17: направления на S^{D−1} по формуле Робертса
`R_d` + Halton-радиусы, затем Gram–Schmidt) строятся последовательными шагами;
каждый шаг только дописывает в конец. Отсюда: при добавлении новых колец старые
не переучиваются и не поворачиваются — численно `max|Δu_inner| = 0`. Здесь это
доказано как общий факт об append-only `foldl` (`foldl_append_take`), без
зависимости от конкретной формулы спирали. Условия применимости и MDL-гейт
роста — вне этого модуля.
-/
import Mathlib

open scoped BigOperators

namespace Hagi.Theory.Spiral

/-- Проекция `v` на ортогональное дополнение к `span Q` (шаг Грама–Шмидта). -/
def gsProject (Q : List (Fin D → ℝ)) (v : Fin D → ℝ) : Fin D → ℝ :=
  v - List.sum (Q.map (fun q => (q ⬝ᵥ v) • q))

/-- Одношаговый рост базиса: дописывает в конец проекцию `v`. -/
def gsStep (Q : List (Fin D → ℝ)) (v : Fin D → ℝ) : List (Fin D → ℝ) :=
  Q ++ [gsProject Q v]

/-- **Append-only foldl сохраняет префикс.** Если каждый шаг только дописывает
в конец (`f Q v = Q ++ [g Q v]`), то `foldl f Q ws` имеет тот же префикс длины `n ≤ |Q|`,
что и `Q`. -/
theorem foldl_append_take {α β : Type} (f : List α → β → List α) (g : List α → β → α)
    (hf : ∀ Q v, f Q v = Q ++ [g Q v]) (Q : List α) (ws : List β) (n : ℕ) (hn : n ≤ Q.length) :
    List.take n (List.foldl f Q ws) = List.take n Q := by
  induction ws generalizing Q with
  | nil => rfl
  | cons w ws ih =>
      have h1 : f Q w = Q ++ [g Q w] := hf Q w
      rw [List.foldl_cons, h1, ih _ (by simp [h1]; omega), List.take_append]
      rw [Nat.sub_eq_zero_of_le hn, List.take_zero, List.append_nil]
/-- **Префикс-стабильность роста.** Базис, grown из `vs ++ ws`, побитово совпадает
с базисом, grown из `vs`: старые кольца не переучиваются и не поворачиваются. -/
theorem gs_prefix_stable (D : ℕ) (vs ws : List (Fin D → ℝ)) :
    (List.foldl gsStep [] (vs ++ ws)).take (List.foldl gsStep [] vs).length
      = List.foldl gsStep [] vs := by
  rw [List.foldl_append]
  rw [foldl_append_take gsStep gsProject (fun Q v => rfl) _ ws _ (Nat.le_refl _), List.take_length]

end Hagi.Theory.Spiral
