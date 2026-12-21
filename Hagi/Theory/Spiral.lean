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

/-- Логит линейного readout по базису `Q` с коэффициентами `A`: `⟨a, φ_Q(x)⟩`,
где `φ_Q(x)_j = ⟨Q_j, x⟩`. -/
def readout (Q : List (Fin D → ℝ)) (A : List ℝ) (x : Fin D → ℝ) : ℝ :=
  List.sum (List.zipWith (fun q a => a * (q ⬝ᵥ x)) Q A)

/-- **Рост с сохранением функции.** Добавление кольца `u` с нулевым коэффициентом
не меняет логит: `readout (Q ++ [u]) (A ++ [0]) x = readout Q A x`. Это формальная
опора `max|Δlogit| = 0` при zero-init нового readout (Net2Widen на спиральном
носителе); вместе с `gs_prefix_stable` — рост изнутри наружу без переучивания. -/
theorem spiral_grow_function_preserving (D : ℕ) (Q : List (Fin D → ℝ)) (A : List ℝ)
    (u : Fin D → ℝ) (x : Fin D → ℝ) (hA : A.length = Q.length) :
    readout (Q ++ [u]) (A ++ [0]) x = readout Q A x := by
  unfold readout
  have hz : List.zipWith (fun q a => a * (q ⬝ᵥ x)) (Q ++ [u]) (A ++ [0])
      = List.zipWith (fun q a => a * (q ⬝ᵥ x)) Q A ++ [0 * (u ⬝ᵥ x)] :=
    @List.zipWith_append _ _ _ (fun q a => a * (q ⬝ᵥ x)) Q [u] A [0] hA.symm
  rw [hz, List.sum_append]
  simp

/-- **Двухчастный MDL-кроссовер.** Символьный путь стоит `N·b_sym` бит; ствол
(нейро-ядро + readout) стоит `N·(b_sym − Δ) + 8·B` бит, где `Δ > 0` — выигрыш
в битах на байт, `B` — байты ствола (не выводятся декодером). Ствол принимается
гейтом (`trunk_cost ≤ sym_cost`) ⟺ `N·Δ ≥ 8·B`; порог `N* = 8B/Δ`.
Измерено code-agent: `Δ = 0.034`, `B = 1152` ⇒ `N* ≈ 271 000 B`. -/
theorem trunk_mdl_crossover (N Δ B b : ℝ) (hΔ : 0 < Δ) (hB : 0 < B) (hN : 0 < N) :
    (N * (b - Δ) + 8 * B ≤ N * b) ↔ 8 * B / Δ ≤ N := by
  constructor
  · intro h
    apply (div_le_iff₀ hΔ).mpr
    nlinarith
  · intro h
    have := (div_le_iff₀ hΔ).mp h
    nlinarith

/-- Порог кроссовера для измеренных значений: `N* = 8·1152/0.034 ≈ 271 059 B`
(порядок величины code-agent: `≈ 270 000 B`). -/
theorem trunk_mdl_threshold :
    (271058 : ℝ) < 8 * (1152 : ℝ) / (0.034 : ℝ) ∧ 8 * (1152 : ℝ) / (0.034 : ℝ) < (271060 : ℝ) := by
  norm_num

end Hagi.Theory.Spiral
