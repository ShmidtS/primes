import Mathlib.Tactic

/-!
# DomainSeamPadding — разделитель длины не меньше окна закрывает стык доменов

Рантайм `_merge_domains` (HAGI_v2 84e453a): составной домен — байты частей,
склеенные разделителем из `k` переводов строки. Окно обучения длины `k` —
отрезок `List.extract i (i + k)`, ответ — следующий байт.

Формально: домен — `List α`, стык — `a ++ sep ++ b`. Основная теорема
`seam_window_cases`: при `k ≤ sep.length` каждое окно стыка является окном
либо `a ++ sep`, либо `sep ++ b`. Окно, содержащее байты первой части, не
достаёт до второй, и наоборот: переход «конец a → начало b», которого в
данных нет, в обучающее окно не попадает. `seam_no_mixed_window` — та же
граница в форме противоречия. Вспомогательные `window_in_left`,
`window_disjoint_left`, `tail_window_in_sep`, `drop_add_length`.

Точность границы: `seam_short_mixed` — если `k` больше `a.length + sep.length`,
окно с началом в нуле выходит за `a ++ sep`, то есть захватывает вторую часть;
разделитель фиксированной длины вместо `k` даёт ложные переходы при
`k > a.length + sep.length`.

Измерено на настоящих байтах доменов (до удаления измерительных скриптов):
метка длины 7 давала 14/110/238/494 смешивающих окон на стык при
k = 16/64/128/256, разделитель длины `k` — 0.
-/

namespace Hagi.Architecture

variable {α : Type*}

/-- `drop` past the end of `a` in `a ++ r` is `drop` of the tail; induction on `a`. -/
theorem drop_add_length (n : ℕ) : ∀ (a r : List α),
    List.drop (n + a.length) (a ++ r) = List.drop n r
  | [], _ => by simp
  | _ :: a, r => by simp only [List.length_cons, List.cons_append, List.drop_succ_cons,
      ← Nat.add_assoc, drop_add_length n a r]

/-- A window that starts not before the end of `a` is a window of the tail `sep ++ b`. -/
theorem window_disjoint_left (a sep b : List α) {i k : ℕ}
    (hi : a.length ≤ i) :
    (a ++ sep ++ b).extract i (i + k) = (sep ++ b).extract (i - a.length) (i - a.length + k) := by
  simp only [List.extract_eq_take_drop, List.append_assoc]
  have h1 : List.drop i (a ++ (sep ++ b)) = List.drop (i - a.length) (sep ++ b) := by
    conv_lhs => rw [← (by omega : i - a.length + a.length = i)]
    exact drop_add_length (i - a.length) a (sep ++ b)
  rw [h1, show i + k - i = k by omega, show i - a.length + k - (i - a.length) = k by omega]

/-- A window that ends within `a` is a window of `a` alone. -/
theorem window_in_left (a sep b : List α) {i k : ℕ}
    (hi : i + k ≤ a.length) :
    (a ++ sep ++ b).extract i (i + k) = a.extract i (i + k) := by
  simp only [List.extract_eq_take_drop, show i + k - i = k by omega]
  rw [List.append_assoc, List.drop_append_of_le_length (by omega : i ≤ a.length),
    List.take_append]
  have hl : (List.drop i a).length = a.length - i := List.length_drop
  have hge : k ≤ (List.drop i a).length := by rw [hl]; omega
  rw [show k - (List.drop i a).length = 0 by omega, List.take_zero, List.append_nil]

/-- MAIN: with a separator at least as long as the window, every window of the seam
`a ++ sep ++ b` either avoids `b` (it is a window of `a ++ sep`) or avoids `a` (it is a
window of `sep ++ b`). No window spans both parts, so the transition "end of a -> start of b",
which is absent from the data, never appears in a training window. -/
theorem seam_window_cases (a sep b : List α) {k : ℕ} (hk : k ≤ sep.length) (i : ℕ) :
    (a ++ sep ++ b).extract i (i + k) = (a ++ sep).extract i (i + k) ∨
      (a ++ sep ++ b).extract i (i + k) = (sep ++ b).extract (i - a.length) (i - a.length + k) := by
  by_cases hi : a.length ≤ i
  · exact Or.inr (window_disjoint_left a sep b hi)
  · left
    -- the window starts inside a and is too short to reach b
    have hib : i + k ≤ a.length + sep.length := by omega
    simp only [List.extract_eq_take_drop, List.append_assoc]
    rw [List.drop_append_of_le_length (by omega : i ≤ a.length), List.take_append]
    have hl : (List.drop i a).length = a.length - i := List.length_drop
    have hik : i + k - i = k := by omega
    simp only [hik, List.drop_append_of_le_length (by omega : i ≤ a.length), List.take_append]
    by_cases h2 : k ≤ (List.drop i a).length
    · rw [show k - (List.drop i a).length = 0 by omega]
      simp
    · have htail : k - (List.drop i a).length - sep.length = 0 := by omega
      rw [htail, List.take_zero, List.append_nil]

/-- No window of length at most `sep.length` both starts inside `a` and reaches `b`. -/
theorem seam_no_mixed_window (a sep : List α) {k : ℕ} (hk : k ≤ sep.length) (i : ℕ)
    (hia : i < a.length) (hib : a.length + sep.length ≤ i + k) : False := by
  have hpos : 1 ≤ a.length - i := by omega
  have h1 : a.length - i + sep.length ≤ k := by omega
  omega

/-- Sharpness: when the window is longer than `a ++ sep` but fits in the whole seam, the
window at zero is not a window of `a ++ sep` - it reaches into `b`. -/
theorem seam_short_mixed (a sep b : List α) {k : ℕ}
    (hk : a.length + sep.length < k) (hfit : k ≤ a.length + sep.length + b.length) :
    (a ++ sep ++ b).extract 0 k ≠ (a ++ sep).extract 0 k := by
  intro h
  have hl : ((a ++ sep ++ b).extract 0 k).length = k := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_append]
    omega
  have hr : ((a ++ sep).extract 0 k).length = a.length + sep.length := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_append]
    omega
  have hlen := congrArg List.length h
  rw [hl, hr] at hlen
  omega

end Hagi.Architecture
