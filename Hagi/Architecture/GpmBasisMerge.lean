import Mathlib.Tactic
import Hagi.Architecture.CortexFiber
import Hagi.Architecture.SpaceDecoupling

/-!
# GpmBasisMerge — объединение базисов с сохранением span старого

Рантайм `_merge_keep_old` (HAGI_v2 f561b7d): новые векторы ортогонализуются
относительно старого базиса, в базис попадают все старые столбцы плюс остаток;
старое подпространство НЕ отбрасывается (раньше `qr(concat)[:, :max_k]` мог
выбросить старые направления → катастрофическое забывание защищённых задач).

Формально: `hcat Uo Q` — горизонтальная конкатенация; `hcat_span_old` — каждый
столбец `Uo` лежит в образе `hcat Uo Q` (span старого сохранён),
`hcat_span_new` — каждый столбец `Q` лежит в образе (новые добавлены).
-/

namespace Hagi.Architecture.GpmBasisMerge

open Matrix

variable {d c k : ℕ}

/-- Стандартный базисный вектор. -/
def e {n : ℕ} (j : Fin n) : Fin n → ℝ := fun x => if x = j then 1 else 0

@[simp] theorem e_self {n : ℕ} (j : Fin n) : e j j = 1 := by simp [e]

theorem e_ne {n : ℕ} {j x : Fin n} (h : x ≠ j) : e j x = 0 := by simp [e, h]

theorem natAdd_ne_castAdd (c k j : ℕ) (h : j < c) (x : Fin k) :
    (Fin.natAdd c x : Fin (c + k)) ≠ Fin.castAdd k ⟨j, h⟩ := by
  intro he; have := Fin.val_eq_of_eq he; simp at this; omega

theorem castAdd_ne_natAdd (c k j : ℕ) (h : j < k) (x : Fin c) :
    (Fin.castAdd k x : Fin (c + k)) ≠ Fin.natAdd c ⟨j, h⟩ := by
  intro he; have := Fin.val_eq_of_eq he; simp at this; omega

/-- Горизонтальная конкатенация `Uo : d×c` и `Q : d×k`. -/
def hcat (Uo : Matrix (Fin d) (Fin c) ℝ) (Q : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin (c + k)) ℝ := Matrix.of fun i j =>
  if h : j.val < c then Uo i ⟨j.val, h⟩ else Q i ⟨j.val - c, by omega⟩

theorem hcat_left (Uo : Matrix (Fin d) (Fin c) ℝ) (Q : Matrix (Fin d) (Fin k) ℝ)
    (i : Fin d) (j : Fin c) : hcat Uo Q i (Fin.castAdd k j) = Uo i j := by
  simp [hcat]

theorem hcat_right (Uo : Matrix (Fin d) (Fin c) ℝ) (Q : Matrix (Fin d) (Fin k) ℝ)
    (i : Fin d) (j : Fin k) : hcat Uo Q i (Fin.natAdd c j) = Q i j := by
  simp [hcat]

theorem hcat_mulVec (Uo : Matrix (Fin d) (Fin c) ℝ) (Q : Matrix (Fin d) (Fin k) ℝ)
    (x : Fin (c + k) → ℝ) (i : Fin d) :
    (hcat Uo Q).mulVec x i =
      ∑ j, Uo i j * x (Fin.castAdd k j) + ∑ j, Q i j * x (Fin.natAdd c j) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add (fun j => hcat Uo Q i j * x j)]
  simp [hcat_left, hcat_right]

/-- Объединение сохраняет span старого: столбец `Uo` — образ базисного вектора. -/
theorem hcat_span_old (Uo : Matrix (Fin d) (Fin c) ℝ) (Q : Matrix (Fin d) (Fin k) ℝ)
    (j : Fin c) : (hcat Uo Q).mulVec (e (Fin.castAdd k j)) = Uo.mulVec (e j) := by
  funext i
  rw [hcat_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  have h1 : (∑ x, Q i x * e (Fin.castAdd k j) (Fin.natAdd c x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [e_ne (natAdd_ne_castAdd c k j.val j.isLt x)]; ring
  have h2 : (∑ x, Uo i x * e (Fin.castAdd k j) (Fin.castAdd k x)) = Uo i j := by
    rw [Finset.sum_eq_single j]
    · rw [e_self]; ring
    · intro b _ hb; rw [e_ne (fun h => hb (Fin.castAdd_inj.mp h))]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, h2, Finset.sum_eq_single j]
  · rw [e_self]; ring
  · intro b _ hb; rw [e_ne hb]; ring
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Объединение добавляет span новых: столбец `Q` — образ базисного вектора. -/
theorem hcat_span_new (Uo : Matrix (Fin d) (Fin c) ℝ) (Q : Matrix (Fin d) (Fin k) ℝ)
    (j : Fin k) : (hcat Uo Q).mulVec (e (Fin.natAdd c j)) = Q.mulVec (e j) := by
  funext i
  rw [hcat_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  have h1 : (∑ x, Uo i x * e (Fin.natAdd c j) (Fin.castAdd k x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [e_ne (castAdd_ne_natAdd c k j.val j.isLt x)]; ring
  have h2 : (∑ x, Q i x * e (Fin.natAdd c j) (Fin.natAdd c x)) = Q i j := by
    rw [Finset.sum_eq_single j]
    · rw [e_self]; ring
    · intro b _ hb; rw [e_ne (fun h => hb (by
        have := Fin.val_eq_of_eq h; simp at this; omega))]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, h2, Finset.sum_eq_single j]
  · rw [e_self]; ring
  · intro b _ hb; rw [e_ne hb]; ring
  · intro h; exact absurd (Finset.mem_univ j) h

end Hagi.Architecture.GpmBasisMerge
