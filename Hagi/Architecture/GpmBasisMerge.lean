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


section GpmStep

/-- **GPM-шаг точно инвариантен на защищённом span.** Шаг весов `ΔW = D·(I − UᵀU)` (проекция
строк на дополнение span входов защищённого домена, `U Uᵀ = I_k`) даёт `ΔW x = 0` для любого
`x ∈ span(U)`, т.е. `x = Uᵀ a`: выход линейной модели на домене не меняется ни на каком порядке. -/
theorem gpm_step_invariant_on_span {m : ℕ} [DecidableEq (Fin d)] [DecidableEq (Fin k)]
    [DecidableEq (Fin m)]
    (D : Matrix (Fin m) (Fin d) ℝ) (U : Matrix (Fin k) (Fin d) ℝ) (hU : U * Uᵀ = 1)
    (a : Fin k → ℝ) :
    (D * ((1 : Matrix (Fin d) (Fin d) ℝ) - Uᵀ * U)) *ᵥ (Uᵀ *ᵥ a) = 0 := by
  have hkey : ((1 : Matrix (Fin d) (Fin d) ℝ) - Uᵀ * U) *ᵥ (Uᵀ *ᵥ a) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have h2 : (Uᵀ * U) *ᵥ (Uᵀ *ᵥ a) = Uᵀ *ᵥ a := by
      simp only [Matrix.mulVec_mulVec]
      have h3 : Uᵀ * U * Uᵀ = Uᵀ * (U * Uᵀ) := Matrix.mul_assoc _ _ _
      rw [h3, hU, Matrix.mul_one]
    rw [h2, sub_self]
  have h1 : (D * ((1 : Matrix (Fin d) (Fin d) ℝ) - Uᵀ * U)) *ᵥ (Uᵀ *ᵥ a)
      = D *ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) - Uᵀ * U) *ᵥ (Uᵀ *ᵥ a)) :=
        (Matrix.mulVec_mulVec _ _ _).symm
  rw [h1, hkey, Matrix.mulVec_zero]

/-- **Стоимость защиты `k` направлений:** шаг остаётся матричным произведением на проектор
`I − UᵀU` (`O(k·d)` на строку) — то же, что GDN-2 rank-k forget (`16o`). -/
theorem gpm_step_cost_rank_k {m : ℕ} [DecidableEq (Fin d)] [DecidableEq (Fin k)] [DecidableEq (Fin m)]
    (D : Matrix (Fin m) (Fin d) ℝ) (U : Matrix (Fin k) (Fin d) ℝ) :
    D * ((1 : Matrix (Fin d) (Fin d) ℝ) - Uᵀ * U) = D - (D * Uᵀ) * U := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

end GpmStep

/-- **Проекция ПОСЛЕ квантования сохраняет GPM-защиту.** Пусть шаг сначала квантуется
поэлементно (`Q(D)`), затем проецируется: `ΔW = Q(D)·(I − UᵀU)`. Тогда `ΔW·x = 0` для
любого `x ∈ span(U)` — в точности `gpm_step_invariant_on_span` с `D' = Q(D)`.
Правило для QAT-STE: GPM-проекцию применять к квантованному обновлению, а не к исходному
(обратный порядок ломает защиту — `gpm_project_then_quant_counterexample`). -/
theorem gpm_quant_then_project_invariant {m : ℕ} [DecidableEq (Fin d)] [DecidableEq (Fin k)]
    (D : Matrix (Fin m) (Fin d) ℝ) (U : Matrix (Fin k) (Fin d) ℝ)
    (hU : U * Uᵀ = 1) (a : Fin k → ℝ) (q : ℝ → ℝ) :
    (Matrix.map D q * ((1 : Matrix (Fin d) (Fin d) ℝ) - Uᵀ * U)) *ᵥ (Uᵀ *ᵥ a) = 0 :=
  gpm_step_invariant_on_span (Matrix.map D q) U hU a

/-- **Контрпример: квантование ПОСЛЕ проекции ломает защиту.** Ортонормированный
`U = (3/5, 4/5)`, `D = (1, 1/10)`. Спроецированный шаг `D·(I − UᵀU) = (74/125, −111/250)`
обнуляет `Uᵀ` (это `gpm_step_invariant_on_span`). Тернарное квантование с порогом `1/2`
даёт `(1, 0)`, и на `Uᵀ` вклад `3/5 ≠ 0`: старый домен сдвигается. Равенство нулю — свойство
суммы, а не отдельных элементов, и поэлементное `q` его не сохраняет. -/
theorem gpm_project_then_quant_counterexample (q : ℝ → ℝ)
    (hq1 : q (74 / 125) = 1) (hq2 : q (-111 / 250) = 0) :
    let U : Fin 1 → Fin 2 → ℝ := fun _ j => if j = 0 then 3 / 5 else 4 / 5
    let D : Fin 1 → Fin 2 → ℝ := fun _ j => if j = 0 then 1 else 1 / 10
    let P : Fin 2 → Fin 2 → ℝ := fun i j => (if i = j then 1 else 0) - U 0 i * U 0 j
    let S : Fin 1 → Fin 2 → ℝ := fun i j => ∑ k, D i k * P k j
    (∑ j, S 0 j * U 0 j) = 0 ∧ (∑ j, q (S 0 j) * U 0 j) = 3 / 5 := by
  intro U D P S
  have hP : P 0 0 = 16 / 25 ∧ P 0 1 = -12 / 25 ∧ P 1 0 = -12 / 25 ∧ P 1 1 = 9 / 25 := by
    simp only [P, U]
    norm_num
  have hS : S 0 0 = 74 / 125 ∧ S 0 1 = -111 / 250 := by
    simp only [S, D, Fin.sum_univ_two]
    rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
    norm_num
  constructor
  · simp only [Fin.sum_univ_two, hS.1, hS.2, U]
    norm_num
  · simp only [Fin.sum_univ_two, hS.1, hS.2, U, hq1, hq2]
    norm_num


end Hagi.Architecture.GpmBasisMerge
