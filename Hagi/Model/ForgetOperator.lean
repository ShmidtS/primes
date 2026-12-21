import Mathlib.Tactic

/-!
# Оператор забывания `I − βkkᵀ`: нерастяжимость и цена клипа

Вдоль направления `k` оператор `I − βkkᵀ` действует как умножение на `1 − β`
(ортогонально `k` — тождественно). Нерастяжимость `(1−β)² ≤ 1` эквивалентна
`β ∈ [0, 2]` (символьная проверка HAGI v14.0: `(1−β)² − 1 = β(β−2)`).

* При `β = 2` (точное отражение Хаусхолдера) `|1−β|^N = 1` при любом `N`.
* При `β = 2 − ε`, `0 < ε ≤ 1`: `|1−β|^N = (1−ε)^N < 1` — экспоненциальное затухание.
  Клип `GDN_BETA_MAX = 1.9` даёт `0.9^32 = 0.034`, уничтожая чётность
  (замер v12.0: горизонт `L = 16 → 32` при `β = 2`).

Формально здесь — только скалярный множитель `1 − β` вдоль `k`; спектр самого
оператора `I − βkkᵀ` — `Hagi/External/MemT/GDN2Spectral.lean`. Само отражение
(в матричной и векторной форме) — `Hagi/Model/HouseholderReflection.lean`.
-/

namespace Hagi.Model.ForgetOperator

/-- Тождество оператора забывания на направлении `k`: `(1−β)² − 1 = β(β−2)`. -/
theorem forget_sq_identity (β : ℝ) : (1 - β) ^ 2 - 1 = β * (β - 2) := by ring

/-- **Нерастяжимость ⟺ `β ∈ [0, 2]`.** Коэффициент `1−β` оператора `I − βkkᵀ` вдоль `k`
не растягивает (`(1−β)² ≤ 1`) тогда и только тогда, когда `β ∈ [0, 2]`. -/
theorem forget_nonexpansive_iff (β : ℝ) : (1 - β) ^ 2 ≤ 1 ↔ 0 ≤ β ∧ β ≤ 2 := by
  constructor
  · intro h
    have h1 : |1 - β| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h
    have := abs_le.1 h1
    constructor <;> linarith
  · rintro ⟨h0, h2⟩
    have h1 : |1 - β| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (sq_le_one_iff_abs_le_one _).2 h1

/-- **Точное отражение не затухает.** При `β = 2` коэффициент `1−β = −1`, и после
любого числа `N` шагов модуль равен `1` — тогда как при `β = 1.9` он убывает как
`0.9^N` (`N = 32`: `0.034`). Это причина, по которой клип `GDN_BETA_MAX = 1.9` ломает
чётность, а `β = 2` сохраняет её (HAGI v12/v13). -/
theorem reflect_no_decay (N : ℕ) : |(1 - (2:ℝ)) ^ N| = 1 := by
  have : (1 - (2:ℝ)) = -(1:ℝ) := by norm_num
  rw [this, abs_pow, abs_neg, abs_one, one_pow]

/-- Затухание при `β = 2 − ε`, `0 < ε ≤ 1`, `N > 0`: модуль коэффициента после `N`
шагов равен `(1 − ε)^N < 1` и убывает к нулю. -/
theorem clip_decays (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {N : ℕ} (hN : 0 < N) :
    |(1 - (2 - ε)) ^ N| = (1 - ε) ^ N ∧ (1 - ε) ^ N < 1 := by
  have h1 : (1:ℝ) - (2 - ε) = -(1 - ε) := by ring
  have hnn : 0 ≤ 1 - ε := by linarith
  constructor
  · rw [h1, abs_pow, abs_neg, abs_of_nonneg hnn]
  · exact pow_lt_one₀ hnn (by linarith) hN.ne'

open scoped Matrix in
/-- Матричный отражатель `R i j = δ_ij − β·k_i·k_j` (`‖k‖² = 1`): `RᵀR = I + β(β−2)·kkᵀ`. -/
theorem reflector_gram {n : Type} [Fintype n] [DecidableEq n] (k : n → ℝ)
    (hk : ∑ i, k i * k i = 1) (β : ℝ) :
    (Matrix.of fun (i j : n) => (if i = j then (1 : ℝ) else 0) - β * k i * k j)ᵀ *
        (Matrix.of fun (i j : n) => (if i = j then (1 : ℝ) else 0) - β * k i * k j)
      = (1 : Matrix n n ℝ) + (β * (β - 2)) • Matrix.of fun (i j : n) => k i * k j := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have expand : ∀ l : n, ((if l = i then (1 : ℝ) else 0) - β * k l * k i)
        * ((if l = j then (1 : ℝ) else 0) - β * k l * k j)
      = (if l = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)
        - β * (if l = i then (1 : ℝ) else 0) * k l * k j
        - β * k l * k i * (if l = j then (1 : ℝ) else 0)
        + β ^ 2 * (k l * k l) * k i * k j := fun l => by ring
  rw [Finset.sum_congr rfl (fun l _ => expand l), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, hk]
  have h2 : (∑ l, β * k l * k i * (if l = j then (1 : ℝ) else 0)) = β * k j * k i := by
    simp
  have h1 : (∑ l, β * (if l = i then (1 : ℝ) else 0) * k l * k j) = β * k i * k j := by
    simp
  rw [h1, h2]
  have hs1 : (∑ x, (if x = i then (1 : ℝ) else 0) * (if x = j then (1 : ℝ) else 0))
      = if i = j then (1 : ℝ) else 0 := by
    by_cases hij : i = j
    · simp [hij]
    · simp [fun h : j = i => hij h.symm, eq_comm]
  have hs2 : (∑ x, β ^ 2 * (k x * k x) * k i * k j) = β ^ 2 * k i * k j := by
    rw [show (∑ x, β ^ 2 * (k x * k x) * k i * k j) = ∑ x, (β ^ 2 * k i * k j) * (k x * k x) from
      Finset.sum_congr rfl fun x _ => by ring]
    rw [← Finset.mul_sum, hk, mul_one]
  rw [hs1, hs2]
  ring
open scoped Matrix in
/-- Фазовый переход при `β = 2`: отражатель (`‖k‖² = 1`) ортогонален тогда и только
тогда, когда `β = 0` или `β = 2` (в частности `β = 1.9` — не ортогонален). -/
theorem reflector_orthogonal_iff {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (k : n → ℝ)
    (hk : ∑ i, k i * k i = 1) (β : ℝ) :
    (Matrix.of fun (i j : n) => (if i = j then (1 : ℝ) else 0) - β * k i * k j)ᵀ *
        (Matrix.of fun (i j : n) => (if i = j then (1 : ℝ) else 0) - β * k i * k j)
      = (1 : Matrix n n ℝ) ↔ β = 0 ∨ β = 2 := by
  classical
  rw [reflector_gram k hk β]
  constructor
  · intro h
    have hne : ∃ i : n, k i ≠ 0 := by
      by_contra hc
      push_neg at hc
      have h0 : (∑ i, k i * k i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc i]; ring
      linarith [hk, h0]
    obtain ⟨i, hi⟩ := hne
    have e1 := congrArg (fun M : Matrix n n ℝ => M i i) h
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] at e1
    have : β * (β - 2) = 0 := by
      have h1 : β * (β - 2) * (k i * k i) = 0 := by linarith [e1]
      have h2 : k i * k i ≠ 0 := mul_ne_zero hi hi
      exact (mul_eq_zero.mp h1).resolve_right h2
    have := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (β - 1) ^ 2 = (1 : ℝ) ^ 2)
    rcases this with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · simp
    · simp
/-- Для `c = 1 − e^{iθ}`: `c̄·c = c + c̄` (т.е. `|c|² = 2·Re c`). -/
theorem one_sub_exp_conj (θ : ℝ) :
    (starRingEnd ℂ (1 - Complex.exp (Complex.I * θ))) * (1 - Complex.exp (Complex.I * θ))
      = (1 - Complex.exp (Complex.I * θ)) + starRingEnd ℂ (1 - Complex.exp (Complex.I * θ)) := by
  have hE : (starRingEnd ℂ (Complex.exp (Complex.I * θ))) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have : -Complex.I * ↑θ + Complex.I * ↑θ = 0 := by ring
    rw [this, Complex.exp_zero]
  simp only [map_sub, map_one]
  rw [mul_sub, sub_mul, sub_mul, one_mul, hE, mul_one]
  ring
/-- Комплексно-унитарный отражатель: `w = z − c·⟨k,z⟩·k` с `‖k‖² = 1` сохраняет
эрмитову норму точно для любого `c` с `c̄·c = c + c̄` (в частности `c = 1 − e^{iθ}`:
`θ = π` — вещественное отражение `β = 2`, `θ = 2π/m` — порядок `m`). -/
theorem unitary_reflector_norm {n : Type} [Fintype n] (k z : n → ℂ) (c : ℂ)
    (hk : ∑ i, (starRingEnd ℂ (k i)) * k i = 1)
    (hc : (starRingEnd ℂ c) * c = c + starRingEnd ℂ c) :
    ∑ i, (starRingEnd ℂ (z i - c * (∑ j, (starRingEnd ℂ (k j)) * z j) * k i))
        * (z i - c * (∑ j, (starRingEnd ℂ (k j)) * z j) * k i)
      = ∑ i, (starRingEnd ℂ (z i)) * z i := by
  classical
  set s : ℂ := ∑ j, (starRingEnd ℂ (k j)) * z j with hs
  have hstar : ∀ i : n, (starRingEnd ℂ (z i - c * s * k i)) * (z i - c * s * k i)
      = (starRingEnd ℂ (z i)) * z i - (starRingEnd ℂ (c * s)) * ((starRingEnd ℂ (k i)) * z i)
        - c * s * ((starRingEnd ℂ (z i)) * k i)
        + (starRingEnd ℂ (c * s)) * (c * s) * ((starRingEnd ℂ (k i)) * k i) := by
    intro i
    rw [map_sub, map_mul, map_mul]
    ring
  simp only [hstar, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ i, (starRingEnd ℂ (k i)) * z i) = s from rfl]
  have hsk : (∑ i, (starRingEnd ℂ (z i)) * k i) = starRingEnd ℂ s := by
    rw [hs, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [map_mul]; rw [Complex.conj_conj]; ring
  rw [hsk, hk]
  have hcs : (starRingEnd ℂ (c * s)) * (c * s)
      = (starRingEnd ℂ (c * s)) * s + c * s * (starRingEnd ℂ s) := by
    rw [map_mul]
    calc (starRingEnd ℂ c) * (starRingEnd ℂ s) * (c * s)
        = ((starRingEnd ℂ c) * c) * ((starRingEnd ℂ s) * s) := by ring
      _ = (c + starRingEnd ℂ c) * ((starRingEnd ℂ s) * s) := by rw [hc]
      _ = (starRingEnd ℂ c) * (starRingEnd ℂ s) * s + c * s * (starRingEnd ℂ s) := by ring
  rw [mul_one, mul_assoc, hcs]
  ring
/-- Умножение на `φ` в кольце золотых целых `ℤ[φ]` — одно сложение:
`(a + bφ)·φ = b + (a + b)φ` (ни одного умножения, `φ² = φ + 1`). -/
theorem golden_mul_add (a b φ : ℝ) (hφ : φ ^ 2 = φ + 1) : (a + b * φ) * φ = b + (a + b) * φ := by
  rw [add_mul, mul_assoc, ← pow_two, hφ]
  ring
end Hagi.Model.ForgetOperator
