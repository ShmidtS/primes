import Mathlib.Tactic

/-!
# Хаусхолдерова голова: полугруппа и точная чётность

Архитектурный результат HAGI v6.x: `GDN2` с `S₀ = 0`, нормировкой `‖k‖₂ = 1` и срезом
`GDN_BETA_MAX = 1.9` теряет длину на чётности (`N=3 → N=8: 36%`), тогда как голова
`EXACT-HH` (`β ≡ 2`, `S₀ = I`, бинарные гейты) даёт `100%` на `N=8` и `81%` на `N=16`
(`v5.0`); в `v6.2` она добавлена **пятой** головой к четырём ассоциативным
(`avg6_tail 2.2929 → 2.2315`, `pb_fail = 0`).

Здесь формализована алгебра этой головы. Пусть `P = k̂ k̂ᵀ` — ортогональный проектор
(`P² = P`), `H(g) = I − 2gP`.

* **Замыкание (симметрическая полугруппа):** `H(g₁)·H(g₂) = H(g₁ + g₂ − 2g₁g₂)` —
  вещественное полилинейное расширение `XOR` (симпийская проверка `v6.1`).
* **Точная чётность:** для бинарных гейтов `g ∈ {0,1}` произведение по `N` шагам равно
  `H(Σ g mod 2)`: чётное число отражений — тождество, нечётное — одно отражение.
  Норма состояния сохраняется при любой длине, без затухания.

Численные claims `v5/v6` (36%, 100%, 81%) здесь не формализуются — только алгебра.
-/

namespace Hagi.Model.GDNHouseholder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `H(g) = I − 2gP` для идемпотентного `P`. -/
def hh (P : Matrix n n ℝ) (g : ℝ) : Matrix n n ℝ := 1 - (2 * g) • P

/-- `(a • P) * (b • P) = (ab) • P` для идемпотентного `P`. -/
theorem smul_mul_smul_of_idem (P : Matrix n n ℝ) (hP : P * P = P) (a b : ℝ) :
    ((a • P) * (b • P)) = (a * b) • P := by
  calc (a • P) * (b • P)
      = a • (P * (b • P)) := smul_mul_assoc _ _ _
    _ = a • (b • (P * P)) := by rw [Matrix.mul_smul]
    _ = a • (b • P) := by rw [hP]
    _ = (a * b) • P := by rw [smul_smul]

/-- **Замыкание полугруппы Хаусхолдера**: `H(g₁)·H(g₂) = H(g₁ + g₂ − 2g₁g₂)`. -/
theorem householder_closure (P : Matrix n n ℝ)
    (hP : P * P = P) (g₁ g₂ : ℝ) :
    (1 - (2 * g₁) • P) * (1 - (2 * g₂) • P) = 1 - (2 * (g₁ + g₂ - 2 * g₁ * g₂)) • P := by
  have e := smul_mul_smul_of_idem P hP (2 * g₁) (2 * g₂)
  simp only [mul_sub, sub_mul, one_mul, mul_one, e]
  have hl : ∀ a c : ℝ, (a • P) - (c • P) = (a - c) • P := fun a c => by rw [sub_smul]
  have ha : ∀ X Y : Matrix n n ℝ, (1:Matrix n n ℝ) - X - Y = 1 - (X + Y) := by
    intro X Y; abel
  have hsum : (2 * g₁) • P + ((2 * g₂) • P - (2 * g₁ * (2 * g₂)) • P)
      = (2 * g₁ + (2 * g₂ - 2 * g₁ * (2 * g₂))) • P := by
    rw [hl (2 * g₂) (2 * g₁ * (2 * g₂)), ← add_smul]
  rw [ha, hsum]
  congr 1
  ring

/-- **Точная чётность.** Произведение отражений с бинарными гейтами зависит только от
чётности числа отражений. -/
theorem householder_parity (P : Matrix n n ℝ) (hP : P * P = P) (g : List Bool) :
    (g.map (fun b => hh P (if b then 1 else 0))).prod
      = hh P (((g.count true) % 2 : ℕ) : ℝ) := by
  induction g with
  | nil => simp [hh]
  | cons b g ih =>
      have hc : ∀ b, (List.count true (b :: g)) % 2
          = ((if b then 1 else 0) + List.count true g) % 2 := by
        intro b; cases b <;> simp <;> omega
      rw [List.map_cons, List.prod_cons, ih, hc b]
      by_cases hb : b
      · subst hb
        simp only [reduceIte, hh]
        rw [householder_closure P hP 1 (((List.count true g) % 2 : ℕ) : ℝ)]
        have hmod : (1 + List.count true g) % 2 = (List.count true g % 2 + 1) % 2 := by omega
        rw [hmod]
        congr 2
        by_cases hc0 : List.count true g % 2 = 0
        · rw [hc0]; norm_num
        · have hc1 : List.count true g % 2 = 1 := by omega
          rw [hc1]; norm_num
      · have hif : (if b = true then (1:ℕ) else 0) = 0 := by rw [if_neg (fun h => hb h)]
        simp only [if_neg (fun h => hb h), hh,
          zero_smul, sub_zero, one_mul, hc b, hif, Nat.cast_zero, zero_smul, sub_zero]
        simp

/-! ## Проективное чтение спинора: инвариантность к антиподу

HAGI v11.0: на `mod-2` линейное чтение `W·q` спинорной `SU(2)`-головы даёт `0.0%`
на длинных `L` (антипод `-q` даёт противоположный знак), а `SO(3)`-проективное
чтение `β·(W·q)²` даёт `100%`. Алгебраическая причина — квадратичная форма
не различает `q` и `−q` (двойное накрытие `SU(2) → SO(3)`).
-/

/-- Линейное чтение `⟪W_i, q⟫` анти-инвариантно к антиподу. -/
theorem linear_readout_anti (w q : n → ℝ) :
    w ⬝ᵥ (-(q : n → ℝ)) = -(w ⬝ᵥ q) := by
  simp [dotProduct, Finset.sum_neg_distrib]

/-- **Проективное чтение инвариантно к антиподу.** Квадратичная форма чтения
`(⟪w, q⟫)²` не различает `q` и `−q` — это алгебраическая причина, по которой
`SO(3)`-проективное чтение `β·(W·q)²` решает `mod-2` (где линейное чтение даёт `0%`
из-за антипода `-q`), HAGI v11.0. -/
theorem quadratic_readout_antipode_invariant (w q : n → ℝ) (β : ℝ) :
    β * (w ⬝ᵥ (-(q : n → ℝ))) ^ 2 = β * (w ⬝ᵥ q) ^ 2 := by
  rw [linear_readout_anti, neg_sq]

/-! ## Оператор забывания `I − βkkᵀ`: нерастяжимость и цена клипа

Вдоль направления `k` оператор `I − βkkᵀ` действует как умножение на `1 − β`
(ортогонально `k` — тождественно). Нерастяжимость `(1−β)² ≤ 1` эквивалентна
`β ∈ [0, 2]` (символьная проверка HAGI v14.0: `(1−β)² − 1 = β(β−2)`).

* При `β = 2` (точное отражение Хаусхолдера) `|1−β|^N = 1` при любом `N`.
* При `β = 2 − ε`, `0 < ε ≤ 1`: `|1−β|^N = (1−ε)^N < 1` — экспоненциальное затухание.
  Клип `GDN_BETA_MAX = 1.9` даёт `0.9^32 = 0.034`, уничтожая чётность
  (замер v12.0: горизонт `L = 16 → 32` при `β = 2`).
-/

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

end Hagi.Model.GDNHouseholder
