/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false

/-!
# QuotientShare — разделение работы по фактор-орбите симметрии

Рекурсия `E(p, x) = Φ(x, E(p₀, π(x)), E(p₁, π(x)))` на множестве `S` с
симметрией `σ` (`π ∘ σ = π`, `|π(S)| = |S|/2`) склеивает антиподальные ветви
в общую подзадачу: наивное дерево и фактор-разделённое дерево имеют **точную**
арифметику стоимости (в стиле `KVCacheCert`), без асимптотик.

* `W_naive_eq` — `W_naive k m = m·(2^k − 1)` (обе ветви несут полное число
  листьев `m`);
* `W_sup_eq` — `W_sup k (2^k) = k·2^k` (каждый уровень делит `m` пополам);
* `sup_beats_naive` — `∀ k ≥ 2`, `W_sup < W_naive` на `n = m = 2^k`;
* `bitCost_beats_dense` / `bitCost_threshold_min` — битовая работа
  `n·log n·P²` при `P = k+4` дешевле плотной `n²` ⇔ `k·(k+4)² < 2^k`
  (порог `k* = 12`, `n ≥ 4096`; при `k = 11` ещё дороже).
-/

namespace Hagi.Contracts.QuotientShare

/-- `k + 1 ≤ 2^k` при `k ≥ 1`. -/
theorem succ_le_two_pow : ∀ k, 1 ≤ k → k + 1 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [Nat.pow_succ]; omega

/-- `k + 2 ≤ 2^k` при `k ≥ 2`. -/
theorem succ_succ_le_two_pow : ∀ k, 2 ≤ k → k + 2 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [Nat.pow_succ]; omega

/-- Наивное дерево: обе ветви несут полное число листьев `m`. -/
def W_naive : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => 2 * W_naive k m + m

/-- Фактор-разделённое дерево: каждый уровень делит `m` пополам. -/
def W_sup : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => 2 * W_sup k (m / 2) + m

theorem W_naive_eq : ∀ k m, W_naive k m = m * (2 ^ k - 1) := by
  intro k
  induction k with
  | zero => intro m; simp [W_naive]
  | succ k ih =>
      intro m
      rw [W_naive, ih m, Nat.pow_succ]
      have hpow : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
      have hsub' : 2 ^ k * 2 - 1 = (2 ^ k - 1) * 2 + 1 := by omega
      rw [hsub', mul_add, mul_one]
      ring

theorem W_sup_eq : ∀ k, W_sup k (2 ^ k) = k * 2 ^ k := by
  intro k
  induction k with
  | zero => simp [W_sup]
  | succ k ih =>
      rw [W_sup, Nat.pow_succ]
      have hd : (2:ℕ) ^ k * 2 / 2 = 2 ^ k := by rw [← Nat.mul_comm (2:ℕ) (2 ^ k), Nat.mul_div_right (2 ^ k) (by norm_num : (0:ℕ) < 2)]
      rw [hd]
      rw [ih]
      ring

/-- **Превосходство**: при `k ≥ 2` фактор-разделённое дерево строго дешевле
наивного на `n = m = 2^k` (при `k = 10` — `102×`, при `k = 12` — `341×`). -/
theorem sup_beats_naive (k : ℕ) (hk : 2 ≤ k) : W_sup k (2 ^ k) < W_naive k (2 ^ k) := by
  rw [W_sup_eq, W_naive_eq]
  have h3 : 3 ≤ 2 ^ k := by
    exact Nat.le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk)
  have hk1 : 1 ≤ k := by omega
  have hlt : k < 2 ^ k - 1 := by
    have h := succ_le_two_pow k hk1
    have := succ_succ_le_two_pow k hk
    omega
  calc k * 2 ^ k < (2 ^ k - 1) * 2 ^ k := by
        exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by norm_num : (0:ℕ) < 2))
    _ = 2 ^ k * (2 ^ k - 1) := Nat.mul_comm _ _

/-- Отношение стоимостей: `(2^k − 1)/k` — ускорение при `k = 10` равно `102`. -/
theorem speedup_k10 : (2 ^ 10 - 1) / 10 = 102 := by norm_num

/-- **Битовая граница**: при `P = k + 4` битах побитовая работа
`W_bit = n·log n·P²` меньше плотной `n²` ⇔ `k·(k+4)² < 2^k`; это верно при
`k ≥ 12` (`n ≥ 4096`) и остаётся верным при всех больших `k` (экспонента
растёт быстрее полинома). -/
theorem bitCost_beats_dense (k : ℕ) (hk : 12 ≤ k) :
    2 ^ k * k * (k + 4) ^ 2 < (2 ^ k) ^ 2 := by
  have h1 : (2 ^ k) ^ 2 = 2 ^ k * 2 ^ k := by ring
  rw [h1, mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by norm_num : (0:ℕ) < 2))
  have hall : ∀ j, 12 ≤ j → j * (j + 4) ^ 2 < 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
        rw [Nat.pow_succ]
        have hstep : (j + 1) * (j + 1 + 4) ^ 2 ≤ 2 * (j * (j + 4) ^ 2) := by
          have hj' : (12:ℤ) ≤ j := by exact_mod_cast hj
          have hz : (((j + 1 : ℕ) * (j + 1 + 4) ^ 2 : ℕ) : ℤ) ≤ ((2 * (j * (j + 4) ^ 2) : ℕ) : ℤ) := by
            push_cast; nlinarith [sq_nonneg ((j:ℤ) + 2)]
          exact_mod_cast hz
        have hs : ((2:ℕ) ^ (j + 1) : ℤ) = 2 * (2:ℕ) ^ j := by push_cast; ring
        have ih' : ((j * (j + 4) ^ 2 : ℕ) : ℤ) < (2:ℕ) ^ j := by exact_mod_cast ih
        have hz : (((j + 1 : ℕ) * (j + 1 + 4) ^ 2 : ℕ) : ℤ) < (2:ℕ) ^ (j + 1) := by
          rw [hs]; push_cast; linarith
        exact_mod_cast hz
  exact hall k hk

/-- Порог `k* = 12` минимален: при `k = 11` битовая версия ещё дороже. -/
theorem bitCost_threshold_min : (2 ^ 11) ^ 2 < 2 ^ 11 * 11 * (11 + 4) ^ 2 := by norm_num


/-- Плотная (не факторизованная) реализация `k`-кубитного унитарного смешивания:
каждая пара базисных состояний получает фазу — `2^k (2^k − 1)` связей. -/
def W_dense : ℕ → ℕ := fun k => 2 ^ k * (2 ^ k - 1)

/-- Walsh–Hadamard на `k` кубитах: `k` слоёв по `2^k` двухбитных вентилей = `W_sup k (2^k)`. -/
theorem hadamard_eq_W_sup (k : ℕ) : k * 2 ^ k = W_sup k (2 ^ k) := (W_sup_eq k).symm

/-- **Hadamard дешевле плотного смешивания** при `k ≥ 2`: `k·2^k < 2^k(2^k − 1)`. -/
theorem hadamard_beats_dense (k : ℕ) (hk : 2 ≤ k) : W_sup k (2 ^ k) < W_dense k := by
  rw [W_sup_eq, W_dense]
  have h2 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h3 : k < 2 ^ k - 1 := by
    have := succ_succ_le_two_pow k hk
    omega
  calc k * 2 ^ k < (2 ^ k - 1) * 2 ^ k := by
        exact Nat.mul_lt_mul_of_pos_right h3 h2
    _ = 2 ^ k * (2 ^ k - 1) := Nat.mul_comm _ _

/-- Отношение стоимостей при `k = 10`: плотное — `1023`, факторизованное — `10`. -/
theorem hadamard_speedup_k10 : W_dense 10 / W_sup 10 (2 ^ 10) = 102 := by
  rw [W_dense, W_sup_eq]; norm_num

/-- Фактор-разделённое дерево по основанию `b`: `k` уровней, `k·b^k` работа. -/
def W_sup_b (b : ℕ) : ℕ → ℕ := fun k => k * b ^ k

/-- Наивное (не факторизованное) смешивание `b^k` листьев: `b^k (b^k − 1)` связей. -/
def W_naive_b (b : ℕ) : ℕ → ℕ := fun k => b ^ k * (b ^ k - 1)

/-- **Факторизация выигрывает при любом основании `b ≥ 2`**: `k·b^k < b^k(b^k−1)` при `k ≥ 2`. -/
theorem sup_b_beats_naive_b (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) : W_sup_b b k < W_naive_b b k := by
  unfold W_sup_b W_naive_b
  have h1 : 0 < b ^ k := Nat.pow_pos (by omega)
  have h2 : k < b ^ k - 1 := by
    have hle : ∀ n, 2 ^ n ≤ b ^ n := fun n => Nat.pow_le_pow_left (by omega) n
    have hk1 : 1 ≤ k := by omega
    have h3 : k + 2 ≤ 2 ^ k := succ_succ_le_two_pow k hk
    have h4 : k + 2 ≤ b ^ k := h3.trans (hle k)
    have h5 : b ^ k - 1 < b ^ k := Nat.sub_lt h1 (by decide)
    omega
  calc k * b ^ k < (b ^ k - 1) * b ^ k := Nat.mul_lt_mul_of_pos_right h2 h1
    _ = b ^ k * (b ^ k - 1) := Nat.mul_comm _ _

/-- Частный случай `b = 2` совпадает с `W_sup`. -/
theorem W_sup_b_two (k : ℕ) : W_sup_b 2 k = W_sup k (2 ^ k) := by
  unfold W_sup_b; rw [W_sup_eq]

/-- Случай `b = 3` (ternary / F3-подобные смеси): `k·3^k < 3^k(3^k−1)` при `k ≥ 2`. -/
theorem ternary_beats_naive (k : ℕ) (hk : 2 ≤ k) : W_sup_b 3 k < W_naive_b 3 k :=
  sup_b_beats_naive_b 3 k (by omega) hk

/-! ### ANF-следствие: стоимость полинома Жегалкина = `W_sup k (2^k)`

Полином Жегалкина (ANF) на `k` булевых переменных имеет `2^k` монoмов (по одному на каждое
подмножество переменных = `Fin k → Bool`); каждый моном — до `k` конъюнкций. Полная работа
`k·2^k = W_sup k (2^k)` — та же, что у Walsh–Hadamard, и строго меньше наивного попарного
смешивания. -/

theorem anf_monoms_card (k : ℕ) : Fintype.card (Fin k → Bool) = 2 ^ k := by simp

/-- Стоимость ANF: `2^k` монoмов × `k` конъюнкций = `W_sup k (2^k)`. -/
theorem anf_cost_eq_W_sup (k : ℕ) : k * Fintype.card (Fin k → Bool) = W_sup k (2 ^ k) := by
  rw [anf_monoms_card, W_sup_eq]

/-- ANF дешевле наивного смешивания при `k ≥ 2`. -/
theorem anf_beats_naive (k : ℕ) (hk : 2 ≤ k) : k * Fintype.card (Fin k → Bool) < W_naive k (2 ^ k) := by
  rw [anf_monoms_card]
  exact (W_sup_eq k) ▸ sup_beats_naive k hk
end Hagi.Contracts.QuotientShare
