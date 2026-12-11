import Hagi.Probability.RademacherFourth

/-!
# RademacherKhinchin — точное тождество Хинчина для четвёртого момента

Синтез V11 (п. Б.2, TO-CODE 20ca): для независимых знаков `rᵢ`
`E[(∑ aᵢ rᵢ)⁴] = 3·(∑ aᵢ²)² − 2·∑ aᵢ⁴ ≤ 3·‖a‖₂⁴` — оптимальная константа
`C₄ = 3` (Khinchine, 1923) с точным остатком `2·‖a‖₄⁴`. Отсюда —
константы в мини-батчевых/Радемахеровских оценках концентрации.

Формализовано над равномерным средним по всем `2^k` векторам знаков
(`sgnc`, `avg_sgnc_four` из `RademacherFourth`), без новых аксиом:
* `four_expand`, `swap3` — раскрытие четвёртой степени суммы и перенос
  знакового суммирования внутрь;
* `fourth_expect` — среднее как сумма `aᵢaⱼaₗaₘ·[разбиение на пары]`;
* `pair_indicator_nat`, `pair_indicator` — точечное включение-исключение
  `[pair] + 2·[все равны] = [A] + [B] + [C]`;
* `sum_diag`, `sum_pair_A/B/C`, `sum_diag4` — свёртка индикаторов
  (каждая пара даёт `(∑a²)²`, диагональ даёт `∑a⁴`);
* `khinchin_fourth` — точное тождество; `khinchin_fourth_le` — граница `≤ 3‖a‖₂⁴`.
-/
open scoped BigOperators
namespace Hagi.Probability
theorem sq_expand {k : ℕ} (f : Fin k → ℝ) : (∑ i, f i) ^ 2 = ∑ i, ∑ j, f i * f j := by
  rw [sq, Finset.sum_mul_sum]
theorem four_expand {k : ℕ} (f : Fin k → ℝ) :
    (∑ i, f i) ^ 4 = ∑ i, ∑ j, ∑ l, ∑ m, f i * f j * f l * f m := by
  have h4 : (∑ i, f i) ^ 4 = ((∑ i, f i) ^ 2) ^ 2 := by rw [← pow_mul]
  have h2 : (∑ i, f i) ^ 2 = ∑ i, ∑ j, f i * f j := sq_expand f
  rw [h4, h2, sq_expand]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
/-- Сумма по `c` проносится через три вложенные суммы. -/
theorem swap3 {k : ℕ} (G : (Fin k → ZMod 2) → Fin k → Fin k → Fin k → Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, ∑ i, ∑ j, ∑ l, ∑ m, G c i j l m)
      = ∑ i, ∑ j, ∑ l, ∑ m, ∑ c : Fin k → ZMod 2, G c i j l m := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
theorem fourth_expect {k : ℕ} (hk : k ≠ 0) (a : Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, (∑ i, a i * sgnc c i) ^ 4) / (2 : ℝ) ^ k
      = ∑ i, ∑ j, ∑ l, ∑ m, a i * a j * a l * a m *
          (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0) := by
  have hstep : ∀ c : Fin k → ZMod 2, (∑ i, a i * sgnc c i) ^ 4
      = ∑ i, ∑ j, ∑ l, ∑ m, (a i * a j * a l * a m) *
          (sgnc c i * sgnc c j * sgnc c l * sgnc c m) := by
    intro c
    rw [four_expand]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl (fun c _ => hstep c), swap3]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  have e : (∑ c : Fin k → ZMod 2, (a i * a j * a l * a m) *
      (sgnc c i * sgnc c j * sgnc c l * sgnc c m))
      = (a i * a j * a l * a m) *
        (∑ c : Fin k → ZMod 2, sgnc c i * sgnc c j * sgnc c l * sgnc c m) :=
    (Finset.mul_sum _ _ _).symm
  rw [← Finset.sum_div, e, mul_div_assoc]
  congr 1
  exact avg_sgnc_four i j l m hk
/-- Точечное включение-исключение (в натуральных значениях): индикатор
«разбиение на две пары» плюс удвоенный индикатор «все четыре равны» равен
сумме трёх индикаторов пар. -/
theorem pair_indicator_nat (i j l m : ℕ) :
    ((if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0)
      + 2 * (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0))
      = (if i = j ∧ l = m then (1:ℝ) else 0) + (if i = l ∧ j = m then (1:ℝ) else 0)
        + (if i = m ∧ j = l then (1:ℝ) else 0) := by
  by_cases h1 : i = j <;> by_cases h2 : i = l <;> by_cases h3 : i = m <;>
    by_cases h4 : j = l <;> by_cases h5 : j = m <;> by_cases h6 : l = m <;>
    simp [*] at * <;> (try norm_num) <;> omega
theorem pair_indicator {k : ℕ} (i j l m : Fin k) :
    ((if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0)
      + 2 * (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0))
      = (if i = j ∧ l = m then (1:ℝ) else 0) + (if i = l ∧ j = m then (1:ℝ) else 0)
        + (if i = m ∧ j = l then (1:ℝ) else 0) := by
  simpa only [Fin.val_eq_val] using pair_indicator_nat i.val j.val l.val m.val

theorem sum_diag {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    (∑ j, if i = j then a i * a j else (0:ℝ)) = a i ^ 2 := by
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem sum_pair_A {k : ℕ} (a : Fin k → ℝ) :
    (∑ i, ∑ j, ∑ l, ∑ m, a i * a j * a l * a m *
      (if i = j ∧ l = m then (1:ℝ) else 0)) = (∑ i, a i ^ 2) ^ 2 := by
  have key : ∀ i j l m : Fin k, a i * a j * a l * a m * (if i = j ∧ l = m then (1:ℝ) else 0)
      = (if i = j then a i * a j else 0) * (if l = m then a l * a m else 0) := by
    intro i j l m; by_cases h : i = j <;> by_cases h' : l = m <;> simp [h, h'] <;> ring
  simp only [key, ← Finset.mul_sum, sum_diag, ← Finset.sum_mul, sq]
theorem sum_pair_B {k : ℕ} (a : Fin k → ℝ) :
    (∑ i, ∑ j, ∑ l, ∑ m, a i * a j * a l * a m *
      (if i = l ∧ j = m then (1:ℝ) else 0)) = (∑ i, a i ^ 2) ^ 2 := by
  have key : ∀ i j l m : Fin k, a i * a j * a l * a m * (if i = l ∧ j = m then (1:ℝ) else 0)
      = (if i = l then a i * a l else 0) * (if j = m then a j * a m else 0) := by
    intro i j l m; by_cases h : i = l <;> by_cases h' : j = m <;> simp [h, h'] <;> ring
  simp only [key, ← Finset.mul_sum, sum_diag, ← Finset.sum_mul, sq]
theorem sum_pair_C {k : ℕ} (a : Fin k → ℝ) :
    (∑ i, ∑ j, ∑ l, ∑ m, a i * a j * a l * a m *
      (if i = m ∧ j = l then (1:ℝ) else 0)) = (∑ i, a i ^ 2) ^ 2 := by
  have key : ∀ i j l m : Fin k, a i * a j * a l * a m * (if i = m ∧ j = l then (1:ℝ) else 0)
      = (if i = m then a i * a m else 0) * (if j = l then a j * a l else 0) := by
    intro i j l m; by_cases h : i = m <;> by_cases h' : j = l <;> simp [h, h'] <;> ring
  simp only [key, ← Finset.mul_sum, sum_diag, ← Finset.sum_mul, sq]
theorem sum_diag4 {k : ℕ} (a : Fin k → ℝ) :
    (∑ i, ∑ j, ∑ l, ∑ m, a i * a j * a l * a m *
      (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)) = ∑ i, a i ^ 4 := by
  have key : ∀ i j l m : Fin k, a i * a j * a l * a m *
        (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)
      = (if i = j then a i * a j else 0) * ((if l = m then a l * a m else 0) * (if j = l then 1 else 0)) := by
    intro i j l m
    by_cases h1 : i = j <;> by_cases h2 : j = l <;> by_cases h3 : l = m <;>
      simp [h1, h2, h3] <;> ring
  have inner : ∀ (i : Fin k) (c : ℝ),
      (∑ m, (if i = m then a i * a m else (0:ℝ)) * c) = a i ^ 2 * c := by
    intro i c; rw [← Finset.sum_mul, sum_diag]
  simp only [key, Finset.mul_sum, ← Finset.mul_sum]
  have inner2 : ∀ (i : Fin k) (c : ℝ),
      (∑ m, c * (if i = m then a i * a m else (0:ℝ))) = c * a i ^ 2 := by
    intro i c; rw [← Finset.mul_sum, sum_diag]
  simp only [inner, inner2]
  have inner3 : ∀ (j : Fin k), (∑ m, a m ^ 2 * (if j = m then (1:ℝ) else 0)) = a j ^ 2 := by
    intro j
    have h : (∑ m, a m ^ 2 * (if j = m then (1:ℝ) else 0))
        = (∑ m, (if j = m then a j * a m else (0:ℝ))) := by
      apply Finset.sum_congr rfl; intro m _; by_cases hm : j = m <;> simp [hm, sq] <;> (try ring)
    rw [h, sum_diag]
  simp only [mul_comm (a _) (a _), ← sq, ← mul_assoc, inner3]
  have inner4 : ∀ (i : Fin k), (∑ m, (if i = m then a i * a m else (0:ℝ)) * a m ^ 2) = a i ^ 4 := by
    intro i
    have h : (∑ m, (if i = m then a i * a m else (0:ℝ)) * a m ^ 2)
        = (∑ m, (if i = m then a i * a m * a m ^ 2 else (0:ℝ))) := by
      apply Finset.sum_congr rfl; intro m _; by_cases hm : i = m <;> simp [hm] <;> ring
    rw [h]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [inner4]


/-- **Тождество Хинчина для четвёртого момента Радемахера (точное):**
`E[(∑ aᵢ rᵢ)⁴] = 3·(∑ aᵢ²)² − 2·∑ aᵢ⁴`, где `r` — независимые знаки
(равномерное среднение по всем `2^k` векторам знаков). -/
theorem khinchin_fourth {k : ℕ} (hk : k ≠ 0) (a : Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, (∑ i, a i * sgnc c i) ^ 4) / (2 : ℝ) ^ k
      = 3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  rw [fourth_expect hk a]
  have hpi : ∀ i j l m : Fin k, a i * a j * a l * a m *
      (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (1:ℝ) else 0)
      = (a i * a j * a l * a m * (if i = j ∧ l = m then (1:ℝ) else 0)
        + a i * a j * a l * a m * (if i = l ∧ j = m then (1:ℝ) else 0)
        + a i * a j * a l * a m * (if i = m ∧ j = l then (1:ℝ) else 0))
        - 2 * (a i * a j * a l * a m * (if i = j ∧ j = l ∧ l = m then (1:ℝ) else 0)) := by
    intro i j l m
    have h := pair_indicator i j l m
    linear_combination (a i * a j * a l * a m) * h
  simp only [hpi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_pair_A, sum_pair_B, sum_pair_C, sum_diag4]
  ring

/-- **Следствие (константа `C₄ = 3` оптимальна):** `E[(∑ aᵢ rᵢ)⁴] ≤ 3·‖a‖₂⁴`. -/
theorem khinchin_fourth_le {k : ℕ} (hk : k ≠ 0) (a : Fin k → ℝ) :
    (∑ c : Fin k → ZMod 2, (∑ i, a i * sgnc c i) ^ 4) / (2 : ℝ) ^ k
      ≤ 3 * (∑ i, a i ^ 2) ^ 2 := by
  rw [khinchin_fourth hk a]
  have h : (0:ℝ) ≤ ∑ i, a i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  linarith

end Hagi.Probability
