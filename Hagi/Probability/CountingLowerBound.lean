/-
  `Hagi/Probability/CountingLowerBound.lean` — нижняя граница CE по размеру класса.

  Счётный аргумент (усреднение): у `M` распределений на `|Y|` символах всегда есть
  символ `y`, на котором **все** `M` распределений дают вероятность ≤ `M/|Y|`
  (`counting_exists_small`). Отсюда `CE(y, q_j) ≥ log(|Y|/M)` для всех `j`
  (`counting_ce_lower_bound`), и для класса `M` моделей над алфавитом `V` на
  последовательностях длины `n` — `CE ≥ n·log V − log M`, то есть побитно не меньше
  `log V − (log M)/n` (`counting_sequence_bound`). Это нижняя граница «по размеру
  модели» в чистом виде: класс из `M` моделей не может быть лучше, чем `log(|Y|/M)`
  в худшем случае — сколько бы данных ни было.
-/
import Mathlib.Tactic

open Finset Real

namespace Hagi.Probability.CountingLowerBound

/-- **Счётная граница (усреднение):** среди `|Y|` символов есть такой, что **все** `M`
    моделей дают ему вероятность не больше `M/|Y|`. Доказательство: `Σ_y Σ_j q_j(y) = M`,
    значит не все слагаемые больше среднего `M/|Y|`. -/
theorem counting_exists_small {Y : Type*} [Fintype Y] [Nonempty Y] {M : ℕ} (hM : 0 < M)
    (q : Fin M → Y → ℝ) (hq0 : ∀ j y, 0 ≤ q j y) (hq1 : ∀ j, ∑ y, q j y = 1) :
    ∃ y : Y, ∀ j : Fin M, q j y ≤ (M : ℝ) / (Fintype.card Y : ℝ) := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card Y : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsum : (∑ y : Y, ∑ j : Fin M, q j y) = (M : ℝ) := by
    rw [Finset.sum_comm]
    simp only [hq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fin]
  by_contra hcon
  have hgt : ∀ y : Y, (M : ℝ) / (Fintype.card Y : ℝ) < ∑ j : Fin M, q j y := by
    intro y
    by_contra hle
    apply hcon
    refine ⟨y, fun j => ?_⟩
    have hsingle := Finset.single_le_sum (f := fun j' : Fin M => q j' y)
      (fun j' _ => hq0 j' y) (Finset.mem_univ j)
    linarith
  obtain ⟨y, hy⟩ : ∃ y : Y, True := ⟨Classical.arbitrary Y, trivial⟩
  have hlt : (∑ y : Y, (M : ℝ) / (Fintype.card Y : ℝ)) < ∑ y : Y, ∑ j : Fin M, q j y := by
    refine Finset.sum_lt_sum (fun y _ => (hgt y).le) ⟨y, Finset.mem_univ y, hgt y⟩
  have hleft : (∑ _y : Y, (M : ℝ) / (Fintype.card Y : ℝ)) = (M : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hleft, hsum] at hlt
  exact lt_irrefl _ hlt

/-- **Нижняя граница CE по размеру класса моделей:** для `M` строго положительных
    распределений на `|Y|` символов есть символ, на котором CE **всех** моделей
    не меньше `log(|Y|/M)`. -/
theorem counting_ce_lower_bound {Y : Type*} [Fintype Y] [Nonempty Y] {M : ℕ} (hM : 0 < M)
    (q : Fin M → Y → ℝ) (hqpos : ∀ j y, 0 < q j y)
    (hq1 : ∀ j, ∑ y, q j y = 1) :
    ∃ y : Y, ∀ j : Fin M,
      Real.log ((Fintype.card Y : ℝ) / (M : ℝ)) ≤ Real.log (1 / q j y) := by
  obtain ⟨y, hy⟩ := counting_exists_small hM q (fun j y => (hqpos j y).le) hq1
  refine ⟨y, fun j => ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hq : 0 < q j y := hqpos j y
  have hle : (Fintype.card Y : ℝ) / (M : ℝ) ≤ 1 / q j y := by
    rw [div_le_div_iff₀ hMpos hq]
    have hqy : q j y * (Fintype.card Y : ℝ) ≤ (M : ℝ) := (le_div_iff₀ hcard).mp (hy j)
    nlinarith [hqy]
  refine Real.log_le_log (by positivity) hle



/-- **Последовательностное следствие: `CE` на символ ≥ `log V − (log M)/n`.** Класс
    из `M` моделей над алфавитом `V` всегда имеет последовательность длины `n`, на которой
    CE всех моделей ≥ `n·log V − log M` (то есть побитно не меньше `log V − (log M)/n`). -/
theorem counting_sequence_bound {V : Type*} [Fintype V] [Nonempty V] (n : ℕ) {M : ℕ}
    (hM : 0 < M) (q : Fin M → (Fin n → V) → ℝ) (hqpos : ∀ j y, 0 < q j y)
    (hq1 : ∀ j, ∑ y, q j y = 1) :
    ∃ y : Fin n → V, ∀ j : Fin M,
      (n : ℝ) * Real.log (Fintype.card V : ℝ) - Real.log (M : ℝ)
        ≤ Real.log (1 / q j y) := by
  obtain ⟨y, hy⟩ := counting_ce_lower_bound (Y := Fin n → V) hM q hqpos hq1
  refine ⟨y, fun j => ?_⟩
  have hcardV : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hc : ((Fintype.card (Fin n → V) : ℝ)) = (Fintype.card V : ℝ) ^ n := by
    rw [Fintype.card_fun]
    simp [Fintype.card_fin]
  have h := hy j
  rw [hc] at h
  rwa [Real.log_div (by positivity) hMpos.ne', Real.log_pow] at h

/-- **Цена сокращения данных.** Дефицит счётной границы `log M / n` убывает с ростом `n`:
    при `0 < n₁ ≤ n₂` и `M ≥ 1` выполнено `log M / n₂ ≤ log M / n₁`. Значит меньшее число
    символов (`N_eff ≤ N`, глава 8.1.1) поднимает дефицит ровно в `n₂/n₁` раз. -/
theorem counting_deficit_antitone {M : ℕ} (hM : 1 ≤ M) {n₁ n₂ : ℕ} (h1 : 0 < n₁)
    (hle : n₁ ≤ n₂) :
    Real.log (M : ℝ) / (n₂ : ℝ) ≤ Real.log (M : ℝ) / (n₁ : ℝ) := by
  have hn1 : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast h1
  have hnle : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
  have hMpos : (0 : ℝ) ≤ Real.log (M : ℝ) := by
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact Real.log_nonneg h1M
  exact div_le_div_of_nonneg_left hMpos hn1 hnle

end Hagi.Probability.CountingLowerBound
