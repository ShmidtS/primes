import Mathlib

/-!
# Априорные распределения и бюджеты поиска (поиск в стиле BONUS по конечному списку)

Поиск, оптимальный по смещению (поиск Левина; OOPS; BONUS, arXiv 2612.37003), делит время
между проверками всех кандидатов в решение: кандидат вероятности `p` получает, по существу,
долю `p` общего времени поиска. Этот файл фиксирует две части этой схемы, которые являются
чистой арифметикой, на КОНЕЧНОМ списке кандидатов `Finset.Icc 1 N` — единственном случае,
где поиск реально выполняется.

* `arithmeticPrior`: `R_β n = n ^ (-β) / Z` — дзета-закон из
  `Hagi.Research.NumberTheory.PrimeGibbs`,
  ограниченный на `1..N` и перенормированный: неотрицателен, в сумме даёт единицу. Он зависит
  от нумерации кандидатов (нумерации Гёделя), поэтому это смещение поиска, которое надо
  проверять, а не мера математической сложности.
* `budget`: закон бюджета `T n = T * P n` раздаёт ровно `T` в сумме, и кандидат получает
  ровно свою вероятность, умноженную на `T`.
* `budget_mix`, `mix_isProb`: смешивание двух априорных распределений с весом `ε ∈ [0, 1` даёт
  априорное распределение, и его бюджет — выпуклая комбинация двух бюджетов. Арифметическое
  априорное распределение может добавить только массу с весом `(1 - ε)`: `budget_mix_le`
  оценивает, сколько смесь может потратить на кандидат.

НЕ утверждается: что это априорное распределение помогает поиску. BONUS почти оптимален
по смещению и асимптотически оптимален относительно любого смещения, которое ему дано
(статья, Def. 1.1); лучше ли дзета-смещение, чем смещение LLM, — эмпирический вопрос,
которого этот файл не касается.
-/

namespace Hagi.Research.BONUS

open scoped BigOperators

/-- Дзета-закон на конечном списке кандидатов `1..N`: `R_β n = n ^ (-β) / Z_N(β)`. -/
noncomputable def arithmeticPrior (β : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc 1 N then (n : ℝ) ^ (-β) / (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) else 0

theorem arithmeticPrior_nonneg (β : ℝ) (N : ℕ) (n : ℕ) : 0 ≤ arithmeticPrior β N n := by
  unfold arithmeticPrior
  split
  · exact div_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => by positivity))
  · exact le_refl 0

theorem arithmeticPrior_sum (β : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, arithmeticPrior β N n = 1 := by
  have hz : 0 < ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β) :=
    Finset.sum_pos (fun k hk => Real.rpow_pos_of_pos (Nat.cast_pos.2 (Finset.mem_Icc.1 hk).1) (-β))
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩
  unfold arithmeticPrior
  rw [Finset.sum_congr rfl (fun x hx => if_pos hx), ← Finset.sum_div]
  exact div_self hz.ne'

/-- Закон бюджета поиска, оптимального по смещению, на конечном списке: `T n = T * P n`. -/
noncomputable def budget (T : ℝ) (P : ℕ → ℝ) (n : ℕ) : ℝ := T * P n

theorem budget_total (T : ℝ) {N : ℕ} (P : ℕ → ℝ) (hN : 1 ≤ N)
    (hP : ∑ n ∈ Finset.Icc 1 N, P n = 1) :
    ∑ n ∈ Finset.Icc 1 N, budget T P n = T := by
  simp only [budget]
  rw [← Finset.mul_sum, hP, mul_one]

theorem budget_share (T p : ℝ) (P : ℕ → ℝ) (n : ℕ) (hP : P n = p) :
    budget T P n = p * T := by simp [budget, hP, mul_comm]

/-- Два априорных распределения, смешанные с весом `ε ∈ [0, 1]`: смещение LLM и арифметическое. -/
noncomputable def mix (ε : ℝ) (P Q : ℕ → ℝ) (n : ℕ) : ℝ := (1 - ε) * P n + ε * Q n

theorem mix_isProb {N : ℕ} (ε : ℝ) (P Q : ℕ → ℝ) (hε : ε ∈ Set.Icc 0 1)
    (hP : ∑ n ∈ Finset.Icc 1 N, P n = 1) (hQ : ∑ n ∈ Finset.Icc 1 N, Q n = 1) :
    ∑ n ∈ Finset.Icc 1 N, mix ε P Q n = 1 := by
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ, mul_one]
  ring

/-- Бюджет смеси — выпуклая комбинация двух бюджетов. -/
theorem budget_mix (T ε : ℝ) (P Q : ℕ → ℝ) (n : ℕ) :
    budget T (mix ε P Q) n = (1 - ε) * budget T P n + ε * budget T Q n := by
  simp only [budget, mix]
  ring

/-- Добавление арифметического смещения веса `ε` не может заставить поиск потратить на
кандидат больше, чем `(1 - ε) T P n + ε T`: арифметическая доля ограничена всем бюджетом.
(Нужно `0 ≤ T`: при отрицательном итоге неравенство меняет знак.) -/
theorem budget_mix_le (T ε : ℝ) (P Q : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T) (hε : ε ∈ Set.Icc 0 1)
    (hQ : Q n ≤ 1) :
    budget T (mix ε P Q) n ≤ (1 - ε) * budget T P n + ε * T := by
  rw [budget_mix, budget, budget]
  have h0 : T * Q n ≤ T := by
    have : T * Q n ≤ T * 1 := mul_le_mul_of_nonneg_left hQ hT
    simpa using this
  have h1 : ε * (T * Q n) ≤ ε * T := mul_le_mul_of_nonneg_left h0 hε.1
  simpa [add_comm] using add_le_add_left h1 ((1 - ε) * (T * P n))
