import Mathlib.Tactic
namespace Hagi.Information.EmbeddingCollapse
open Real Finset Topology

variable {n : Type} [Fintype n]

/-- Итерация tied-эмбеддингов: weight decay `(1 − α)` и градиент униграмм-цели —
каждая строка получает один и тот же сдвиг `γ • b`. -/
def embIter (b : n → ℝ) (α γ : ℝ) (E₀ : n → n → ℝ) : ℕ → n → n → ℝ
  | 0 => E₀
  | k + 1 => fun i j => (1 - α) * embIter b α γ E₀ k i j + γ * b j

/-- **Геометрическое тождество:** `(r − 1)·Σ_{l<k} r^l + 1 = r^k`. -/
theorem geom_step_identity (r : ℝ) (k : ℕ) :
    (r - 1) * (∑ l ∈ range k, r ^ l) + 1 = r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ]
      calc (r - 1) * ((∑ l ∈ range k, r ^ l) + r ^ k) + 1
          = ((r - 1) * (∑ l ∈ range k, r ^ l) + 1) + (r - 1) * r ^ k := by ring
        _ = r ^ k + (r - 1) * r ^ k := by rw [ih]
        _ = r ^ (k + 1) := by ring

omit [Fintype n] in
/-- **Замкнутая форма итерации:** `E k i j = (1−α)^k E₀ i j + γ·(Σ_{l<k}(1−α)^l)·b j`. -/
theorem embIter_eq (b : n → ℝ) (α γ : ℝ) (E₀ : n → n → ℝ) :
    ∀ (k : ℕ) (i j : n), embIter b α γ E₀ k i j
      = (1 - α) ^ k * E₀ i j + γ * (∑ l ∈ range k, (1 - α) ^ l) * b j := by
  intro k
  induction k with
  | zero => intro i j; simp [embIter]
  | succ k ih =>
      intro i j
      simp only [embIter, ih, pow_succ, sum_range_succ]
      have h := geom_step_identity (1 - α) k
      linear_combination γ * b j * h

omit [Fintype n] in
/-- **Коллапс к рангу-1.** При `α ∈ (0,1)` каждая строка `E k i ·` сходится к
`(γ/α) • b` — одному и тому же вектору для всех строк `i`: в пределе строки равны,
эффективный ранг `1`. Это и есть механизм O78: weight decay на tied-эмбеддингах
плюс градиент униграмм-цели (все строки тянутся в одну сторону). -/
theorem embIter_collapse (b : n → ℝ) (α γ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (E₀ : n → n → ℝ) (i j : n) :
    Filter.Tendsto (fun k => embIter b α γ E₀ k i j) Filter.atTop (𝓝 ((γ / α) * b j)) := by
  have hr : |1 - α| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpow : Filter.Tendsto (fun k => (1 - α) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  have hr1 : (1 - α : ℝ) ≠ 1 := by have := hα0; linarith
  have hsum : Filter.Tendsto (fun k => ∑ l ∈ range k, (1 - α) ^ l) Filter.atTop
      (𝓝 ((0 - 1) / ((1 - α) - 1))) := by
    have h := hpow.sub
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1:ℝ)) Filter.atTop (𝓝 (1:ℝ)))
    have hd : Filter.Tendsto (fun k => ((1 - α) ^ k - 1) / ((1 - α) - 1)) Filter.atTop
        (𝓝 ((0 - 1) / ((1 - α) - 1))) := h.div_const ((1 : ℝ) - α - 1)
    simp_rw [geom_sum_eq hr1]
    exact hd
  have hs0 : (0 - 1 : ℝ) / ((1 - α) - 1) = 1 / α := by
    have hne : (1 - α : ℝ) - 1 ≠ 0 := by have := hα0; linarith
    field_simp
    ring
  rw [hs0] at hsum
  have h1 : Filter.Tendsto (fun k => (1 - α) ^ k * E₀ i j) Filter.atTop (𝓝 (0 * E₀ i j)) := by
    simpa [mul_comm] using hpow.const_mul (E₀ i j)
  have h2 : Filter.Tendsto (fun k => γ * (∑ l ∈ range k, (1 - α) ^ l) * b j) Filter.atTop
      (𝓝 (γ * (1 / α) * b j)) := by
    simpa only [mul_assoc] using (hsum.mul_const (b j)).const_mul γ
  have heq : (fun k => embIter b α γ E₀ k i j)
      = fun k => (1 - α) ^ k * E₀ i j + γ * (∑ l ∈ range k, (1 - α) ^ l) * b j :=
    funext fun k => embIter_eq b α γ E₀ k i j
  rw [heq]
  convert h1.add h2 using 1 ; ring

end Hagi.Information.EmbeddingCollapse
