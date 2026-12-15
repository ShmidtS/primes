import Mathlib.Tactic
import Hagi.Model.SpecDecoding

/-!
# SpecDecodingCost — спекулятивное декодирование с ценой драфта (исправление `speculative_win`)

`Speculative.speculative_win` показывает лишь `E[tokens] = Σ_{i≤k} α^i > 1`, игнорируя
стоимость драфт-модели. Честный критерий (Leviathan et al. 2023; Chen et al. 2023):
цикл стоит `c_draft·k + c_target` (k драфт-токенов + один проверяющий проход), и он
выигрывает у последовательной генерации `E` токенов (`c_target·E`) тогда и только тогда,
когда `ρ·k + 1 < E(α,k)`, где `ρ = c_draft/c_target`.

* `spec_tokens_eq`: `E(α,k) = (1 − α^{k+1})/(1 − α)` для `α ≠ 1`.
* `spec_cost_win_iff`: выигрыш ⇔ `ρ·k < Σ_{i=1..k} α^i`.
* `spec_gain_eq`: выигрыш `= Σ_{i=1..k} (α^i − ρ)`.
* `spec_no_win_of_rho_ge_alpha`: при `ρ ≥ α`, `α ∈ [0,1]` выигрыша нет ни при каком `k`.
* `spec_gain_step`, `spec_gain_step_mono`: приращения `α^{k+1} − ρ` не возрастают —
  выигрыш вогнут по `k`; `spec_optimal_k_exists`: `k* = min{k : α^{k+1} ≤ ρ}` существует.
-/

namespace Hagi.Model.SpeculativeCost

/-- Ожидаемое число токенов за цикл (k драфт-токенов): `E = Σ_{i=0..k} α^i`. -/
noncomputable def specTokens (α : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), α ^ i

/-- Стоимость цикла в единицах `c_target`: `ρ·k + 1`. -/
noncomputable def specCost (ρ : ℝ) (k : ℕ) : ℝ := ρ * k + 1

/-- Замкнутая форма ожидаемых токенов. -/
theorem spec_tokens_eq (α : ℝ) (k : ℕ) (hα : α ≠ 1) :
    specTokens α k = (1 - α ^ (k + 1)) / (1 - α) := by
  unfold specTokens
  rw [geom_sum_eq hα]
  field_simp
  ring

/-- **Критерий выигрыша**: цикл быстрее последовательной генерации ожидаемых `E` токенов
⇔ `ρ·k < Σ_{i=1..k} α^i`. -/
theorem spec_cost_win_iff (α ρ : ℝ) (k : ℕ) :
    specCost ρ k < specTokens α k ↔ ρ * k < ∑ i ∈ Finset.range k, α ^ (i + 1) := by
  unfold specCost specTokens
  rw [Finset.sum_range_succ']
  constructor <;> intro h <;> linarith

/-- **Выигрыш как сумма**: `E − cost = Σ_{i=1..k} (α^i − ρ)`. -/
theorem spec_gain_eq (α ρ : ℝ) (k : ℕ) :
    specTokens α k - specCost ρ k = ∑ i ∈ Finset.range k, (α ^ (i + 1) - ρ) := by
  unfold specTokens specCost
  rw [Finset.sum_range_succ', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_range]
  ring

/-- `α^{i+1} ≤ α` при `α ∈ [0,1]`. -/
theorem pow_succ_le_self (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : ℕ) : α ^ (i + 1) ≤ α := by
  calc α ^ (i + 1) = α ^ i * α := by ring
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right (pow_le_one₀ hα0 hα1) hα0
    _ = α := one_mul α

/-- **Дорогой драфт не окупается**: при `ρ ≥ α`, `α ∈ [0,1]` выигрыш `≤ 0` для всех `k`. -/
theorem spec_no_win_of_rho_ge_alpha (α ρ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ≤ ρ)
    (k : ℕ) : specTokens α k ≤ specCost ρ k := by
  have hg := spec_gain_eq α ρ k
  have h : specTokens α k - specCost ρ k ≤ 0 := by
    rw [hg]
    exact Finset.sum_nonpos (fun i _ => sub_nonpos.2 ((pow_succ_le_self α hα0 hα1 i).trans hρ))
  linarith

/-- Приращение выигрыша от `k` к `k+1`: `α^{k+1} − ρ`. -/
theorem spec_gain_step (α ρ : ℝ) (k : ℕ) :
    (specTokens α (k + 1) - specCost ρ (k + 1)) - (specTokens α k - specCost ρ k)
      = α ^ (k + 1) - ρ := by
  unfold specTokens specCost
  rw [Finset.sum_range_succ]
  push_cast
  ring

/-- Приращения не возрастают (при `0 ≤ α ≤ 1`). -/
theorem spec_gain_step_mono (α ρ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) :
    (specTokens α (k + 2) - specCost ρ (k + 2)) - (specTokens α (k + 1) - specCost ρ (k + 1))
      ≤ (specTokens α (k + 1) - specCost ρ (k + 1)) - (specTokens α k - specCost ρ k) := by
  rw [spec_gain_step, spec_gain_step]
  have h1 : α ^ (k + 1 + 1) ≤ α ^ (k + 1) := by
    calc α ^ (k + 1 + 1) = α ^ (k + 1) * α := by ring
      _ ≤ α ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hα1 (pow_nonneg hα0 (k + 1))
      _ = α ^ (k + 1) := mul_one _
  exact sub_le_sub_right h1 ρ

/-- **Оптимальный k существует** (при `0 < ρ`, `0 ≤ α < 1`): `k* = min{k : α^{k+1} ≤ ρ}`,
для всех `j < k*` приращения положительны, начиная с `k*` — неположительны. -/
theorem spec_optimal_k_exists (α ρ : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 < ρ) :
    ∃ k : ℕ, α ^ (k + 1) ≤ ρ ∧ ∀ j < k, ρ < α ^ (j + 1) := by
  have hnonempty : ∃ n : ℕ, α ^ (n + 1) ≤ ρ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ hα1
    refine ⟨n, ?_⟩
    calc α ^ (n + 1) = α ^ n * α := by ring
      _ ≤ α ^ n * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 n); linarith
      _ = α ^ n := mul_one _
      _ ≤ ρ := le_of_lt hn
  refine ⟨Nat.find hnonempty, Nat.find_spec hnonempty, fun j hj => ?_⟩
  by_contra hneg
  push Not at hneg
  have hmem : j + 1 - 1 ∈ {n : ℕ | α ^ (n + 1) ≤ ρ} := by simpa using hneg
  have hlt : Nat.find hnonempty ≤ j := le_trans (Nat.find_min' hnonempty hmem) (by simpa)
  exact absurd hlt (not_le.2 hj)


/-- Разность степеней на `[0,1]`: `|a^i − b^i| ≤ i·|a − b|` (телескопинг). -/
theorem pow_sub_pow_le (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (i : ℕ) :
    |a ^ i - b ^ i| ≤ i * |a - b| := by
  induction i with
  | zero => simp
  | succ n ih =>
      have hsplit : a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) := by ring
      rw [hsplit]
      have h1 : |a ^ n - b ^ n| * a ≤ (n:ℝ) * |a - b| * a := mul_le_mul_of_nonneg_right ih ha
      have h2 : b ^ n * |a - b| ≤ 1 * |a - b| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb1) (abs_nonneg _)
      calc |(a ^ n - b ^ n) * a + b ^ n * (a - b)|
          ≤ |(a ^ n - b ^ n) * a| + |b ^ n * (a - b)| := abs_add_le _ _
        _ = |a ^ n - b ^ n| * a + b ^ n * |a - b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (pow_nonneg hb n)]
        _ ≤ ((n:ℝ) * |a - b|) * a + 1 * |a - b| := add_le_add h1 h2
        _ ≤ ((n:ℝ) * |a - b|) * 1 + 1 * |a - b| :=
              add_le_add_left (mul_le_mul_of_nonneg_left ha1 (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))) _
        _ = ((n:ℝ) + 1) * |a - b| := by ring
        _ = ((n + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- `Σ_{i<k} (i+1) = k(k+1)/2`. -/
theorem sum_succ_range (k : ℕ) : (∑ i ∈ Finset.range k, ((i : ℝ) + 1)) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- **Выигрыш спекуляции липшицев по `α`:** `|gain(k,α) − gain(k,β)| ≤ k(k+1)/2·|α − β|`.
Оценка `α̂` по потоку с ошибкой `ε` стоит не больше `k(k+1)/2·ε` байт за цикл: для
большого `k` нужна точная оценка (`k = 4`: ≤ 10ε, `k = 16`: ≤ 136ε). -/
theorem spec_gain_lipschitz (α β ρ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ) :
    |(specTokens α k - specCost ρ k) - (specTokens β k - specCost ρ k)|
      ≤ (k * (k + 1) / 2 : ℝ) * |α - β| := by
  rw [spec_gain_eq, spec_gain_eq]
  have hsum : (∑ i ∈ Finset.range k, (α ^ (i + 1) - ρ)) - (∑ i ∈ Finset.range k, (β ^ (i + 1) - ρ))
      = ∑ i ∈ Finset.range k, (α ^ (i + 1) - β ^ (i + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  calc |∑ i ∈ Finset.range k, (α ^ (i + 1) - β ^ (i + 1))|
      ≤ ∑ i ∈ Finset.range k, |α ^ (i + 1) - β ^ (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range k, ((i : ℝ) + 1) * |α - β| := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa using pow_sub_pow_le α β hα0 hα1 hβ0 hβ1 (i + 1)
    _ = ((k * (k + 1) / 2 : ℝ)) * |α - β| := by rw [← Finset.sum_mul, sum_succ_range]

end Hagi.Model.SpeculativeCost
