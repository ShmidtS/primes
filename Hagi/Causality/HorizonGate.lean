import Mathlib.Tactic
import Hagi.External.MemT.GDN2Spectral

/-!
# HorizonGate — Multi-Scale Horizon Gate (отчёт №2, блок 3)

`lyapunov_horizon` (15p) даёт для каждого масштаба `k` с показателем Ляпунова `λ_k` и
начальной ошибкой `ε_k` горизонт `t*_k = ln(Δ/ε_k)/λ_k`: при `t ≤ t*_k` ошибка остаётся в допуске.
Gate выбирает **самый дешёвый** масштаб, чей горизонт покрывает запрошенное `t`.

* `horizon_gate_valid` — выбранный масштаб сертифицирует `δ_k t ≤ Δ`.
* `horizon_gate_skip_faster` — масштаб с `t*_k' < t` не гарантирует допуск: его граница
  `ε_k'·e^{λ_k' t}` уже выше `Δ`.
* `horizon_bits_gain` — удвоение бит состояния (`ε → ε/2`) отодвигает горизонт на `ln 2 / λ`.
-/

namespace Hagi.Causality.HorizonGate

/-- Горизонт масштаба `k`: `t*_k = ln(Δ/ε_k)/λ_k`. -/
noncomputable def horizonOf (lam ε Δ : ℝ) : ℝ := Real.log (Δ / ε) / lam

/-- Gate: первый (самый дешёвый) масштаб `k` с `t ≤ t*_k` (существует по гипотезе). -/
noncomputable def horizonK (lam ε : ℕ → ℝ) (Δ : ℝ) (t : ℕ)
    (h : ∃ k, (t : ℝ) ≤ horizonOf (lam k) (ε k) Δ) : ℕ := Nat.find h

/-- **Выбранный масштаб валиден:** если gate вернул `k`, то `δ_k t ≤ Δ`. -/
theorem horizon_gate_valid (δ : ℕ → ℕ → ℝ) (lam ε : ℕ → ℝ) (Δ : ℝ) (t k : ℕ)
    (hlam : 0 < lam k) (hε : 0 < ε k) (hΔ : 0 < Δ)
    (hstep : ∀ s, δ k (s + 1) ≤ Real.exp (lam k) * δ k s) (hδ0 : 0 ≤ δ k 0) (h0 : δ k 0 ≤ ε k)
    (h : ∃ k, (t : ℝ) ≤ horizonOf (lam k) (ε k) Δ) (hk : horizonK lam ε Δ t h = k) :
    δ k t ≤ Δ := by
  have hk' : (t : ℝ) ≤ horizonOf (lam k) (ε k) Δ := by
    rw [← hk]
    exact Nat.find_spec h
  exact Hagi.External.MemT.lyapunov_horizon (δ k) (lam k) (ε k) Δ hlam hε hstep hδ0 h0 t hk' hΔ

/-- **Более быстрый масштаб не подходит:** если `t*_k' < t`, его граница `ε_k'·e^{λ_k' t}`
превышает `Δ` — допуск не гарантирован. -/
theorem horizon_gate_skip_faster (lam ε : ℕ → ℝ) (Δ : ℝ) (t k' : ℕ)
    (hlam : 0 < lam k') (hε : 0 < ε k') (hΔ : 0 < Δ)
    (hskip : horizonOf (lam k') (ε k') Δ < (t : ℝ)) :
    Δ < ε k' * Real.exp (lam k' * (t : ℝ)) := by
  unfold horizonOf at hskip
  have h1 : Real.log (Δ / ε k') < lam k' * (t : ℝ) := by
    rw [div_lt_iff₀ hlam] at hskip
    linarith
  have h2 : Real.exp (Real.log (Δ / ε k')) < Real.exp (lam k' * (t : ℝ)) :=
    Real.exp_lt_exp.2 h1
  rw [Real.exp_log (div_pos hΔ hε)] at h2
  rw [div_lt_iff₀ hε] at h2
  linarith

/-- **Удвоение бит состояния:** `ε → ε/2` отодвигает горизонт ровно на `ln 2 / λ`. -/
theorem horizon_bits_gain (lam ε Δ : ℝ) (hlam : 0 < lam) (hε : 0 < ε) (hΔ : 0 < Δ) :
    horizonOf lam (ε / 2) Δ - horizonOf lam ε Δ = Real.log 2 / lam := by
  unfold horizonOf
  have h1 : Real.log (Δ / (ε / 2)) = Real.log (Δ / ε) + Real.log 2 := by
    have heq : Δ / (ε / 2) = (Δ / ε) * 2 := by ring
    rw [heq, Real.log_mul (ne_of_gt (div_pos hΔ hε)) (by norm_num : (2:ℝ) ≠ 0)]
  rw [h1]
  ring

end Hagi.Causality.HorizonGate
