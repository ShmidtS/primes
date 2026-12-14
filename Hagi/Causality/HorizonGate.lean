import Mathlib.Tactic
import Hagi.External.MemT.GDN2Spectral
import Mathlib.Analysis.Calculus.MeanValue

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

/-- **Шаг ошибки из оценки якобиана.** Если траектория `F`-итераций и приближённая
траектория обе лежат в выпуклом множестве `s`, где `‖J_F‖ ≤ C`, то за один шаг
ошибка растёт не более чем в `C` раз (теорема Лагранжа о среднем в нормированном виде). -/
theorem step_of_jacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (C : ℝ) (s : Set E) (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ F x)
    (hJ : ∀ x ∈ s, ‖fderiv ℝ F x‖ ≤ C)
    (x x' : ℕ → E) (hin : ∀ t, x t ∈ s ∧ x' t ∈ s)
    (hiter : ∀ t, x (t + 1) = F (x t) ∧ x' (t + 1) = F (x' t)) (t : ℕ) :
    ‖x (t + 1) - x' (t + 1)‖ ≤ C * ‖x t - x' t‖ := by
  obtain ⟨hx, hx'⟩ := hin t
  obtain ⟨h1, h2⟩ := hiter t
  rw [h1, h2]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := s) hd hJ hs hx' hx

/-- Показатель Ляпунова по якобиану: `λ = ln C` (при `C ≥ 1`), так что `e^λ = C`. -/
noncomputable def lamOfJacobian (C : ℝ) : ℝ := Real.log C

theorem exp_lamOfJacobian {C : ℝ} (hC : 0 < C) : Real.exp (lamOfJacobian C) = C :=
  Real.exp_log hC

/-- **Якобиан даёт показатель Ляпунова для гейта:** при `1 < C` горизонт
`horizonOf (lamOfJacobian C) ε Δ` валиден — ошибка `δ t ≤ ε·C^t`. -/
theorem jacobian_step_horizon (δ : ℕ → ℝ) (C : ℝ) (hC : 1 < C) (ε Δ : ℝ)
    (hε : 0 < ε) (hΔ : 0 < Δ) (h0 : 0 ≤ δ 0) (hε0 : δ 0 ≤ ε)
    (hstep : ∀ t, δ (t + 1) ≤ C * δ t) (t : ℕ)
    (h : (t : ℝ) ≤ horizonOf (lamOfJacobian C) ε Δ) : δ t ≤ Δ := by
  have hlam : 0 < lamOfJacobian C := by
    unfold lamOfJacobian
    exact Real.log_pos (by linarith : 1 < C)
  have hstep' : ∀ s, δ (s + 1) ≤ Real.exp (lamOfJacobian C) * δ s := by
    intro s; rw [exp_lamOfJacobian (by linarith)]; exact hstep s
  exact Hagi.External.MemT.lyapunov_horizon δ (lamOfJacobian C) ε Δ hlam hε hstep' h0 hε0 t h hΔ


end Hagi.Causality.HorizonGate
