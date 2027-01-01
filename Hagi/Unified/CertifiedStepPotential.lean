/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Unified.PotentialLaw
import Hagi.Model.SoftmaxRangeMajorant
import Hagi.Probability.GibbsThermo

/-!
# Сертифицированный шаг и закон потенциала

Мост между доказанной гарантией сертифицированного спуска
`Hagi.Model.batch_mix_descent` и единым законом принятия `potential_descent`.

* `certified_step_potential` — один шаг: если фактические потери не превышают
  значения мажоранты в её аргмине, ресурсы растут не более чем на `ΔC`, и
  `λ·ΔC < A²/(4C)`, то потенциал `Φ = L + λC` строго убывает.
* `certified_loop_potential` — `n ≥ 1` таких шагов: `Φₙ < Φ₀`.
-/

namespace Hagi.Unified

open Set

/-- **Сертифицированный шаг опускает потенциал.** Мост между доказанной
гарантией `Hagi.Model.batch_mix_descent` (`ΔL x₀ ≤ −A²/(4C)`) и единым законом принятия
`potential_descent`: если потери после шага равны `l0 + ΔL x₀`, ресурсы растут
не более чем на `ΔC`, и гарантированное убывание `γ = A²/(4C)` перекрывает
`λ·ΔC` (здесь `ε = 0` — сертификат точный), то потенциал `Φ = L + λC`
строго убывает. -/
theorem certified_step_potential (ΔL G : ℝ → ℝ) (A C lam l0 c0 c1 dc : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hl : 0 ≤ lam) (hG0 : G 0 = 0)
    (hGcont : ContinuousOn G (Ici 0))
    (hGcoerce : ∀ K : ℝ, ∃ B, K ≤ B ∧ ∀ η, B ≤ η → K ≤ G η)
    (hGquad : ∀ η, 0 ≤ η → G η ≤ -A * η + C * η ^ 2)
    (hmaj : ∀ η, 0 ≤ η → ΔL η ≤ G η)
    (hCstep : c1 ≤ c0 + dc) (hstep : lam * dc < A ^ 2 / (4 * C)) :
    ∃ x₀, 0 < x₀ ∧ potential lam (l0 + ΔL x₀) c1 < potential lam l0 c0 := by
  obtain ⟨x₀, hx₀pos, -, hΔ⟩ :=
    Hagi.Model.batch_mix_descent ΔL G A C hA hC hG0 hGcont hGcoerce hGquad hmaj
  refine ⟨x₀, hx₀pos, ?_⟩
  have hL : l0 + ΔL x₀ ≤ l0 - (A ^ 2 / (4 * C)) + 0 := by linarith
  have hstep' : 0 + lam * dc < A ^ 2 / (4 * C) := by linarith
  exact potential_descent lam l0 (l0 + ΔL x₀) c0 c1 (A ^ 2 / (4 * C)) 0 dc hL hCstep hl hstep'
/-- **Последовательность сертифицированных шагов строго опускает потенциал.**
Если на каждом шаге `t` мажоранта `G t` удовлетворяет посылкам
`Hagi.Model.batch_mix_descent` с `A t, C t`, фактические потери следуют мажоранте в
аргмине, ресурсы растут не более чем на `dc t`, и `λ·dc t < A t²/(4C t)`,
то после `n ≥ 1` шагов `Φₙ < Φ₀`. -/
theorem certified_loop_potential (L : ℕ → ℝ) (Cn : ℕ → ℝ) (A C dc : ℕ → ℝ) (lam : ℝ)
    (hl : 0 ≤ lam) (hA : ∀ t, 0 < A t) (hC : ∀ t, 0 < C t)
    (hL : ∀ t, L (t + 1) ≤ L t - A t ^ 2 / (4 * C t))
    (hCstep : ∀ t, Cn (t + 1) ≤ Cn t + dc t)
    (hstep : ∀ t, lam * dc t < A t ^ 2 / (4 * C t)) {n : ℕ} (hn : 1 ≤ n) :
    potential lam (L n) (Cn n) < potential lam (L 0) (Cn 0) :=
  potential_accepted lam L Cn (fun t => A t ^ 2 / (4 * C t)) (fun _ => 0) dc
    (fun t => by simpa using hL t) hCstep hl (fun t => by simpa using hstep t) hn

end Hagi.Unified
