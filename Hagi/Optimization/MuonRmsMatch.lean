import Mathlib.Tactic
set_option linter.unusedSectionVars false

/-!
# MuonRmsMatch — соответствие RMS обновления и веса (Moonlight-скейлинг)

Muon обновляет `W ← W − η·A`, где `A = NewtonSchulz(G)` имеет все сингулярные числа
`≈ 1`. В He-инициализации `E‖W_ij‖² = 1/c`, поэтому `RMS(W) = 1/√c`. Для широких матриц
(`r ≤ c`, `A Aᵀ = I_r`) `‖A‖_F² = r` и `RMS(A) = 1/√c` — обновление и вес **уже в одном
масштабе**, множитель не нужен. Для высоких (`r > c`, `Aᵀ A = I_c`) `RMS(A) = 1/√r`, и
нужен множитель `√(r/c)` (`Moonlight`, `max(1, r/c)^{1/2}`).

* `frobSq_wide_orthogonal`, `frobSq_tall_orthogonal` — энергия ортогонализованного обновления.
* `rms_he_weight` — RMS веса при He-инициализации (`Σ W_ij² = r`).
* `rms_match_wide`, `rms_match_tall_scaled` — `ΔW = η·A` (wide) и `η·√(r/c)·A` (tall)
  дают `RMS(ΔW)² = η²·RMS(W)²`.
* `rms_match_tall_unscaled` — без множителя RMS² обновления занижен в `r/c` раз.
-/

namespace Hagi.Optimization.MuonRmsMatch

open Matrix

variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

/-- Квадрат нормы Фробениуса. -/
noncomputable def frobSq (A : Matrix r c ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frobSq_eq_trace (A : Matrix r c ℝ) : frobSq A = (Aᵀ * A).trace := by
  unfold frobSq
  rw [Matrix.trace]
  have hd : ∀ i, (Aᵀ * A).diag i = ∑ j, A j i * A j i := by
    intro i; rw [Matrix.diag, Matrix.mul_apply]; simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hd i), ← Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Квадрат нормы линейно по скаляру. -/
theorem frobSq_smul (A : Matrix r c ℝ) (k : ℝ) : frobSq (k • A) = k ^ 2 * frobSq A := by
  unfold frobSq
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- RMS матрицы: `‖M‖_F / √(r c)`. -/
noncomputable def rms (M : Matrix r c ℝ) : ℝ :=
  Real.sqrt (frobSq M / ((Fintype.card r : ℝ) * Fintype.card c))

theorem rms_eq (M : Matrix r c ℝ) : rms M ^ 2 = frobSq M / ((Fintype.card r : ℝ) * Fintype.card c) := by
  unfold rms; exact Real.sq_sqrt (div_nonneg (by unfold frobSq; positivity) (by positivity))

/-- **Широкая ортогональная:** `A Aᵀ = 1` ⇒ `‖A‖_F² = r`. -/
theorem frobSq_wide_orthogonal (A : Matrix r c ℝ) (hA : A * Aᵀ = 1) :
    frobSq A = (Fintype.card r : ℝ) := by
  rw [frobSq_eq_trace, Matrix.trace_mul_comm, hA]
  simp [Matrix.trace_one]

/-- **Высокая ортогональная:** `Aᵀ A = 1` ⇒ `‖A‖_F² = c`. -/
theorem frobSq_tall_orthogonal (A : Matrix r c ℝ) (hA : Aᵀ * A = 1) :
    frobSq A = (Fintype.card c : ℝ) := by
  rw [frobSq_eq_trace, hA]
  simp [Matrix.trace_one]

/-- **He-вес:** `Σ W_ij² = r` (каждая строка имеет мощность 1) ⇒ `RMS(W)² = 1/c`. -/
theorem rms_he_weight (W : Matrix r c ℝ) (hW : frobSq W = (Fintype.card r : ℝ))
    (hr : (0:ℝ) < Fintype.card r) (hc : (0:ℝ) < Fintype.card c) :
    rms W ^ 2 = 1 / (Fintype.card c : ℝ) := by
  rw [rms_eq, hW]
  field_simp

/-- **Широкая матрица: скейлинг не нужен.** `ΔW = η·A`, `A Aᵀ = 1` ⇒ `RMS(ΔW)² = η²·RMS(W)²`. -/
theorem rms_match_wide (A W : Matrix r c ℝ) (hA : A * Aᵀ = 1)
    (hW : frobSq W = (Fintype.card r : ℝ)) (η : ℝ)
    (hr : (0:ℝ) < Fintype.card r) (hc : (0:ℝ) < Fintype.card c) :
    rms (η • A) ^ 2 = η ^ 2 * rms W ^ 2 := by
  rw [rms_eq, frobSq_smul, frobSq_wide_orthogonal A hA, rms_he_weight W hW hr hc]
  field_simp

/-- **Высокая матрица: множитель `√(r/c)` восстанавливает масштаб.** -/
theorem rms_match_tall_scaled (A W : Matrix r c ℝ) (hA : Aᵀ * A = 1)
    (hW : frobSq W = (Fintype.card r : ℝ)) (η : ℝ) (hr : (0:ℝ) < Fintype.card r)
    (hc : (0:ℝ) < Fintype.card c) :
    rms ((η * Real.sqrt ((Fintype.card r : ℝ) / Fintype.card c)) • A) ^ 2 = η ^ 2 * rms W ^ 2 := by
  have hs : (η * Real.sqrt ((Fintype.card r : ℝ) / Fintype.card c)) ^ 2
      = η ^ 2 * ((Fintype.card r : ℝ) / Fintype.card c) :=
    by rw [mul_pow, Real.sq_sqrt (div_nonneg hr.le hc.le)]
  rw [rms_eq, frobSq_smul, hs, frobSq_tall_orthogonal A hA, rms_he_weight W hW hr hc]
  field_simp

/-- **Без множителя RMS² обновления занижен в `r/c` раз** (для высоких матриц). -/
theorem rms_match_tall_unscaled (A W : Matrix r c ℝ) (hA : Aᵀ * A = 1)
    (hW : frobSq W = (Fintype.card r : ℝ)) (η : ℝ) (hr : (0:ℝ) < Fintype.card r)
    (hc : (0:ℝ) < Fintype.card c) :
    rms (η • A) ^ 2 = η ^ 2 * rms W ^ 2 * ((Fintype.card c : ℝ) / Fintype.card r) := by
  rw [rms_eq, frobSq_smul, frobSq_tall_orthogonal A hA, rms_he_weight W hW hr hc]
  field_simp


section NQM

/-! **Noisy Quadratic Model (Zhang et al. 1907.04164; Dang et al. 2610.08975).** Для
направления с кривизной `a > 0`, координатой `x`, шумом `σ²/B` оптимальный шаг
`η* = a·x²·B / (a²·x²·B + σ²) = (1/a)·(B/B_crit)/(1 + B/B_crit)`, `B_crit = σ²/(a²·x²)`
(curvature-to-noise). При `B ≪ B_crit` — `η* ≈ B/(a·B_crit)` (linear-in-B scaling),
при `B ≫ B_crit` — `η* → 1/a` (насыщение). Preconditioning (Muon: все `a → 1`) делает
`B_crit` однородной и максимальной ⇒ больший критический batch, чем у SGD. -/

/-- Оптимальный шаг в NQM-направлении. -/
noncomputable def nqmEtaStar (a x σ B : ℝ) : ℝ := a * x ^ 2 * B / (a ^ 2 * x ^ 2 * B + σ ^ 2)

/-- `η*` минимизирует `E[(1 − ηa)²x² + η²σ²/B] = (1−ηa)²x² + η²σ²/B`. -/
theorem nqmEtaStar_minimizes (a x σ B : ℝ) (ha : 0 < a) (hB : 0 < B) (hx : x ≠ 0)
    (η : ℝ) :
    (1 - nqmEtaStar a x σ B * a) ^ 2 * x ^ 2 + (nqmEtaStar a x σ B) ^ 2 * σ ^ 2 / B
      ≤ (1 - η * a) ^ 2 * x ^ 2 + η ^ 2 * σ ^ 2 / B := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hden : 0 < a ^ 2 * x ^ 2 * B + σ ^ 2 := by positivity
  have hpos : 0 ≤ σ ^ 2 / B := div_nonneg (sq_nonneg _) hB.le
  have key : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
    intro u v; nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
  have hquad : ∀ η : ℝ, (1 - η * a) ^ 2 * x ^ 2 + η ^ 2 * σ ^ 2 / B
      = ((a * x) ^ 2 * B + σ ^ 2) / B * (η - nqmEtaStar a x σ B) ^ 2
        + (1 - nqmEtaStar a x σ B * a) ^ 2 * x ^ 2 + (nqmEtaStar a x σ B) ^ 2 * σ ^ 2 / B := by
    intro η
    unfold nqmEtaStar
    field_simp
    ring
  have hq := hquad η
  have hcoef : 0 ≤ ((a * x) ^ 2 * B + σ ^ 2) / B := by positivity
  have hs : 0 ≤ (η - nqmEtaStar a x σ B) ^ 2 := sq_nonneg _
  have hm := mul_nonneg hcoef hs
  linarith [hq]

/-- **`η* = (1/a)·(B/B_crit)/(1 + B/B_crit)`, `B_crit = σ²/(a²x²)`** (при `x ≠ 0`, `σ ≠ 0`). -/
theorem nqmEtaStar_eq_bcrit (a x σ B : ℝ) (ha : 0 < a) (hx : x ≠ 0) (hσ : σ ≠ 0) (hB : 0 < B) :
    nqmEtaStar a x σ B = (1 / a) * (B / (σ ^ 2 / (a ^ 2 * x ^ 2)))
      / (1 + B / (σ ^ 2 / (a ^ 2 * x ^ 2))) := by
  unfold nqmEtaStar
  have hxa : a ^ 2 * x ^ 2 ≠ 0 := by positivity
  have hσ2 : σ ^ 2 ≠ 0 := sq_pos_of_ne_zero hσ |>.ne'
  have hxa2 : a ≠ 0 := ne_of_gt ha
  field_simp
  ring

/-- **Насыщение:** `η* < 1/a` всегда (и → 1/a при `B → ∞`). -/
theorem nqmEtaStar_lt_inv (a x σ B : ℝ) (ha : 0 < a) (hB : 0 < B) (hσ : 0 < σ) :
    nqmEtaStar a x σ B < 1 / a := by
  unfold nqmEtaStar
  have hden : 0 < a ^ 2 * x ^ 2 * B + σ ^ 2 := by positivity
  apply (div_lt_iff₀ hden).2
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ ha]
  have hxσ : 0 < σ ^ 2 := sq_pos_of_pos hσ
  nlinarith [sq a, sq x]

/-- **Linear-in-B режим:** при `B ≤ σ²/(a²x²)` (т.е. `B ≤ B_crit`) `η* ≥ B·a·x²/(2σ²)`,
т.е. `η*` растёт линейно по `B` с константой `a·x²/(2σ²)`. -/
theorem nqmEtaStar_linear_regime (a x σ B : ℝ) (ha : 0 ≤ a) (hB : 0 < B) (hσ : 0 < σ)
    (hle : a ^ 2 * x ^ 2 * B ≤ σ ^ 2) :
    a * x ^ 2 * B / (2 * σ ^ 2) ≤ nqmEtaStar a x σ B := by
  unfold nqmEtaStar
  have hden : 0 < a ^ 2 * x ^ 2 * B + σ ^ 2 := by positivity
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  apply (div_le_div_iff₀ h2σ hden).2
  have hX : 0 ≤ a * x ^ 2 * B := mul_nonneg (mul_nonneg ha (sq_nonneg x)) hB.le
  have hle' : a ^ 2 * x ^ 2 * B + σ ^ 2 ≤ 2 * σ ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_left hle' hX

/-- **Preconditioning выравнивает `B_crit`:** Muon заменяет `a` на `1` во всех направлениях
(ортогонализация), поэтому `B_crit^Muon = σ²/x²` не зависит от кривизны — нет направлений
с малой `B_crit` (острые), которые у SGD ограничивают batch. -/
theorem nqm_bcrit_precond_uniform (x σ : ℝ) :
    σ ^ 2 / ((1:ℝ) ^ 2 * x ^ 2) = σ ^ 2 / x ^ 2 := by ring

end NQM


section AdamWTimescale

/-! **AdamW timescale (Power Lines, Bergsma et al., NeurIPS 2025).** `τ = B/(η·λ·D)` —
число шагов, за которое weight decay уменьшает вес в `e` раз при данном бюджета токенов
`D` на параметр. Оптимум требует `τ = const` ⇒ `λ_opt ∝ B/(η·D)`; с 17y (`‖W‖ → b/λ`) —
стационарная норма `‖W‖ ∝ b·η·D/B`: **больше batch — меньше норма** при том же decay. -/

noncomputable def adamwTimescale (B eta lam D : ℝ) : ℝ := B / (eta * lam * D)

/-- **Правило: `λ_opt ∝ B` при фиксированных `η, D`.** -/
theorem adamw_lambda_scales_with_batch (B B' eta lam lam' D : ℝ)
    (heta : 0 < eta) (hlam : 0 < lam) (hD : 0 < D) (hB : 0 < B) (hB' : 0 < B') (hlam' : 0 < lam')
    (hτ : adamwTimescale B eta lam D = adamwTimescale B' eta lam' D) :
    lam' = lam * B' / B := by
  unfold adamwTimescale at hτ
  have hden : eta * lam * D ≠ 0 := by positivity
  have hden' : eta * lam' * D ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden'] at hτ
  have hne : eta * D ≠ 0 := by positivity
  apply (mul_left_cancel₀ hne)
  calc eta * D * lam' = eta * lam' * D := by ring
    _ = B' * (eta * lam * D) / B := by
      rw [eq_div_iff hB.ne']
      linarith
    _ = eta * D * (lam * B' / B) := by field_simp

/-- **Стационарная норма при данном `τ`:** `‖W‖_∞ = b/λ = b·η·D/(B/τ) = b·η·τ·D/B` —
растёт с `D`, падает с `B`. -/
theorem adamw_norm_scales (b B eta lam D tau : ℝ)
    (hB : 0 < B) (heta : 0 < eta) (hlam : 0 < lam) (hD : 0 < D)
    (htau : adamwTimescale B eta lam D = tau) :
    b / lam = b * eta * tau * D / B := by
  unfold adamwTimescale at htau
  have hden : eta * lam * D ≠ 0 := by positivity
  rw [div_eq_iff (by positivity : eta * lam * D ≠ 0)] at htau
  have hlam' : lam = B / (eta * tau * D) := by
    have ht : 0 < tau := by
      have : 0 < eta * lam * D := by positivity
      nlinarith
    field_simp
    nlinarith
  rw [hlam']
  have hne : eta * tau * D ≠ 0 := by
    have : eta * lam * D ≠ 0 := by positivity
    nlinarith
  field_simp

end AdamWTimescale


section GradientNoiseScale

/-! **Gradient noise scale (McCandlish et al. 1812.06162).** Для `g_B = (1/B)Σ g_i` с i.i.d.
градиентами (mean `g`, cov `Σ`): `E‖g_B − g‖² = tr(Σ)/B`, `E‖g_B‖² = ‖g‖² + tr(Σ)/B`.
Прогресс на шаг (после оптимального LR) `∝ B_eff(B) = B·B_crit/(B + B_crit)`,
`B_crit = tr(Σ)/‖g‖²` — «шумовой масштаб». При `B ≪ B_crit` прогресс `∝ B`; при
`B ≫ B_crit` — насыщается (`B_eff → B_crit`). Удвоение batch за `B_crit` даёт `< 1/2`
прироста. Power Lines (2025): `B_crit ∝ D^α`, независимо от `N`. -/

/-- Эффективный batch: `B·B_crit/(B + B_crit)`. -/
noncomputable def batchEff (B Bc : ℝ) : ℝ := B * Bc / (B + Bc)

/-- Прогресс строго возрастает по `B`. -/
theorem batchEff_strict_mono (B₁ B₂ Bc : ℝ) (h1 : 0 < B₁) (h2 : B₁ < B₂) (hc : 0 < Bc) :
    batchEff B₁ Bc < batchEff B₂ Bc := by
  unfold batchEff
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_pos hc (sub_pos.2 h2), mul_pos h1 hc]

/-- **Насыщение:** `B_eff < B_crit` всегда. -/
theorem batchEff_lt_crit (B Bc : ℝ) (hB : 0 < B) (hc : 0 < Bc) : batchEff B Bc < Bc := by
  unfold batchEff
  apply (div_lt_iff₀ (by linarith)).2
  nlinarith

/-- **Удвоение за `B_crit` даёт меньше половины:** при `B ≥ B_crit`
`B_eff(2B) − B_eff(B) < B_eff(B)/2` — data parallelism не окупается. -/
theorem batchEff_doubling_sublinear (B Bc : ℝ) (hB : 0 < B) (hc : 0 < Bc) (hle : Bc ≤ B) :
    batchEff (2 * B) Bc - batchEff B Bc < batchEff B Bc / 2 := by
  have hA : batchEff (2 * B) Bc - batchEff B Bc = B * Bc ^ 2 / ((2 * B + Bc) * (B + Bc)) := by
    unfold batchEff; field_simp
    ring
  have hB' : batchEff B Bc / 2 = B * Bc / (2 * (B + Bc)) := by
    unfold batchEff; field_simp
  rw [hA, hB']
  apply (div_lt_div_iff₀ (by nlinarith) (by nlinarith)).2
  have hkey : 2 * Bc < 2 * B + Bc := by linarith
  have hprod : 0 < B * Bc * (B + Bc) := by positivity
  have := mul_lt_mul_of_pos_right hkey hprod
  nlinarith [this]

/-- **Малый batch — линейный режим:** при `B ≤ B_crit` `B_eff ≥ B/2`. -/
theorem batchEff_linear_regime (B Bc : ℝ) (hB : 0 < B) (hc : 0 < Bc) (hle : B ≤ Bc) :
    B / 2 ≤ batchEff B Bc := by
  unfold batchEff
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Power Laws: `B_crit ∝ D^α` не зависит от `N`.** Если `B_crit = c·D^α`, то при
`D → kD` критический batch растёт как `k^α`; при изменении `N` — не меняется. -/
theorem bcrit_scales_with_D (c α D k : ℝ) (hc : c ≠ 0) (hk : 0 < k) (hD : 0 < D) :
    (c * (k * D) ^ α) / (c * D ^ α) = k ^ α := by
  rw [Real.mul_rpow hk.le hD.le]
  field_simp

end GradientNoiseScale


section AdamBeta2

/-! **Выбор `β₂` Адама при малом batch (Porian et al. 2024).** Оценка второго момента
`v_t = β₂v_{t−1} + (1−β₂)g_t²` — EMA с фактором подавления шума `(1−β₂)/(1+β₂)` (18a).
Относительная ошибка нормировки `ε(β₂) = ρ·√((1−β₂)/(1+β₂))`, где `ρ = CV(g²)` —
коэффициент вариации квадрата градиента (`∝ 1/√B`). Чтобы `ε ≤ ε₀`, нужно
`β₂ ≥ β₂_min = (1 − ε₀²/ρ²)/(1 + ε₀²/ρ²)`. При малом batch `ρ ↑` ⇒ `β₂_min ↓`, но и
эффективный горизонт `1/(1−β₂)` сокращается: оптимальный `β₂` (баланс смещения и шума)
уменьшается с batch — вывод Porian: tuning `β₂` обязательно при малых batch. -/

/-- Нижняя граница `β₂` по допуску `ε₀` и `ρ = CV(g²)`. -/
noncomputable def beta2Min (ε₀ ρ : ℝ) : ℝ := (1 - ε₀ ^ 2 / ρ ^ 2) / (1 + ε₀ ^ 2 / ρ ^ 2)

/-- **Достаточное условие:** при `β₂ ≥ beta2Min ε₀ ρ` относительная ошибка `≤ ε₀`. -/
theorem beta2Min_sound (ε₀ ρ β₂ : ℝ) (hε : 0 < ε₀) (hρ : ε₀ < ρ) (_hβ : 0 ≤ β₂)
    (hge : beta2Min ε₀ ρ ≤ β₂) :
    ρ * Real.sqrt ((1 - β₂) / (1 + β₂)) ≤ ε₀ := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos (lt_trans hε hρ)
  have hx : 0 < ε₀ ^ 2 / ρ ^ 2 := by positivity
  have hlt : ε₀ ^ 2 / ρ ^ 2 < 1 := (div_lt_one hρ2).2 (by nlinarith [sq_pos_of_pos hε])
  have hmin : 0 < beta2Min ε₀ ρ := by
    unfold beta2Min
    apply div_pos (sub_pos.2 (by linarith)) (by linarith)
  have hden : 0 < 1 + β₂ := by linarith
  have hdens : 0 < 1 + beta2Min ε₀ ρ := by linarith
  have hfrac : (1 - β₂) / (1 + β₂) ≤ (1 - beta2Min ε₀ ρ) / (1 + beta2Min ε₀ ρ) := by
    rw [div_le_div_iff₀ hden hdens]
    nlinarith
  have hsq : (1 - beta2Min ε₀ ρ) / (1 + beta2Min ε₀ ρ) = ε₀ ^ 2 / ρ ^ 2 := by
    unfold beta2Min
    field_simp
    ring
  have hsqrt : Real.sqrt ((1 - β₂) / (1 + β₂)) ≤ Real.sqrt (ε₀ ^ 2 / ρ ^ 2) := by
    rw [← hsq]; exact Real.sqrt_le_sqrt hfrac
  calc ρ * Real.sqrt ((1 - β₂) / (1 + β₂))
      ≤ ρ * Real.sqrt (ε₀ ^ 2 / ρ ^ 2) := mul_le_mul_of_nonneg_left hsqrt (by linarith)
    _ = ε₀ := by
      rw [Real.sqrt_div (sq_nonneg ε₀) (ρ ^ 2), Real.sqrt_sq hε.le, Real.sqrt_sq (by linarith : (0:ℝ) ≤ ρ),
        mul_comm, div_mul_cancel₀ _ (ne_of_gt (lt_trans hε hρ))]

/-- **Больший шум ⇒ выше нижняя граница `β₂`:** `beta2Min` строго возрастает по `ρ`.
При малом batch (`ρ ∝ 1/√B`) допуск `ε₀` становится недостижимым (`beta2Min → 1`) —
поэтому на практике `β₂` **снижают** и принимают большую ошибку нормировки
(Porian 2024: tuning `β₂` обязателен при малых batch). -/
theorem beta2Min_increases_with_noise (ε₀ ρ₁ ρ₂ : ℝ) (hε : 0 < ε₀) (h1 : ε₀ < ρ₁) (h2 : ρ₁ < ρ₂) :
    beta2Min ε₀ ρ₁ < beta2Min ε₀ ρ₂ := by
  have hρ1 : 0 < ρ₁ := lt_trans hε h1
  have hρ2 : 0 < ρ₂ := lt_trans hρ1 h2
  have hs : ρ₁ ^ 2 < ρ₂ ^ 2 := by nlinarith [mul_pos (sub_pos.2 h2) (by linarith : 0 < ρ₂ + ρ₁)]
  have hlt : ε₀ ^ 2 / ρ₂ ^ 2 < ε₀ ^ 2 / ρ₁ ^ 2 :=
    (div_lt_div_iff₀ (sq_pos_of_pos hρ2) (sq_pos_of_pos hρ1)).2 (mul_lt_mul_of_pos_left hs (sq_pos_of_pos hε))
  unfold beta2Min
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

/-- **Оптимальная скорость EMA при дрейфе и шуме.** Стационарная ошибка экспоненциального
среднего, отслеживающего случайное блуждание с шагом `σ_d` (лаг) при шуме наблюдения с
дисперсией `s²`, в переменной `u = (1 − β₂)/(1 + β₂) ∈ (0, 1]` равна
`f u = σ_d²·(1 − u)²/(4u) + s²·u`. Её минимум достигается в
`u* = 1/√(1 + 4s²/σ_d²)` — глобальный минимум на `(0, ∞)`, без посылки `u ≤ 1`. -/
theorem ema_drift_noise_min (a s u : ℝ) (ha : 0 < a) (hs : 0 < s) (hu : 0 < u)
    (h1 : 0 < 1 + 4 * s ^ 2 / a) :
    let ustar : ℝ := 1 / Real.sqrt (1 + 4 * s ^ 2 / a)
    a * (1 - ustar) ^ 2 / (4 * ustar) + s ^ 2 * ustar
      ≤ a * (1 - u) ^ 2 / (4 * u) + s ^ 2 * u := by
  intro ustar
  have hus : 0 < ustar := by
    unfold ustar
    apply one_div_pos.2
    apply Real.sqrt_pos.2
    linarith
  have hsq : ustar ^ 2 * (1 + 4 * s ^ 2 / a) = 1 := by
    unfold ustar
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 + 4 * s ^ 2 / a), one_div]
    exact inv_mul_cancel₀ (by linarith : (1 + 4 * s ^ 2 / a : ℝ) ≠ 0)
  have hf : ∀ v : ℝ, 0 < v → a * (1 - v) ^ 2 / (4 * v) + s ^ 2 * v
      = a / (4 * v) + (a / 4 + s ^ 2) * v - a / 2 := by
    intro v hv
    have hv0 : v ≠ 0 := ne_of_gt hv
    field_simp
    ring
  have hkey : a / 4 + s ^ 2 = (a / 4) / ustar ^ 2 := by
    rw [div_div]
    have hsq' : (a + 4 * s ^ 2) * ustar ^ 2 = a := by
      have : (a + 4 * s ^ 2 : ℝ) = a * (1 + 4 * s ^ 2 / a) := by
        field_simp
      have hsq2 : (1 + 4 * s ^ 2 / a : ℝ) * ustar ^ 2 = 1 := by rw [mul_comm]; exact hsq
      rw [this, mul_assoc, hsq2, mul_one]
    have hpos : (0:ℝ) < 1 + 4 * s ^ 2 / a := h1
    field_simp
    nlinarith [hsq']
  rw [hf ustar hus, hf u hu, hkey]
  have hden : (4 * u * ustar) ≠ 0 := by positivity
  rw [div_eq_mul_inv]
  field_simp
  nlinarith [sq_nonneg (u - ustar), mul_pos hu hus, mul_pos hus hus]

/-- **Шум `ρ` растёт при малом batch:** для i.i.d. градиентов `ρ² ∝ 1/B`:
`ρ(B) = ρ₁/√B`. -/
theorem cv_scales_inverse_sqrt (ρ₁ B : ℝ) (_hρ : 0 < ρ₁) (hB : 0 < B) :
    (ρ₁ / Real.sqrt B) ^ 2 * B = ρ₁ ^ 2 := by
  rw [div_pow, Real.sq_sqrt hB.le, div_mul_cancel₀ _ hB.ne']

end AdamBeta2

end Hagi.Optimization.MuonRmsMatch
namespace Hagi.Optimization.MuonRmsMatch

section WeightDecay

/-- **Weight decay ограничивает норму без предположения ограниченности градиента.**
Рекуррентная норма `w_{t+1} ≤ (1 − λη)·w_t + η·b` (Muon: `W ← (1 − λη)W − η·O_t`,
`‖O_t‖ ≤ b` — норма ортогонализованного обновления ограничена конструкцией) даёт
`w_t ≤ b/λ + (w₀ − b/λ)⁺·(1 − λη)^t` — экспоненциальное притяжение к `b/λ`. -/
theorem weight_decay_bounds_norm (w : ℕ → ℝ) (lam eta b : ℝ) (hlam : 0 < lam) (_heta : 0 < eta)
    (hle : lam * eta ≤ 1) (_hb : 0 ≤ b)
    (hrec : ∀ t, w (t + 1) ≤ (1 - lam * eta) * w t + eta * b) (_hw0 : 0 ≤ w 0) (t : ℕ) :
    w t ≤ b / lam + max 0 (w 0 - b / lam) * (1 - lam * eta) ^ t := by
  have hnonneg : 0 ≤ 1 - lam * eta := by linarith
  have hid : (1 - lam * eta) * (b / lam) + eta * b = b / lam := by
    field_simp
    ring
  induction t with
  | zero =>
    simp only [pow_zero, mul_one]
    by_cases h : w 0 ≤ b / lam
    · rw [max_eq_left (by linarith)]; simpa using h
    · rw [max_eq_right (by linarith)]; linarith
  | succ t ih =>
    calc w (t + 1) ≤ (1 - lam * eta) * w t + eta * b := hrec t
      _ ≤ (1 - lam * eta) * (b / lam + max 0 (w 0 - b / lam) * (1 - lam * eta) ^ t) + eta * b :=
        add_le_add (mul_le_mul_of_nonneg_left ih hnonneg) (le_refl _)
      _ = b / lam + max 0 (w 0 - b / lam) * (1 - lam * eta) ^ (t + 1) := by
        rw [mul_add, pow_succ]
        nlinarith [hid]

/-- **Стационарная граница:** для любого `ε > 0` в пределе `w_t ≤ b/λ + ε`. -/
theorem weight_decay_stationary_bound (w : ℕ → ℝ) (lam eta b : ℝ) (hlam : 0 < lam) (heta : 0 < eta)
    (hle : lam * eta ≤ 1) (hb : 0 ≤ b)
    (hrec : ∀ t, w (t + 1) ≤ (1 - lam * eta) * w t + eta * b) (hw0 : 0 ≤ w 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, w (t : ℕ) ≤ b / lam + ε := by
  have hpos : 0 < lam * eta := mul_pos hlam heta
  have hnonneg : 0 ≤ 1 - lam * eta := by linarith
  have h1 : 1 - lam * eta < 1 := by linarith
  have h : Filter.Tendsto (fun t : ℕ => (1 - lam * eta) ^ t) Filter.atTop (nhds 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg h1
  have hmul := (tendsto_const_nhds (x := max 0 (w 0 - b / lam)) (α := ℕ)).mul h
  have hadd : Filter.Tendsto (fun t : ℕ => max 0 (w 0 - b / lam) * (1 - lam * eta) ^ t + b / lam)
      Filter.atTop (nhds (0 + b / lam)) := by
    simpa using hmul.add (tendsto_const_nhds (x := b / lam))
  have hlim : Filter.Tendsto (fun t : ℕ => b / lam + max 0 (w 0 - b / lam) * (1 - lam * eta) ^ t)
      Filter.atTop (nhds (b / lam)) := by
    convert hadd using 1 <;> simp [add_comm]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by linarith)
  refine Filter.eventually_atTop.2 ⟨N, fun t ht => ?_⟩
  have hb' := weight_decay_bounds_norm w lam eta b hlam heta hle hb hrec hw0 t
  have hclose := hN t ht
  rw [Real.dist_eq, abs_lt] at hclose
  have : b / lam + max 0 (w 0 - b / lam) * (1 - lam * eta) ^ (t : ℕ) < b / lam + ε / 2 := by linarith
  linarith

end WeightDecay

section MomentumVariance

/-- **Дисперсия EMA-момента (стационар):** `m_t = μ m_{t−1} + (1−μ) g_t` при i.i.d. `g_t` с
дисперсией `σ²` даёт `Var(m) = (1−μ)² σ² Σ_k μ^{2k} = σ²·(1−μ)/(1+μ)` — фактор подавления
шума `(1−μ)/(1+μ)` (μ = 0.9 → 1/19; μ = 0.85 → 0.075). -/
theorem momentum_variance_ratio (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    (1 - μ) ^ 2 * (1 / (1 - μ ^ 2)) = (1 - μ) / (1 + μ) := by
  have h : (1:ℝ) - μ ^ 2 = (1 - μ) * (1 + μ) := by ring
  have hne : 1 - μ ^ 2 ≠ 0 := by nlinarith
  have hne2 : 1 + μ ≠ 0 := by linarith
  field_simp
  nlinarith

/-- **Частичная сумма весов момента:** `Σ_{k<N} μ^{2k} = (1 − μ^{2N})/(1 − μ²)`. -/
theorem momentum_weight_sum (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, μ ^ (2 * k) = (1 - μ ^ (2 * N)) / (1 - μ ^ 2) := by
  have hx : μ ^ 2 ≠ 1 := by nlinarith [sq μ]
  simp only [pow_mul]
  rw [geom_sum_eq hx N]
  have hne : 1 - μ ^ 2 ≠ 0 := by nlinarith [sq μ]
  field_simp
  ring

/-- **Предел весов:** `Σ_{k<N} μ^{2k} → 1/(1 − μ²)` при `|μ| < 1`. -/
theorem momentum_weight_sum_limit (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, μ ^ (2 * k)) Filter.atTop
      (nhds (1 / (1 - μ ^ 2))) := by
  have hsq : μ ^ 2 < 1 := by nlinarith
  have hnonneg : (0:ℝ) ≤ μ ^ 2 := sq_nonneg μ
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hsq
  have h2 : Filter.Tendsto (fun N : ℕ => μ ^ (2 * N)) Filter.atTop (nhds 0) := by
    have heq : (fun N : ℕ => μ ^ (2 * N)) = fun N => (μ ^ 2) ^ N := by
      funext N; rw [pow_mul]
    rw [heq]; exact h
  have hnum : Filter.Tendsto (fun N : ℕ => 1 - μ ^ (2 * N)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h2
  have hden : (0:ℝ) < 1 - μ ^ 2 := by linarith
  have := hnum.div_const (1 - μ ^ 2)
  have hsum := momentum_weight_sum μ hμ0 hμ1
  have hfn : (fun N : ℕ => ∑ k ∈ Finset.range N, μ ^ (2 * k)) = fun N => (1 - μ ^ (2 * N)) / (1 - μ ^ 2) :=
    funext fun N => hsum N
  rw [hfn]
  simpa [one_div] using this

end MomentumVariance

section HalfBatchNoise

/-! **Оценка B_crit по половинам батча: смещение и поправка (TO-CODE 18k).**
Скалярная модель: энергия батч-градиента `q = ‖g̃‖²` имеет вид `q = G + s / B`,
где `G = ∇²` — энергия истинного градиента, `s = tr Σ` — след ковариации по
примеру (шум с нулевым средним и дисперсией `s / B`). Наивная оценка
`B_crit = s / q` занижена (делитель завышен на `s / B`); несмещённая —
`s / (q − s / B) = s / G`. -/

/-- **Наивная оценка B_crit занижена:** `s / q < s / G`, равенство только при `G = 0`. -/
theorem bcrit_naive_underestimates (G s B : ℝ) (hG : 0 < G) (hs : 0 < s) (hB : 0 < B) :
    s / (G + s / B) < s / G := by
  have hq : 0 < G + s / B := add_pos hG (div_pos hs hB)
  have hsB : 0 < s / B := div_pos hs hB
  rw [div_lt_div_iff₀ hq hG]
  nlinarith [mul_pos hs hq, mul_pos hs hG]

/-- **Поправленная оценка точна:** `s / (q − s / B) = s / G` при `q = G + s / B`. -/
theorem bcrit_corrected_exact (G s B q : ℝ) (_hG : 0 < G) (_hs : 0 < s) (_hB : 0 < B)
    (hq : q = G + s / B) : s / (q - s / B) = s / G := by
  rw [hq]
  ring_nf

/-- **B_eff занижена вдвое при G = s / B:** наивная `s/q` вдвое меньше истинной. -/
theorem bcrit_naive_halves_at_noise_floor (G s B : ℝ) (_hG : 0 < G) (hs : 0 < s)
    (hB : 0 < B) (h : G = s / B) : s / (G + s / B) = (s / G) / 2 := by
  rw [h]
  field_simp
  ring
/-- **Поправка из наивной оценки:** если `b₀ = s/q` (наивное `B_crit`), то точное
`B_crit = b₀ / (1 − b₀/B)`. Это форма `bcrit_corrected_exact` для случая, когда известна
только наивная оценка (запасной путь `optimal_lm.py`, «pairs»), — без восстановления `s`, `G`. -/
theorem bcrit_corrected_from_naive (G s B : ℝ) (hG : 0 < G) (hs : 0 < s) (hB : 0 < B) :
    (s / (G + s / B)) / (1 - (s / (G + s / B)) / B) = s / G := by
  have hq : 0 < G + s / B := add_pos hG (div_pos hs hB)
  field_simp
  ring_nf

/-- **Наивная оценка всегда меньше батча:** `s/q < B` при `G > 0` (супремум `B` при `G → 0`).
Следствие для кода: условие запуска `bn0 > batch` недостижимо при положительном сигнале. -/
theorem bcrit_naive_lt_batch (G s B : ℝ) (hG : 0 < G) (hs : 0 < s) (hB : 0 < B) :
    s / (G + s / B) < B := by
  have hq : 0 < G + s / B := add_pos hG (div_pos hs hB)
  have hBq : B * (G + s / B) = B * G + s := by
    field_simp
  rw [div_lt_iff₀ hq, hBq]
  have hBG : 0 < B * G := mul_pos hB hG
  linarith

/-- **Поправка верна только в согласованной шкале:** если энергия `q` ошибочно
масштабирована в `c` раз, оценка `s / (c·q − s / B)` равна `s / G` лишь при `c = 1`;
при `c < 1` знаменатель может занулиться — оценка уходит в бесконечность и маскируется
как «истинный градиент ≈ 0». -/
theorem bcrit_corrected_scale_sensitive (G s B c : ℝ) (hG : 0 < G) (hs : 0 < s)
    (hB : 0 < B) (hc : c ≠ 1) : s / (c * (G + s / B) - s / B) ≠ s / G := by
  intro he
  have hpos : 0 < G + s / B := add_pos hG (div_pos hs hB)
  have hne : c * (G + s / B) - s / B ≠ 0 := by
    intro h0
    rw [h0] at he
    have hz : s / 0 = s / G := he
    have h1 : s / 0 = 0 := by simp
    rw [h1] at hz
    have h2 : s = 0 := (div_eq_iff (ne_of_gt hG)).1 hz.symm |> fun h => by linarith [h]
    exact absurd h2 hs.ne'
  have hkey : c * (G + s / B) - s / B = G :=
    mul_left_cancel₀ hs.ne' ((div_eq_div_iff hne hG.ne').1 he).symm
  have : (c - 1) * (G + s / B) = 0 := by nlinarith
  have hc1 : c - 1 = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (ne_of_gt hpos)
  apply hc
  linarith [hc1]

end HalfBatchNoise

end Hagi.Optimization.MuonRmsMatch
