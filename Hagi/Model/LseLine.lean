/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Core.Ambig

/-!
# LseLine — производные log-sum-exp вдоль прямой

Для приложения нелинейной мажоранты Беннетта (`Hagi.Model.BennettLine.bennett_majorant_line`)
к потерям перекрёстной энтропии нужны три производные линии `t ↦ ln Σ_v e^{a v + t·b v}` —
они суть моменты направления `b` под softmax-весами.

Формализовано (без новых аксиом):
* `hasDerivAt_weighted_exp_sum_line` — производная взвешенной суммы экспонент;
* `exp_sum_line_pos` — положительность суммы экспонент;
* `hasDerivAt_lse_line_second` — **вторая производная** lse как отношение
  `(S''·S − S'·S')/S²` (равна дисперсии `b` под softmax-весами).

* `lseM` — моменты `Sₖ = Σ b^k·e^{a+tb}`; `hasDerivAt_lseM` — `Sₖ' = S_{k+1}`;
* `hasDerivAt_lse_line_third` — **третья производная** lse: `(N'S₀² − N·2S₀S₁)/S₀⁴`.

* `lseP`, `lseMu` — softmax-веса и среднее направления; `sum_lseP_pow`, `sum_lseP_one`;
* `lseG2_eq_second_minus_sq`, `lseG2_eq_central_second`, `lseG2_nonneg` — вторая
  производная равна дисперсии `b` под softmax-весами;
* `lseG3_eq_raw_moments`, `lseG3_eq_central_third` — третья производная равна третьему
  центральному моменту `b` под softmax-весами.

Все три производные линии есть и сведены к моментам; открыт экземпляр ядра
(`bennett_majorant_line` с `M` — размахом `b`).
-/

set_option relaxedAutoImplicit false

open Set

namespace Hagi.Model.LseLine

/-- Производная взвешенной суммы экспонент вдоль прямой: для `s ↦ Σ_v k v · e^{a v + s·b v)`
производная равна `Σ_v k v · b v · e^{a v + s·b v}`. -/
theorem hasDerivAt_weighted_exp_sum_line {V : Type*} [Fintype V] (a b k : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∑ v, k v * Real.exp (a v + t * b v))
      (∑ v, k v * b v * Real.exp (a v + s * b v)) s := by
  have hEach : ∀ v : V, HasDerivAt (fun t => k v * Real.exp (a v + t * b v))
      (k v * (b v * Real.exp (a v + s * b v))) s := by
    intro v
    have h1 : HasDerivAt (fun t => a v + t * b v) (b v) s := by
      convert (((hasDerivAt_id s).const_mul (b v)).add_const (a v)) using 1
      · funext x; simp only [id]; ring
      · ring
    convert (hasDerivAt_const s (k v)).mul h1.exp using 1 <;> ring
  convert HasDerivAt.sum (u := Finset.univ)
    (A := fun v (t : ℝ) => k v * Real.exp (a v + t * b v))
    (A' := fun v => k v * (b v * Real.exp (a v + s * b v)))
    (fun v _ => hEach v) using 1
  · funext x
    simp only [Finset.sum_apply]
  · apply Finset.sum_congr rfl
    intro v _
    ring

theorem exp_sum_line_pos {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (s : ℝ) :
    0 < ∑ v, Real.exp (a v + s * b v) :=
  Hagi.Core.exp_sum_pos _

/-- Вторая производная `lse` вдоль прямой как отношение:
`(S''·S − S'·S')/S²`, где `S = Σ e^{a+sb}`, `S' = Σ b·e^{a+sb}`, `S'' = Σ b²·e^{a+sb}`. -/
theorem hasDerivAt_lse_line_second {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => (∑ v, b v * Real.exp (a v + t * b v)) / ∑ v, Real.exp (a v + t * b v))
      (((∑ v, b v * b v * Real.exp (a v + s * b v)) * (∑ v, Real.exp (a v + s * b v))
        - (∑ v, b v * Real.exp (a v + s * b v)) * (∑ v, b v * Real.exp (a v + s * b v)))
        / (∑ v, Real.exp (a v + s * b v)) ^ 2) s := by
  have hS : HasDerivAt (fun t => ∑ v, Real.exp (a v + t * b v))
      (∑ v, b v * Real.exp (a v + s * b v)) s := by
    simpa only [one_mul] using hasDerivAt_weighted_exp_sum_line a b (fun _ => 1) s
  have hS' : HasDerivAt (fun t => ∑ v, b v * Real.exp (a v + t * b v))
      (∑ v, b v * b v * Real.exp (a v + s * b v)) s :=
    hasDerivAt_weighted_exp_sum_line a b b s
  have hpos := exp_sum_line_pos a b s
  convert hS'.div hS (ne_of_gt hpos) using 1 <;> ring

variable {V : Type*} [Fintype V]

/-- `Sₖ t = Σ_v b v ^ k · e^{a v + t·b v}` — моменты направления `b` с весами-экспонентами. -/
noncomputable def lseM (a b : V → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ v, b v ^ k * Real.exp (a v + t * b v)

theorem hasDerivAt_lseM {a b : V → ℝ} (k : ℕ) (t : ℝ) :
    HasDerivAt (lseM a b k) (lseM a b (k + 1) t) t := by
  have h := hasDerivAt_weighted_exp_sum_line a b (fun v => b v ^ k) t
  convert h using 1
  · rfl
  · unfold lseM
    apply Finset.sum_congr rfl
    intro v _
    rw [pow_succ]

/-- `N = S₂S₀ − S₁²` — числитель второй производной. -/
noncomputable def lseN (a b : V → ℝ) (t : ℝ) : ℝ :=
  lseM a b 2 t * lseM a b 0 t - lseM a b 1 t * lseM a b 1 t

/-- `N' = S₃S₀ − S₁S₂`. -/
noncomputable def lseN' (a b : V → ℝ) (t : ℝ) : ℝ :=
  lseM a b 3 t * lseM a b 0 t - lseM a b 1 t * lseM a b 2 t

/-- **Третья производная lse вдоль прямой** в терминах `lseM`: `(N'·S₀² − N·2S₀S₁)/S₀⁴`. -/
theorem hasDerivAt_lse_line_third {a b : V → ℝ} (t : ℝ) (hpos : 0 < lseM a b 0 t) :
    HasDerivAt (fun x => lseN a b x / lseM a b 0 x ^ 2)
      ((lseN' a b t * lseM a b 0 t ^ 2
        - lseN a b t * (2 * lseM a b 0 t * lseM a b 1 t)) / lseM a b 0 t ^ 4) t := by
  have hS0 := hasDerivAt_lseM (a := a) (b := b) 0 t
  have hS1 := hasDerivAt_lseM (a := a) (b := b) 1 t
  have hS2 := hasDerivAt_lseM (a := a) (b := b) 2 t
  have hS3 := hasDerivAt_lseM (a := a) (b := b) 3 t
  have hN : HasDerivAt (lseN a b) (lseN' a b t) t := by
    unfold lseN lseN'
    convert (hS2.mul hS0).sub (hS1.mul hS1) using 1 <;> ring
  have hD : HasDerivAt (fun x => lseM a b 0 x ^ 2)
      (2 * lseM a b 0 t * lseM a b 1 t) t := by
    have h := (hS0.pow 2)
    convert h using 1 <;> ring
  have := hN.div hD (pow_ne_zero 2 (ne_of_gt hpos))
  convert this using 1 <;> ring

/-- Softmax-веса вдоль прямой: `p v = e^{a v + t·b v} / S₀`. -/
noncomputable def lseP (a b : V → ℝ) (t : ℝ) (v : V) : ℝ :=
  Real.exp (a v + t * b v) / lseM a b 0 t

/-- Среднее направления под softmax-весами: `μ = S₁/S₀`. -/
noncomputable def lseMu (a b : V → ℝ) (t : ℝ) : ℝ := lseM a b 1 t / lseM a b 0 t

/-- **Производящая функция моментов в форме сумм:** `Σ_v p v · b v ^ k = Sₖ/S₀`. -/
theorem sum_lseP_pow {a b : V → ℝ} {t : ℝ} (k : ℕ) :
    ∑ v, lseP a b t v * b v ^ k = lseM a b k t / lseM a b 0 t := by
  unfold lseP lseM
  have hterm : ∑ v, (Real.exp (a v + t * b v) / ∑ w, b w ^ 0 * Real.exp (a w + t * b w)) * b v ^ k
      = ∑ v, (b v ^ k * Real.exp (a v + t * b v)) / ∑ w, b w ^ 0 * Real.exp (a w + t * b w) := by
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hterm, ← Finset.sum_div]

/-- **Производящая функция с множителем `1`:** `Σ_v p v = 1`. -/
theorem sum_lseP_one {a b : V → ℝ} {t : ℝ} (hpos : 0 < lseM a b 0 t) :
    ∑ v, lseP a b t v = 1 := by
  have h := sum_lseP_pow (a := a) (b := b) (t := t) 0
  have h0 : ∀ v : V, lseP a b t v * b v ^ 0 = lseP a b t v := by
    intro v; rw [pow_zero, mul_one]
  simp only [h0] at h
  have h0' : ∀ v : V, b v ^ 0 * Real.exp (a v + t * b v) = Real.exp (a v + t * b v) := by
    intro v; rw [pow_zero, one_mul]
  simp only [lseM, h0'] at h
  rw [h]
  exact div_self (by simpa [lseM] using hpos.ne')

/-- **Вторая производная lse — второй момент минус квадрат среднего:**
`lseN/S₀² = Σ p b² − (Σ p b)²`. -/
theorem lseG2_eq_second_minus_sq {a b : V → ℝ} {t : ℝ} (hpos : 0 < lseM a b 0 t) :
    lseN a b t / lseM a b 0 t ^ 2
      = (∑ v, lseP a b t v * b v ^ 2) - (∑ v, lseP a b t v * b v) ^ 2 := by
  have hS0 : lseM a b 0 t ≠ 0 := ne_of_gt hpos
  have h1 : ∑ v, lseP a b t v * b v = ∑ v, lseP a b t v * b v ^ 1 := by
    apply Finset.sum_congr rfl
    intro v _
    rw [pow_one]
  rw [sum_lseP_pow 2, h1, sum_lseP_pow 1]
  unfold lseN
  field_simp

/-- **Третья производная lse в сырых моментах:**
`(N'S₀² − 2NS₀S₁)/S₀⁴ = S₃/S₀ − 3μ·S₂/S₀ + 2μ³`, `μ = S₁/S₀`. -/
theorem lseG3_eq_raw_moments {a b : V → ℝ} {t : ℝ} (hpos : 0 < lseM a b 0 t) :
    ((lseN' a b t * lseM a b 0 t ^ 2 - lseN a b t * (2 * lseM a b 0 t * lseM a b 1 t))
        / lseM a b 0 t ^ 4)
      = (∑ v, lseP a b t v * b v ^ 3)
        - 3 * lseMu a b t * (∑ v, lseP a b t v * b v ^ 2) + 2 * lseMu a b t ^ 3 := by
  have hS0 : lseM a b 0 t ≠ 0 := ne_of_gt hpos
  have h1 : ∑ v, lseP a b t v * b v = lseMu a b t := by
    rw [lseMu, ← sum_lseP_pow 1]
    apply Finset.sum_congr rfl
    intro v _; rw [pow_one]
  have h2 := sum_lseP_pow (a := a) (b := b) (t := t) 2
  have h3 := sum_lseP_pow (a := a) (b := b) (t := t) 3
  have hraw : ∑ v, lseP a b t v * b v ^ 1 = lseMu a b t := by
    simp only [pow_one]
    exact h1
  rw [h3, h2]
  unfold lseN lseN' lseMu
  field_simp
  ring_nf

/-- **Третья производная lse — третий центральный момент под softmax-весами.** -/
theorem lseG3_eq_central_third {a b : V → ℝ} {t : ℝ} (hpos : 0 < lseM a b 0 t) :
    ((lseN' a b t * lseM a b 0 t ^ 2 - lseN a b t * (2 * lseM a b 0 t * lseM a b 1 t))
        / lseM a b 0 t ^ 4)
      = ∑ v, lseP a b t v * (b v - lseMu a b t) ^ 3 := by
  have h1 : ∑ v, lseP a b t v * b v = lseMu a b t := by
    rw [lseMu, ← sum_lseP_pow 1]
    apply Finset.sum_congr rfl
    intro v _
    rw [pow_one]
  have hone := sum_lseP_one hpos
  rw [lseG3_eq_raw_moments hpos]
  have hexp : ∀ v : V, lseP a b t v * (b v - lseMu a b t) ^ 3
      = lseP a b t v * b v ^ 3 - 3 * lseMu a b t * (lseP a b t v * b v ^ 2)
        + 3 * lseMu a b t ^ 2 * (lseP a b t v * b v) - lseMu a b t ^ 3 * lseP a b t v := by
    intro v; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h1, hone]
  rw [sum_lseP_pow 2, sum_lseP_pow 3]
  ring

/-- **Вторая производная lse — второй центральный момент (дисперсия) под softmax-весами.** -/
theorem lseG2_eq_central_second {a b : V → ℝ} {t : ℝ} (hpos : 0 < lseM a b 0 t) :
    lseN a b t / lseM a b 0 t ^ 2
      = ∑ v, lseP a b t v * (b v - lseMu a b t) ^ 2 := by
  have h1 : ∑ v, lseP a b t v * b v = lseMu a b t := by
    rw [lseMu, ← sum_lseP_pow 1]
    apply Finset.sum_congr rfl
    intro v _
    rw [pow_one]
  have hone := sum_lseP_one hpos
  rw [lseG2_eq_second_minus_sq hpos]
  have hexp : ∀ v : V, lseP a b t v * (b v - lseMu a b t) ^ 2
      = lseP a b t v * b v ^ 2 - 2 * lseMu a b t * (lseP a b t v * b v)
        + lseMu a b t ^ 2 * lseP a b t v := by
    intro v; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hone]
  ring

/-- Вторая производная lse неотрицательна (дисперсия). -/
theorem lseG2_nonneg {a b : V → ℝ} {t : ℝ} (hpos : 0 < lseM a b 0 t) :
    0 ≤ lseN a b t / lseM a b 0 t ^ 2 := by
  rw [lseG2_eq_central_second hpos]
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le hpos.le) (sq_nonneg _)


/-- **Односторонняя самосогласованность LSE (третье → второе):** если направление ограничено
сверху `b v − μ ≤ M₊`, то `φ'''(t) ≤ M₊·φ''(t)`. Поточечно `x³ ≤ M₊·x²` при `x ≤ M₊`; суммирование
с положительными весами `lseP` даёт неравенство для центральных моментов. Это заменяет грубую
оценку третьей производной через разброс `R` (`|x| ≤ R`): нужна только верхняя сторона. -/
theorem lseG3_le_mul_lseG2 {a b : V → ℝ} {t : ℝ} (hpos : 0 < lseM a b 0 t) (M : ℝ)
    (hM : ∀ v, b v - lseMu a b t ≤ M) :
    (lseN' a b t * lseM a b 0 t ^ 2 - lseN a b t * (2 * lseM a b 0 t * lseM a b 1 t))
        / lseM a b 0 t ^ 4
      ≤ M * (lseN a b t / lseM a b 0 t ^ 2) := by
  rw [lseG3_eq_central_third hpos, lseG2_eq_central_second hpos]
  have hpt : ∀ v, 0 ≤ lseP a b t v := by
    intro v; unfold lseP; positivity
  calc (∑ v, lseP a b t v * (b v - lseMu a b t) ^ 3)
      ≤ ∑ v, lseP a b t v * (M * (b v - lseMu a b t) ^ 2) := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ (hpt v)
        have hx : b v - lseMu a b t ≤ M := hM v
        nlinarith [sq_nonneg (b v - lseMu a b t)]
    _ = M * (∑ v, lseP a b t v * (b v - lseMu a b t) ^ 2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring

end Hagi.Model.LseLine
