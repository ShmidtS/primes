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

Все три производные линии есть; открыт экземпляр ядра (сведение `lseG2`/`lseG3`
к дисперсии и третьему моменту под softmax-весами и посылка `|φ'''| ≤ M·φ''`).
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

end Hagi.Model.LseLine
