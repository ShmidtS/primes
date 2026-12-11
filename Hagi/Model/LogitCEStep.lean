import Hagi.State.StormStep
import Hagi.Model.SoftmaxStep

/-!
# Цель = CE: мажоранта десцента для логистической головы на опорном батче

`TrainState.energy` — норма весов, а не ошибка на данных (`EnergySemantics`). Здесь
в роли целевой функции взята настоящая ошибка: суммарная CE бинарной логистической
головы `w` на опорном батче `(x_b, y_b)`, `y_b ∈ {−1, 1}`:
`ceRef B w = ∑_b logitCE (y_b·⟨w, x_b⟩)`.

Доказано, что для `ceRef` выполнена мажоранта десцента из `StormStep.storm_step_gen`:
`ceRef (w − γ·m) ≤ ceRef w − γ·⟨∇ceRef w, m⟩ + (L/2)·γ²·‖m‖²`, где
`L = |Β|·max_b ‖x_b‖²/2`. Вывод: одномерная `logitCE_descent_lemma` (константа 1/4),
суммирование по батчу и Коши–Буняковский. Тем самым STORM-теоремы применимы
к настоящей ошибке, а не к норме весов.
-/

open Hagi.Model

namespace Hagi.Model.LogitCEStep

open Hagi.State.StormPhi
open Hagi.State.StormStep

variable {n : ℕ} {β : Type} [Fintype β]

/-- Опорный батч: входы и метки `±1`. -/
structure RefBatch (n : ℕ) (β : Type) [Fintype β] where
  /-- Входы. -/
  x : β → Fin n → ℝ
  /-- Метки `±1`. -/
  y : β → ℝ

/-- CE логистической головы на опорном батче (сумма по батчу). -/
noncomputable def ceRef (B : RefBatch n β) (w : Fin n → ℝ) : ℝ :=
  ∑ b, logitCE (B.y b * dotP w (B.x b))

/-- Градиент `ceRef`. -/
noncomputable def ceRefGrad (B : RefBatch n β) (w : Fin n → ℝ) : Fin n → ℝ :=
  ∑ b, (logitGrad (B.y b * dotP w (B.x b)) * B.y b) • B.x b

theorem dotP_comm (u v : Fin n → ℝ) : dotP u v = dotP v u := by
  unfold dotP; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dotP_sub_right (u a b : Fin n → ℝ) : dotP u (a - b) = dotP u a - dotP u b := by
  unfold dotP
  have e : ∀ i, u i * (a - b) i = u i * a i - u i * b i := fun i => by
    simp only [Pi.sub_apply, mul_sub]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib]

theorem dotP_sub_left (a b u : Fin n → ℝ) : dotP (a - b) u = dotP a u - dotP b u := by
  rw [dotP_comm, dotP_sub_right, dotP_comm a u, dotP_comm b u]

theorem dotP_smul_left (c : ℝ) (a u : Fin n → ℝ) : dotP (c • a) u = c * dotP a u := by
  unfold dotP
  have e : ∀ i, (c • a) i * u i = c * (a i * u i) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum]

theorem dotP_sum_left {ι : Type} [Fintype ι] (a : ι → Fin n → ℝ) (u : Fin n → ℝ) :
    dotP (∑ b, a b) u = ∑ b, dotP (a b) u := by
  unfold dotP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_apply (ι := ι) (s := Finset.univ) (g := fun b => a b), ← Finset.sum_mul]

/-- Коши–Буняковский, верхняя оценка: `|⟨x, y⟩| ≤ ‖x‖·‖y‖`. -/
theorem dotP_abs_le (x y : Fin n → ℝ) :
    |dotP x y| ≤ Real.sqrt (dotP x x) * Real.sqrt (dotP y y) := by
  have hX : 0 ≤ dotP x x := dotP_nonneg x
  have hY : 0 ≤ dotP y y := dotP_nonneg y
  have hcs : dotP x y ^ 2 ≤ dotP x x * dotP y y := by
    have hsx : (∑ i, x i ^ 2) = dotP x x := by unfold dotP; simp only [sq]
    have hsy : (∑ i, y i ^ 2) = dotP y y := by unfold dotP; simp only [sq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i) (fun i => y i)
    rw [hsx, hsy] at h
    change dotP x y ^ 2 ≤ _
    exact h
  have hle : |dotP x y| ≤ Real.sqrt (dotP x x * dotP y y) :=
    (Real.le_sqrt (abs_nonneg _) (mul_nonneg hX hY)).2 (by rw [sq_abs]; exact hcs)
  rwa [Real.sqrt_mul hX] at hle

theorem ceRef_nonneg (B : RefBatch n β) (w : Fin n → ℝ) : 0 ≤ ceRef B w :=
  Finset.sum_nonneg (fun b _ => logitCE_nonneg _)

/-- Линейный член батча: `∑_b logitGrad(t_b)·(−γ·y_b·⟨m, x_b⟩) = −γ·⟨∇ceRef w, m⟩`. -/
theorem linear_term (B : RefBatch n β) (w m : Fin n → ℝ) (γ : ℝ) :
    (∑ b, logitGrad (B.y b * dotP w (B.x b)) * (-γ * (B.y b * dotP m (B.x b))))
      = -γ * dotP (ceRefGrad B w) m := by
  have hgrad : dotP (ceRefGrad B w) m
      = ∑ b, logitGrad (B.y b * dotP w (B.x b)) * B.y b * dotP m (B.x b) := by
    unfold ceRefGrad
    rw [dotP_sum_left]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [dotP_smul_left, dotP_comm m (B.x b), mul_assoc]
  rw [hgrad, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

/-- **Сдвиг маргина по Коши–Буняковскому (для меток `±1`):**
`(y·⟨m, x⟩)² ≤ ‖m‖²·‖x‖²`. -/
theorem margin_shift_sq_le (m x : Fin n → ℝ) {y : ℝ} (hy : y ^ 2 = 1) :
    (y * dotP m x) ^ 2 ≤ dotP m m * dotP x x := by
  have hm := dotP_nonneg m
  have hx := dotP_nonneg x
  have h := dotP_abs_le m x
  have hy2 : y ^ 2 = 1 := hy
  calc (y * dotP m x) ^ 2 = y ^ 2 * (dotP m x) ^ 2 := by ring
    _ = (dotP m x) ^ 2 := by rw [hy2]; ring
    _ = |dotP m x| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (dotP m m) * Real.sqrt (dotP x x)) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h
    _ = dotP m m * dotP x x := by rw [mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hx]

/-- **Мажоранта десцента для CE на опорном батче** — посылка `hM` теоремы
`StormStep.storm_step_gen` с `E = fun _ => ceRef B` и `L = |Β|·max_b ‖x_b‖²/2`:
`ceRef (w − γ·m) ≤ ceRef w − γ·⟨∇ceRef w, m⟩ + (L/2)·γ²·‖m‖²`
(при `‖x_b‖² ≤ X²` для всех `b`). -/
theorem ceRef_descent_majorant (B : RefBatch n β) (w m : Fin n → ℝ) (γ X : ℝ)
    (hy : ∀ b, (B.y b) ^ 2 = 1)
    (hX : ∀ b, dotP (B.x b) (B.x b) ≤ X) :
    ceRef B (w - γ • m) ≤ ceRef B w - γ * dotP (ceRefGrad B w) m
      + ((Fintype.card β * X) / 4) * γ ^ 2 * dotP m m := by
  have hstep : ∀ b, B.y b * dotP (w - γ • m) (B.x b)
      = B.y b * dotP w (B.x b) - γ * (B.y b * dotP m (B.x b)) := by
    intro b
    rw [dotP_sub_left, dotP_smul_left]; ring
  have hlem : ∀ b, logitCE (B.y b * dotP (w - γ • m) (B.x b))
      ≤ logitCE (B.y b * dotP w (B.x b))
        + logitGrad (B.y b * dotP w (B.x b)) * (-γ * (B.y b * dotP m (B.x b)))
        + (1 / 4) * (γ * (B.y b * dotP m (B.x b))) ^ 2 := by
    intro b
    have h := logitCE_descent_lemma (B.y b * dotP w (B.x b))
      (B.y b * dotP w (B.x b) - γ * (B.y b * dotP m (B.x b)))
    calc logitCE (B.y b * dotP (w - γ • m) (B.x b))
        = logitCE (B.y b * dotP w (B.x b) - γ * (B.y b * dotP m (B.x b))) := by rw [hstep b]
      _ ≤ logitCE (B.y b * dotP w (B.x b))
          + logitGrad (B.y b * dotP w (B.x b))
              * ((B.y b * dotP w (B.x b) - γ * (B.y b * dotP m (B.x b))) - B.y b * dotP w (B.x b))
          + (1 / 4) * ((B.y b * dotP w (B.x b) - γ * (B.y b * dotP m (B.x b))) - B.y b * dotP w (B.x b)) ^ 2 :=
        logitCE_descent_lemma _ _
      _ = _ := by ring
  have hq : ∀ b, (1 / 4) * (γ * (B.y b * dotP m (B.x b))) ^ 2
      ≤ (1 / 4) * γ ^ 2 * X * dotP m m := by
    intro b
    have hcs := margin_shift_sq_le m (B.x b) (hy b)
    have hXb := hX b
    have hn : 0 ≤ dotP m m := dotP_nonneg m
    have hg : 0 ≤ γ ^ 2 := sq_nonneg γ
    have h1 : (B.y b * dotP m (B.x b)) ^ 2 ≤ dotP m m * dotP (B.x b) (B.x b) := hcs
    have h2 : dotP m m * dotP (B.x b) (B.x b) ≤ dotP m m * X := mul_le_mul_of_nonneg_left hXb hn
    have h3 : (1 / 4 : ℝ) * γ ^ 2 * (B.y b * dotP m (B.x b)) ^ 2
        ≤ (1 / 4 : ℝ) * γ ^ 2 * (dotP m m * X) := by
      have := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show (0:ℝ) ≤ (1/4) * γ ^ 2 by positivity)
      convert this using 1 <;> ring
    calc (1 / 4) * (γ * (B.y b * dotP m (B.x b))) ^ 2
        = (1 / 4) * γ ^ 2 * (B.y b * dotP m (B.x b)) ^ 2 := by ring
      _ ≤ (1 / 4) * γ ^ 2 * (dotP m m * X) := h3
      _ = (1 / 4) * γ ^ 2 * X * dotP m m := by ring
  have hs : (∑ b, logitCE (B.y b * dotP (w - γ • m) (B.x b)))
      ≤ ∑ b, (logitCE (B.y b * dotP w (B.x b))
        + logitGrad (B.y b * dotP w (B.x b)) * (-γ * (B.y b * dotP m (B.x b)))
        + (1 / 4) * γ ^ 2 * X * dotP m m) :=
    le_trans (Finset.sum_le_sum (fun b _ => hlem b))
      (Finset.sum_le_sum (fun b _ => add_le_add (le_refl _) (hq b)))
  have hsplit : (∑ b, (logitCE (B.y b * dotP w (B.x b))
        + logitGrad (B.y b * dotP w (B.x b)) * (-γ * (B.y b * dotP m (B.x b)))
        + (1 / 4) * γ ^ 2 * X * dotP m m))
      = ceRef B w + (∑ b, logitGrad (B.y b * dotP w (B.x b)) * (-γ * (B.y b * dotP m (B.x b))))
        + ((Fintype.card β * X) / 4) * γ ^ 2 * dotP m m := by
    have h3 : (∑ b : β, ((1 / 4 : ℝ) * γ ^ 2 * X * dotP m m))
        = ((Fintype.card β * X) / 4) * γ ^ 2 * dotP m m := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
    unfold ceRef
    calc (∑ b, (logitCE (B.y b * dotP w (B.x b))
          + logitGrad (B.y b * dotP w (B.x b)) * (-γ * (B.y b * dotP m (B.x b)))
          + (1 / 4) * γ ^ 2 * X * dotP m m))
        = (∑ b, logitCE (B.y b * dotP w (B.x b)))
          + (∑ b, logitGrad (B.y b * dotP w (B.x b)) * (-γ * (B.y b * dotP m (B.x b))))
          + (∑ b, ((1 / 4 : ℝ) * γ ^ 2 * X * dotP m m)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = _ := by rw [h3]
  have hlin := linear_term B w m γ
  unfold ceRef at hs ⊢
  rw [hsplit] at hs
  rw [hlin] at hs
  unfold ceRef at hs
  have hring : ((Fintype.card β * X) / 4) * γ ^ 2 * dotP m m = ↑(Fintype.card β) * X / 4 * γ ^ 2 * dotP m m := by ring
  rw [hring]
  linarith

end Hagi.Model.LogitCEStep
