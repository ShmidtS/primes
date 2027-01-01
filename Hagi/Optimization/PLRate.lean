/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Math.Info.InfoCore

/-!
# PLRate — абстрактные скорости градиентного спуска (выпуклость lse, PL, O(1/T), SGD)

Вынесено из `Hagi.Model.CEGlobalConvergence` (P2-386): секции «Часть 1/1b»
(выпуклость и гладкость `lse`/CE), «Часть 2» (PL на абстрактном евклидовом
пространстве), «Часть 3» (гладкость линейной head), «Часть 4» (сублинейная
скорость O(1/T) без PL, шумовой пол SGD, оптимальный шаг, мини-батч).
Содержимое — `E`-пространство, `V → ℝ`, `lse` и `softDef` из
`Hagi.Math.Info.InfoCore` (нижний слой).
-/

open scoped Matrix InnerProductSpace

namespace Hagi.Optimization.PLRate
/-! ## Часть 1: выпуклость лог-линейного CE по параметрам -/

section Convexity

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- Взвешенное Гёльдера для двух точек применительно к сумме экспонент: для веса
`a ∈ [0, 1]` сумма `exp (a * z₁ v + (1 - a) * z₂ v)` не
превосходит `S ^ a * T ^ (1 - a)`, где `S`, `T` — две суммы экспонент.  Взвешенное AM-GM
по координатам (`Real.
geom_mean_le_arith_mean2_weighted`), просуммированное по словарю;
массы детей после нормализации равны `1`. -/
theorem holder_exp_sum (a : ℝ) (ha : a ∈ Set.Icc 0 1) (z₁ z₂ : V → ℝ) :
    ∑ v, Real.exp (a * z₁ v + (1 - a) * z₂ v)
      ≤ (∑ v, Real.exp (z₁ v)) ^ a * (∑ v, Real.exp (z₂ v)) ^ (1 - a) := by
  have ha' : 0 ≤ a := ha.1
  have hb' : 0 ≤ 1 - a := by linarith [ha.1, ha.2]
  have hw : a + (1 - a) = 1 := by ring
  have hSpos : 0 < ∑ v, Real.exp (z₁ v) := Hagi.Core.exp_sum_pos z₁
  have hTpos : 0 < ∑ v, Real.exp (z₂ v) := Hagi.Core.exp_sum_pos z₂
  set S : ℝ := ∑ v, Real.exp (z₁ v) with hSdef
  set T : ℝ := ∑ v, Real.exp (z₂ v) with hTdef
  set p : V → ℝ := fun v => Real.exp (z₁ v) / S with hp
  set q : V → ℝ := fun v => Real.exp (z₂ v) / T with hq
  have hSa : 0 < S ^ a := Real.rpow_pos_of_pos hSpos a
  have hTb : 0 < T ^ (1 - a) := Real.rpow_pos_of_pos hTpos (1 - a)
  have hppos : ∀ v, 0 ≤ p v :=
    fun v => div_nonneg (Real.exp_nonneg _) hSpos.le
  have hqpos : ∀ v, 0 ≤ q v :=
    fun v => div_nonneg (Real.exp_nonneg _) hTpos.le
  have hamgm : ∀ v, p v ^ a * q v ^ (1 - a) ≤ a * p v + (1 - a) * q v :=
    fun v => Real.geom_mean_le_arith_mean2_weighted
      ha' hb' (hppos v) (hqpos v) hw
  have hrew : ∀ v,
      Real.exp (a * z₁ v + (1 - a) * z₂ v)
        = S ^ a * T ^ (1 - a) * (p v ^ a * q v ^ (1 - a)) := by
    intro v
    have h1 : Real.exp (a * z₁ v) = (Real.exp (z₁ v)) ^ a := by
      rw [Real.rpow_def_of_pos (Real.exp_pos (z₁ v)) a, Real.log_exp,
        mul_comm]
    have h2 : Real.exp ((1 - a) * z₂ v) = (Real.exp (z₂ v)) ^ (1 - a) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos (z₂ v)) (1 - a), Real.log_exp,
        mul_comm]
    rw [Real.exp_add, h1, h2, hp, hq,
      Real.div_rpow (Real.exp_nonneg _) hSpos.le a,
      Real.div_rpow (Real.exp_nonneg _) hTpos.le (1 - a)]
    field_simp
  have hp1 : ∑ v, p v = 1 := by
    show ∑ v, Real.exp (z₁ v) / S = 1
    rw [← Finset.sum_div, hSdef, div_self (ne_of_gt hSpos)]
  have hq1 : ∑ v, q v = 1 := by
    show ∑ v, Real.exp (z₂ v) / T = 1
    rw [← Finset.sum_div, hTdef, div_self (ne_of_gt hTpos)]
  have hmass : ∑ v, (a * p v + (1 - a) * q v) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]
    ring
  have hsumle : ∑ v, (p v ^ a * q v ^ (1 - a))
      ≤ ∑ v, (a * p v + (1 - a) * q v) :=
    Finset.sum_le_sum (fun v _ => hamgm v)
  rw [Finset.sum_congr rfl (fun v _ => hrew v)]
  calc ∑ v, S ^ a * T ^ (1 - a) * (p v ^ a * q v ^ (1 - a))
      = S ^ a * T ^ (1 - a) * ∑ v, (p v ^ a * q v ^ (1 - a)) := by
        rw [← Finset.mul_sum]
    _ ≤ S ^ a * T ^ (1 - a) * ∑ v, (a * p v + (1 - a) * q v) :=
        mul_le_mul_of_nonneg_left hsumle (mul_nonneg hSa.le hTb.le)
    _ = S ^ a * T ^ (1 - a) * 1 := by rw [hmass]
    _ = S ^ a * T ^ (1 - a) := mul_one _

/-- Глобальная выпуклость log-sum-exp: `Hagi.lse` `ConvexOn`
на всём пространстве логитов.  Обобщает `lse_midpoint_le` (случай веса
`1/2`) на произвольные веса через `holder_exp_sum` и
монотонность логарифма. -/
theorem convexOn_lse : ConvexOn ℝ (Set.univ : Set (V → ℝ)) Hagi.lse := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd => ?_⟩
  have hc' : c ∈ Set.Icc 0 1 := ⟨hc, by linarith [hd, hcd]⟩
  have hS : (0 : ℝ) < ∑ v, Real.exp (x v) := Hagi.Core.exp_sum_pos x
  have hT : (0 : ℝ) < ∑ v, Real.exp (y v) := Hagi.Core.exp_sum_pos y
  have hH := holder_exp_sum c hc' x y
  have hcd1 : 1 - c = d := by linarith [hcd]
  rw [hcd1] at hH
  have hfun : ∀ v, (c • x + d • y) v = c * x v + d * y v := by
    intro v
    simp [smul_eq_mul]
  show Real.log (∑ v, Real.exp ((c • x + d • y) v))
      ≤ c * Real.log (∑ v, Real.exp (x v))
        + d * Real.log (∑ v, Real.exp (y v))
  rw [Finset.sum_congr rfl (fun v _ => by rw [hfun])]
  have hrr : c * Real.log (∑ v, Real.exp (x v))
      + d * Real.log (∑ v, Real.exp (y v))
      = Real.log ((∑ v, Real.exp (x v)) ^ c * (∑ v, Real.exp (y v)) ^ d) := by
    rw [← Real.log_rpow hS, ← Real.log_rpow hT,
      Real.log_mul (by positivity) (by positivity)]
  rw [hrr]
  exact Real.log_le_log (Hagi.Core.exp_sum_pos (fun v => c * x v + d * y v)) hH

/-- Лог-линейная head CE выпукла по параметрам: `θ ↦
Hagi.ceOneHot t (X *ᵥ θ)` выпукла на всём пространстве параметров
`Fin d → ℝ`.  Это выпуклость линейной head (`LogitMap.ident`),
стоящая за посылкой PL; для насыщающей head никаких
утверждений не делается.  Log-sum-exp линейных функций (`convexOn_lse`,
скомпонованный с `Matrix.mulVecLin`) минус линейный функционал. -/
theorem ce_loglinear_convex (X : Matrix V (Fin d) ℝ) (t : V) :
    ConvexOn ℝ (Set.univ : Set (Fin d → ℝ))
      (fun θ => Hagi.ceOneHot t (X *ᵥ θ)) := by
  have h1 : ConvexOn ℝ (Set.univ : Set (Fin d → ℝ))
      (fun θ : Fin d → ℝ => Hagi.lse (X *ᵥ θ)) := by
    have h := (convexOn_lse (V := V)).comp_linearMap (Matrix.mulVecLin X)
    rwa [Set.preimage_univ] at h
  have h2 : ConvexOn ℝ (Set.univ : Set (Fin d → ℝ))
      (fun θ : Fin d → ℝ => -((X *ᵥ θ) t)) := by
    refine ⟨convex_univ, fun x _ y _ c d _ _ hcd => ?_⟩
    have hmul : (X *ᵥ (c • x + d • y)) t
        = c * (X *ᵥ x) t + d * (X *ᵥ y) t := by
      have hmix : (X *ᵥ (c • x + d • y))
          = c • (X *ᵥ x) + d • (X *ᵥ y) := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
      rw [hmix]
      simp [smul_eq_mul]
    show -(X *ᵥ (c • x + d • y)) t
        ≤ c * (-(X *ᵥ x) t) + d * (-(X *ᵥ y) t)
    rw [hmul, neg_add, ← mul_neg, ← mul_neg]
  have h3 := h1.add h2
  convert h3 using 1
  funext θ
  show Hagi.lse (X *ᵥ θ) - (X *ᵥ θ) t
      = Hagi.lse (X *ᵥ θ) + -((X *ᵥ θ) t)
  rw [sub_eq_add_neg]

end Convexity


/-! ## Часть 1b: гладкость лог-линейного CE по параметрам

Лемма спуска для `Hagi.lse` с константой `1`, доказанная
классической редукцией к одномерному случаю (гессиан log-sum-exp `diag p − ppᵀ ⪯ I`,
ср. Boyd–Vandenberghe, Convex Optimization §9.1): для прямой
`s ↦ log ∑ exp (a v + s * b v)` вторая производная — это
дисперсия по `softDef` величины `b`, следовательно лежит в `[0, ∑ b v ^ 2]`; два
применения теоремы о среднем значении
(`exists_deriv_eq_slope`) дают `lse_descent`.  Композиция с
матрицей признаков `X` (Коши–Буняковский по строкам,
`Finset.sum_mul_sq_le_sq_mul_sq`) даёт лемму спуска для
`θ ↦ ceOneHot t (X *ᵥ θ)` с константой энергии строк `ceSmoothL`.
-/

section Smoothness

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- Производная нормализатора экспонент вдоль прямой. -/
theorem hasDerivAt_exp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ v, Real.exp (a v + s * b v))
      (∑ v, b v * Real.exp (a v + s * b v)) s := by
  have hEach : ∀ v : V, HasDerivAt
      (fun s => Real.exp (a v + s * b v))
      (b v * Real.exp (a v + s * b v)) s := by
    intro v
    have h1 : HasDerivAt (fun s => a v + s * b v) (b v) s := by
      convert (((hasDerivAt_id s).const_mul (b v)).add_const (a v)) using 1
      · funext x; simp only [id]; ring
      · ring
    have h2 := h1.exp
    convert h2 using 1
    · ring
  convert HasDerivAt.sum (u := Finset.univ)
    (A := fun v (s : ℝ) => Real.exp (a v + s * b v))
    (A' := fun v => b v * Real.exp (a v + s * b v)) (fun v _ => hEach v) using 1
  funext x
  simp only [Finset.sum_apply]

/-- Положительность нормализатора экспонент вдоль прямой. -/
theorem exp_sum_line_pos (a b : V → ℝ) (s : ℝ) :
    0 < ∑ v, Real.exp (a v + s * b v) :=
  Hagi.Core.exp_sum_pos _

/-- Производная прямой `s ↦ lse (a + s • b)`. -/
private theorem hasDerivAt_log_exp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun s => Real.log (∑ v, Real.exp (a v + s * b v)))
      ((∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)) s :=
  (hasDerivAt_exp_sum_line a b s).log (ne_of_gt (exp_sum_line_pos a b s))

/-- Производная числителя `∑ b v * exp (a v + s * b v)`. -/
private theorem hasDerivAt_bexp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ v, b v * Real.exp (a v + s * b v))
      (∑ v, b v * (b v * Real.exp (a v + s * b v))) s := by
  have hEach : ∀ v : V, HasDerivAt
      (fun s => b v * Real.exp (a v + s * b v))
      (b v * (b v * Real.exp (a v + s * b v))) s := by
    intro v
    have h1 : HasDerivAt (fun s => a v + s * b v) (b v) s := by
      convert (((hasDerivAt_id s).const_mul (b v)).add_const (a v)) using 1
      · funext x; simp only [id]; ring
      · ring
    have h2 := (hasDerivAt_const s (b v)).mul h1.exp
    convert h2 using 1
    · ring
  convert HasDerivAt.sum (u := Finset.univ)
    (A := fun v (s : ℝ) => b v * Real.exp (a v + s * b v))
    (A' := fun v => b v * (b v * Real.exp (a v + s * b v)))
    (fun v _ => hEach v) using 1
  funext x
  simp only [Finset.sum_apply]

/-- Вторая производная прямой: форма дисперсии по `softDef`
`(N''·N − N'²)/N²`. -/
private theorem hasDerivAt_grad_log_exp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt
      (fun s => (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v))
      (((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2) s := by
  convert (hasDerivAt_bexp_sum_line a b s).div
    (hasDerivAt_exp_sum_line a b s) (ne_of_gt (exp_sum_line_pos a b s)) using 1
  · rw [show (∑ v, b v * (b v * Real.exp (a v + s * b v)))
        = ∑ v, b v * b v * Real.exp (a v + s * b v) from
      Finset.sum_congr rfl (fun v _ => by ring), ← pow_two]

/-- Взвешенный Коши–Буняковский: `(∑ b e)² ≤ (∑ b² e)(∑ e)`. -/
private theorem exp_line_cs (a b : V → ℝ) (s : ℝ) :
    (∑ v, b v * Real.exp (a v + s * b v))^2
      ≤ (∑ v, b v * b v * Real.exp (a v + s * b v))
        * ∑ v, Real.exp (a v + s * b v) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun v _ => mul_nonneg (mul_self_nonneg (b v)) (Real.exp_nonneg _))
    (fun v _ => Real.exp_nonneg _)
    (fun v _ => by
      have h : (b v * Real.exp (a v + s * b v))^2
          = b v * b v * Real.exp (a v + s * b v)
            * Real.exp (a v + s * b v) := by ring
      rw [h])

/-- Неотрицательность второй производной (форма дисперсии). -/
private theorem second_deriv_nonneg (a b : V → ℝ) (s : ℝ) :
    (0:ℝ) ≤ ((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2 := by
  refine div_nonneg ?_ (sq_nonneg _)
  nlinarith [exp_line_cs a b s]

/-- Вторая производная не превосходит квадрата нормы
направления: дисперсия `≤ ∑ softDef v * b v² ≤ ∑ b v²`. -/
private theorem second_deriv_le (a b : V → ℝ) (s : ℝ) :
    ((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2
      ≤ ∑ v, b v * b v := by
  have hNpos : (0:ℝ) < ∑ v, Real.exp (a v + s * b v) :=
    exp_sum_line_pos a b s
  have hNsq : (0:ℝ) < (∑ v, Real.exp (a v + s * b v))^2 := by positivity
  have hfrac : ((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2
      ≤ (∑ v, b v * b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v) := by
    rw [div_le_div_iff₀ hNsq hNpos]
    nlinarith [sq_nonneg (∑ v, b v * Real.exp (a v + s * b v))]
  have h : ∀ v : V, Real.exp (a v + s * b v)
      / ∑ c, Real.exp (a c + s * b c)
      = Hagi.Prelude.softDef (fun w => a w + s * b w) v := fun _ => rfl
  have hnn : (∑ v, b v * b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)
      = ∑ v, Hagi.Prelude.softDef (fun w => a w + s * b w) v * (b v * b v) := by
    have hrw : ∑ v, Hagi.Prelude.softDef (fun w => a w + s * b w) v * (b v * b v)
        = ∑ v, (b v * b v * Real.exp (a v + s * b v))
          / ∑ c, Real.exp (a c + s * b c) :=
      Finset.sum_congr rfl (fun v _ => by rw [← h v]; ring)
    rw [hrw, Finset.sum_div]
  refine le_trans hfrac ?_
  rw [hnn]
  have hle1 : ∀ v, Hagi.Prelude.softDef (fun w => a w + s * b w) v ≤ 1 := by
    intro v
    calc Hagi.Prelude.softDef (fun w => a w + s * b w) v
        ≤ ∑ w, Hagi.Prelude.softDef (fun w => a w + s * b w) w :=
          Finset.single_le_sum (fun w _ => (Hagi.Prelude.softDef_pos _ w).le) (Finset.mem_univ v)
      _ = 1 := Hagi.Prelude.softDef_sum_one _
  calc ∑ v, Hagi.Prelude.softDef (fun w => a w + s * b w) v * (b v * b v)
      ≤ ∑ v, 1 * (b v * b v) :=
        Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right
          (hle1 v) (mul_self_nonneg _))
    _ = ∑ v, b v * b v := by simp

/-- Оценка среднего значения на градиент прямой: производная
прямой монотонна с константой Липшица `∑ b v²`. -/
theorem grad_line_bounds (a b : V → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
      ≤ (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)
    ∧ (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)
      ≤ (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + s * ∑ v, b v * b v := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · constructor <;> simp
  set Gp : ℝ → ℝ := fun s => (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v) with hGp
  have hGp_deriv : ∀ x : ℝ, HasDerivAt Gp
      (((∑ v, b v * b v * Real.exp (a v + x * b v))
          * ∑ v, Real.exp (a v + x * b v)
        - (∑ v, b v * Real.exp (a v + x * b v))^2)
        / (∑ v, Real.exp (a v + x * b v))^2) x :=
    fun x => hasDerivAt_grad_log_exp_sum_line a b x
  have hcont : ContinuousOn Gp (Set.Icc 0 s) := fun x _ =>
    ((hGp_deriv x).continuousAt.continuousWithinAt)
  have hdiff : DifferentiableOn ℝ Gp (Set.Ioo 0 s) := fun x hx =>
    (hGp_deriv x).differentiableAt.differentiableWithinAt
  obtain ⟨η, _, hη⟩ := exists_deriv_eq_slope Gp hpos hcont hdiff
  rw [(hGp_deriv η).deriv] at hη
  have hM := second_deriv_nonneg a b η
  have hM' := second_deriv_le a b η
  have hkey : Gp s - Gp 0 = ((∑ v, b v * b v * Real.exp (a v + η * b v))
          * ∑ v, Real.exp (a v + η * b v)
        - (∑ v, b v * Real.exp (a v + η * b v))^2)
        / (∑ v, Real.exp (a v + η * b v))^2 * s := by
    rw [hη, sub_zero]
    field_simp
  have hG0 : Gp 0 = (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v) := by
    simp only [hGp]
    norm_num
  rw [← hG0]
  constructor <;> nlinarith

/-- **Лемма спуска для log-sum-exp** с константой гладкости `1`
(норма L2 записана явной суммой):
`lse (a + b) ≤ lse a + ∑ softDef a v * b v + (∑ b v ^ 2) / 2`.
Доказательство — классическая редукция к прямой: вторая производная
`s ↦ lse (a + s • b)` — дисперсия по `softDef`, ограниченная `∑ b v²`;
два аргумента среднего значения интегрируют эту оценку. -/
theorem lse_descent (a b : V → ℝ) :
    Hagi.lse (a + b) ≤ Hagi.lse a
      + ∑ v, Hagi.Prelude.softDef a v * b v
      + (∑ v, b v * b v) / 2 := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => hasDerivAt_log_exp_sum_line a b x
  set M : ℝ := ∑ v, b v * b v with hM
  set h : ℝ → ℝ := fun s => G 0 + ((∑ v, b v * Real.exp (a v))
        / ∑ v, Real.exp (a v)) * s + M / 2 * s ^ 2 - G s with hH
  have hhd : ∀ x : ℝ, HasDerivAt h
      ((∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + M * x - (∑ v, b v * Real.exp (a v + x * b v))
          / ∑ v, Real.exp (a v + x * b v)) x := by
    intro x
    have hGx := hGd x
    have hcomp := (((hasDerivAt_const x (G 0)).add
      ((hasDerivAt_const x ((∑ v, b v * Real.exp (a v))
        / ∑ v, Real.exp (a v))).mul (hasDerivAt_id x))).add
      ((hasDerivAt_const x (M / 2)).mul
        ((hasDerivAt_id x).pow 2))).sub hGx
    convert hcomp using 1
    · first | (funext z; simp only [id]) | rfl
    · simp only [id]; norm_num; ring
  have hcont : ContinuousOn h (Set.Icc 0 1) := fun x _ =>
    (hhd x).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (Set.Ioo 0 1) := fun x hx =>
    (hhd x).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope h (by norm_num) hcont hdiff
  rw [(hhd ξ).deriv] at hξd
  have hb2 : (∑ v, b v * Real.exp (a v + ξ * b v))
        / ∑ v, Real.exp (a v + ξ * b v)
      ≤ (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + ξ * ∑ v, b v * b v :=
    (grad_line_bounds a b (le_of_lt hξ.1)).2
  rw [← hM] at hb2
  have h1 : h 1 - h 0
      = (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + M * ξ - (∑ v, b v * Real.exp (a v + ξ * b v))
          / ∑ v, Real.exp (a v + ξ * b v) := by
    rw [hξd]; norm_num
  have h0 : h 0 = 0 := by
    simp only [hH]
    norm_num
  rw [h0] at h1
  have hMnn : 0 ≤ M := Finset.sum_nonneg (fun v _ => mul_self_nonneg _)
  have hξpos : 0 < ξ := hξ.1
  have hres : h 1 ≥ 0 := by nlinarith
  simp only [hH, one_pow] at hres
  have hGab : G 1 = Hagi.lse (a + b) := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  have hGa : G 0 = Hagi.lse a := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  rw [hGab, hGa] at hres
  have hsoft : (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
      = ∑ v, Hagi.Prelude.softDef a v * b v := by
    have hdef : ∀ v : V, Real.exp (a v) / ∑ c, Real.exp (a c)
        = Hagi.Prelude.softDef a v := fun _ => rfl
    have hrw : ∑ v, Hagi.Prelude.softDef a v * b v
        = ∑ v, Real.exp (a v) * b v / ∑ c, Real.exp (a c) :=
      Finset.sum_congr rfl (fun v _ => by rw [← hdef v]; ring)
    rw [hrw, Finset.sum_div]
    try exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [hsoft] at hres
  linarith


/-- **`lse` 1-липшицева вдоль прямой в евклидовой норме:**
`|lse (a + b) − lse a| ≤ √(∑ b v²)`. Доказательство: `G 1 − G 0 = G'(τ) = Σ softDef_v · b v`
и Коши–Буняковский по вероятности `softDef` (её сумма равна 1, каждый член ≤ 1):
`(Σ p v · b v)² ≤ (Σ p v)·(Σ p v · b v²) ≤ Σ b v²`. -/
theorem lse_line_lipschitz_one (a b : V → ℝ) :
    Hagi.lse (a + b) - Hagi.lse a ≤ Real.sqrt (∑ v, b v * b v) := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => hasDerivAt_log_exp_sum_line a b x
  have hcont : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt
  have hdiff : DifferentiableOn ℝ G (Set.Ioo 0 1) := fun x _ =>
    (hGd x).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτ, hτd⟩ := exists_deriv_eq_slope G (by norm_num) hcont.continuousOn hdiff
  rw [(hGd τ).deriv] at hτd
  have hτ0 : (0:ℝ) < τ := hτ.1
  have hτ1 : τ < 1 := hτ.2
  have hbound : ∀ x : ℝ,
      (∑ v, b v * Real.exp (a v + x * b v)) / ∑ v, Real.exp (a v + x * b v)
        ≤ Real.sqrt (∑ v, b v * b v) := by
    intro x
    set S : ℝ := ∑ v, Real.exp (a v + x * b v) with hS
    have hpos : 0 < S := exp_sum_line_pos a b x
    have hS1 : (∑ v, b v * Real.exp (a v + x * b v)) / S = ∑ v, (Real.exp (a v + x * b v) / S) * b v := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by field_simp
    rw [hS1]
    have hle1 : ∀ v, Real.exp (a v + x * b v) / S ≤ 1 := fun v =>
      (div_le_one hpos).2 (Finset.single_le_sum
        (fun (k:V) (_ : k ∈ Finset.univ) => (Real.exp_pos (a k + x * b k)).le) (Finset.mem_univ v))
    have hnn : ∀ v, 0 ≤ Real.exp (a v + x * b v) / S := fun v => (div_pos (Real.exp_pos _) hpos).le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v => Real.exp (a v + x * b v) / S) (fun v => b v)
    have hsq : (∑ v, (Real.exp (a v + x * b v) / S) ^ 2) ≤ 1 := by
      calc ∑ v, (Real.exp (a v + x * b v) / S) ^ 2
          ≤ ∑ v, Real.exp (a v + x * b v) / S :=
            Finset.sum_le_sum fun v _ => by nlinarith [hnn v, hle1 v]
        _ = 1 := by rw [← Finset.sum_div]; exact div_self hpos.ne'
    have hbn : 0 ≤ ∑ v, b v * b v := Finset.sum_nonneg fun v _ => mul_self_nonneg _
    have hcs' : (∑ v, (Real.exp (a v + x * b v) / S) * b v) ^ 2
        ≤ (∑ v, b v * b v) := by
      have h := hcs.trans (mul_le_mul_of_nonneg_right hsq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      simpa [pow_two] using h
    have h1 : (∑ v, (Real.exp (a v + x * b v) / S) * b v) ^ 2
        ≤ (Real.sqrt (∑ v, b v * b v)) ^ 2 := by
      rw [Real.sq_sqrt hbn]; exact hcs'
    exact le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
  have hG0 : G 0 = Hagi.lse a := by
    simp [hG, Hagi.lse]
  have hG1 : G 1 = Hagi.lse (a + b) := by
    show Real.log (∑ v, Real.exp (a v + 1 * b v)) = Hagi.lse (a + b)
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [Pi.add_apply]
  rw [hG0, hG1] at hτd
  rw [sub_zero, div_one] at hτd
  have := hbound τ
  linarith

/-- **`lse` 1-липшицева вдоль прямой, симметричная форма:** `|lse (a + b) − lse a| ≤ ‖b‖₂`. -/
theorem lse_line_lipschitz_abs (a b : V → ℝ) :
    |Hagi.lse (a + b) - Hagi.lse a| ≤ Real.sqrt (∑ v, b v * b v) := by
  have h1 := lse_line_lipschitz_one a b
  have h2 : Hagi.lse a - Hagi.lse (a + b) ≤ Real.sqrt (∑ v, (-b v) * (-b v)) := by
    have := lse_line_lipschitz_one (a + b) (fun v => -b v)
    have hab : a + b + (fun v => -b v) = a := by
      funext v; simp [Pi.add_apply, Pi.neg_apply]
    rw [hab] at this
    simpa [sub_eq_add_neg] using this
  simp only [neg_mul_neg] at h2
  rw [abs_le]
  exact ⟨by linarith, h1⟩


/-- **Оценка среднего значения вдоль прямой:** если `f` непрерывна, везде дифференцируема и
производная ограничена сверху `C`, то `f 1 − f 0 ≤ C`. -/
private theorem line_slope_le (f f' : ℝ → ℝ) (hcont : Continuous f)
    (hd : ∀ x, HasDerivAt f (f' x) x) (C : ℝ) (h : ∀ x, f' x ≤ C) :
    f 1 - f 0 ≤ C := by
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1) := fun x _ =>
    (hd x).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτ, hτd⟩ := exists_deriv_eq_slope f (by norm_num) hcont.continuousOn hdiff
  have hτ0 : (0:ℝ) < τ := hτ.1
  have hτ1 : τ < 1 := hτ.2
  rw [(hd τ).deriv] at hτd
  have := h τ
  rw [hτd] at this
  field_simp at this
  nlinarith

/-- **One-hot CE √2-липшицева по логитам (евклидова):** `|CE (a + b) − CE a| ≤ √2·‖b‖₂`.
Вдоль прямой `f t = lse (a + t·b) − (a y + t·b y)` производная равна `Σ (p v − 𝟙_{v=y})·b v`;
Коши–Буняковский и `ce_grad_l2_sq_le_two` (`‖p − e_y‖₂² ≤ 2`) дают `|f'| ≤ √2·‖b‖₂`. -/
theorem ce_line_lipschitz_sqrt_two {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (a : V → ℝ) (y : V) (b : V → ℝ) :
    |(Hagi.lse (a + b) - (a + b) y) - (Hagi.lse a - a y)|
      ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  set f : ℝ → ℝ := fun s => G s - (a y + s * b y) with hf
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => hasDerivAt_log_exp_sum_line a b x
  have hfd : ∀ x : ℝ, HasDerivAt f
      ((∑ v, b v * Real.exp (a v + x * b v)) / ∑ v, Real.exp (a v + x * b v) - b y) x := by
    intro x
    have h2 : HasDerivAt (fun s => a y + s * b y) (b y) x := by
      simpa [id, one_mul, add_comm] using (((hasDerivAt_id x).mul_const (b y)).add_const (a y))
    exact (hGd x).sub h2
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hfd x).continuousAt
  have hbound : ∀ x : ℝ,
      |(∑ v, b v * Real.exp (a v + x * b v)) / ∑ v, Real.exp (a v + x * b v) - b y|
        ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) := by
    intro x
    set S : ℝ := ∑ v, Real.exp (a v + x * b v) with hS
    have hpos : 0 < S := exp_sum_line_pos a b x
    set p : V → ℝ := Hagi.Prelude.softDef (fun w => a w + x * b w) with hp
    have hp0 : ∀ v, 0 ≤ p v := Hagi.Prelude.softDef_nonneg _
    have hps : ∑ v, p v = 1 := Hagi.Prelude.softDef_sum_one _
    have hnum : (∑ v, b v * Real.exp (a v + x * b v)) / S = ∑ v, p v * b v := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => by
        show b v * Real.exp (a v + x * b v) / S = p v * b v
        rw [hp]; show _ = (Real.exp (a v + x * b v) / S) * b v
        field_simp
    have hby : b y = ∑ v, (if v = y then 1 else 0) * b v := by
      simp
    rw [hnum, hby, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun v _ => (sub_mul (p v) _ (b v)).symm)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v => p v - if v = y then 1 else 0) (fun v => b v)
    have hgrad : ∑ j, (p j - if j = y then 1 else 0) ^ 2 ≤ 2 := by
      have hle1p : ∀ j, p j ≤ 1 := by
        intro j
        have : p j ≤ ∑ k, p k := Finset.single_le_sum (fun k _ => hp0 k) (Finset.mem_univ j)
        rw [hps] at this
        exact this
      have hsq : ∀ j, (p j) ^ 2 ≤ p j := by
        intro j
        have h := mul_le_mul_of_nonneg_left (hle1p j) (hp0 j)
        nlinarith
      have hsumsq : ∑ j, (p j) ^ 2 ≤ ∑ j, p j := Finset.sum_le_sum fun j _ => hsq j
      have hsplit : ∑ j, (p j - if j = y then 1 else 0) ^ 2
          = ∑ j, (p j) ^ 2 - 2 * p y + 1 := by
        have h1 : ∀ j, ((p j - if j = y then 1 else 0) ^ 2 : ℝ)
            = (p j) ^ 2 - 2 * p j * (if j = y then 1 else 0)
              + (if j = y then 1 else 0) ^ 2 := by
          intro j; split <;> ring
        simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h2 : (∑ j, (2 * p j * (if j = y then 1 else 0) : ℝ)) = 2 * p y := by
          simpa using Finset.sum_eq_single
            (f := fun j => 2 * p j * (if j = y then 1 else 0)) y
            (fun j _ hj => by rw [if_neg hj]; ring) (fun h => absurd (Finset.mem_univ y) h)
        have h3 : (∑ j, ((if j = y then 1 else 0) ^ 2 : ℝ)) = 1 := by
          simpa using Finset.sum_eq_single
            (f := fun j => ((if j = y then 1 else 0) ^ 2 : ℝ)) y
            (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ y) h)
        rw [h2, h3]
      rw [hsplit]
      have h2 := hsumsq
      rw [hps] at h2
      have hy : 0 ≤ p y := hp0 y
      linarith
    have hbnn : 0 ≤ ∑ v, b v * b v := Finset.sum_nonneg fun v _ => mul_self_nonneg _
    have hb2 : ∑ v, b v ^ 2 = ∑ v, b v * b v := by simp [pow_two]
    have heq : (∑ v, (p v - if v = y then 1 else 0) * b v) ^ 2
        ≤ (Real.sqrt 2 * Real.sqrt (∑ v, b v * b v)) ^ 2 := by
      have h1 : (∑ v, (p v - if v = y then 1 else 0) * b v) ^ 2
          ≤ (∑ v, (p v - if v = y then 1 else 0) ^ 2) * ∑ v, b v ^ 2 := by
        simpa [mul_comm, hb2] using hcs
      have h2 : (∑ v, (p v - if v = y then 1 else 0) ^ 2) * ∑ v, b v ^ 2
          ≤ (Real.sqrt 2 * Real.sqrt (∑ v, b v * b v)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hbnn]
        have : ∑ v, b v ^ 2 = ∑ v, b v * b v := hb2
        nlinarith [hgrad]
      exact h1.trans h2
    have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [abs_le]
    constructor
    · have hneg : (-(∑ v, (p v - if v = y then 1 else 0) * b v)) ^ 2
          ≤ (Real.sqrt 2 * Real.sqrt (∑ v, b v * b v)) ^ 2 := by
        rw [neg_pow_two]; exact heq
      simpa using (neg_le_neg_iff).2 (le_of_sq_le_sq hneg hnn)
    · exact le_of_sq_le_sq heq hnn
  have hf0 : f 0 = Hagi.lse a - a y := by
    simp only [hf, hG, zero_mul, add_zero, Hagi.lse]
  have hf1 : f 1 = Hagi.lse (a + b) - (a + b) y := by
    simp only [hf, hG, one_mul, Hagi.lse, Pi.add_apply]
  have hup : f 1 - f 0 ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) :=
    have hb := fun x => (abs_le.mp (hbound x)).2
    line_slope_le f (fun x => (∑ v, b v * Real.exp (a v + x * b v))
      / ∑ v, Real.exp (a v + x * b v) - b y) hcont hfd _ hb
  have hlo : -f 1 - (-f 0) ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) := by
    refine line_slope_le (fun t => -f t)
      (fun x => -((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v) - b y)) hcont.neg (fun x => (hfd x).neg) _ ?_
    intro x
    have := (abs_le.mp (hbound x)).1
    linarith
  rw [hf0, hf1] at hup hlo
  rw [abs_le]
  constructor
  · linarith
  · exact hup

end Smoothness

/-! ## Часть 2: скорость PL на абстрактном евклидовом пространстве -/

section PL

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Один шаг градиентного спуска с каноническим шагом
гладкости `1 / L`. -/
noncomputable def plStep (grad : E → E) (L : ℝ) : E → E :=
  fun θ => θ - (1 / L) • grad θ

/-- **Общая лемма спуска (общее ядро).** Шаг `θ ← θ − γ•grad θ` при гладкости `L`
уменьшает `f` не менее чем на `γ (1 − Lγ/2)‖grad θ‖²`. Её частный случай `γ = 1/L` —
`plStep_descent`; потребители: `pl_descent_step`, `Model.CEMarginPL.pl_descent_step_at`,
`Theory.SafeStep.plStep_nonincreasing`, `gd_progress_convex`,
`Theory.NegativeTransfer.nl_step_mono`. -/
theorem gd_descent (f : E → ℝ) (grad : E → E) (L γ : ℝ)
    (hγpos : 0 < γ) (θ : E)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2) :
    f (θ - γ • grad θ) ≤ f θ
      - γ * (1 - L * γ / 2) * ‖grad θ‖ ^ 2 := by
  have hstep := h_smooth θ (θ - γ • grad θ)
  have hin : ⟪grad θ, θ - γ • grad θ - θ⟫_ℝ = -(γ) * ‖grad θ‖ ^ 2 := by
    rw [show θ - γ • grad θ - θ = -(γ • grad θ) by module,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖θ - γ • grad θ - θ‖ ^ 2 = γ ^ 2 * ‖grad θ‖ ^ 2 := by
    rw [show θ - γ • grad θ - θ = -(γ • grad θ) by module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγpos, mul_pow]
  rw [hin, hnorm] at hstep
  have hcoef : L / 2 * (γ ^ 2 * ‖grad θ‖ ^ 2)
      = γ * (L * γ / 2) * ‖grad θ‖ ^ 2 := by ring
  rw [hcoef] at hstep
  linarith

/-- **Лемма спуска (общее ядро).** При гладкости `L` в форме посылки шаг `plStep`
уменьшает `f` не менее чем на `‖grad θ‖² / (2L)`. Её используют `pl_descent_step`,
`Model.CEMarginPL.pl_descent_step_at` и `Theory.SafeStep.plStep_nonincreasing`. -/
theorem plStep_descent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L : ℝ) (θ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    f (plStep grad L θ) ≤ f θ - ‖grad θ‖ ^ 2 / (2 * L) := by
  have h := gd_descent f grad L (1 / L) (by positivity) θ h_smooth
  rw [plStep]
  have hg : (1 / L : ℝ) * (1 - L * (1 / L) / 2) * ‖grad θ‖ ^ 2 = ‖grad θ‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  rw [hg] at h
  exact h

/-- Одношаговый спуск PL: при лемме спуска с константой
гладкости `L` (форма посылки) и неравенстве PL в форме
нормы градиента `2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2` один
`plStep` контрагирует зазор loss на фактор `1 - μ / L`.  Чистая
арифметика первого порядка; выпуклость не используется. -/
theorem pl_descent_step (f : E → ℝ) (grad : E → E) (L μ fstar : ℝ)
    (θ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_pl : ∀ x : E, 2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2)
    (h_floor : ∀ x : E, fstar ≤ f x) :
    f (plStep grad L θ) - fstar
      ≤ (1 - μ / L) * (f θ - fstar) := by
  have h := plStep_descent f grad L θ hL h_smooth
  have hA : 0 ≤ f θ - fstar := sub_nonneg.2 (h_floor θ)
  have hg : 2 * μ * (f θ - fstar) ≤ ‖grad θ‖ ^ 2 := h_pl θ
  have hd : (1 - μ / L) * (f θ - fstar)
      = (f θ - fstar) - μ * (f θ - fstar) / L := by
    ring
  rw [hd]
  have hmu : μ * (f θ - fstar) / L ≤ ‖grad θ‖ ^ 2 / (2 * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hg, hL]
  linarith

/-- Глобальная геометрическая сходимость при PL: после `T` шагов
`plStep grad L` зазор loss затухает геометрически с фактором
`1 - μ / L`.  Посылка `h_rate : μ ≤ L` держит фактор
неотрицательным (чтение как контракции); достаточно PL + гладкости —
выпуклость не посылка. -/
theorem ce_global_convergence (f : E → ℝ) (grad : E → E) (L μ fstar : ℝ)
    (hL : 0 < L) (h_rate : μ ≤ L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_pl : ∀ x : E, 2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2)
    (h_floor : ∀ x : E, fstar ≤ f x)
    (θ₀ : E) (T : ℕ) :
    f ((plStep grad L)^[T] θ₀) - fstar
      ≤ (1 - μ / L) ^ T * (f θ₀ - fstar) := by
  induction T with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ T ih =>
    have hstep := pl_descent_step f grad L μ fstar
      ((plStep grad L)^[T] θ₀) hL h_smooth h_pl h_floor
    have hnn : 0 ≤ 1 - μ / L := by
      rw [sub_nonneg, div_le_one hL]
      linarith
    rw [Function.iterate_succ_apply', pow_succ]
    calc f (plStep grad L ((plStep grad L)^[T] θ₀)) - fstar
        ≤ (1 - μ / L) * (f ((plStep grad L)^[T] θ₀) - fstar) := hstep
      _ ≤ (1 - μ / L) * ((1 - μ / L) ^ T * (f θ₀ - fstar)) :=
          mul_le_mul_of_nonneg_left ih hnn
      _ = (1 - μ / L) ^ T * (1 - μ / L) * (f θ₀ - fstar) := by ring

end PL

end Hagi.Optimization.PLRate
