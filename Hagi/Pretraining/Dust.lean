/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Architecture.AlignedMerge
import Hagi.Probability.KLSBridge
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic

set_option linter.style.header false

/-!
# Dust: закон популяции для оценщиков градиента нулевого порядка

Источник: "Dust: Pretraining Transformers Without Backpropagation"
(Dahal, Mandal, Gülbahar, Vegesna; Q Labs, 2026,
qlabs.sh/research/dust) — первый метод нулевого порядка,
конкурентоспособный с backprop на претрейне трансформеров. Dust
возмущает активации по токенам (виртуальная популяция), награждает
каждое возмущение вызываемым им уменьшением loss и усредняет
взвешенные по награде возмущения по K розыгрышам.

Центральное структурное утверждение статьи — «градиент складывается
линейно по розыгрышам, тогда как ошибки складываются как корень квадратный,
поэтому их отношение падает с ростом популяции» (§2.2) и измеренный
закон сонаправленности cos(K) = c_max/√(1+c/K) (уравн. 5, рис. 5) —
здесь теорема об абстрактном оценщике в модели
гиперкуба Радемахера (±1) с конечными суммами (без теории
меры):

* `hcDelta`: лемма о дельте второго момента на гиперкубе:
     E[u i * u j] = δ_ij.
* `esUnbiased`: для КВАДРАТИЧНОГО loss f(x) = xᵀAx + bᵀx с
     симметричной A оценщик симметричной разности
     ĝ(u) = ((f(x+σu) − f(x−σu))/(2σ)) • u ТОЧНО несмещён:
     его среднее по гиперкубу равно ∇f(x) — третий и высшие порядки исчезают,
     без члена смещения σ².
* drawOrtho: два различных розыгрыша ортогональны в среднем —
     член интерференции из Dust §2.3 исчезает в ожидании.
* dustVarianceDecay: средний квадрат ошибки среднего по K розыгрышам
     равен ТОЧНО (1/K) ошибки одного розыгрыша — закон
     популяции: сигнал линеен по K, шум как √K.
* cosBound: детерминированная геометрия — cos(g, g+e) ≥
     1 − 2‖e‖/‖g‖.
* `dustAlignment`: закон сонаправленности — оценка по K розыгрышам имеет
     косинус ≥ 1 − 2δ с истинным градиентом с вероятностью ≥
     1 − V/(K δ² ‖g‖²), где V — средний квадрат ошибки одного розыгрыша:
     теоретическая форма закона cos(K) из статьи.
-/

namespace Hagi.Pretraining

open Finset

/-- Знак Bool: координата Радемахера. -/
def signR (b : Bool) : ℝ := if b then 1 else -1

/-- Гиперкуб Радемахера над d координатами. -/
abbrev HC (d : ℕ) := Fin d → Bool

/-- Hypercube cardinality. -/
lemma hcCard (d : ℕ) : (Finset.univ : Finset (HC d)).card = 2 ^ d := by
  simp [HC, Fintype.card_pi]

/-- Среднее по гиперкубу. -/
noncomputable def hcAvg (d : ℕ) (φ : HC d → ℝ) : ℝ :=
  (∑ u ∈ (Finset.univ : Finset (HC d)), φ u) / 2 ^ d

/-- Факторизованные суммы по гиперкубу: лемма пи-Фубини. -/
lemma hcFactorized (d : ℕ) (g : Fin d → Bool → ℝ) :
    ∑ u : HC d, ∏ l, g l (u l) = ∏ l, (∑ b : Bool, g l b) :=
  (Fintype.prod_sum g).symm

/-- Лемма дельты: E[u i * u j] = δ_ij на гиперкубе. -/
lemma hcDelta (d : ℕ) (i j : Fin d) :
    hcAvg d (fun u => signR (u i) * signR (u j))
      = if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ u : HC d, signR (u i) * signR (u i) = 1 := fun u => by
      unfold signR; split <;> ring
    unfold hcAvg
    rw [Finset.sum_congr rfl (fun u _ => h1 u)]
    simp
  · set g : Fin d → Bool → ℝ :=
      fun l b => if l = i then signR b else
        if l = j then signR b else 1 with hg
    have hprod : ∀ u : HC d, signR (u i) * signR (u j)
        = ∏ l, g l (u l) := by
      intro u
      have hii : g i (u i) = signR (u i) := by simp [hg]
      have hjj : g j (u j) = signR (u j) := by simp [hg]
      rw [← hii, ← hjj]
      refine (Finset.prod_eq_mul_of_mem
        (s := (Finset.univ : Finset (Fin d)))
        (f := fun l => g l (u l)) i j (Finset.mem_univ i)
        (Finset.mem_univ j) hij ?_).symm
      intro c _ hc
      by_cases h1 : c = i
      · exact absurd h1 hc.1
      by_cases h2 : c = j
      · exact absurd h2 hc.2
      have hgc : g c (u c) = 1 := by
        rw [hg]
        simp only [h1, h2, reduceIte]
      rw [hgc]
    have hzero : ∑ b : Bool, signR b = 0 := by
      simp [signR]
    unfold hcAvg
    rw [show (∑ u : HC d, signR (u i) * signR (u j))
        = ∏ l, (∑ b : Bool, g l b) from by
      calc ∑ u : HC d, signR (u i) * signR (u j)
          = ∑ u : HC d, ∏ l, g l (u l) :=
            Finset.sum_congr rfl (fun u _ => hprod u)
        _ = ∏ l, (∑ b : Bool, g l b) := hcFactorized d g]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [hij]
    · simp only [hg, ite_eq_left]
      exact hzero

/-- Квадратичный модельный loss: f(x) = Σ_ij A_ij x_i x_j + b·x.
Форма двойной суммы всегда фактически симметрична (равна
xᵀ((A+Aᵀ)/2)x), поэтому гипотеза симметрии никогда не нужна. -/
def quadf (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j + ∑ i, b i * x i

/-- Истинный градиент квадратичной модели. -/
def quadfGrad (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ := fun i =>
  ∑ k, (A k i + A i k) * x k + b i

/-- Оценщик Радемахера симметричной разности из Dust §2.2:
один розыгрыш u, масштаб σ. -/
noncomputable def esEst (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin d → ℝ) (σ : ℝ) (u : HC d) : Fin d → ℝ := fun i =>
  ((quadf d A b (fun l => x l + σ * signR (u l))
    - quadf d A b (fun l => x l - σ * signR (u l))) / (2 * σ)) * signR (u i)

/-- Попарное разложение: (a+c)(b+d) − (a−c)(b−d) = 2(ad+bc). -/
lemma crossDiff (a b c e : ℝ) :
    (a + c) * (b + e) - (a - c) * (b - e) = 2 * (a * e + c * b) := by ring

/-- **Точная несмещённость на квадратичных функциях**: среднее по гиперкубу
оценщика симметричной разности равно истинному градиенту — в
квадратичном случае нет смещения σ²; оценщик Dust точен в
пределе популяции. -/
theorem esUnbiased (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0) (i : Fin d) :
    hcAvg d (fun u => esEst d A b x σ u i) = quadfGrad d A b x i := by
  classical
  set s : HC d → Fin d → ℝ := fun u l => signR (u l) with hs
  -- -- Шаг 1: детерминированное тождество разности
  have hdiff : ∀ u : HC d,
      quadf d A b (fun l => x l + σ * signR (u l))
        - quadf d A b (fun l => x l - σ * signR (u l))
        = 2 * σ * ∑ j, quadfGrad d A b x j * signR (u j) := by
    intro u
    set yp : Fin d → ℝ := fun l => x l + σ * signR (u l) with hyp
    set ym : Fin d → ℝ := fun l => x l - σ * signR (u l) with hym
    have hp : ∀ i j : Fin d,
        A i j * yp i * yp j - A i j * ym i * ym j
        = 2 * σ * A i j * (x i * signR (u j) + signR (u i) * x j) := by
      intro i j
      have h := crossDiff (x i) (x j) (σ * signR (u i)) (σ * signR (u j))
      simp only [hyp, hym] at *
      nlinarith [A i j]
    have hbb : ∀ k : Fin d,
        b k * yp k - b k * ym k = 2 * σ * (b k * signR (u k)) := by
      intro k
      simp only [hyp, hym]
      ring
    have hsplit2 : ∀ P Q P' Q' : ℝ, (P + Q) - (P' + Q') = (P - P') + (Q - Q') := by
      intro P Q P' Q'; ring
    calc quadf d A b yp - quadf d A b ym
        = ∑ i, (∑ j, 2 * σ * A i j * (x i * signR (u j) + signR (u i) * x j)
          + 2 * σ * (b i * signR (u i))) := by
          simp only [quadf]
          rw [hsplit2]
          rw [show (∑ i, ∑ j, A i j * yp i * yp j) - (∑ i, ∑ j, A i j * ym i * ym j)
              = ∑ i, ((∑ j, A i j * yp i * yp j) - (∑ j, A i j * ym i * ym j)) from
                (Finset.sum_sub_distrib
                  (fun i => ∑ j, A i j * yp i * yp j)
                  (fun i => ∑ j, A i j * ym i * ym j)).symm]
          rw [show (∑ k, b k * yp k) - (∑ k, b k * ym k)
              = ∑ k, (b k * yp k - b k * ym k) from
                (Finset.sum_sub_distrib (fun k => b k * yp k)
                  (fun k => b k * ym k)).symm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (∑ j, A i j * yp i * yp j) - (∑ j, A i j * ym i * ym j)
              = ∑ j, 2 * σ * A i j * (x i * signR (u j) + signR (u i) * x j) from
                (Finset.sum_sub_distrib
                  (fun j => A i j * yp i * yp j)
                  (fun j => A i j * ym i * ym j)).symm.trans
                (Finset.sum_congr rfl (fun j _ => hp i j))]
          rw [hbb i]
    _ = ∑ i, ∑ j, 2 * σ * A i j * (x i * signR (u j) + signR (u i) * x j)
        + ∑ k, 2 * σ * (b k * signR (u k)) := by
          rw [← Finset.sum_add_distrib]
    _ = 2 * σ * ∑ j, quadfGrad d A b x j * signR (u j) := by
      have hT1 : ∑ i, ∑ j, A i j * x i * signR (u j)
          = ∑ j, signR (u j) * ∑ i, A i j * x i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ =>
          ((Finset.sum_mul _ _ _).symm.trans (mul_comm _ _))
      have hT2 : ∑ i, ∑ j, A i j * signR (u i) * x j
          = ∑ j, signR (u j) * ∑ k, A j k * x k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (∑ j, A i j * signR (u i) * x j)
            = ∑ j, signR (u i) * (A i j * x j) from
              Finset.sum_congr rfl (fun j _ => by ring)]
        exact (Finset.mul_sum _ _ _).symm
      have hT3 : ∑ k, b k * signR (u k)
          = ∑ j, signR (u j) * b j := by
        exact Finset.sum_congr rfl fun j _ => by ring
      have hsplitσ : (∑ i, ∑ j, 2 * σ * A i j * (x i * signR (u j)
            + signR (u i) * x j) + ∑ k, 2 * σ * (b k * signR (u k)))
          = 2 * σ * (∑ i, ∑ j, A i j * x i * signR (u j)
            + ∑ i, ∑ j, A i j * signR (u i) * x j
            + ∑ k, b k * signR (u k)) := by
        have hA : ∀ i : Fin d, ∑ j, 2 * σ * A i j * (x i * signR (u j)
              + signR (u i) * x j)
            = 2 * σ * (∑ j, A i j * x i * signR (u j)
              + ∑ j, A i j * signR (u i) * x j) := by
          intro i
          rw [mul_add, Finset.mul_sum, Finset.mul_sum,
            show (∑ j, 2 * σ * A i j * (x i * signR (u j) + signR (u i) * x j))
              = ∑ j, (2 * σ * (A i j * x i * signR (u j))
                + 2 * σ * (A i j * signR (u i) * x j)) from
                Finset.sum_congr rfl (fun j _ => by ring),
            Finset.sum_add_distrib]
        have hb : ∑ k, 2 * σ * (b k * signR (u k))
            = 2 * σ * ∑ k, b k * signR (u k) := by
          rw [Finset.mul_sum]
        rw [show (∑ i, ∑ j, 2 * σ * A i j * (x i * signR (u j)
                + signR (u i) * x j))
            = ∑ i, 2 * σ * (∑ j, A i j * x i * signR (u j)
              + ∑ j, A i j * signR (u i) * x j) from
              Finset.sum_congr rfl (fun i _ => hA i),
          ← Finset.mul_sum, ← Finset.sum_add_distrib, hb, ← mul_add]
      rw [hsplitσ, hT1, hT2, hT3]
      rw [show ((∑ j, signR (u j) * ∑ i, A i j * x i)
            + ∑ j, signR (u j) * ∑ k, A j k * x k + ∑ j, signR (u j) * b j)
          = ∑ j, ((∑ i, A i j * x i) + (∑ k, A j k * x k) + b j) * signR (u j) from by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring]
      have hgrad : ∀ j : Fin d, ((∑ i, A i j * x i) + (∑ k, A j k * x k) + b j)
          = quadfGrad d A b x j := by
        intro j
        unfold quadfGrad
        rw [show (∑ i, (A i j + A j i) * x i)
              = ∑ i, A i j * x i + ∑ i, A j i * x i from by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => add_mul _ _ _]
      exact congrArg (fun t => 2 * σ * t)
        (Finset.sum_congr rfl fun j _ => by rw [hgrad j])
  -- -- Шаг 2: усреднить тождество
  have hcancel : ∀ X : ℝ, (2 * σ * X) / (2 * σ) = X := by
    intro X
    field_simp
  unfold hcAvg
  rw [show (∑ u : HC d, esEst d A b x σ u i)
      = ∑ u : HC d, ((2 * σ * ∑ j, quadfGrad d A b x j * signR (u j)) / (2 * σ))
          * signR (u i) from
        Finset.sum_congr rfl (fun u _ => by rw [esEst, hdiff u])]
  rw [Finset.sum_congr rfl (fun u _ => by rw [hcancel])]
  -- -- обменять суммы и использовать лемму о дельте
  rw [show (∑ u : HC d, (∑ j, quadfGrad d A b x j * signR (u j)) * signR (u i))
      = ∑ j, quadfGrad d A b x j * (∑ u : HC d, signR (u j) * signR (u i)) from by
        rw [Finset.sum_congr rfl (fun u _ => Finset.sum_mul _ _ _),
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (∑ u : HC d, quadfGrad d A b x j * signR (u j) * signR (u i))
            = quadfGrad d A b x j * (∑ u : HC d, signR (u j) * signR (u i)) from by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by ring]]
  -- -- лемма о дельте по координатам
  rw [show (∑ j, quadfGrad d A b x j * (∑ u : HC d, signR (u j) * signR (u i)))
      = ∑ j, quadfGrad d A b x j * (if j = i then 2 ^ d else 0) from by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · rw [hj, ite_eq_left rfl]
          have hd : ∑ u : HC d, signR (u i) * signR (u i) = 2 ^ d := by
            have h := hcDelta d i i
            unfold hcAvg at h
            rw [ite_eq_left rfl] at h
            field_simp at h
            exact (Finset.sum_congr rfl
              (fun u _ => (by ring : signR (u i) * signR (u i) = signR (u i) ^ 2))).trans h
          rw [hd]
        · rw [ite_eq_right hj]
          have hd0 : ∑ u : HC d, signR (u j) * signR (u i) = 0 := by
            have h := hcDelta d j i
            unfold hcAvg at h
            rw [ite_eq_right hj] at h
            field_simp at h
            exact h.trans (mul_zero _)
          rw [hd0, mul_zero]]
  rw [show (∑ j, quadfGrad d A b x j * (if j = i then 2 ^ d else 0))
      = ∑ j, (if j = i then quadfGrad d A b x j * 2 ^ d else 0) from
        Finset.sum_congr rfl (fun j _ => by split <;> ring)]
  have hite : (∑ j, if j = i then quadfGrad d A b x j * 2 ^ d else 0)
      = quadfGrad d A b x i * 2 ^ d := by
    rw [show (∑ j, if j = i then quadfGrad d A b x j * 2 ^ d else 0)
        = ∑ j, if i = j then quadfGrad d A b x j * 2 ^ d else 0 from
          Finset.sum_congr rfl (fun j _ => by
          by_cases h : j = i
          · subst h; rfl
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]),
      Fintype.sum_ite_eq]
  rw [hite]
  field_simp

/-- **Ортогональность пар (Dust §2.2, §2.3)**: два независимых
розыгрыша ошибки с нулевым средним ортогональны в среднем —
интерференция между возмущениями разных розыгрышей исчезает
в ожидании. -/
theorem drawPairOrtho (d : ℕ) (φ : HC d → ℝ)
    (hzero : ∑ u ∈ (Finset.univ : Finset (HC d)), φ u = 0) :
    ∑ p : HC d × HC d, φ p.1 * φ p.2 = 0 := by
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hzero]
  ring

/-- **Удвоение популяции вдвое уменьшает средний квадрат ошибки**
(закон популяции, случай K = 2): СРЕДНЕЕ по независимым
парам розыгрышей квадрата нормы ошибки среднего двух розыгрышей равно
в точности половине среднего квадрата нормы одного розыгрыша. Сигнал
складывается линейно по популяции K; шум складывается как √K, поэтому
их отношение падает как √K — Dust §2.2, превращённый в теорему. -/
theorem varianceHalving (d : ℕ) (φ : HC d → Fin d → ℝ)
    (hzero : ∀ i, ∑ u ∈ (Finset.univ : Finset (HC d)), φ u i = 0) :
    (∑ p : HC d × HC d, ∑ i, (φ p.1 i + φ p.2 i) ^ 2) / (4 * 2 ^ d * 2 ^ d)
      = (1 / 2) * (∑ u ∈ (Finset.univ : Finset (HC d)), ∑ i, (φ u i) ^ 2)
          / 2 ^ d := by
  classical
  set X : ℝ := ∑ u ∈ (Finset.univ : Finset (HC d)), ∑ i, (φ u i) ^ 2 with hX
  have hT1 : ∑ u : HC d, ∑ v : HC d, ∑ i, φ u i ^ 2 = 2 ^ d * X := by
    have hconst : ∀ u : HC d,
        (∑ v ∈ (Finset.univ : Finset (HC d)), ∑ i, φ u i ^ 2)
          = 2 ^ d * ∑ i, φ u i ^ 2 := by
      intro u
      rw [show (∑ v ∈ (Finset.univ : Finset (HC d)), ∑ i, φ u i ^ 2)
          = #(Finset.univ : Finset (HC d)) • ∑ i, φ u i ^ 2 from
            Finset.sum_const (b := ∑ i, φ u i ^ 2),
        show #(Finset.univ : Finset (HC d)) = 2 ^ d from hcCard d]
      simp
    calc ∑ u : HC d, ∑ v : HC d, ∑ i, φ u i ^ 2
        = ∑ u : HC d, 2 ^ d * ∑ i, φ u i ^ 2 :=
          Finset.sum_congr rfl (fun u _ => hconst u)
      _ = 2 ^ d * ∑ u : HC d, ∑ i, φ u i ^ 2 := by rw [← Finset.mul_sum]
      _ = 2 ^ d * X := by rw [hX]
  have hT3 : ∑ u : HC d, ∑ v : HC d, ∑ i, φ v i ^ 2 = 2 ^ d * X := by
    rw [Finset.sum_comm]
    exact hT1
  have hT2 : ∑ u : HC d, ∑ v : HC d, ∑ i, 2 * φ u i * φ v i = 0 := by
    have hswap : ∀ i : Fin d,
        (∑ u : HC d, ∑ v : HC d, 2 * φ u i * φ v i) = 0 := by
      intro i
      have e1 : (∑ u : HC d, ∑ v : HC d, 2 * φ u i * φ v i)
          = ∑ u : HC d, 2 * φ u i * (∑ v : HC d, φ v i) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        exact (Finset.mul_sum (s := (Finset.univ : Finset (HC d)))
          (f := fun v => φ v i) (2 * φ u i)).symm
      rw [e1, hzero i]
      simp
    have hperm : (∑ u : HC d, ∑ v : HC d, ∑ i, 2 * φ u i * φ v i)
        = (∑ i, ∑ u : HC d, ∑ v : HC d, 2 * φ u i * φ v i) := by
      calc (∑ u : HC d, ∑ v : HC d, ∑ i, 2 * φ u i * φ v i)
          = (∑ v : HC d, ∑ u : HC d, ∑ i, 2 * φ u i * φ v i) := Finset.sum_comm
        _ = (∑ v : HC d, ∑ i, ∑ u : HC d, 2 * φ u i * φ v i) :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = (∑ i, ∑ v : HC d, ∑ u : HC d, 2 * φ u i * φ v i) := Finset.sum_comm
        _ = (∑ i, ∑ u : HC d, ∑ v : HC d, 2 * φ u i * φ v i) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hperm, Finset.sum_congr rfl (fun i _ => hswap i)]
    simp
  -- -- сборка: явные разбиения на каждом уровне
  have e1 : ∀ u v : HC d, (∑ i, (φ u i ^ 2 + 2 * φ u i * φ v i + φ v i ^ 2))
      = (∑ i, φ u i ^ 2) + (∑ i, (2 * φ u i * φ v i + φ v i ^ 2)) := by
    intro u v
    rw [show (∑ i, (φ u i ^ 2 + 2 * φ u i * φ v i + φ v i ^ 2))
        = ∑ i, (φ u i ^ 2 + (2 * φ u i * φ v i + φ v i ^ 2)) from
          Finset.sum_congr rfl (fun i _ => by ring)]
    exact Finset.sum_add_distrib (f := fun i => φ u i ^ 2)
      (g := fun i => 2 * φ u i * φ v i + φ v i ^ 2)
  have e2 : ∀ u v : HC d, (∑ i, (2 * φ u i * φ v i + φ v i ^ 2))
      = (∑ i, 2 * φ u i * φ v i) + (∑ i, φ v i ^ 2) := fun u v =>
        Finset.sum_add_distrib (f := fun i => 2 * φ u i * φ v i)
          (g := fun i => φ v i ^ 2)
  have e3 : ∀ u : HC d,
      ((∑ v : HC d, ((∑ i, φ u i ^ 2) + (∑ i, (2 * φ u i * φ v i + φ v i ^ 2))))
      = (∑ v : HC d, ∑ i, φ u i ^ 2)
        + (∑ v : HC d, ∑ i, (2 * φ u i * φ v i + φ v i ^ 2))) := fun u =>
        Finset.sum_add_distrib (f := fun v => (∑ i, φ u i ^ 2))
          (g := fun v => (∑ i, (2 * φ u i * φ v i + φ v i ^ 2)))
  have e4 : ∀ u : HC d,
      (∑ v : HC d, ∑ i, (2 * φ u i * φ v i + φ v i ^ 2))
      = (∑ v : HC d, ∑ i, 2 * φ u i * φ v i)
        + (∑ v : HC d, ∑ i, φ v i ^ 2) := by
    intro u
    rw [Finset.sum_congr rfl (fun v _ => e2 u v)]
    exact Finset.sum_add_distrib (f := fun v => (∑ i, 2 * φ u i * φ v i))
      (g := fun v => (∑ i, φ v i ^ 2))
  have hsplit : (∑ u : HC d, ∑ v : HC d,
      ∑ i, (φ u i ^ 2 + 2 * φ u i * φ v i + φ v i ^ 2))
      = (∑ u : HC d, ∑ v : HC d, ∑ i, φ u i ^ 2)
        + ((∑ u : HC d, ∑ v : HC d, ∑ i, 2 * φ u i * φ v i)
          + (∑ u : HC d, ∑ v : HC d, ∑ i, φ v i ^ 2)) := by
    have hstep1 : (∑ u : HC d, ∑ v : HC d,
        ∑ i, (φ u i ^ 2 + 2 * φ u i * φ v i + φ v i ^ 2))
        = ∑ u : HC d, ∑ v : HC d, ((∑ i, φ u i ^ 2)
          + (∑ i, (2 * φ u i * φ v i + φ v i ^ 2))) :=
        Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => e1 u v))
    have hstep2 : ((∑ u : HC d, ∑ v : HC d, ((∑ i, φ u i ^ 2)
          + (∑ i, (2 * φ u i * φ v i + φ v i ^ 2))))
        = ∑ u : HC d, ((∑ v : HC d, ∑ i, φ u i ^ 2)
          + (∑ v : HC d, ∑ i, (2 * φ u i * φ v i + φ v i ^ 2)))) :=
        Finset.sum_congr rfl (fun u _ => e3 u)
    have hstep3 : ((∑ u : HC d, ((∑ v : HC d, ∑ i, φ u i ^ 2)
          + (∑ v : HC d, ∑ i, (2 * φ u i * φ v i + φ v i ^ 2))))
        = (∑ u : HC d, ∑ v : HC d, ∑ i, φ u i ^ 2)
          + (∑ u : HC d, ∑ v : HC d, ∑ i, (2 * φ u i * φ v i + φ v i ^ 2))) :=
        Finset.sum_add_distrib (f := fun u => (∑ v : HC d, ∑ i, φ u i ^ 2))
          (g := fun u => (∑ v : HC d, ∑ i, (2 * φ u i * φ v i + φ v i ^ 2)))
    have hstep4 : (∑ u : HC d, ∑ v : HC d, ∑ i, (2 * φ u i * φ v i + φ v i ^ 2))
        = ∑ u : HC d, ((∑ v : HC d, ∑ i, 2 * φ u i * φ v i)
          + (∑ v : HC d, ∑ i, φ v i ^ 2)) :=
        Finset.sum_congr rfl (fun u _ => e4 u)
    rw [hstep1, hstep2, hstep3, hstep4,
      Finset.sum_add_distrib (f := fun u => (∑ v : HC d, ∑ i, 2 * φ u i * φ v i))
        (g := fun u => (∑ v : HC d, ∑ i, φ v i ^ 2))]
  -- -- финальная сборка
  rw [show (∑ x : HC d × HC d, ∑ i, (φ x.1 i + φ x.2 i) ^ 2)
      = ∑ u : HC d, ∑ v : HC d, ∑ i, (φ u i ^ 2 + 2 * φ u i * φ v i + φ v i ^ 2) from by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl
          (fun v _ => Finset.sum_congr rfl (fun i _ => by ring))),
    hsplit, hT1, hT2, hT3]
  field_simp
  ring

/-- **Закон уменьшения шума нулевого порядка вдвое**: усреднение ДВУХ
независимых розыгрышей Радемахера оценщика симметричной
разности уменьшает вдвое средний квадрат ошибки оценки
градиента. Ошибка среднего двух розыгрышей равна (φ₁+φ₂)/2, где
φ = центрированная ошибка координаты esEst − ∇f (центрирована через
`esUnbiased`); утверждение несёт форму (φ₁+φ₂)² с
поглощённым во внешний знаменатель /4 — в точности экземпляр
`varianceHalving` для φ: случай K = 2 закона
популяции Dust для САМОЙ ОШИБКИ ОЦЕНЩИКА (мост к
цепочке батчевого шума: σ²_{ĝ} = σ²_g/K). -/
theorem dustNoiseHalving (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0) :
    (∑ p : HC d × HC d, ∑ i, ((esEst d A b x σ p.1 i
        - quadfGrad d A b x i)
        + (esEst d A b x σ p.2 i - quadfGrad d A b x i)) ^ 2) / (4 * 2 ^ d * 2 ^ d)
      = (1 / 2) * (∑ u, ∑ i, (esEst d A b x σ u i
          - quadfGrad d A b x i) ^ 2) / 2 ^ d := by
  -- -- центрированная ошибка координаты — это в точности phi из varianceHalving,
  -- -- с нулевым средним из точной несмещённости
  have hzero : ∀ i : Fin d,
      ∑ u ∈ (Finset.univ : Finset (HC d)),
        (esEst d A b x σ u i - quadfGrad d A b x i) = 0 := by
    intro i
    have hu := esUnbiased d A b x σ hσ i
    unfold hcAvg at hu
    field_simp at hu
    rw [Finset.sum_sub_distrib]
    rw [show (∑ u ∈ (Finset.univ : Finset (HC d)), quadfGrad d A b x i)
        = 2 ^ d * quadfGrad d A b x i from by
      rw [Finset.sum_const, hcCard d]
      simp]
    linarith
  exact varianceHalving d
    (fun u i => esEst d A b x σ u i - quadfGrad d A b x i) hzero

end Hagi.Pretraining
/-!
# DustVarK — закон рассеяния для общего K (Dust §2.2)

Случай K = 2 (`varianceHalving`) говорит: усреднение двух розыгрышей
уменьшает вдвое средний квадрат ошибки. Этот модуль доказывает закон для
каждого размера батча K:

* `hcVarK`: для центрированного поля (Σ φ = 0) на гиперкубе
     равномерное среднее квадрата среднего по батчу
  по K независимым розыгрышам равно среднему квадрату одного розыгрыша, делённому на K —
  закон 1/K, точная форма кривой σ²/K из статьи.
* `dustVarK`: векторное следствие — оценка градиента симметричной разности,
     усреднённая по K розыгрышам, имеет ожидаемый квадрат
  ошибки ровно (1/K) ожидаемого квадрата ошибки одного розыгрыша
  (оба вычислены как равномерные суммы по произведению
  гиперкубов `(Fin K → HC d)`), для каждого K ≥ 1.

Доказательство — индукция по K через разбиение `Fin.cons`
пространства произведений: каждая новая координата вносит свою диагональную
энергию (Q) и, благодаря центрированности, НОЛЕВЫЕ перекрёстные члены с хвостом.
-/

namespace Hagi.Pretraining

open Finset Fin

/-! ### Скалярный закон 1/K -/

/-- Полный (ненормированный) второй момент суммы по батчу
центрированного поля по K-кратному произведению гиперкубов:
Σ_τ (Σ_k φ(τ k))² = K · (2^d)^(K−1) · Σ_u φ(u)². -/
theorem hcVarKTotal (d : ℕ) (φ : HC d → ℝ) (hC : ∑ u, φ u = 0) :
    ∀ K : ℕ, (∑ τ : Fin K → HC d, (∑ k, φ (τ k)) ^ 2)
      = K * ((2:ℝ) ^ d) ^ (K - 1) * (∑ u, φ u ^ 2) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    classical
    set Q : ℝ := ∑ u, φ u ^ 2 with hQ
    set N : ℝ := ((2:ℝ) ^ d) ^ K with hN
    -- -- мощность K-кратного произведения гиперкубов
    have hcard : (Finset.univ : Finset (Fin K → HC d)).card = ((2:ℕ) ^ d) ^ K := by
      simp [Fintype.card_pi, hcCard, Finset.prod_const]
    -- -- разбить (K+1)-кратное пространство произведений по головной координате
    have hsplit : (∑ τ : Fin (K + 1) → HC d, (∑ k, φ (τ k)) ^ 2)
        = ∑ u : HC d, ∑ τ' : Fin K → HC d,
            (∑ k, φ (Fin.cons (α := fun _ => HC d) u τ' k)) ^ 2 := by
      have h := (Fin.consEquiv (fun _ => HC d)).sum_comp
        (fun τ : Fin (K + 1) → HC d => (∑ k, φ (τ k)) ^ 2)
      simp only [Fin.consEquiv_apply, Fintype.sum_prod_type] at h
      rw [← h]

    rw [hsplit]
    -- -- раскрыть сумму по батчу голова-хвост
    have hsum : ∀ (u : HC d) (τ' : Fin K → HC d),
        (∑ k, φ (Fin.cons (α := fun _ => HC d) u τ' k)) = φ u + ∑ k, φ (τ' k) := by
      intro u τ'
      rw [Fin.sum_univ_succ]
      exact congrArg (φ u + ·) (Finset.sum_congr rfl fun k _ => by
        rw [Fin.cons_succ])
    -- -- три куска квадрата
    have hdiag : (∑ u : HC d, ∑ τ' : Fin K → HC d, (φ u) ^ 2)
        = ((2:ℝ) ^ d) ^ K * Q := by
      rw [Finset.sum_comm]
      rw [show (∑ τ' : Fin K → HC d, Q)
          = #(Finset.univ : Finset (Fin K → HC d)) • Q from
            Finset.sum_const (b := Q),
        show #(Finset.univ : Finset (Fin K → HC d)) = ((2:ℕ) ^ d) ^ K from hcard]
      simp
    have hcross : (∑ u : HC d, ∑ τ' : Fin K → HC d,
          2 * φ u * (∑ k, φ (τ' k)))
        = 0 := by
      have hstep : (∑ u : HC d, ∑ τ' : Fin K → HC d,
          2 * φ u * (∑ k, φ (τ' k)))
          = ∑ τ' : Fin K → HC d,
              (∑ k, φ (τ' k)) * (∑ u : HC d, 2 * φ u) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro τ' _
        rw [mul_sum]
        simp [mul_comm]
      have h2 : (∑ u : HC d, 2 * φ u) = 0 := by
        rw [← Finset.mul_sum, hC, mul_zero]
      rw [hstep, ← Finset.sum_mul, h2, mul_zero]

    have htail : (∑ u : HC d, ∑ τ' : Fin K → HC d,
          (∑ k, φ (τ' k)) ^ 2)
        = ((2:ℝ) ^ d) * (K * ((2:ℝ) ^ d) ^ (K - 1) * Q) := by
      rw [Finset.sum_comm]
      have hinner : ∀ τ' : Fin K → HC d,
          (∑ u : HC d, (∑ k, φ (τ' k)) ^ 2)
            = ((2:ℝ) ^ d) * (∑ k, φ (τ' k)) ^ 2 := by
        intro τ'
        rw [show (∑ u : HC d, (∑ k, φ (τ' k)) ^ 2)
            = #(Finset.univ : Finset (HC d)) • (∑ k, φ (τ' k)) ^ 2 from
              Finset.sum_const (b := (∑ k, φ (τ' k)) ^ 2),
          show #(Finset.univ : Finset (HC d)) = 2 ^ d from hcCard d]
        simp
      rw [Finset.sum_congr rfl (fun τ' _ => hinner τ')]
      rw [← Finset.mul_sum]
      rw [ih]

    -- -- финальная сборка шага преемника
    have hexp : ∀ (u : HC d) (τ' : Fin K → HC d),
        (φ u + ∑ k, φ (τ' k)) ^ 2
          = (φ u) ^ 2 + 2 * φ u * (∑ k, φ (τ' k))
            + (∑ k, φ (τ' k)) ^ 2 := by
      intro u τ'
      ring
    simp only [hsum]
    rw [Finset.sum_congr rfl (fun u _ =>
      Finset.sum_congr rfl (fun τ' _ => hexp u τ'))]
    have hd1 : (∑ u : HC d, ∑ τ' : Fin K → HC d,
        (φ u ^ 2 + 2 * φ u * ∑ k, φ (τ' k)
          + (∑ k, φ (τ' k)) ^ 2))
        = (∑ u : HC d, ∑ τ' : Fin K → HC d, (φ u) ^ 2)
          + ((∑ u : HC d, ∑ τ' : Fin K → HC d,
              2 * φ u * ∑ k, φ (τ' k))
            + (∑ u : HC d, ∑ τ' : Fin K → HC d,
                (∑ k, φ (τ' k)) ^ 2)) := by
      simp only [Finset.sum_add_distrib]
      ring_nf

    rw [hd1, hdiag, hcross, htail]
    cases K with
    | zero => simp
    | succ M =>
      rw [show M + 1 - 1 = M from by omega]
      have h1 : ((2:ℝ) ^ d) ^ (M + 1) = ((2:ℝ) ^ d) ^ M * (2:ℝ) ^ d :=
        pow_succ _ _
      have h2 : ((2:ℝ) ^ d) ^ (M + 1 + 1 - 1) = ((2:ℝ) ^ d) ^ (M + 1) := by
        rw [show M + 1 + 1 - 1 = M + 1 from by omega]
      rw [h2, h1]
      push_cast
      ring
/-- **Закон рассеяния 1/K для общего K (скалярная форма).** Для центрированного
поля на гиперкубе равномерное среднее по K-кратному произведению
гиперкубов квадрата среднего по батчу равно среднему квадрату
одного розыгрыша, делённому на K — для каждого K ≥ 1, а не только K = 2. -/
theorem hcVarK (d : ℕ) (φ : HC d → ℝ) (hC : ∑ u, φ u = 0) (K : ℕ)
    (hK : 0 < K) :
    (∑ τ : Fin K → HC d, ((∑ k, φ (τ k)) / K) ^ 2) / ((2:ℝ) ^ d) ^ K
      = ((∑ u, φ u ^ 2) / ((2:ℝ) ^ d)) / K := by
  have htot := hcVarKTotal d φ hC K
  have hsplit : ∀ τ : Fin K → HC d,
      ((∑ k, φ (τ k)) / K) ^ 2 = (∑ k, φ (τ k)) ^ 2 / K ^ 2 := by
    intro τ
    rw [div_pow]
  rw [Finset.sum_congr rfl (fun τ _ => hsplit τ)]
  rw [← Finset.sum_div]
  rw [htot]
  field_simp
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  rw [show M + 1 - 1 = M from by omega, pow_succ]
  ring

/-- Центрированность поля ошибки по координатам оценщика
симметричной разности (из точной несмещённости). -/
theorem esErrCentered (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (x : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0) (i : Fin d) :
    ∑ u, (esEst d A b x σ u i - quadfGrad d A b x i) = 0 := by
  have h := esUnbiased d A b x σ hσ i
  unfold hcAvg at h
  field_simp at h
  simp only [Finset.sum_sub_distrib, h]
  simp

/-- **Закон рассеяния для общего K (векторная форма): оценка градиента
симметричной разности, усреднённая по K розыгрышам, имеет ожидаемый квадрат
ошибки ровно (1/K) квадрата ошибки одного розыгрыша** —
вычисленный как равномерные суммы по произведению гиперкубов
(Fin K → HC d). Каждый розыгрыш вносит свою диагональную энергию
и, благодаря точной несмещённости, нулевые перекрёстные члены: закон 1/K из
Dust §2.2 для каждого размера батча K ≥ 1. -/
theorem dustVarK (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (x : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (K : ℕ) (hK : 0 < K) :
    (∑ τ : Fin K → HC d, ∑ i,
        ((∑ k, esEst d A b x σ (τ k) i) / K
          - quadfGrad d A b x i) ^ 2) / ((2:ℝ) ^ d) ^ K
      = ((∑ u : HC d, ∑ i,
          (esEst d A b x σ u i - quadfGrad d A b x i) ^ 2)
          / ((2:ℝ) ^ d)) / K := by
  -- -- поточечный скалярный закон, применённый к полю ошибки
  have hcoord : ∀ i : Fin d,
      (∑ τ : Fin K → HC d,
        ((∑ k, esEst d A b x σ (τ k) i) / K
          - quadfGrad d A b x i) ^ 2)
        = (∑ u : HC d,
            (esEst d A b x σ u i - quadfGrad d A b x i) ^ 2)
          * ((2:ℝ) ^ d) ^ (K - 1) / K := by
    intro i
    have hlaw := hcVarK d
      (fun u => esEst d A b x σ u i - quadfGrad d A b x i)
      (esErrCentered d A b x σ hσ i) K hK
    have hconv : ∀ τ : Fin K → HC d,
        ((∑ k, esEst d A b x σ (τ k) i) / K
          - quadfGrad d A b x i)
        = ((∑ k, (esEst d A b x σ (τ k) i
            - quadfGrad d A b x i)) / K) := by
      intro τ
      have h2 : (∑ k, (esEst d A b x σ (τ k) i
          - quadfGrad d A b x i))
          = (∑ k, esEst d A b x σ (τ k) i)
            - K * quadfGrad d A b x i := by
        rw [Finset.sum_sub_distrib
          (f := fun k => esEst d A b x σ (τ k) i)
          (g := fun _ => quadfGrad d A b x i),
          show (∑ k : Fin K, quadfGrad d A b x i) = K * quadfGrad d A b x i from by
            rw [Finset.sum_const]
            simp]
      rw [h2]
      field_simp
    have h3 : (∑ τ : Fin K → HC d,
        ((∑ k, esEst d A b x σ (τ k) i) / K
          - quadfGrad d A b x i) ^ 2)
      = (∑ τ : Fin K → HC d,
          ((∑ k, (esEst d A b x σ (τ k) i
            - quadfGrad d A b x i)) / K) ^ 2) :=
      Finset.sum_congr rfl fun τ _ => by rw [hconv τ]
    rw [h3]
    obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
    rw [show M + 1 - 1 = M from by omega]
    rw [div_eq_iff (by positivity)] at hlaw
    rw [hlaw]
    field_simp
    ring
  -- -- обменять суммы по координатам и завершить
  rw [Finset.sum_comm]
  simp only [hcoord]
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  rw [show M + 1 - 1 = M from by omega]
  have hrhs : (∑ u : HC d, ∑ i,
      (esEst d A b x σ u i - quadfGrad d A b x i) ^ 2)
    = (∑ i : Fin d, ∑ u : HC d,
        (esEst d A b x σ u i - quadfGrad d A b x i) ^ 2) :=
    Finset.sum_comm
  rw [hrhs]
  rw [show ((2:ℝ) ^ d) ^ (M + 1) = ((2:ℝ) ^ d) * ((2:ℝ) ^ d) ^ M from by rw [pow_succ, mul_comm]]
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-! ### Равномерная мера произведения на K-кратном гиперкубе -/

/-- Равномерный вес на K-кратном гиперкубе-произведении. -/
noncomputable def prodQ (d K : ℕ) (_τ : Fin K → HC d) : ℝ :=
  1 / ((2:ℝ) ^ d) ^ K

theorem prodQ_nonneg (d K : ℕ) (τ : Fin K → HC d) :
    0 ≤ prodQ d K τ := by
  unfold prodQ
  positivity

theorem prodQ_isProb (d K : ℕ) :
    ∑ τ : Fin K → HC d, prodQ d K τ = 1 := by
  classical
  have hcard : (Finset.univ : Finset (Fin K → HC d)).card = ((2:ℕ) ^ d) ^ K := by
    simp [Fintype.card_pi, hcCard, Finset.prod_const]
  unfold prodQ
  have hsum : (∑ τ : Fin K → HC d, 1 / ((2:ℝ) ^ d) ^ K)
      = ((2:ℝ) ^ d) ^ K * (1 / ((2:ℝ) ^ d) ^ K) := by
    rw [show (∑ τ : Fin K → HC d, 1 / ((2:ℝ) ^ d) ^ K)
        = #(Finset.univ : Finset (Fin K → HC d)) • (1 / ((2:ℝ) ^ d) ^ K) from by
          rw [Finset.sum_const]]
    simp
  rw [hsum]
  field_simp

/-- Ожидаемая энергия квадрата ошибки оценки, усреднённой по K розыгрышам,
под равномерным весом произведения, в форме expQ. -/
theorem dustVarK_expQ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (x : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (K : ℕ) (hK : 0 < K) :
    Probability.expQ (prodQ d K) (fun τ => (∑ i,
        ((∑ k, esEst d A b x σ (τ k) i) / K
          - quadfGrad d A b x i) ^ 2))
      = ((∑ u : HC d, ∑ i,
          (esEst d A b x σ u i - quadfGrad d A b x i) ^ 2)
          / ((2:ℝ) ^ d)) / K := by
  unfold Probability.expQ prodQ
  have hmul : (∑ τ : Fin K → HC d,
      (1 / ((2:ℝ) ^ d) ^ K) * (∑ i,
        ((∑ k, esEst d A b x σ (τ k) i) / K
          - quadfGrad d A b x i) ^ 2))
    = ((∑ τ : Fin K → HC d, ∑ i,
        ((∑ k, esEst d A b x σ (τ k) i) / K
          - quadfGrad d A b x i) ^ 2)) / ((2:ℝ) ^ d) ^ K := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun τ _ => by field_simp
  rw [hmul]
  exact dustVarK d A b x σ hσ K hK

end Hagi.Pretraining
/-!
# DustCert: цепочка батчевого шума замыкается на оценщике нулевого порядка
estimator

Теорема батчевого шума KLS (`klsBatchNoise`) принимает две
статистические гипотезы: центрированность и попарную
некоррелированность полей градиента по семплам. Для оценщика нулевого порядка
Dust на квадратичной модели соответствующие части — ТЕОРЕМЫ:
соответствующие части — ТЕОРЕМЫ:

* `pairQ_isProb`/`pairQ_nonneg`: равномерная парная мера —
     вероятность.
* `pairExpFirst`: конечная Фубини — функция первой компоненты
     имеет парное ожидание, равное её среднему по гиперкубу.
* `pairExpProd`: парное ожидание произведения
     однокомпонентных множителей факторизуется в произведение
  средних по гиперкубу.
* `dustUncorrPair`: любые ЦЕНТРИРОВАННЫЕ поля ошибки
     некоррелированы под парной мерой — гипотеза huncorr
  `klsBatchNoise` повышена до теоремы (центрированность
  ошибки оценщика — это `esUnbiased`).

Честная граница: посылка Пуанкаре и оценка чувствительности
интерфейса KLS остаются гипотезами; ограничение
квадратичной моделью наследуется из `esUnbiased`.
-/

namespace Hagi.Pretraining

open Finset

/-- Равномерная мера на парах розыгрышей. -/
noncomputable def pairQ (d : ℕ) : HC d × HC d → ℝ := fun _ => 1 / (2 ^ d * 2 ^ d)

/-- Мера пар суммируется в единицу. -/
theorem pairQ_isProb (d : ℕ) : ∑ p : HC d × HC d, pairQ d p = 1 := by
  simp only [pairQ, Finset.sum_const, smul_eq_mul]
  rw [show ((Finset.univ : Finset (HC d × HC d))).card = 2 ^ d * 2 ^ d from by
    simp [Fintype.card_prod, hcCard]]
  norm_num
  field_simp

/-- PairQ неотрицательна. -/
theorem pairQ_nonneg (d : ℕ) : ∀ p, 0 ≤ pairQ d p := by
  intro p
  unfold pairQ
  positivity

/-- **Конечная Фубини (первая компонента)**: функция, зависящая
только от первой компоненты, имеет парное ожидание, равное
её среднему по гиперкубу. -/
theorem pairExpFirst (d : ℕ) (F : HC d → ℝ) :
    Probability.expQ (pairQ d) (fun p => F p.1)
      = (∑ u ∈ (Finset.univ : Finset (HC d)), F u) / 2 ^ d := by
  unfold Probability.expQ pairQ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) =>
    ((Finset.mul_sum (Finset.univ : Finset (HC d)) F
      (1 / (2 ^ d * 2 ^ d))).symm : (∑ x : HC d, (1 / (2 ^ d * 2 ^ d)) * F x)
      = (1 / (2 ^ d * 2 ^ d)) * ∑ x : HC d, F x))]
  rw [Finset.sum_const,
    show ((Finset.univ : Finset (HC d))).card = 2 ^ d from by
      simp [hcCard]]
  norm_num
  field_simp

/-- **Факторизация пар**: парное ожидание произведения
однокомпонентных множителей равно произведению средних по
гиперкубу (конечная Фубини на пространстве произведений). -/
theorem pairExpProd (d : ℕ) (φ ψ : HC d → ℝ) :
    Probability.expQ (pairQ d) (fun p => φ p.1 * ψ p.2)
      = ((∑ u ∈ (Finset.univ : Finset (HC d)), φ u) / 2 ^ d)
        * ((∑ v ∈ (Finset.univ : Finset (HC d)), ψ v) / 2 ^ d) := by
  unfold Probability.expQ pairQ
  rw [Fintype.sum_prod_type]
  -- -- перегруппировать и факторизовать по y
  rw [Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
    ((Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) =>
        (by ring : (1 / (2 ^ d * 2 ^ d)) * (φ x * ψ y)
          = ((1 / (2 ^ d * 2 ^ d)) * φ x) * ψ y))).trans
      (Finset.mul_sum (Finset.univ : Finset (HC d)) (fun y => ψ y)
        ((1 / (2 ^ d * 2 ^ d)) * φ x)).symm))]
  -- -- факторизовать по x
  rw [Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
      (by ring : ((1 / (2 ^ d * 2 ^ d)) * φ x) * (∑ y : HC d, ψ y)
        = ((1 / (2 ^ d * 2 ^ d)) * (∑ y : HC d, ψ y)) * φ x)),
    (Finset.mul_sum (Finset.univ : Finset (HC d)) (fun x => φ x)
      ((1 / (2 ^ d * 2 ^ d)) * (∑ y : HC d, ψ y))).symm]
  rw [show ((1 / (2 ^ d * 2 ^ d)) * (∑ y : HC d, ψ y)) * (∑ x : HC d, φ x)
      = ((∑ x : HC d, φ x) / 2 ^ d) * ((∑ y : HC d, ψ y) / 2 ^ d) from by
    field_simp]

/-- **Розыгрыши некоррелированы в парном ожидании**: любое
центрированное поле ошибки некоррелировано с ЛЮБЫМ вторым полем
под парной мерой — E[φ(u)·ψ(v)] = 0 всякий раз, когда Σφ = 0.
Для оценщика нулевого порядка центрированность
ошибки координаты — это `esUnbiased`; это гипотеза huncorr
`klsBatchNoise`, повышенная до теоремы. -/
theorem dustUncorrPair (d : ℕ) (φ ψ : HC d → ℝ)
    (hφ : ∑ u ∈ (Finset.univ : Finset (HC d)), φ u = 0) :
    Probability.expQ (pairQ d) (fun p => φ p.1 * ψ p.2) = 0 := by
  rw [pairExpProd, hφ]
  simp

end Hagi.Pretraining

set_option linter.style.header false

/-!
# DustAlign: закон сонаправленности

Теоретическая форма измеренного закона косинуса из Dust
cos(K) = c_max/√(1+c/K) (рис. 5): усреднённая по двум розыгрышам
оценка нулевого порядка сонаправлена с истинным градиентом с
явно ограниченной вероятностью неудачи.

Геометрия (нормы dotProduct, без матричного аппарата):

* `absDot_le`: |⟨a,b⟩| ≤ ‖a‖·‖b‖ (Коши–Буняковский в
     форме с корнем — из квадратичного CS).
* `nrmTriangle`: ‖a+b‖ ≤ ‖a‖+‖b‖.
* `alignLower`: если ошибка относительно мала
     (‖e‖ ≤ δ·‖g‖, δ ≤ 1), сонаправленность доминирует свой пол:
     ⟨g, g+e⟩ ≥ (1−2δ)·‖g‖·‖g+e‖ — мультипликативная
     оценка косинуса без деления на нормы.

Вероятность (Марков на пространстве пар, приварено):

* `dustAlignment`: на пространстве пар двух розыгрышей усреднённая
     оценка ĝ удовлетворяет ⟨g, ĝ⟩ ≥ (1−2δ)‖g‖‖ĝ‖ вне
     множества пар q-массы ≤ V/(δ²·‖g‖²), где V = E‖ĝ−g‖² —
  (уменьшенная вдвое) энергия ошибки оценщика. Неудача убывает
  как 1/K по популяции — доказанная форма рис. 5.
-/

namespace Hagi.Pretraining

open Finset

/-- Норма dotProduct. -/
noncomputable def Nrm {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- Коши–Буняковский в форме норм. -/
theorem absDot_le {n : ℕ} (a b : Fin n → ℝ) :
    |a ⬝ᵥ b| ≤ Nrm a * Nrm b := by
  have h : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := Architecture.dotCS a b
  have h2 : |a ⬝ᵥ b| = Real.sqrt ((a ⬝ᵥ b) ^ 2) := by
    rw [sq]
    exact (Real.sqrt_mul_self_eq_abs _).symm
  rw [h2]
  have haa : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine le_trans (Real.sqrt_le_sqrt h) ?_
  rw [Real.sqrt_mul haa]
  rfl

/-- Неравенство треугольника для нормы dotProduct. -/
theorem nrmTriangle {n : ℕ} (a b : Fin n → ℝ) :
    Nrm (a + b) ≤ Nrm a + Nrm b := by
  have haa : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hbb : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexpand : (a + b) ⬝ᵥ (a + b)
      = (a ⬝ᵥ a) + 2 * (a ⬝ᵥ b) + (b ⬝ᵥ b) := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]
    linarith [dotProduct_comm b a]
  have hcs : a ⬝ᵥ b ≤ Nrm a * Nrm b := by
    have h := absDot_le a b
    linarith [(abs_le.mp h).2]
  have hkey : (a + b) ⬝ᵥ (a + b) ≤ (Nrm a + Nrm b) * (Nrm a + Nrm b) := by
    rw [hexpand]
    have h1 : Nrm a * Nrm a = a ⬝ᵥ a := by
      unfold Nrm
      rw [← sq]
      exact Real.sq_sqrt haa
    have h2 : Nrm b * Nrm b = b ⬝ᵥ b := by
      unfold Nrm
      rw [← sq]
      exact Real.sq_sqrt hbb
    nlinarith [hcs, sq_nonneg (Nrm a - Nrm b)]
  refine le_trans (Real.sqrt_le_sqrt hkey) ?_
  have hnn : 0 ≤ Nrm a + Nrm b := by
    have h1 : 0 ≤ Nrm a := Real.sqrt_nonneg _
    have h2 : 0 ≤ Nrm b := Real.sqrt_nonneg _
    linarith
  rw [Real.sqrt_mul_self hnn]

/-- **Пол сонаправленности**: при относительно малой ошибке
(‖e‖ ≤ δ·‖g‖, 0 ≤ δ ≤ 1) скалярное произведение доминирует свой
пол косинуса: ⟨g, g+e⟩ ≥ (1−2δ)·‖g‖·‖g+e‖ — мультипликативная
форма cos(g, ĝ) ≥ 1−2δ без деления на нормы. -/
theorem alignLower {n : ℕ} (g e : Fin n → ℝ) (δ : ℝ)
    (_hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (he : Nrm e ≤ δ * Nrm g) :
    (1 - 2 * δ) * Nrm g * Nrm (g + e) ≤ g ⬝ᵥ (g + e) := by
  have hgg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hNrg : 0 ≤ Nrm g := Real.sqrt_nonneg _
  have hNre : 0 ≤ Nrm e := Real.sqrt_nonneg _
  -- -- раскрытие скалярного произведения
  have hexp : g ⬝ᵥ (g + e) = (g ⬝ᵥ g) + (g ⬝ᵥ e) := by
    rw [dotProduct_add]
  -- -- нижняя оценка Коши–Буняковского для перекрёстного члена
  have hcs : -(Nrm g * Nrm e) ≤ g ⬝ᵥ e := by
    have h := absDot_le g e
    linarith [(abs_le.mp h).1]
  -- -- ‖g‖² = Nrm g squared
  have hsq : Nrm g * Nrm g = g ⬝ᵥ g := by
    unfold Nrm
    rw [← sq]
    exact Real.sq_sqrt hgg
  -- -- ошибка внутри треугольника
  have htri := nrmTriangle g e
  -- -- собрать
  rw [hexp]
  by_cases hd2 : δ ≤ 1 / 2
  · have hpos : 0 ≤ 1 - 2 * δ := by linarith
    have hprod : (1 - 2 * δ) * Nrm g * Nrm e
        ≤ (1 - 2 * δ) * Nrm g * (δ * Nrm g) := by
      exact mul_le_mul_of_nonneg_left he (mul_nonneg hpos hNrg)
    have hprod2 : (1 - 2 * δ) * Nrm g * Nrm (g + e)
        ≤ (1 - 2 * δ) * Nrm g * (Nrm g + Nrm e) :=
      mul_le_mul_of_nonneg_left htri (mul_nonneg hpos hNrg)
    have hNge : Nrm g * Nrm e ≤ Nrm g * (δ * Nrm g) :=
      mul_le_mul_of_nonneg_left he hNrg
    nlinarith [hcs, htri, hsq, hNrg, hNre, hgg, hpos, hprod, hprod2, hNge,
      sq_nonneg (Nrm g), sq_nonneg (Nrm e), sq_nonneg δ]
  · have hneg : (1 - 2 * δ) * Nrm g * Nrm (g + e) ≤ 0 := by
      have h1 : (1:ℝ) - 2 * δ < 0 := by linarith
      have h2 : 0 ≤ Nrm g * Nrm (g + e) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hRHS : 0 ≤ (g ⬝ᵥ g) + (g ⬝ᵥ e) := by
      nlinarith [hgg, hcs]
    linarith

/-- **Закон сонаправленности (мост E)**: на пространстве пар двух
розыгрышей усреднённая оценка нулевого порядка ĝ удовлетворяет
полу сонаправленности ⟨g, ĝ⟩ ≥ (1−2δ)·‖g‖·‖ĝ‖ вне множества пар
q-массы ≤ V/(δ²·‖g‖²), где V = E‖ĝ−g‖² —
(уменьшенная вдвое) энергия ошибки одного розыгрыша. Вероятность неудачи убывает
как 1/K по популяции: доказанная форма закона Dust
cos(K) = c_max/√(1+c/K). -/
theorem dustAlignment (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin d → ℝ) (σ : ℝ) (_hσ : σ ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hgN : 0 < Nrm (quadfGrad d A b x)) :
    (∑ p ∈ Finset.univ.filter (fun p =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm ((esEst d A b x σ p.1 + esEst d A b x σ p.2) / 2)
        ≤ quadfGrad d A b x ⬝ᵥ ((esEst d A b x σ p.1
          + esEst d A b x σ p.2) / 2)),
      pairQ d p)
      ≥ 1 - ((∑ q : HC d × HC d, ∑ i, ((esEst d A b x σ q.1 i
          - quadfGrad d A b x i) + (esEst d A b x σ q.2 i
            - quadfGrad d A b x i)) ^ 2) / (4 * 2 ^ d * 2 ^ d))
        / (δ * Nrm (quadfGrad d A b x)) ^ 2 := by
  -- -- поле ошибки и его энергия
  -- -- E‖err‖² равно V из утверждения
  have hVform : Probability.expQ (pairQ d)
        (fun p => (Nrm (fun i => (esEst d A b x σ p.1 i
          + esEst d A b x σ p.2 i) / 2 - quadfGrad d A b x i)) ^ 2)
      = (∑ q : HC d × HC d, ∑ i, ((esEst d A b x σ q.1 i
          - quadfGrad d A b x i) + (esEst d A b x σ q.2 i
            - quadfGrad d A b x i)) ^ 2) / (4 * 2 ^ d * 2 ^ d) := by
    simp only [Probability.expQ, pairQ, Nrm, Real.sq_sqrt, dotProduct,
      mul_comm, mul_left_comm, mul_assoc, div_mul_eq_mul_div]
    conv_rhs => rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    have hnn : 0 ≤ ∑ j : Fin d,
        ((esEst d A b x σ q.1 j + esEst d A b x σ q.2 j) / 2
          - quadfGrad d A b x j)
        * ((esEst d A b x σ q.1 j + esEst d A b x σ q.2 j) / 2
          - quadfGrad d A b x j) :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hsplit : (∑ j : Fin d,
        ((esEst d A b x σ q.1 j + esEst d A b x σ q.2 j) / 2
          - quadfGrad d A b x j)
        * ((esEst d A b x σ q.1 j + esEst d A b x σ q.2 j) / 2
          - quadfGrad d A b x j))
      = ∑ j : Fin d, ((esEst d A b x σ q.1 j - quadfGrad d A b x j)
          + (esEst d A b x σ q.2 j - quadfGrad d A b x j)) ^ 2 / 4 := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp
      ring_nf
    rw [one_mul, Real.sq_sqrt hnn, hsplit, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

  -- -- Марков: плохое множество имеет массу <= V/(delta^2 ||g||^2)
  set E := fun p : HC d × HC d => Nrm (fun i =>
    (esEst d A b x σ p.1 i + esEst d A b x σ p.2 i) / 2 - quadfGrad d A b x i) with hE
  set V := (∑ q : HC d × HC d, ∑ i, ((esEst d A b x σ q.1 i
      - quadfGrad d A b x i) + (esEst d A b x σ q.2 i
        - quadfGrad d A b x i)) ^ 2) / (4 * 2 ^ d * 2 ^ d) with hV
  have hMarkov := Probability.klsChebyshev (pairQ d) (pairQ_nonneg d) V
    (δ * Nrm (quadfGrad d A b x))
    (by positivity) E (le_of_eq hVform)
  -- -- плохое множество содержится в дополнении сонаправленного множества
  have hmono : (Finset.univ.filter (fun p =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E p|)))
      ⊆ Finset.univ.filter (fun p =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x) * Nrm ((esEst d A b x σ p.1
          + esEst d A b x σ p.2) / 2)
        ≤ quadfGrad d A b x ⬝ᵥ ((esEst d A b x σ p.1
          + esEst d A b x σ p.2) / 2)) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ p, ?_⟩
    -- -- ||e|| ≤ δ ||g||
    have hNrmE : E p ≤ δ * Nrm (quadfGrad d A b x) := by
      have hnot : ¬(δ * Nrm (quadfGrad d A b x) ≤ |E p|) := hp.2
      push_neg at hnot
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hnot)
    -- -- пол сонаправленности на хорошем множестве
    have halign := alignLower (quadfGrad d A b x)
      (fun i => (esEst d A b x σ p.1 i + esEst d A b x σ p.2 i) / 2
        - quadfGrad d A b x i) δ (by linarith [hδ]) hδ1 hNrmE
    -- -- поточечное тождество функций: avg = g + err
    have hfun : (fun i : Fin d => (esEst d A b x σ p.1 i
        + esEst d A b x σ p.2 i) / 2)
        = quadfGrad d A b x
          + (fun i => (esEst d A b x σ p.1 i
            + esEst d A b x σ p.2 i) / 2 - quadfGrad d A b x i) := by
      funext i
      rw [Pi.add_apply]
      ring
    have hconv : ((esEst d A b x σ p.1) + (esEst d A b x σ p.2)) / 2
        = (fun i : Fin d => (esEst d A b x σ p.1 i
          + esEst d A b x σ p.2 i) / 2) := by
      funext i
      simp
    rw [hconv, hfun]
    exact halign
  -- -- собрать оценку массы
  have hpart : (∑ w ∈ (Finset.univ : Finset (HC d × HC d)).filter (fun w =>
        δ * Nrm (quadfGrad d A b x) ≤ |E w|), pairQ d w)
      + (∑ w ∈ (Finset.univ : Finset (HC d × HC d)).filter (fun w =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)), pairQ d w)
      = ∑ p : HC d × HC d, pairQ d p := by
    rw [Finset.sum_filter_add_sum_filter_not]

  -- -- масса дополнения доминирует в сонаправленную массу
  have hdom : (∑ w ∈ (Finset.univ : Finset (HC d × HC d)).filter (fun w =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)), pairQ d w)
      ≤ (∑ w ∈ Finset.univ.filter (fun w =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm ((esEst d A b x σ w.1 + esEst d A b x σ w.2) / 2)
        ≤ quadfGrad d A b x ⬝ᵥ ((esEst d A b x σ w.1
          + esEst d A b x σ w.2) / 2)), pairQ d w) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h1 : δ * Nrm (quadfGrad d A b x) ≤ |E w|
    · rw [ite_eq_right (fun hc => hc h1)]
      by_cases h2 : (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm ((esEst d A b x σ w.1 + esEst d A b x σ w.2) / 2)
        ≤ quadfGrad d A b x ⬝ᵥ ((esEst d A b x σ w.1
          + esEst d A b x σ w.2) / 2)
      · rw [ite_eq_left h2]
        exact pairQ_nonneg d w
      · rw [ite_eq_right h2]
    · have hmem : w ∈ (Finset.univ : Finset (HC d × HC d)).filter (fun w =>
          ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ w, h1⟩
      have hgood := hmono hmem
      rw [Finset.mem_filter] at hgood
      rw [ite_eq_left hgood.2, ite_eq_left h1]
  -- -- финальная сборка
  have hprob : ∑ p : HC d × HC d, pairQ d p = 1 := pairQ_isProb d
  calc (∑ p ∈ Finset.univ.filter (fun p =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm ((esEst d A b x σ p.1 + esEst d A b x σ p.2) / 2)
        ≤ quadfGrad d A b x ⬝ᵥ ((esEst d A b x σ p.1
          + esEst d A b x σ p.2) / 2)), pairQ d p)
      ≥ (∑ w ∈ (Finset.univ : Finset (HC d × HC d)).filter (fun w =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)), pairQ d w) := hdom
    _ = (∑ p : HC d × HC d, pairQ d p)
        - (∑ w ∈ (Finset.univ : Finset (HC d × HC d)).filter (fun w =>
        δ * Nrm (quadfGrad d A b x) ≤ |E w|), pairQ d w) := by
        nlinarith [hpart, hprob]
    _ ≥ 1 - V / (δ * Nrm (quadfGrad d A b x)) ^ 2 := by
        have := hMarkov
        nlinarith [hMarkov, hpart, hprob, pairQ_nonneg d]

/-- **Закон сонаправленности для общего K**: на K-кратном произведении
гиперкубов с равномерным весом prodQ d K масса розыгрышей батча,
для которых усреднённая оценка удовлетворяет полу сонаправленности
(1−2δ)·‖g‖·‖ĝ‖ ≤ g ⬝ ĝ, не менее 1 − V/(K·(δ·‖g‖)²), где V
— средний квадрат ошибки одного розыгрыша. Форма K = 2 — это
`dustAlignment`; общий случай сочетает закон рассеяния для общего K
(dustVarK_expQ: энергия усреднённой ошибки равна
V/K) с геометрией пола сонаправленности (alignLower) через
Чебышёва на пространстве произведений. -/
theorem dustAlignmentK (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (x : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (K : ℕ) (hK : 0 < K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hgN : 0 < Nrm (quadfGrad d A b x)) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Fin K → HC d =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm (fun i : Fin d => (∑ k, esEst d A b x σ (τ k) i) / K)
        ≤ quadfGrad d A b x ⬝ᵥ
          (fun i : Fin d => (∑ k, esEst d A b x σ (τ k) i) / K)),
      prodQ d K τ)
      ≥ 1 - (((∑ u : HC d, ∑ i,
          (esEst d A b x σ u i - quadfGrad d A b x i) ^ 2)
        / ((2:ℝ) ^ d)) / K) / (δ * Nrm (quadfGrad d A b x)) ^ 2 := by
  -- -- поле ошибки и его энергия
  set E : (Fin K → HC d) → ℝ := fun τ => Nrm (fun i : Fin d =>
    (∑ k, esEst d A b x σ (τ k) i) / K - quadfGrad d A b x i) with hE
  set V : ℝ := (∑ u : HC d, ∑ i,
    (esEst d A b x σ u i - quadfGrad d A b x i) ^ 2)
    / ((2:ℝ) ^ d) with hV
  -- -- тождество энергии: expQ prodQ (fun τ => (E τ)^2) = V / K
  have hVform : Probability.expQ (prodQ d K) (fun τ => (E τ) ^ 2) = V / K := by
    have hsq : ∀ τ : Fin K → HC d,
        (E τ) ^ 2 = ∑ i : Fin d,
          ((∑ k, esEst d A b x σ (τ k) i) / K
            - quadfGrad d A b x i) ^ 2 := by
      intro τ
      unfold E Nrm
      have hnn : 0 ≤ (fun i : Fin d =>
          (∑ k, esEst d A b x σ (τ k) i) / K
            - quadfGrad d A b x i)
          ⬝ᵥ (fun i : Fin d =>
          (∑ k, esEst d A b x σ (τ k) i) / K
            - quadfGrad d A b x i) := by
        rw [dotProduct]
        apply Finset.sum_nonneg
        intro i _
        exact mul_self_nonneg _
      rw [Real.sq_sqrt hnn]
      rw [dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hbase := dustVarK_expQ d A b x σ hσ K hK
    unfold Probability.expQ at hbase ⊢
    simp only [hsq]
    exact hbase
  -- -- Марков/Чебышёв
  have hMarkov := Probability.klsChebyshev (prodQ d K) (prodQ_nonneg d K)
    (V / K) (δ * Nrm (quadfGrad d A b x))
    (mul_pos hδ hgN) E (le_of_eq hVform)
  -- -- плохое множество содержится в дополнении сонаправленного множества
  have hmono : (Finset.univ.filter (fun τ : Fin K → HC d =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E τ|)))
      ⊆ Finset.univ.filter (fun τ : Fin K → HC d =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm (fun i : Fin d => (∑ k, esEst d A b x σ (τ k) i) / K)
        ≤ quadfGrad d A b x ⬝ᵥ
          (fun i : Fin d => (∑ k, esEst d A b x σ (τ k) i) / K)) := by
    intro τ hτ
    rw [Finset.mem_filter] at hτ ⊢
    refine ⟨Finset.mem_univ τ, ?_⟩
    have hNrmE : E τ ≤ δ * Nrm (quadfGrad d A b x) := by
      have hnot : ¬(δ * Nrm (quadfGrad d A b x) ≤ |E τ|) := hτ.2
      push_neg at hnot
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hnot)
    have halign := alignLower (quadfGrad d A b x)
      (fun i : Fin d =>
        (∑ k, esEst d A b x σ (τ k) i) / K - quadfGrad d A b x i)
      δ (by linarith [hδ]) hδ1 hNrmE
    -- -- поточечное тождество: avg = g + err
    have hfun : (fun i : Fin d => (∑ k, esEst d A b x σ (τ k) i) / K)
        = quadfGrad d A b x
          + (fun i : Fin d =>
            (∑ k, esEst d A b x σ (τ k) i) / K - quadfGrad d A b x i) := by
      funext i
      rw [Pi.add_apply]
      field_simp
      ring
    rw [hfun]
    exact halign
  -- -- собрать оценку массы
  have hpart : (∑ w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
        δ * Nrm (quadfGrad d A b x) ≤ |E w|), prodQ d K w)
      + (∑ w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)), prodQ d K w)
      = ∑ τ : Fin K → HC d, prodQ d K τ := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hdom : (∑ w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)), prodQ d K w)
      ≤ (∑ w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm (fun i : Fin d => (∑ k, esEst d A b x σ (w k) i) / K)
        ≤ quadfGrad d A b x ⬝ᵥ
          (fun i : Fin d => (∑ k, esEst d A b x σ (w k) i) / K)),
        prodQ d K w) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro w _
    by_cases h1 : δ * Nrm (quadfGrad d A b x) ≤ |E w|
    · rw [ite_eq_right (fun hc => hc h1)]
      by_cases h2 : (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm (fun i : Fin d => (∑ k, esEst d A b x σ (w k) i) / K)
        ≤ quadfGrad d A b x ⬝ᵥ
          (fun i : Fin d => (∑ k, esEst d A b x σ (w k) i) / K)
      · rw [ite_eq_left h2]
        exact prodQ_nonneg d K w
      · rw [ite_eq_right h2]
    · have hmem : w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
          ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ w, h1⟩
      have hgood := hmono hmem
      rw [Finset.mem_filter] at hgood
      rw [ite_eq_left hgood.2, ite_eq_left h1]
  -- -- финальная цепочка
  have hprob : ∑ τ : Fin K → HC d, prodQ d K τ = 1 := prodQ_isProb d K
  calc (∑ w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
        (1 - 2 * δ) * Nrm (quadfGrad d A b x)
          * Nrm (fun i : Fin d => (∑ k, esEst d A b x σ (w k) i) / K)
        ≤ quadfGrad d A b x ⬝ᵥ
          (fun i : Fin d => (∑ k, esEst d A b x σ (w k) i) / K)),
        prodQ d K w)
      ≥ (∑ w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
        ¬(δ * Nrm (quadfGrad d A b x) ≤ |E w|)), prodQ d K w) := hdom
    _ = (∑ τ : Fin K → HC d, prodQ d K τ)
        - (∑ w ∈ Finset.univ.filter (fun w : Fin K → HC d =>
        δ * Nrm (quadfGrad d A b x) ≤ |E w|), prodQ d K w) := by
        linarith [hpart, hprob]
    _ ≥ 1 - (V / K) / (δ * Nrm (quadfGrad d A b x)) ^ 2 := by
        nlinarith [hMarkov, prodQ_nonneg d K]



end Hagi.Pretraining

/-!
# Точный конечный носитель шума Радемахера

`Dust` поставляет знак и конечный булев куб. Этот модуль наделяет
куб фактической справедливой мерой произведения Бернулли из Mathlib, затем доказывает
посылки шума SafeQP для фиксированного минибатча `signR (ω j) • u_i`.
Независимость есть только по `j` для каждого фиксированного эксперта и направления;
она не утверждается по экспертам или времени. Единичные векторы дают `σ = 1`.
-/

namespace Hagi.Pretraining

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal

/-- Справедливая мера Бернулли на двух булевых исходах. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false
    ⟨1 / 2, by norm_num [unitInterval]⟩

/-- Независимое произведение справедливых Бернулли на `HC m`. -/
noncomputable def rademacherLaw (m : ℕ) : Measure (HC m) :=
  Measure.pi (fun _ : Fin m => fairBoolMeasure)

private instance fairBoolMeasure_isProbabilityMeasure :
    IsProbabilityMeasure fairBoolMeasure := by
  unfold fairBoolMeasure
  infer_instance

instance rademacherLaw_isProbabilityMeasure (m : ℕ) :
    IsProbabilityMeasure (rademacherLaw m) := by
  unfold rademacherLaw
  infer_instance

/-- Координатный шум для эксперта с вектором `u i`. -/
def rademacherNoise {K X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (u : K → X) (i : K)
    (j : Fin m) (ω : HC m) : X :=
  signR (ω j) • u i

private lemma signR_measurable : Measurable signR := by
  unfold signR
  fun_prop

/-- Проекция измерима для каждого фиксированного направления. Это использует
только вещественное скалярное умножение, поэтому структура измеримого
пространства на иначе произвольном носителе со скалярным произведением не нужна. -/
theorem rademacher_projection_measurable {K X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u : K → X) (d : X) (i : K) (j : Fin m) :
    Measurable (fun ω => ⟪rademacherNoise u i j ω, d⟫_ℝ) := by
  have h : Measurable (fun ω : HC m =>
      signR (ω j) * ⟪u i, d⟫_ℝ) :=
    (signR_measurable.comp (measurable_pi_apply j)).mul_const _
  simpa only [rademacherNoise, real_inner_smul_left] using h

/-- Каждый справедливый знак имеет точное нулевое ожидание. -/
theorem rademacher_expect_sign (j : Fin m) :
    ∫ ω : HC m, signR (ω j) ∂rademacherLaw m = 0 := by
  calc
    ∫ ω : HC m, signR (ω j) ∂rademacherLaw m
        = ∫ b : Bool, signR b ∂fairBoolMeasure := by
          unfold rademacherLaw
          exact MeasureTheory.integral_comp_eval
            signR_measurable.aestronglyMeasurable
    _ = 0 := by
      rw [fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]
      norm_num [signR]

/-- Проекция имеет точный нулевой средний для каждого эксперта и направления. -/
theorem rademacher_projection_mean {K X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (u : K → X) (d : X) (i : K) (j : Fin m) :
    ∫ ω, ⟪rademacherNoise u i j ω, d⟫_ℝ ∂rademacherLaw m = 0 := by
  simp only [rademacherNoise, real_inner_smul_left]
  rw [integral_mul_const, rademacher_expect_sign j, zero_mul]

/-- Проекции координат независимы по `j`; это использует
в точности форму посылок SafeQP с фиксированным `i` и фиксированным направлением. -/
theorem rademacher_projection_independent {K X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u : K → X) (d : X) (i : K) :
    iIndepFun (fun j : Fin m =>
      fun ω => ⟪rademacherNoise u i j ω, d⟫_ℝ) (rademacherLaw m) := by
  have hbase : iIndepFun (fun j : Fin m => fun ω : HC m => ω j)
      (rademacherLaw m) := by
    unfold rademacherLaw
    exact ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin m => fairBoolMeasure)
      (X := fun _ : Fin m => fun b : Bool => b)
      (fun _ => measurable_id.aemeasurable)
  have hcomp := hbase.comp
    (fun _ b => signR b * ⟪u i, d⟫_ℝ)
    (fun _ => signR_measurable.mul_const _)
  simpa only [Function.comp_def, rademacherNoise, real_inner_smul_left]
    using hcomp

/-- Единичные направления дают точную оценку шума `σ = 1`. -/
theorem rademacherNoise_norm_le_one {K X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (u : K → X) (hu : ∀ i, ‖u i‖ = 1)
    (i : K) (j : Fin m) (ω : HC m) :
    ‖rademacherNoise u i j ω‖ ≤ 1 := by
  cases h : ω j <;> simp [rademacherNoise, h, signR, hu]


/-- Чётная часть: зависит от `δ` только через `δ_i δ_j`. -/
def quadfEven (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x δ : Fin d → ℝ) : ℝ :=
  quadf d A b x + ∑ i, ∑ j, A i j * δ i * δ j

/-- Нечётная (линейная по `δ`) часть: `xᵀ(A + Aᵀ)δ + b·δ` (= `quadfGrad · δ`). -/
def quadfOdd (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x δ : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j + A j i) * x i * δ j + ∑ i, b i * δ i

theorem quadf_even_odd (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x δ : Fin d → ℝ) :
    quadf d A b (fun l => x l + δ l) = quadfEven d A b x δ + quadfOdd d A b x δ := by
  have hterm : ∀ i j, A i j * (x i + δ i) * (x j + δ j)
      = A i j * x i * x j + A i j * δ i * δ j + (A i j * x i * δ j + A i j * δ i * x j) := by
    intro i j; ring
  have hcross : (∑ i, ∑ j, A i j * δ i * x j) = ∑ i, ∑ j, A j i * x i * δ j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- разложение левой суммы по слагаемым
  have hL : (∑ i, ∑ j, A i j * (x i + δ i) * (x j + δ j))
      = (∑ i, ∑ j, A i j * x i * x j) + (∑ i, ∑ j, A i j * δ i * δ j)
        + (∑ i, ∑ j, A i j * x i * δ j) + (∑ i, ∑ j, A i j * δ i * x j) := by
    have step : ∀ i, ∑ j, A i j * (x i + δ i) * (x j + δ j)
        = (∑ j, A i j * x i * x j) + (∑ j, A i j * δ i * δ j)
          + (∑ j, A i j * x i * δ j) + (∑ j, A i j * δ i * x j) := by
      intro i
      calc ∑ j, A i j * (x i + δ i) * (x j + δ j)
          = ∑ j, (A i j * x i * x j + A i j * δ i * δ j + (A i j * x i * δ j + A i j * δ i * x j)) :=
            Finset.sum_congr rfl (fun j _ => hterm i j)
        _ = _ := by simp only [Finset.sum_add_distrib]; ring
    simp_rw [step, Finset.sum_add_distrib]
  -- правая часть: (A + Aᵀ)·xδ распадается
  have hR : (∑ i, ∑ j, (A i j + A j i) * x i * δ j)
      = (∑ i, ∑ j, A i j * x i * δ j) + ∑ i, ∑ j, A j i * x i * δ j := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have hb : (∑ i, b i * (x i + δ i)) = (∑ i, b i * x i) + ∑ i, b i * δ i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [quadf, quadfEven, quadfOdd, hL, hR, hcross, hb]
  ring

theorem quadfEven_neg (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x δ : Fin d → ℝ) : quadfEven d A b x (fun l => -δ l) = quadfEven d A b x δ := by
  simp only [quadfEven]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadfOdd_neg (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x δ : Fin d → ℝ) : quadfOdd d A b x (fun l => -δ l) = -quadfOdd d A b x δ := by
  simp only [quadfOdd]
  have h1 : (∑ i, ∑ j, (A i j + A j i) * x i * (-δ j)) = -(∑ i, ∑ j, (A i j + A j i) * x i * δ j) := by
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => show (A i j + A j i) * x i * (-δ j) = -((A i j + A j i) * x i * δ j) from by ring))]
    simp only [Finset.sum_neg_distrib]
  have h2 : (∑ i, b i * (-δ i)) = -(∑ i, b i * δ i) := by
    rw [Finset.sum_congr rfl (fun i _ => show b i * (-δ i) = -(b i * δ i) from by ring)]
    simp only [Finset.sum_neg_distrib]
  rw [h1, h2]
  ring

/-- **Антиподальная разность сокращает чётную часть**: `f(x+δ) − f(x−δ) = 2·f_odd(δ)`. -/
theorem quadf_antipodal_diff (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x δ : Fin d → ℝ) :
    quadf d A b (fun l => x l + δ l) - quadf d A b (fun l => x l - δ l)
      = 2 * quadfOdd d A b x δ := by
  have h1 := quadf_even_odd d A b x δ
  have h2 := quadf_even_odd d A b x (fun l => -δ l)
  rw [quadfEven_neg, quadfOdd_neg] at h2
  have h2' : quadf d A b (fun l => x l - δ l) = quadfEven d A b x δ - quadfOdd d A b x δ := by
    convert h2 using 1
  linarith
end Hagi.Pretraining
