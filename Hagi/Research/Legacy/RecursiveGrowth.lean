/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Math.Foundations.Ortho
import Hagi.Step.ProjectionDescent
import Hagi.Math.Foundations.Telescope
/-!
Карантин (происхождение): архивный исследовательский код вне сборки по умолчанию; не живой код.

# Постадийная декомпозиция Ляпунова макро-цикла

Каждая стадия Grow → Merge → Joint → Compress оценивается
отдельно: `merge_stage` (энергия слитого ≤ средняя энергия
экспертов, через неотрицательный зазор Дженсена), `joint_stage` (
L-гладкий шаг SafeQP с `eta ≤ 1/L` уменьшает энергию не
менее чем на `eta * ‖d*‖² / 2`), `compress_stage` (тернарное округление
стоит не более `kappa * s / 2`). `macro_step_decrease`
композирует их в одно уменьшение не менее чем на
`G + eta * ‖d*‖² / 2 − kappa * s / 2`; `macro_termination`
превращает уменьшение на шаг ≥ ε в оценку горизонта.

Постадийные гипотезы (гладкость, Липшицева кривизна,
отслеживание слияния) — посылки h_emp_; доказывается именно
декомпозиция.
-/

open Finset Real

namespace Hagi.Unified

/-! ## Сжатие макро-цикла -/

/-- Композиция трёх оценок стадий (каждая h_emp_): макро-шаг
удовлетворяет
`E4 ≤ Emean − (G + eta * dnorm² / 2 − kappa * s / 2)`. -/
theorem macro_step_decrease (_E1 E2 E3 E4 Emean G L eta dnorm inner kappa s dnormq : ℝ)
    (h_emp_merge : E2 ≤ Emean - G) (hgap : 0 ≤ G)
    (hL : 0 < L) (heta : eta ≤ 1 / L) (heta0 : 0 ≤ eta)
    (hdescent : dnorm ^ 2 ≤ inner)
    (h_emp_smooth : E3 ≤ E2 - eta * inner + L * eta ^ 2 * dnorm ^ 2 / 2)
    (hkappa : 0 ≤ kappa) (hs : 0 ≤ s) (hdnq : 0 ≤ dnormq)
    (h_emp_dist : dnormq ≤ 1 / 2)
    (h_emp_lip : E4 - E3 ≤ kappa * s * dnormq) :
    E4 ≤ Emean - (G + eta * dnorm ^ 2 / 2 - kappa * s / 2) := by
  have hm : E2 ≤ Emean := Hagi.Foundations.merge_stage Emean G E2 h_emp_merge hgap
  have hj : E3 ≤ E2 - eta * dnorm ^ 2 / 2 :=
    Hagi.Foundations.joint_stage L eta dnorm inner E3 E2 hL heta heta0 hdescent h_emp_smooth
  have hc : E4 - E3 ≤ kappa * s / 2 :=
    Hagi.Foundations.compress_stage kappa s dnormq E4 E3 hkappa hs hdnq h_emp_dist h_emp_lip
  have hchain : E4 ≤ Emean - eta * dnorm ^ 2 / 2 + kappa * s / 2 := by linarith
  linarith

end Hagi.Unified

namespace Hagi

end Hagi
set_option linter.style.header false

/-!
# Рекурсивный рост: разреженный гейтинг, нуль-пространство Фишера,
возмущение изометрии, аналитические шаги, бюджет спуска SafeQP

* `topk_routing_optimal` (ortho_norm_sq/gating_tail_bound — Foundations/Ortho):
  тождество Парсеваля для ортонормальных коэффициентов; ошибка
маршрутизации равна энергии хвоста `Σ_{i∉s} c i ^ 2`; top-k
множество минимизирует хвост среди k-элементных подмножеств.
* `fisher_nullspace`: шаг в ядре Фишера с
квадратичной оценкой h_emp_ имеет `dL ≤ 0`.
* `unitary_perturb_bound` / `unitary_perturb_metric`:
δ-возмущённая изометрия удовлетворяет `‖Q̃x‖ ≤ (1+δ)‖x‖` и
  `|‖Q̃x‖ − ‖x‖| ≤ δ‖x‖`.
* `optimal_step_*`: гарантированно убывающая квадратичная
функция `g(η) = η·inner − L·dn2·η²/2` максимизируется в
`η* = inner/(L·dn2)` со значением `inner²/(2·L·dn2)`.
* `safeqp_cumulative` / `safeqp_total_descent` /
  `safeqp_eps_critical`: уменьшение на шаг ≥ `η_t·dn_t²/2`
  даёт `Σ η_t·dn_t² ≤ 2(E 0 − Emin)` и оценку числа шагов
  до ε-критичности.
* `gram_cone_inner` / `safeqp_pareto_orthogonality`:
  неотрицательная смесь градиентов неотрицательна на безопасном
  конусе; нулевой шаг SafeQP влечёт точную ортогональность градиента
  смеси каждому безопасному направлению.

Не утверждается: эквивалентность Фаркаша, скорость
Парето-стационарности O(ε) и специализации для ошибок округления.
-/

open Finset Real InnerProductSpace

namespace Hagi.Unified

/-- Если `s` имеет `k` элементов и каждый сохранённый коэффициент
доминирует по квадрату над каждым отброшенным
(`∀ i ∈ s, ∀ j ∉ s, c j ^ 2 ≤ c i ^ 2`), то хвост
`∑ i ∈ sᶜ, c i ^ 2` минимален среди всех k-элементных подмножеств. -/
theorem topk_routing_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (k : ℕ) (s s' : Finset ι)
    (hcard : s.card = k) (hcard' : s'.card = k)
    (htop : ∀ i ∈ s, ∀ j ∉ s, c j ^ 2 ≤ c i ^ 2) :
    ∑ i ∈ sᶜ, c i ^ 2 ≤ ∑ i ∈ s'ᶜ, c i ^ 2 := by
  classical
  -- cardinalities of the exchange parts agree
  have hcc : s.card = s'.card := by rw [hcard, hcard']
  have hcs : (s \ s').card = (s' \ s).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff,
      Finset.inter_comm s s']
    omega
  -- exchange: sum over s' \ s ≤ sum over s \ s'
  have key : ∑ i ∈ s' \ s, c i ^ 2 ≤ ∑ i ∈ s \ s', c i ^ 2 := by
    rcases Finset.eq_empty_or_nonempty (s \ s') with hne | hne
    · -- s \ s' = ∅ ⟹ s = s ∩ s' ⟹ s' \ s = ∅
      have hne' : s' \ s = ∅ := by
        have h0 : (s \ s').card = 0 := by rw [hne]; simp
        have : (s' \ s).card = 0 := by omega
        exact Finset.card_eq_zero.mp this
      rw [hne, hne']
    · obtain ⟨m, hm⟩ := (s \ s').exists_min_image (fun i => c i ^ 2) hne
      have hms : m ∈ s := (Finset.mem_sdiff.1 hm.1).1
      have hle : ∀ j ∈ s' \ s, c j ^ 2 ≤ c m ^ 2 := fun j hj =>
        htop m hms j (Finset.mem_sdiff.1 hj).2
      calc ∑ i ∈ s' \ s, c i ^ 2
          ≤ ∑ i ∈ s' \ s, c m ^ 2 := Finset.sum_le_sum hle
        _ = (s' \ s).card • (c m ^ 2) := Finset.sum_const _
        _ = (s \ s').card • (c m ^ 2) := by rw [hcs]
        _ = ∑ i ∈ s \ s', c m ^ 2 := (Finset.sum_const _).symm
        _ ≤ ∑ i ∈ s \ s', c i ^ 2 := Finset.sum_le_sum hm.2
  -- split off the common intersection and conclude via complements
  have hsdi : s \ (s ∩ s') = s \ s' := by
    ext i; simp [Finset.mem_sdiff]
  have hsdi' : s' \ (s' ∩ s) = s' \ s := by
    ext i; simp [Finset.mem_sdiff]
  have hsub : s ∩ s' ⊆ s := fun _ h => (Finset.mem_inter.1 h).1
  have hsub' : s' ∩ s ⊆ s' := fun _ h => (Finset.mem_inter.1 h).1
  have hd1 := Finset.sum_sdiff (f := fun i => c i ^ 2) hsub
  have hd2 := Finset.sum_sdiff (f := fun i => c i ^ 2) hsub'
  rw [hsdi] at hd1
  rw [hsdi'] at hd2
  -- hd1 : ∑ (s \ s') + ∑ (s ∩ s') = ∑ s ; hd2 analogous
  rw [Finset.inter_comm s s'] at hd1
  rw [Finset.compl_eq_univ_sdiff s, Finset.compl_eq_univ_sdiff s']
  have hu1 := Finset.sum_sdiff (f := fun i => c i ^ 2) (Finset.subset_univ s)
  have hu2 := Finset.sum_sdiff (f := fun i => c i ^ 2) (Finset.subset_univ s')
  linarith

/-! ## Нуль-пространство Фишера — без забывания -/

/-- Если `dL ≤ ⟪dW, F dW⟫` (h_emp_quad) и `F dW = 0`, то
`dL ≤ 0`. -/
theorem fisher_nullspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E →L[ℝ] E) (dW : E) (dL : ℝ)
    (h_emp_quad : dL ≤ inner ℝ dW (F dW))
    (hker : F dW = 0) :
    dL ≤ 0 := by
  rw [hker] at h_emp_quad
  rw [show inner ℝ dW 0 = 0 from by simp] at h_emp_quad
  linarith

/-! ## Возмущение унитарности — оценка Уилкинсона -/

/-- Если `Q` — изометрия, `Qt x = Q x + Err x` и
`‖Err x‖ ≤ d * ‖x‖` для всех `x`, то `‖Qt x‖ ≤ (1 + d) * ‖x‖`. -/
theorem unitary_perturb_bound {E : Type*} [NormedAddCommGroup E]
    (Q Qt Err : E → E) (d : ℝ) (hQ : ∀ x, ‖Q x‖ = ‖x‖)
    (hsum : ∀ x, Qt x = Q x + Err x)
    (hnorm : ∀ x, ‖Err x‖ ≤ d * ‖x‖) (x : E) :
    ‖Qt x‖ ≤ (1 + d) * ‖x‖ := by
  rw [hsum x]
  calc ‖Q x + Err x‖ ≤ ‖Q x‖ + ‖Err x‖ := norm_add_le _ _
    _ = ‖x‖ + ‖Err x‖ := by rw [hQ x]
    _ ≤ ‖x‖ + d * ‖x‖ := by
      have := hnorm x
      linarith
    _ = (1 + d) * ‖x‖ := by ring

/-- При гипотезах `unitary_perturb_bound`:
`|‖Qt x‖ − ‖x‖| ≤ d * ‖x‖`. -/
theorem unitary_perturb_metric {E : Type*} [NormedAddCommGroup E]
    (Q Qt Err : E → E) (d : ℝ) (hQ : ∀ x, ‖Q x‖ = ‖x‖)
    (hsum : ∀ x, Qt x = Q x + Err x)
    (hnorm : ∀ x, ‖Err x‖ ≤ d * ‖x‖) (x : E) :
    |‖Qt x‖ - ‖x‖| ≤ d * ‖x‖ := by
  rw [hsum x]
  have hle : ‖Q x + Err x‖ ≤ ‖x‖ + d * ‖x‖ := by
    calc ‖Q x + Err x‖ ≤ ‖Q x‖ + ‖Err x‖ := norm_add_le _ _
      _ = ‖x‖ + ‖Err x‖ := by rw [hQ x]
      _ ≤ ‖x‖ + d * ‖x‖ := by
        have := hnorm x
        linarith
  have hge : ‖x‖ - d * ‖x‖ ≤ ‖Q x + Err x‖ := by
    calc ‖x‖ - d * ‖x‖ = ‖Q x‖ - d * ‖x‖ := by rw [hQ x]
      _ ≤ ‖Q x‖ - ‖Err x‖ := by
          have := hnorm x
          linarith
      _ ≤ ‖Q x + Err x‖ := by
          have h1 : ‖Q x‖ = ‖(Q x + Err x) + (-Err x)‖ := by
            have hcalc : (Q x + Err x) + (-Err x) = Q x := by abel
            rw [hcalc]
          rw [h1]
          have h2 : ‖(Q x + Err x) + (-Err x)‖ ≤ ‖Q x + Err x‖ + ‖-Err x‖ :=
            norm_add_le _ _
          have h3 : ‖-Err x‖ = ‖Err x‖ := norm_neg _
          linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-! ## Аналитический шаг с учётом кривизны

Гарантированное уменьшение `g(η) = η·inner − L·dn2·η²/2` —
вогнутая квадратичная функция, максимум в `η* = inner/(L·dn2)`.
-/

/-- Для `0 < L` и `0 < dn2` каждый `η'` удовлетворяет
`η' * inner − L * dn2 * η' ^ 2 / 2 ≤ inner ^ 2 / (2 * L * dn2)`;
максимум достигается в `η* = inner / (L * dn2)`
(`optimal_step_value`), и `1 / L ≤ η*` при `dn2 ≤ inner`
(`optimal_step_ge_recip`). -/
theorem optimal_step_unconstrained (L dn2 inner : ℝ)
    (hL : 0 < L) (hdn : 0 < dn2) :
    ∀ η' : ℝ, η' * inner - L * dn2 * η' ^ 2 / 2
      ≤ inner ^ 2 / (2 * L * dn2) := by
  intro η'
  -- completing the square: inner²/(2Ldn2) − g(η') = (L·dn2/2)·(η' − inner/(L·dn2))²
  have hsq : inner ^ 2 / (2 * L * dn2) - (η' * inner - L * dn2 * η' ^ 2 / 2)
      = (L * dn2 / 2) * (η' - inner / (L * dn2)) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ (L * dn2 / 2) * (η' - inner / (L * dn2)) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

theorem optimal_step_value (L dn2 inner : ℝ)
    (hL : 0 < L) (hdn : 0 < dn2) :
    (inner / (L * dn2)) * inner - L * dn2 * (inner / (L * dn2)) ^ 2 / 2
      = inner ^ 2 / (2 * L * dn2) := by
  field_simp
  ring

theorem optimal_step_ge_recip (L dn2 inner : ℝ)
    (hL : 0 < L) (hdn : 0 < dn2) (hin : dn2 ≤ inner) :
    1 / L ≤ inner / (L * dn2) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < L * dn2)]
  have hkey : 1 / L * (L * dn2) = dn2 := by field_simp
  nlinarith [hin]

/-! ## Итерации SafeQP — бюджет спуска

При уменьшении на шаг `E (t+1) ≤ E t − eta t * dn t ^ 2 / 2`
и `E ≥ Emin`: `safeqp_cumulative` телескопируется,
`safeqp_total_descent` даёт
`Σ eta t * dn t ^ 2 ≤ 2 (E 0 − Emin)`, а
`safeqp_eps_critical` ограничивает число шагов с
  `eta t ≥ etamin` и `dn t ^ 2 ≥ eps ^ 2` величиной
`2 (E 0 − Emin) / (etamin * eps ^ 2)`. Связь с
ε-стационарностью Парето не утверждается.
-/

theorem safeqp_cumulative (E eta dn : ℕ → ℝ) (Emin : ℝ)
    (_hE : ∀ t, Emin ≤ E t)
    (hstep : ∀ t, E (t + 1) ≤ E t - eta t * dn t ^ 2 / 2)
    (n : ℕ) :
    (∑ t ∈ Finset.range n, eta t * dn t ^ 2) / 2 + E n ≤ E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := hstep n
    have h2 : (∑ t ∈ Finset.range n, eta t * dn t ^ 2 + eta n * dn n ^ 2) / 2 + E (n + 1)
        ≤ (∑ t ∈ Finset.range n, eta t * dn t ^ 2) / 2 + E n := by linarith
    linarith [ih, h2]

theorem safeqp_total_descent (E eta dn : ℕ → ℝ) (Emin : ℝ)
    (hE : ∀ t, Emin ≤ E t)
    (hstep : ∀ t, E (t + 1) ≤ E t - eta t * dn t ^ 2 / 2)
    (n : ℕ) :
    ∑ t ∈ Finset.range n, eta t * dn t ^ 2 ≤ 2 * (E 0 - Emin) := by
  have hc := safeqp_cumulative E eta dn Emin hE hstep n
  have hEn := hE n
  linarith

theorem safeqp_eps_critical (E eta dn : ℕ → ℝ) (Emin etamin eps : ℝ)
    (hE : ∀ t, Emin ≤ E t)
    (hstep : ∀ t, E (t + 1) ≤ E t - eta t * dn t ^ 2 / 2)
    (hetamin : ∀ t, etamin ≤ eta t) (heps : 0 < eps) (hetamin0 : 0 < etamin)
    (hactive : ∀ t, eps ^ 2 ≤ dn t ^ 2) (n : ℕ) :
    (n : ℝ) ≤ 2 * (E 0 - Emin) / (etamin * eps ^ 2) := by
  have hsum := safeqp_total_descent E eta dn Emin hE hstep n
  have hlb : (n : ℝ) * (etamin * eps ^ 2) ≤ ∑ t ∈ Finset.range n, eta t * dn t ^ 2 := by
    have hterm : ∀ t ∈ Finset.range n, etamin * eps ^ 2 ≤ eta t * dn t ^ 2 := by
      intro t _
      have h1 := hetamin t
      have h2 := hactive t
      nlinarith
    have hmono : ∑ t ∈ Finset.range n, etamin * eps ^ 2 ≤ ∑ t ∈ Finset.range n, eta t * dn t ^ 2 :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmono
    exact hmono
  have hpos : 0 < etamin * eps ^ 2 := by positivity
  have hgoal : (n:ℝ) * (etamin * eps ^ 2) ≤ 2 * (E 0 - Emin) := by linarith
  rw [le_div_iff₀ hpos]
  linarith

/-! ## Связь с Парето (двойственность Грама)

`gram_cone_inner`: неотрицательная смесь градиентов
неотрицательна на безопасном конусе. `safeqp_pareto_orthogonality`:
нулевой шаг SafeQP влечёт точную ортогональность градиента смеси
каждому безопасному направлению. Эквивалентность Фаркаша
и скорость Парето-стационарности O(ε) не утверждаются.
-/

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Если `lam i ≥ 0` и `0 ≤ ⟪g i, d⟫_ℝ` для всех `i`, то
`0 ≤ ⟪∑ i, lam i • g i, d⟫_ℝ`. -/
theorem gram_cone_inner {K : Type} [Fintype K] (g : K → X) (lam : K → ℝ) (d : X)
    (hlam : ∀ i, 0 ≤ lam i) (hsafe : ∀ i, 0 ≤ ⟪g i, d⟫_ℝ) :
    0 ≤ ⟪∑ i, lam i • g i, d⟫_ℝ := by
  rw [real_inner_comm, inner_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [real_inner_smul_right, real_inner_comm]
  exact mul_nonneg (hlam i) (hsafe i)

/-- Если 0 минимизирует расстояние до `g0` по выпуклому
безопасному конусу, на котором каждый градиент `g i` неотрицателен,
`g0` — неотрицательная смесь `∑ w i • g i`, а `d` безопасен, то
`⟪g0, d⟫_ℝ = 0`. -/
theorem safeqp_pareto_orthogonality {K : Type} [Fintype K]
    (C : Set X) (hconv : Convex ℝ C) (g : K → X) (w : K → ℝ) (g0 : X)
    (hw : ∀ i, 0 ≤ w i)
    (hC0 : (0:X) ∈ C)
    (h0min : ∀ d ∈ C, dist (0:X) g0 ≤ dist d g0)
    (hmix : g0 = ∑ i, w i • g i)
    (hsafecone : ∀ d ∈ C, ∀ i, 0 ≤ ⟪g i, d⟫_ℝ)
    (d : X) (hd : d ∈ C) :
    ⟪g0, d⟫_ℝ = 0 := by
  have hvi := Hagi.min_dist_to_vi C hconv g0 0 hC0 h0min d hd
  rw [show g0 - (0:X) = g0 by simp, show d - (0:X) = d by simp] at hvi
  have hge : 0 ≤ ⟪g0, d⟫_ℝ := by
    rw [hmix]
    exact gram_cone_inner g w d hw (hsafecone d hd)
  exact le_antisymm hvi hge

end Hagi.Unified

