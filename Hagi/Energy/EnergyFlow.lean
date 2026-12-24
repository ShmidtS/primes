/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Math.Info.InfoCore
import Hagi.Energy.PairwiseCategorical
import Hagi.Energy.EnergyCoordinateStep


/-!
# Непрерывный поток CRAM: алгебраическое тождество Ляпунова, заданная траектория

Непрерывная часть (CRAM / arXiv:2611.17309), разбитая по приложению на (1) алгебраические
тождества и (2) теорему монотонности для ЗАДАННОЙ ТРАЕКТОРИИ — сознательно без какого-либо
API существования решений ОДУ.

Алгебраический слой:

* `quadraticVar` — дисперсионная форма `uᵀ(diag p − ppᵀ)u = Σ p u² − (Σ p u)²`
  квадратичной формы гессиана logsumexp (БЕЗ тяжёлой техники гессианов).
* `quadraticVar_eq` — `= Σ p (u − Σ p u)²` (тождество дисперсии).
* `quadraticVar_nonneg` — `≥ 0` для векторов вероятностей (PSD).
* `quadraticVar_const` — постоянное `u` есть нулевое направление (`H1 = 0`,
  замечание о калибровке: постоянная калибровки в ячейке невидима для потока).
* `softmax_legendre_identity` — `vᵀp − β⁻¹ log Σ e^{βv} = β⁻¹ Σ p log p`.
* `logsumexp_grad_along_dir` — градиент logsumexp ЕСТЬ `p`: производная
  `β⁻¹ log Σ e^{β(v + s·u)}` по s в точке `s = 0` равна.
  `Σ softDef(βv)·u`.
* `soft_curve_deriv` — `ṗ_a = β·p_a·(u'_a − Σ p_b u'_b)` вдоль
  дифференцируемой кривой (softmax-образ скорости).

Слой траектории:

* `localMeanField` — поле в пространстве убеждений `B_i(a) +
  Σ_{j≠i} Σ_b K_ij(a,b)·p_j(b)`.
* `cram_energy_hasDerivAt` — (E2c ГЛАВНОЕ) производная вдоль ЗАДАННОЙ ТРАЕКТОРИИ:
  при фиксированных `β > 0`, `τ > 0`, симметричном `K` и дифференцируемой кривой
  `v(t)`, скорость `u(t)` которой удовлетворяет ОДУ CRAM
  `u = −(1/τ)·(v + localMeanField p)` поточечно (`p = softDef(βv)` в
  каждой ячейке), свободная энергия `E(s) = meanFieldFreeEnergy β B K (softDef(βv(s)))`
  имеет в точке `t` производную `−τβ·Σ_i Var_{p_i}(u_i)`.
* `cram_continuous_energy_nonincreasing` — следствие: эта производная
  `≤ 0`. Имя утверждает лишь НЕВОЗРАСТАНИЕ вдоль ЗАДАННОЙ траектории —
  без сходимости, без аттрактивности, без существования решения ОДУ.

## Честные границы

Посылки явные и минимальные: фиксированное `θ` (B, K), фиксированные ограничители
(здесь отсутствуют — нет ограниченных ячеек), фиксированные `β > 0`, `τ > 0`, симметричное `K`
(CRAM `W = sym(K)`), покомпонентная дифференцируемость в точке
и поточечное соотношение ОДУ. Дискретные шаги Эйлера этого потока НЕ
охвачены (оговорка самой статьи) — безопасный дискретный сертификат:
`Hagi.Energy.coordinate_kl_identity`. Нулевое направление калибровки
(`quadraticVar_const`) — причина того, что постоянные лог-разделения по ячейкам
сокращаются в доказательстве (след `GaugeQuotient`, рамка E4+).
-/

namespace Hagi.Energy

open Hagi.Prelude (softDef softDef_pos softDef_sum_one)

section Algebraic

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Дисперсионная форма квадратичной формы гессиана logsumexp:
`uᵀ(diag p − ppᵀ)u = Σ p u² − (Σ p u)²`. -/
def quadraticVar (p u : α → ℝ) : ℝ :=
  (∑ a, p a * u a * u a) - (∑ a, p a * u a) ^ 2

omit [Nonempty α] in
/-- Тождество дисперсии: квадратичная форма есть Σ квадратов отклонений
от среднего по `p`. -/
theorem quadraticVar_eq (p u : α → ℝ) (hsum : ∑ a, p a = 1) :
    quadraticVar p u = ∑ a, p a * (u a - ∑ b, p b * u b) ^ 2 := by
  have key : ∀ a, p a * (u a - ∑ b, p b * u b) ^ 2
      = p a * u a * u a - (2 * (p a * u a)) * (∑ b, p b * u b)
        + p a * ((∑ b, p b * u b) * (∑ b, p b * u b)) := fun a => by ring
  have e2 : (∑ a, (2 * (p a * u a)) * (∑ b, p b * u b))
      = 2 * (∑ a, p a * u a) * (∑ b, p b * u b) := by
    rw [sum_mul_right_eq]
    congr 1
    rw [Finset.mul_sum]
  have e3 : (∑ a, p a * ((∑ b, p b * u b) * (∑ b, p b * u b)))
      = (∑ a, p a * u a) * (∑ b, p b * u b) := by
    rw [sum_mul_right_eq, hsum, one_mul]
  rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, e2, e3]
  unfold quadraticVar
  ring

omit [Nonempty α] in
omit [Nonempty α] in
/-- PSD в дисперсионной форме: неотрицательность для векторов вероятностей. -/
theorem quadraticVar_nonneg (p u : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) : 0 ≤ quadraticVar p u := by
  rw [quadraticVar_eq p u hsum]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _)

omit [Nonempty α] in
omit [Nonempty α] in
/-- Калибровка: постоянное направление есть нулевое направление (`H1 = 0`). -/
theorem quadraticVar_const (p : α → ℝ) (hsum : ∑ a, p a = 1) (c : ℝ) :
    quadraticVar p (fun _ => c) = 0 := by
  rw [quadraticVar]
  have h1 : (∑ a, p a * c * c) = c * c := by
    rw [sum_mul_right_eq, sum_mul_right_eq, hsum, one_mul]
  have h2 : (∑ a, p a * c) = c := by
    rw [sum_mul_right_eq, hsum, one_mul]
  rw [h1, h2]
  ring

/-- Тождество Лежандра для softmax:
`vᵀp − β⁻¹ log Σ e^{βv} = β⁻¹ Σ p log p` при `p = softDef(βv)`
(двойственный зазор энтропийно-регуляризованной линейной задачи). -/
theorem softmax_legendre_identity (β : ℝ) (hβ : β ≠ 0) (v : α → ℝ) :
    (∑ a, softDef (fun b => β * v b) a * v a)
      - (1 / β) * Real.log (∑ a, Real.exp (β * v a))
      = (1 / β) * (∑ a, softDef (fun b => β * v b) a
          * Real.log (softDef (fun b => β * v b) a)) := by
  have hlog : ∀ a, Real.log (softDef (fun b => β * v b) a) = β * v a
      - Real.log (∑ b, Real.exp (β * v b)) :=
    fun a => log_softDef (fun b => β * v b) a
  have hsum : ∑ a, softDef (fun b => β * v b) a = 1 := softDef_sum_one _
  have hterm : ∀ a, softDef (fun b => β * v b) a
      * Real.log (softDef (fun b => β * v b) a)
      = softDef (fun b => β * v b) a * v a * β
          - softDef (fun b => β * v b) a
            * Real.log (∑ b, Real.exp (β * v b)) := by
    intro a; rw [hlog a]; ring
  conv_rhs => rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  rw [Finset.sum_sub_distrib]
  have hL : (∑ a, softDef (fun b => β * v b) a
      * Real.log (∑ b, Real.exp (β * v b)))
      = Real.log (∑ b, Real.exp (β * v b)) := by
    rw [sum_mul_right_eq, hsum, one_mul]
  rw [hL, sum_mul_right_eq]
  field_simp

/-- Градиент logsumexp ЕСТЬ `p` (направленная форма): производная
`s ↦ β⁻¹·log Σ exp(β·(v + s·u))` в точке `s = 0` равна `Σ softDef(βv)·u`. -/
theorem logsumexp_grad_along_dir (β : ℝ) (hβ : β ≠ 0) (v u : α → ℝ) :
    HasDerivAt (fun s : ℝ => (1 / β) * Real.log (∑ a, Real.exp (β * (v a + s * u a))))
      (∑ a, softDef (fun b => β * v b) a * u a) 0 := by
  have hstep : ∀ a : α, HasDerivAt (fun s : ℝ => β * (v a + s * u a)) (β * u a) 0 := by
    intro a
    exact (((hasDerivAt_id 0).mul_const (u a)).const_add (v a)).const_mul β
      |>.congr_deriv (by ring)
  have hdN : HasDerivAt (fun s : ℝ => ∑ a, Real.exp (β * (v a + s * u a)))
      (∑ a, Real.exp (β * v a) * (β * u a)) 0 :=
    HasDerivAt.fun_sum fun a _ =>
      ((hstep a).exp).congr_deriv (by rw [zero_mul, add_zero])
  have hZpos : 0 < ∑ a, Real.exp (β * v a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ0 : (∑ a, Real.exp (β * (v a + 0 * u a))) = (∑ a, Real.exp (β * v a)) := by
    simp only [zero_mul, add_zero]
  refine (((hdN.log (by
      simp only [zero_mul, add_zero]
      exact ne_of_gt hZpos)).const_mul (1 / β)).congr_deriv ?_)
  have hR : (∑ a, softDef (fun b => β * v b) a * u a)
      = (∑ a, Real.exp (β * v a) * u a) / (∑ a, Real.exp (β * v a)) := by
    rw [Finset.sum_congr rfl (fun a _ => by
      rw [softDef, div_mul_eq_mul_div]), Finset.sum_div]
  show (1 / β) * ((∑ a, Real.exp (β * v a) * (β * u a))
      / (∑ a, Real.exp (β * (v a + 0 * u a))))
      = (∑ a, softDef (fun b => β * v b) a * u a)
  rw [hZ0, show (∑ a, Real.exp (β * v a) * (β * u a))
      = β * (∑ a, Real.exp (β * v a) * u a) from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring, hR]
  field_simp

/-- Softmax-образ скорости:
`ṗ_a = β·p_a·(u'_a − Σ_b p_b·u'_b)` вдоль дифференцируемой кривой. -/
theorem soft_curve_deriv (β : ℝ) (w : ℝ → α → ℝ) (w' : ℝ → α → ℝ) (t : ℝ)
    (hw : ∀ a, HasDerivAt (w · a) (w' t a) t) (a : α) :
    HasDerivAt (fun s => softDef (fun b => β * w s b) a)
      (β * (softDef (fun b => β * w t b) a
        * (w' t a - ∑ b, softDef (fun c => β * w t c) b * w' t b))) t := by
  have hdN : HasDerivAt (fun s => ∑ b, Real.exp (β * w s b))
      (∑ b, Real.exp (β * w t b) * (β * w' t b)) t :=
    HasDerivAt.fun_sum fun b _ => ((hw b).const_mul β).exp
  have hZpos : 0 < ∑ b, Real.exp (β * w t b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ : (∑ b, Real.exp (β * w t b)) ≠ 0 := ne_of_gt hZpos
  have hde : HasDerivAt (fun s => Real.exp (β * w s a))
      (Real.exp (β * w t a) * (β * w' t a)) t := ((hw a).const_mul β).exp
  have hsd : (∑ b, softDef (fun c => β * w t c) b * w' t b)
      = (∑ b, Real.exp (β * w t b) * w' t b)
        / (∑ b, Real.exp (β * w t b)) := by
    rw [Finset.sum_congr rfl (fun b _ => by
      rw [softDef, div_mul_eq_mul_div]), Finset.sum_div]
  refine (hde.div hdN hZ).congr_deriv ?_
  rw [hsd, softDef,
    Finset.sum_congr rfl (fun x _ => (by ring :
      Real.exp (β * w t x) * (β * w' t x) = β * (Real.exp (β * w t x) * w' t x))),
    ← Finset.mul_sum Finset.univ (fun x => Real.exp (β * w t x) * w' t x) β]
  field_simp

end Algebraic

section Flow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

/-- Среднее поле в пространстве убеждений в ячейке `i`, значение `a`:
`B_i(a) + Σ_{j≠i} Σ_b K_ij(a,b)·p_j(b)`. -/
noncomputable def localMeanField (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (p : ι → (α → ℝ)) (i : ι) (a : α) : ℝ :=
  B i a + ∑ j ∈ Finset.univ \ {i}, ∑ b, K i j a b * p j b

end Flow

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

/-- Перестановочность внедиагональной двойной суммы (вспомогательное для
симметризации попарной производной): перестановка двух индексов суммы по
упорядоченным парам оставляет её инвариантной. -/
theorem sum_offdiag_comm (f : ι → ι → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ \ {i}, f i j)
      = (∑ i, ∑ j ∈ Finset.univ \ {i}, f j i) := by
  classical
  have e1 : ∀ (g : ι → ℝ) (i : ι),
      (∑ j ∈ Finset.univ \ {i}, g j)
        = (∑ j ∈ Finset.univ, if j = i then (0:ℝ) else g j) := by
    intro g i
    have step1 : (∑ j ∈ Finset.univ \ {i}, g j)
        = (∑ j ∈ Finset.univ \ {i}, if j = i then (0:ℝ) else g j) :=
      Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
        simp [hj.2]
    rw [step1]
    refine Finset.sum_subset (Finset.subset_univ (Finset.univ \ {i})) ?_
    intro x _ hx
    simp only [Finset.mem_sdiff, Finset.notMem_singleton] at hx
    rw [ite_eq_left (by
      refine Decidable.byContradiction fun hne => hx ?_
      exact ⟨Finset.mem_univ x, hne⟩)]
  rw [Finset.sum_congr rfl fun i _ => e1 (f i) i]
  conv_rhs => rw [Finset.sum_congr rfl fun i _ => e1 (fun j => f j i) i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Полная перестановка индексов двойной суммы (значения): `∑ a ∑ b, g a b = ∑ a ∑ b, g b a`. -/
theorem sum_swap (g : α → α → ℝ) : (∑ a, ∑ b, g a b) = (∑ a, ∑ b, g b a) := by
  rw [Finset.sum_comm]

omit [DecidableEq α] in
/-- Производная `x ↦ x·log x` вдоль дифференцируемой положительной кривой. -/
theorem xlog_deriv (x x' : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (x' t) t) (hpos : 0 < x t) :
    HasDerivAt (fun s => x s * Real.log (x s))
      ((Real.log (x t) + 1) * x' t) t := by
  have hl : HasDerivAt (fun s => Real.log (x s)) (x' t / x t) t :=
    hx.log (ne_of_gt hpos)
  refine hx.mul hl |>.congr_deriv ?_
  field_simp

omit [DecidableEq α] in
/-- Тождество суммы отклонений: `∑ p·(u − ∑ p u)·u = quadraticVar p u` для
вектора вероятностей `p` (мост дрейф/дисперсия в ячейке). -/
theorem sum_dev_mul (p u : α → ℝ) (_hsum : ∑ a, p a = 1) :
    (∑ a, p a * (u a - ∑ b, p b * u b) * u a) = quadraticVar p u := by
  have key : ∀ a, p a * (u a - ∑ b, p b * u b) * u a
      = p a * (u a * u a) - (∑ b, p b * u b) * (p a * u a) := fun a => by ring
  rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_sub_distrib]
  show (∑ x, p x * (u x * u x)) - ∑ x, (∑ b, p b * u b) * (p x * u x)
      = (∑ a, p a * u a * u a) - (∑ a, p a * u a) ^ 2
  have e : (∑ a, p a * u a) ^ 2
      = ∑ x, (∑ b, p b * u b) * (p x * u x) := by
    rw [pow_two, Finset.mul_sum]
  rw [e]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- (E2c ГЛАВНОЕ) производная вдоль ЗАДАННОЙ ТРАЕКТОРИИ: при фиксированных `β > 0`, `τ > 0`,
симметричном `K` (CRAM `W = sym(K)`) и кривой `v`, дифференцируемой в `t`,
со скоростью `u t`, удовлетворяющей поточечному ОДУ CRAM
`u = −(1/τ)·(v + localMeanField p)`, `p = softDef(βv)` в каждой ячейке, энергия среднего поля
вдоль траектории имеет производную
`−τβ·∑ᵢ Var_{pᵢ}(uᵢ)`. Существование решения ОДУ не утверждается: траектория и её
скорость ЗАДАНЫ. -/
theorem cram_energy_hasDerivAt
    (β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ)
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a)
    (v : ℝ → ι → α → ℝ) (u : ℝ → ι → α → ℝ) (t : ℝ)
    (hv : ∀ i a, HasDerivAt (fun s => v s i a) (u t i a) t)
    (hode : ∀ i a, u t i a = -(1 / τ) * (v t i a
      + localMeanField B K (fun i => softDef (fun a => β * v t i a)) i a)) :
    HasDerivAt (fun s => meanFieldFreeEnergy β B K
        (fun i => softDef (fun a => β * v s i a)))
      (-(τ * β) * ∑ i, quadraticVar (softDef (fun a => β * v t i a))
        (fun a => u t i a)) t := by
  classical
  -- notation
  set P : ℝ → ι → α → ℝ := fun s i => softDef (fun a => β * v s i a) with hP
  set dp : ι → α → ℝ := fun i a => β * (P t i a
    * (u t i a - ∑ b, P t i b * u t i b)) with hdp
  -- производная убеждения-распределения softmax (по ячейкам)
  have hdP : ∀ i a, HasDerivAt (fun s => P s i a) (dp i a) t := by
    intro i a
    have h := soft_curve_deriv β (fun s => v s i) (fun s => u s i) t
      (fun b => hv i b) a
    rw [hP]
    exact h
  -- entropy part
  have hdEnt : HasDerivAt (fun s => ∑ i, ∑ a, P s i a * Real.log (P s i a))
      (∑ i, ∑ a, (Real.log (P t i a) + 1) * dp i a) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => ?_
    exact xlog_deriv (fun s => P s i a) (fun _ => dp i a) t (hdP i a)
      (softDef_pos _ a)
  -- unary part
  have hdUn : HasDerivAt (fun s => ∑ i, ∑ a, B i a * P s i a)
      (∑ i, ∑ a, B i a * dp i a) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => ?_
    exact ((hdP i a).const_mul (B i a)) |>.congr_deriv (by ring)
  -- pairwise part
  have hdPair : HasDerivAt (fun s => ∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
        K i j a b * (P s i a * P s j b))
      (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
        K i j a b * (dp i a * P t j b + P t i a * dp j b)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum
      (fun j _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_)
    have h1 : HasDerivAt (fun s => P s i a) (dp i a) t := hdP i a
    have h2 : HasDerivAt (fun s => P s j b) (dp j b) t := hdP j b
    exact (h1.mul h2).const_mul (K i j a b) |>.congr_deriv (by ring)
  -- total
  have hTot : HasDerivAt (fun s => meanFieldFreeEnergy β B K
        (fun i => softDef (fun a => β * v s i a)))
      ((1 / β) * (∑ i, ∑ a, (Real.log (P t i a) + 1) * dp i a)
        + (∑ i, ∑ a, B i a * dp i a)
        + (1 / 2) * (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
            K i j a b * (dp i a * P t j b + P t i a * dp j b))) t := by
    have h1 := (hdEnt.const_mul (1 / β)).add hdUn
    have h2 := h1.add (hdPair.const_mul (1 / 2))
    exact h2
  refine hTot.congr_deriv ?_
  -- collapse: D = -τβ · ∑ᵢ Var_{Pᵢ}(uᵢ)
  set Ub : ι → ℝ := fun i => ∑ b, P t i b * u t i b with hUb
  set MFp : ι → α → ℝ := fun i a =>
    ∑ j ∈ Finset.univ \ {i}, ∑ b, K i j a b * P t j b with hMFp
  set ci : ι → ℝ := fun i => 1 / β
    - (1 / β) * Real.log (∑ b, Real.exp (β * v t i b)) with hci
  -- (P1) транспонированная половина попарной производной равна прямой половине
  have hA2eqA1 : (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
        K i j a b * (P t i a * dp j b))
      = (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
          K i j a b * (dp i a * P t j b)) := by
    rw [sum_offdiag_comm (fun i j => ∑ a, ∑ b,
      K i j a b * (P t i a * dp j b))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sum_swap (fun a b => K j i a b * (P t j a * dp i b))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hK j i b a]
    ring
  -- (P2) свёрнутая попарная производная равна dp · MFp
  have hPairColl : (1 / 2) * (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
        K i j a b * (dp i a * P t j b + P t i a * dp j b))
      = (∑ i, ∑ a, dp i a * MFp i a) := by
    have hsplit : (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
        K i j a b * (dp i a * P t j b + P t i a * dp j b))
      = (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (dp i a * P t j b))
        + (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
            K i j a b * (P t i a * dp j b)) := by
      have hd : ∀ (i j a b), K i j a b * (dp i a * P t j b + P t i a * dp j b)
          = K i j a b * (dp i a * P t j b) + K i j a b * (P t i a * dp j b) := by
        intro i j a b; ring
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          hd i j a b]
      simp only [Finset.sum_add_distrib]
    rw [hsplit, hA2eqA1]
    have halve : ∀ x : ℝ, (1 / 2) * (x + x) = x := fun x => by ring
    rw [halve]
    have hre : (∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
          K i j a b * (dp i a * P t j b))
        = (∑ i, ∑ a, dp i a * MFp i a) := by
      rw [hMFp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : ∀ j ∈ Finset.univ \ {i},
          (∑ b, K i j a b * (dp i a * P t j b))
            = dp i a * (∑ b, K i j a b * P t j b) := by
        intro j _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [Finset.sum_congr rfl (fun j hj => hc j hj), ← Finset.mul_sum]
    rw [hre]
  -- (P3) энтропия+калибровка: (1/β)·(log P + 1) = v + ci
  have hlog : ∀ i a, (1 / β) * (Real.log (P t i a) + 1)
      = v t i a + ci i := by
    intro i a
    have hz : Real.log (P t i a) = β * v t i a
        - Real.log (∑ b, Real.exp (β * v t i b)) := by
      show Real.log (softDef (fun a => β * v t i a) a) = _
      exact log_softDef (fun a => β * v t i a) a
    rw [hci, hz]
    field_simp
    ring
  -- (P4) total: D = ∑ᵢₐ dp·(v + MF + ci)
  have hD1 : (1 / β) * (∑ i, ∑ a, (Real.log (P t i a) + 1) * dp i a)
      = ∑ i, ∑ a, dp i a * (v t i a + ci i) := by
    have h3 : ∀ i a, (Real.log (P t i a) + 1) = β * (v t i a + ci i) := by
      intro i a
      rw [← hlog i a]
      field_simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h3 i a]
    field_simp
  -- (P5) ODE: v + MF = -τ·u
  have hODE : ∀ i a, v t i a
      + localMeanField B K (fun i => P t i) i a = -(τ * u t i a) := by
    intro i a
    show v t i a
        + localMeanField B K (fun i => softDef (fun a => β * v t i a)) i a
          = -(τ * u t i a)
    rw [hode i a]
    field_simp
  -- (P6) поглощение среднего по ячейкам: ∑ₐ P·(u − Ub) = 0
  have hAbs : ∀ i, (∑ a, P t i a * (u t i a - Ub i)) = 0 := by
    intro i
    have hsum : ∑ a, P t i a = 1 := softDef_sum_one (fun a => β * v t i a)
    rw [hUb]
    have expand : (∑ a, P t i a * (u t i a - ∑ b, P t i b * u t i b))
        = (∑ a, P t i a * u t i a)
          - (∑ b, P t i b * u t i b) * (∑ a, P t i a) := by
      have he : ∀ a, P t i a * (u t i a - ∑ b, P t i b * u t i b)
          = P t i a * u t i a - P t i a * (∑ b, P t i b * u t i b) := fun a => by ring
      rw [Finset.sum_congr rfl (fun a _ => he a), Finset.sum_sub_distrib,
        Finset.mul_sum]
      ring
    rw [expand, hsum, mul_one, sub_self]
  -- (P7) калибровочная часть исчезает: ∑ᵢₐ dp·ci = 0
  have hGauge : (∑ i, ∑ a, dp i a * ci i) = 0 := by
    have hterm : ∀ i a, dp i a * ci i
        = (P t i a * (u t i a - Ub i)) * (β * ci i) := by
      intro i a
      rw [hdp, hUb]
      ring
    have h1 : (∑ i, ∑ a, dp i a * ci i)
        = (∑ i, ∑ a, (P t i a * (u t i a - Ub i)) * (β * ci i)) := by
      simp only [hterm]
    have h2 : (∑ i, ∑ a, (P t i a * (u t i a - Ub i)) * (β * ci i))
        = (∑ i, β * ci i * (∑ a, P t i a * (u t i a - Ub i))) := by
      simp only [Hagi.Energy.sum_mul_right_eq]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    simp only [hAbs, mul_zero, Finset.sum_const_zero]
  -- (P8) дрейфовая часть — это сумма дисперсий
  have hDrift : (∑ i, ∑ a, dp i a * u t i a)
      = β * (∑ i, quadraticVar (P t i) (fun a => u t i a)) := by
    have hterm : ∀ i a, dp i a * u t i a
        = β * (P t i a * (u t i a - Ub i) * u t i a) := by
      intro i a
      rw [hdp, hUb]
      ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      hterm i a]
    have hstep : (∑ i, ∑ a, β * (P t i a * (u t i a - Ub i) * u t i a))
        = β * ∑ i, (∑ a, P t i a * (u t i a - Ub i) * u t i a) := by
      have hg : ∀ i, (∑ a, β * (P t i a * (u t i a - Ub i) * u t i a))
          = β * (∑ a, P t i a * (u t i a - Ub i) * u t i a) := by
        intro i
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => hg i, Finset.mul_sum]
    rw [hstep]
    exact congrArg (fun x => β * x) (Finset.sum_congr rfl fun i _ =>
      sum_dev_mul (P t i) (fun a => u t i a)
        (softDef_sum_one (fun a => β * v t i a)))
  -- (P9) определение среднего поля: localMeanField = B + MFp
  have hMFdef : ∀ i a, localMeanField B K (fun i => P t i) i a
      = B i a + MFp i a := by
    intro i a
    rw [localMeanField, hMFp]
  -- (P10) assemble
  have hsplit3 : (∑ i, ∑ a, dp i a * (v t i a + ci i))
        + (∑ i, ∑ a, B i a * dp i a)
        + (∑ i, ∑ a, dp i a * MFp i a)
      = ∑ i, ∑ a, dp i a * (v t i a
          + localMeanField B K (fun i => P t i) i a + ci i) := by
    have hterm : ∀ i a, dp i a * (v t i a + ci i) + B i a * dp i a
        + dp i a * MFp i a
        = dp i a * (v t i a
            + localMeanField B K (fun i => P t i) i a + ci i) := by
      intro i a
      rw [hMFdef i a]
      ring
    rw [show (∑ i, ∑ a, dp i a * (v t i a + ci i))
            + (∑ i, ∑ a, B i a * dp i a)
            + (∑ i, ∑ a, dp i a * MFp i a)
        = ∑ i, ∑ a, (dp i a * (v t i a + ci i) + B i a * dp i a
            + dp i a * MFp i a) from by
        simp only [← Finset.sum_add_distrib]]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun a _ => hterm i a
  -- финальное числовое тождество
  have hODErep : (∑ i, ∑ a, dp i a * (v t i a
        + localMeanField B K (fun i => P t i) i a + ci i))
      = -(τ * β) * ∑ i, quadraticVar (P t i) (fun a => u t i a) := by
    have hpre : (∑ i, ∑ a, dp i a * (v t i a
          + localMeanField B K (fun i => P t i) i a + ci i))
        = ∑ i, ∑ a, dp i a * (-(τ * u t i a) + ci i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hODE i a]
    have hsplit4 : (∑ i, ∑ a, dp i a * (-(τ * u t i a) + ci i))
      = -(τ * (∑ i, ∑ a, dp i a * u t i a)) + (∑ i, ∑ a, dp i a * ci i) := by
      have hstep1 : (∑ i, ∑ a, dp i a * (-(τ * u t i a) + ci i))
          = (∑ i, ∑ a, dp i a * (-(τ * u t i a))) + (∑ i, ∑ a, dp i a * ci i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hca : ∀ a, dp i a * (-(τ * u t i a) + ci i)
            = dp i a * -(τ * u t i a) + dp i a * ci i := fun a => by ring
        rw [Finset.sum_congr rfl (fun a ha => hca a), Finset.sum_add_distrib]
      have hstep2 : (∑ i, ∑ a, dp i a * (-(τ * u t i a)))
          = -(τ * (∑ i, ∑ a, dp i a * u t i a)) := by
        have hterm : ∀ i, (∑ a, dp i a * (-(τ * u t i a)))
            = -τ * (∑ a, dp i a * u t i a) := by
          intro i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        simp only [Finset.mul_sum]
        simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hstep1, hstep2]
    rw [hpre, hsplit4, hDrift, hGauge]
    ring
  -- final chain
  rw [hD1, hPairColl, hsplit3, hODErep]

/-- Следствие: производная энергии вдоль заданной траектории, удовлетворяющей ОДУ CRAM,
неположительна — тождество Ляпунова в форме невозрастания
(НЕ утверждение о сходимости). -/
theorem cram_continuous_energy_nonincreasing
    (β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ)
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a)
    (v : ℝ → ι → α → ℝ) (u : ℝ → ι → α → ℝ) (t : ℝ)
    (hv : ∀ i a, HasDerivAt (fun s => v s i a) (u t i a) t)
    (hode : ∀ i a, u t i a = -(1 / τ) * (v t i a
      + localMeanField B K (fun i => softDef (fun a => β * v t i a)) i a)) :
    HasDerivAt (fun s => meanFieldFreeEnergy β B K
        (fun i => softDef (fun a => β * v s i a)))
      (-(τ * β) * ∑ i, quadraticVar (softDef (fun a => β * v t i a))
        (fun a => u t i a)) t
    ∧ (-(τ * β) * ∑ i, quadraticVar (softDef (fun a => β * v t i a))
        (fun a => u t i a)) ≤ 0 := by
  refine ⟨cram_energy_hasDerivAt β τ hβ hτ B K hK v u t hv hode, ?_⟩
  have hnn : ∀ i, 0 ≤ quadraticVar (softDef (fun a => β * v t i a))
      (fun a => u t i a) :=
    fun i => quadraticVar_nonneg _ _ (fun a => le_of_lt (softDef_pos _ a))
      (softDef_sum_one _)
  have hX : 0 ≤ τ * β * ∑ i, quadraticVar (softDef (fun a => β * v t i a))
      (fun a => u t i a) :=
    mul_nonneg (mul_nonneg (le_of_lt hτ) (le_of_lt hβ))
      (Finset.sum_nonneg fun i _ => hnn i)
  linarith

end Main

end Hagi.Energy

