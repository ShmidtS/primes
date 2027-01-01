/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Cert.StepGen
import Hagi.Contracts.SparseInferenceCert
import Hagi.Model.CEGlobalConvergence
import Hagi.Optimization.PLRate
import Hagi.Budget.DesignOpt
import Mathlib.Tactic


/-!
# Суммарные вычисления до качества: скорость спуска × работа на шаг

Сквозное воплощение «минимизация вычислений» из ЦЕЛИ: сколько
сертифицированных шагов нужно, чтобы достичь качества ε (скорость спуска), и каков
СУММАРНЫЙ сертифицированный объём вычислений (шаги × FLOP на шаг). Оба
носителя уже есть; новым является только их КОМПОЗИЦИЯ:

* носитель скорости спуска — (`Hagi.Model.CEDescent`): пошаговый
  сертификат `ceOneHot_next_le`
  `next ≤ cur − η·A + (η·R)²/8`, который на безопасном шаге
  `safeStepSize = 4A/R²` (`ceMajorizer_safeStep_eq`) сертифицирует
  ТОЧНОЕ падение `d = 2·A²/R²` (`ceOneHot_safeStep_le_residual`).
  ЦИТИРУЕТСЯ ТОЛЬКО В СТРОКАХ ДОКУМЕНТАЦИИ — композиция берёт равномерное
  падение как ПОСЫЛКУ над полем `CertStepGen.drop`
  ядра; никакие константы скорости здесь не изобретаются и не выводятся заново.
* носитель FLOP на шаг —
  (`Hagi.Contracts.SparseInferenceCert`): модель работы
  `denseMatVecWork n = n²`, `lowRankMatVecWork k n = 2kn`,
  `lowrank_op_ratio` — цитируется дословно, не доказывается заново.
* ядро — (`Hagi.Cert.CertStepGen`): телескоп падения
  `trajectory_telescope_gen` — это двигатель; этот модуль добавляет
  недостающий БЮДЖЕТНЫЙ телескоп (точное тождество реестра) и теоремы
  о числе шагов / суммарных вычислениях / компромиссе / упаковке
  поверх него.

Честная область действия:

* только детерминированная посылка спуска: гипотеза равномерного падения —
  честный интерфейс к носителю; адаптивность, шум
  SGD и стохастические скорости не утверждаются.
* Граница (d, W) ЭМПИРИЧЕСКАЯ: сохраняется ли константа спуска у сжатой
  конфигурации (`d ≤ d'` в
  `lowrank_total_compute_le`) — это ПОСЫЛКА; не утверждается, что
  сжатие сохраняет скорость спуска; компромисс явный:
  total(d, W) = (Δ₀/d)·W минимизируется по границе.
* Посылка минимальности числа шагов (`hceil` в
  `total_compute_to_quality`) — честная арифметика округления вверх: из
  спуска следует только `Δ₀ ≤ n·d` (траектория может пробежать дальше);
  минимальный свидетель n = ⌈Δ₀/d⌉ удовлетворяет ОБЕИМ посылкам.
* Работа измеряется в модели чтения элементов; никакой асимптотики, никакой
  аппаратной модели, никакой вероятности; числа живут только в числовых
  леммах `Anchor`.
-/

open Hagi.Contracts.SparseInferenceCert


namespace Hagi.Contracts.ComputeToQuality

variable {S TaskId : Type*}
variable (M : Hagi.Cert.SystemMetrics S TaskId) (obl : Hagi.Cert.StepObligations TaskId)

/-! ## Бюджетный телескоп (четвёртый канал) -/

/-- **Бюджетный телескоп** — недостающий четвёртый телескоп
ядра (падение, дельта и риск уже телескопируются): конечный
бюджет вычислений равен начальному бюджету минус ТОЧНАЯ сумма
расходов по шагам (индукция по `CertStepGen.budget_next`; форма
тождества, более сильная, чем поточечный `CertStepGen.budgetBound`).
Это закон реестра ресурсов, которого бюджетный паттерн требовал
для вычислений. -/
theorem budget_telescope_gen (deltaLevel : S → ℝ)
    (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1))) :
    M.budget (t n) = M.budget (t 0)
      - ∑ j ∈ Finset.range n, (steps j).budgetSpend :=
  Hagi.Cert.additive_ledger_telescope_eq (level := M.budget) n t steps

/-! ## Шаги до качества (сторона скорости спуска) -/

/-- **ГЛАВНЫЙ 1 — шаги до качества**: если каждый сертифицированный шаг понижает
целевую функцию не менее чем на `d` (посылка равномерного падения — честный
интерфейс к носителю: на безопасном шаге сертифицированное
падение равно ровно `2·A²/R²` согласно
`ceOneHot_safeStep_le_
residual`, но здесь не вшита НИКАКАЯ константа), и начальный зазор
`Δ₀ = objective (t 0) − ε` помещается в `n` падений (`Δ₀ ≤ n·d`), то
после `n` шагов пол качества ε достигнут: `objective (t n) ≤ ε`.
Чистое телескопирование
(двигатель — `trajectory_telescope_gen`; оценка суммы —
`Finset.sum_le_sum`). Верхняя граница на n не утверждается и не нужна. -/
theorem steps_to_quality (deltaLevel : S → ℝ)
    (ε d : ℝ) (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd : ∀ j ∈ Finset.range n, d ≤ (steps j).drop)
    (hgap : M.objective (t 0) - ε ≤ n * d) :
    M.objective (t n) ≤ ε := by
  have htel := Hagi.Cert.trajectory_telescope_gen M obl deltaLevel n t steps
  have hsum : n * d ≤ ∑ j ∈ Finset.range n, (steps j).drop := by
    calc n * d = ∑ _j ∈ Finset.range n, d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range n, (steps j).drop := Finset.sum_le_sum hd
  linarith

/-! ## Суммарные вычисления до качества (шаги × FLOP на шаг) -/

/-- **ГЛАВНЫЙ 2 — суммарные вычисления до качества**: арифметика округления вверх
для произведения «шаги × FLOP на шаг» — если каждый шаг тратит ≤ W
бюджета вычислений и число шагов является МИНИМАЛЬНЫМ свидетелем (честная
посылка округления вверх `n·d ≤ Δ₀ + d`, выполненная для n = ⌈Δ₀/d⌉, где Δ₀ =
`objective (t 0) − ε` — начальный зазор, а d — равномерное
сертифицированное падение из ГЛАВНОГО 1; минимальность НЕ следует из одного
лишь спуска — траектория может пробежать дальше), то суммарные сертифицированные
вычисления не превосходят `(Δ₀ + d)/d · W ≤ (Δ₀/d + 1)·W`: сквозное
утверждение «минимизация вычислений». -/
theorem total_compute_to_quality (deltaLevel : S → ℝ)
    (ε d W : ℝ) (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hceil : n * d ≤ M.objective (t 0) - ε + d)
    (hW : ∀ j ∈ Finset.range n, (steps j).budgetSpend ≤ W)
    (hd0 : 0 < d) (hW0 : 0 ≤ W) :
    ∑ j ∈ Finset.range n, (steps j).budgetSpend
      ≤ (M.objective (t 0) - ε + d) / d * W := by
  have hn : (n : ℝ) ≤ (M.objective (t 0) - ε + d) / d := by
    rw [le_div_iff₀ hd0]
    linarith
  have hsum : ∑ j ∈ Finset.range n, (steps j).budgetSpend ≤ n * W := by
    calc ∑ j ∈ Finset.range n, (steps j).budgetSpend
          ≤ ∑ _j ∈ Finset.range n, W := Finset.sum_le_sum hW
      _ = n * W := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hstep : (n : ℝ) * W ≤ (M.objective (t 0) - ε + d) / d * W :=
    mul_le_mul_of_nonneg_right hn hW0
  calc ∑ j ∈ Finset.range n, (steps j).budgetSpend ≤ (n : ℝ) * W := hsum
    _ ≤ (M.objective (t 0) - ε + d) / d * W := hstep

/-- Идеализированное произведение суммарных вычислений `(Δ₀/d)·W`: функционал
«бюджет → качество», минимизируемый по эмпирической границе (d, W)
(ОПРЕДЕЛЕНИЕ, о котором говорят теорема о компромиссе и якоря;
невычислимо — деление в ℝ). -/
noncomputable def totalComputeProduct (Δ d W : ℝ) : ℝ := Δ / d * W

/-- **Компромисс за счёт разреженности, в честной форме посылки**: если
константа спуска на шаг у СЖАТОЙ конфигурации не лучше, чем у
плотной (`hdd : d ≤ d'` — ПОСЫЛКА; не утверждается, что
сжатие сохраняет скорость спуска), зазор неотрицателен,
и ранг достаточно мал для преимущества на шаге (`2k ≤ n`,
 что делает долю работы `lowrank_op_ratio` ≤ 1), то идеализированные
суммарные вычисления низкого ранга `(Δ₀/d')·2kn` выигрывают у плотных `(Δ₀/d)·n²`:
на границе (d, W) более дешёвая работа на шаг выигрывает ровно тогда,
когда константа спуска не ухудшается. Произведения работы ЦИТИРУЮТСЯ
(`denseMatVecWork`, `lowRankMatVecWork`, `lowrank_op_ratio`), сравнение —
единственное новое содержание. -/
theorem lowrank_total_compute_le (Δ d d' : ℝ) {k n : ℕ}
    (hΔ : 0 ≤ Δ) (hd : 0 < d) (hd' : 0 < d') (hdd : d ≤ d')
    (hn : 0 < n) (h2k : 2 * k ≤ n) :
    totalComputeProduct Δ d' (lowRankMatVecWork k n : ℝ)
      ≤ totalComputeProduct Δ d (denseMatVecWork n : ℝ) := by
  have hr : (lowRankMatVecWork k n : ℝ)
      = (2 * (k : ℝ) / n) * (denseMatVecWork n : ℝ) :=
    lowrank_op_ratio k n hn
  have hnn : (0 : ℝ) < (n : ℝ) := by positivity
  have hfrac : (2 * (k : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [div_le_one hnn]
    exact_mod_cast h2k
  have key : (2 * (k : ℝ) / (n : ℝ)) / d' ≤ 1 / d := by
    rw [div_le_div_iff₀ hd' hd]
    have h1 : 2 * (k : ℝ) / (n : ℝ) * d ≤ 1 * d :=
      mul_le_mul_of_nonneg_right hfrac hd.le
    linarith
  have hD : (0 : ℝ) ≤ (denseMatVecWork n : ℝ) := Nat.cast_nonneg _
  unfold totalComputeProduct
  rw [hr]
  calc (Δ / d') * ((2 * (k : ℝ) / (n : ℝ)) * (denseMatVecWork n : ℝ))
        = (Δ * (denseMatVecWork n : ℝ)) * ((2 * (k : ℝ) / (n : ℝ)) / d') := by
          field_simp
    _ ≤ (Δ * (denseMatVecWork n : ℝ)) * (1 / d) := by
          exact mul_le_mul_of_nonneg_left key (mul_nonneg hΔ hD)
    _ = Δ / d * (denseMatVecWork n : ℝ) := by field_simp

/-! ## Упаковка реестра ресурсов -/

/-- **ГЛАВНЫЙ 3 — сертификат бюджета вычислений**: траектория с равномерным
сертифицированным падением d и ТОЧНЫМ расходом вычислений W на шаг
одновременно выполняет три обязательства реестра — пол качества достигнут
(`steps_to_quality`), бюджетный канал замыкается точно
(`budget_telescope_gen`: `budget (t n) = budget (t 0) − n·W`,
неотрицательный остаток — это собственный `budget_nonneg` ядра), и
реестр суммарных вычислений — точная сумма `Σ spends = n·W`.
Итог для потребителя: один сертификат, три книги. -/
theorem compute_budget_certificate (deltaLevel : S → ℝ)
    (ε d W : ℝ) (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd : ∀ j ∈ Finset.range n, d ≤ (steps j).drop)
    (hgap : M.objective (t 0) - ε ≤ n * d)
    (hW : ∀ j ∈ Finset.range n, (steps j).budgetSpend = W) :
    M.objective (t n) ≤ ε
      ∧ M.budget (t n) = M.budget (t 0) - n * W
      ∧ ∑ j ∈ Finset.range n, (steps j).budgetSpend = n * W := by
  refine ⟨steps_to_quality M obl deltaLevel ε d n t steps hd hgap, ?_, ?_⟩
  · rw [budget_telescope_gen M obl deltaLevel n t steps,
      Finset.sum_congr rfl (fun j hj => hW j hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (fun j hj => hW j hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Числовые якоря: Δ₀ = 1, d = 0.01, W = 1000 -/

namespace Anchor

/-- Якорный зазор закрывается ровно за 100 сертифицированных падений по 1/100:
`Δ₀ = 1`, `d = 1/100` — посылка `hgap` теоремы
`steps_to_quality` с подставленными значениями (norm_num). -/
theorem anchor_gap : (1 : ℝ) - (1 : ℝ) / 100 ≤ 100 * ((1 : ℝ) / 100) := by norm_num

/-- Якорные суммарные вычисления: `totalComputeProduct 1 (1/100) 1000
= 100000` — 100 сертифицированных шагов по 1000 FLOPs работы на шаг:
100000 суммарных сертифицированных FLOPs до качества (norm_num). -/
theorem anchor_total : totalComputeProduct 1 ((1 : ℝ) / 100) 1000 = 100000 := by
  unfold totalComputeProduct; norm_num

end Anchor

open scoped InnerProductSpace in
/-- **Время-до-качества для усреднённого GD (мост Model × Budget)**: если до
точности `ε` взято `N ≥ L·‖θ₀ − θ*‖²/(2ε)` шагов по `Fstep` FLOPs (compute-bound),
то средняя итерата даёт `f(x̄_N) − f* ≤ ε`, а время по часам ≤ `Tl + N·Fstep/Rc`. -/
theorem averaged_time_to_quality {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ) (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (hN : 0 < N) (hsteps : L * ‖θ₀ - θstar‖ ^ 2 / (2 * ε) ≤ (N : ℝ))
    (Fstep Bstep Rc Rb Tl : ℝ) (hF : 0 ≤ Fstep) (hB : 0 ≤ Bstep)
    (hRc : 0 < Rc) (hRb : 0 < Rb) (hcb : Bstep / Rb ≤ Fstep / Rc) :
    f ((1 / (N : ℝ)) • ∑ t ∈ Finset.range N,
        (Hagi.Optimization.PLRate.plStep grad L)^[t + 1] θ₀) - fstar ≤ ε ∧
      Hagi.Budget.wallClock ((N : ℝ) * Fstep) ((N : ℝ) * Bstep) Rc Rb Tl
        ≤ Tl + (N : ℝ) * Fstep / Rc := by
  refine ⟨?_, ?_⟩
  · exact Hagi.Optimization.PLRate.ce_rate_averaged_steps f grad L fstar θstar θ₀ hL
      h_smooth h_convex h_attains ε hε N hN hsteps
  · exact (Hagi.Budget.wallClock_time_to_quality (N : ℝ) Fstep Bstep Rc Rb Tl
      (Nat.cast_nonneg N) hF hB hRc hRb).2 hcb


open scoped InnerProductSpace in
/-- **Шаги до точности `ε` для усреднённого SGD**: если `T ≥ (Dσ/ε)²`, то при
`γ = D/(σ√T)` средняя итерата даёт `f(x̄_T) − f* ≤ ε`. -/
theorem sgd_steps_to_quality {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar σ D ε : ℝ) (θstar : E) (x gt : ℕ → E) (T : ℕ)
    (hσ : 0 < σ) (hD : 0 < D) (hε : 0 < ε)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - (D / (σ * Real.sqrt (T : ℝ))) • gt t)
    (hunb : ∀ t, gt t = grad (x t))
    (hσb : ∀ t, ‖gt t‖ ^ 2 ≤ σ ^ 2) (hDb : ‖x 0 - θstar‖ ^ 2 ≤ D ^ 2)
    (hT : 0 < T) (hsteps : (D * σ / ε) ^ 2 ≤ (T : ℝ)) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar ≤ ε := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTr
  have hγ : 0 < D / (σ * Real.sqrt T) := div_pos hD (mul_pos hσ hs)
  have h := Hagi.Optimization.PLRate.sgd_rate_averaged_bounded f grad fstar (D / (σ * Real.sqrt T)) σ D θstar x gt
    hγ hσ.le hD.le h_convex h_attains hstep hunb hσb hDb T hT
  have hopt := Hagi.Optimization.PLRate.sgd_optimal_step D σ (T : ℝ) (D / (σ * Real.sqrt T)) hD.le hσ
    (Nat.cast_pos.mpr hT) rfl
  have hε0 : 0 < ε * Real.sqrt T := mul_pos hε hs
  have hsqT : (Real.sqrt T) ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
  rw [← hsqT] at hsteps
  rw [sq_le_sq₀ (div_nonneg (mul_nonneg hD.le hσ.le) hε.le) (by positivity)] at hsteps
  rw [div_le_iff₀ hε] at hsteps
  have hDσ : D * σ / Real.sqrt (T : ℝ) ≤ ε := by
    rw [div_le_iff₀ hs]
    nlinarith [hsteps]
  linarith [h, hopt, hDσ]


open scoped InnerProductSpace in
/-- **Время-до-качества для усреднённого SGD (мост SGD × roofline)**: если
`T ≥ (Dσ/ε)²` шагов оптимального SGD по `Fstep` FLOPs (compute-bound), то `f(x̄_T) − f* ≤ ε`
и время ≤ `Tl + T·Fstep/Rc`. -/
theorem sgd_time_to_quality {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar σ D ε : ℝ) (θstar : E) (x gt : ℕ → E) (T : ℕ)
    (hσ : 0 < σ) (hD : 0 < D) (hε : 0 < ε)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - (D / (σ * Real.sqrt (T : ℝ))) • gt t)
    (hunb : ∀ t, gt t = grad (x t))
    (hσb : ∀ t, ‖gt t‖ ^ 2 ≤ σ ^ 2) (hDb : ‖x 0 - θstar‖ ^ 2 ≤ D ^ 2)
    (hT : 0 < T) (hsteps : (D * σ / ε) ^ 2 ≤ (T : ℝ))
    (Fstep Bstep Rc Rb Tl : ℝ) (hF : 0 ≤ Fstep) (hB : 0 ≤ Bstep)
    (hRc : 0 < Rc) (hRb : 0 < Rb) (hcb : Bstep / Rb ≤ Fstep / Rc) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar ≤ ε ∧
      Hagi.Budget.wallClock ((T : ℝ) * Fstep) ((T : ℝ) * Bstep) Rc Rb Tl
        ≤ Tl + (T : ℝ) * Fstep / Rc := by
  refine ⟨?_, ?_⟩
  · exact sgd_steps_to_quality f grad fstar σ D ε θstar x gt T hσ hD hε h_convex h_attains
      hstep hunb hσb hDb hT hsteps
  · exact (Hagi.Budget.wallClock_time_to_quality (T : ℝ) Fstep Bstep Rc Rb Tl
      (Nat.cast_nonneg T) hF hB hRc hRb).2 hcb


end Hagi.Contracts.ComputeToQuality
