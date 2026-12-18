/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import Hagi.Math.Foundations.Recurrence
import Hagi.Budget.RankBudget
/-!
# RecursiveDistill: цикл рост-сжатие при фиксированной ширине (§6b.1, линия gen8)

Программа рекурсивной дистилляции из плана времени исполнения (2026-10-05,
§6b.1): модель ВЗРЫВАЕТСЯ при фиксированной ширине H и растёт по ПЛОТНОСТИ —
`gen_k: 3 sibs (H) → merged (3H) → joint → distill into a student (H)`,
`gen_{k+1}` сибсы засеиваются из дистиллята. Что должно выполняться
математически, чтобы цикл стоило прогонять до шага n:

* **Телескопический мост** (`distill_chain_telescoping`):
  мост одного цикла `CE_q(θ) − CE_q(E) ≤ KL + M‖q−p_E‖₁` (
  `distill_kl_bridge`) композиционируется по поколениям телескопически —
  накопленный зазор АДДИТИВЕН: после n циклов дистиллят
  находится не более чем на `Σ δ_k` выше ПЕРВОГО ансамбля.

* **Линейное накопление чистого выигрыша** (`distill_compound_gain`,
  `genMean_compound` из плана): если каждый цикл сочетает
  сертифицированный выигрыш роста c_k с зазором дистилляции `δ_k` и
  чистый результат `c_k − δ_k ≥ g > 0`, то дистиллят поколения n
  превосходит начальный ансамбль минимум на `n·g`. Честная цель:
  сертифицировано только «дистиллят gen_k превосходит дистиллят gen_{k−1}»
  — дистиллят остаётся хуже несжатого совместного,
  что принято по замыслу.

* **Гейт утечки** (`distill_leak_gate`): цикл с
  `c ≤ δ` имеет неположительный чистый результат — цепочка не может
  улучшиться через него; цикл должен ОСТАНОВИТЬСЯ (runtime: η-гейт на цикл
  по эффективности дистилляции, в натах).

* **Исчерпание поля разногласия** (`harvest_budget`,
  `exhausted_when`): питающее рост разногласие D затухает
  геометрически (`D_{t+1} ≤ ρ·D_t`, `ρ < 1`); суммарный
  собираемый выигрыш на любом горизонте не превосходит `γ·D_0/(1−ρ)`
  (`G* = D/(1−ρ)` из плана), а когда остаточное поле
  `ρ^n·D_0` опускается ниже `ε/γ`, ни один будущий цикл не может сертифицировать ε —
  ИСЧЕРПАНО: сменить корпус, а не добавлять циклы.

Все утверждения — условный учёт над ℝ-последовательностями с
ИМЕНОВАННЫМИ посылками (hdist, hgrow, hnet, hdecay, hgain); никакая
посылка `h_emp_` внутри не спрятана. Источники:
мост одного цикла (2609.38666 / 2607.15467 / 2609.39436);
ядро геометрического бюджета (`geom_sum_le_inv`).
-/

namespace Hagi.Ensemble

open Finset

variable {E S delta c : ℕ → ℝ}

/-! ## Телескопирование моста -/

/-- **Телескопический мост** (§6b.1: `distill_kl_bridge`,
сцепленный по поколениям). Цикл k: ансамбль `E k` дистиллируется
в студента `S k` (зазор `delta k` — мост одного цикла
`KL_k + M_k‖q−p_E‖₁`), а следующий ансамбль `E (k+1)`
выращивается ИЗ дистиллята (без бесплатного выигрыша от перемаркировки).
Для каждого k ≤ n и k < n соответственно:

* `hdist k`: `S k ≤ E k + delta k`;
* `hgrow k`: `E (k + 1) ≤ S k`.

Тогда дистиллят поколения n находится не более чем на
`Σ_{k≤n} delta k` выше НАЧАЛЬНОГО ансамбля: зазор моста
аддитивен по поколениям, никогда не мультипликативен. -/
theorem distill_chain_telescoping (n : ℕ)
    (hdist : ∀ k ≤ n, S k ≤ E k + delta k)
    (hgrow : ∀ k < n, E (k + 1) ≤ S k) :
    S n ≤ E 0 + ∑ k ∈ Finset.range (n + 1), delta k := by
  induction n with
  | zero =>
      have h0 : S 0 ≤ E 0 + delta 0 := hdist 0 (Nat.le_refl 0)
      simpa using h0
  | succ n ih =>
      have h1 : S (n + 1) ≤ E (n + 1) + delta (n + 1) :=
        hdist (n + 1) (Nat.le_refl (n + 1))
      have h2 : E (n + 1) ≤ S n := hgrow n (Nat.lt_succ_self n)
      have hsum : ∑ k ∈ Finset.range (n + 2), delta k
          = ∑ k ∈ Finset.range (n + 1), delta k + delta (n + 1) := by
        rw [Finset.sum_range_succ]
      have hmono : ∀ k ≤ n, S k ≤ E k + delta k :=
        fun k hk => hdist k (Nat.le_trans hk (Nat.le_succ n))
      have hmono2 : ∀ k < n, E (k + 1) ≤ S k :=
        fun k hk => hgrow k (Nat.lt_trans hk (Nat.lt_succ_self n))
      have hih := ih hmono hmono2
      calc S (n + 1) ≤ E (n + 1) + delta (n + 1) := h1
        _ ≤ S n + delta (n + 1) := add_le_add h2 (le_refl _)
        _ ≤ (E 0 + ∑ k ∈ Finset.range (n + 1), delta k) + delta (n + 1) :=
            add_le_add hih (le_refl _)
        _ = E 0 + ∑ k ∈ Finset.range (n + 2), delta k := by
            rw [hsum]; ring

/-- **Линейный спуск ансамблей**: при
законах на цикл (hgrow в форме улучшения + hnet с положительным чистым
результатом) ансамбль каждого поколения лучше предыдущего минимум на `g`
— по индукции, `E n + n·g ≤ E 0`. -/
theorem ensemble_linear_descent (n : ℕ) {g : ℝ}
    (hdist : ∀ k < n, S k ≤ E k + delta k)
    (hgrow : ∀ k < n, E (k + 1) + c k ≤ S k)
    (hnet : ∀ k < n, g ≤ c k - delta k) :
    E n + n * g ≤ E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hk := hgrow n (Nat.lt_succ_self n)
      have hd := hdist n (Nat.lt_succ_self n)
      have hn := hnet n (Nat.lt_succ_self n)
      have hstep : E (n + 1) + g ≤ E n := by linarith [hk, hd, hn]
      have hmono : ∀ k < n, S k ≤ E k + delta k :=
        fun k _hk => hdist k (Nat.lt_trans _hk (Nat.lt_succ_self n))
      have hmono2 : ∀ k < n, E (k + 1) + c k ≤ S k :=
        fun k _hk => hgrow k (Nat.lt_trans _hk (Nat.lt_succ_self n))
      have hmono3 : ∀ k < n, g ≤ c k - delta k :=
        fun k _hk => hnet k (Nat.lt_trans _hk (Nat.lt_succ_self n))
      have hih := ih hmono hmono2 hmono3
      have hcast : (((n:ℕ) + 1):ℝ) * g = ((n:ℕ):ℝ) * g + g := by
        push_cast
        ring
      have hgoal : E (n + 1) + (((n:ℕ) + 1):ℝ) * g ≤ E 0 := by
        rw [hcast]
        linarith [hih, hstep]
      rw [Nat.cast_succ]
      exact hgoal

/-- **Линейное накопление, пока чистый результат положителен** (из
плана `genMean_compound`). На цикл k < n: hdist (зазор моста
`delta k`), hgrow (следующий ансамбль улучшает
дистиллят на сертифицированный выигрыш `c k`), hnet (чистый
`c k − delta k ≥ g > 0`). Тогда дистиллят поколения n
превосходит начальный ансамбль минимум на `n·g` с точностью до
собственного зазора одного цикла: `S n + n·g ≤ E 0 + delta n`. Пока чистый
результат положителен, улучшение накапливается ЛИНЕЙНО по
числу циклов. -/
theorem distill_compound_gain (n : ℕ) {g : ℝ}
    (hdist : ∀ k ≤ n, S k ≤ E k + delta k)
    (hgrow : ∀ k < n, E (k + 1) + c k ≤ S k)
    (hnet : ∀ k < n, g ≤ c k - delta k) :
    S n + n * g ≤ E 0 + delta n := by
  have hdesc := ensemble_linear_descent (E := E) (S := S) (delta := delta)
    (c := c) n
    (fun k hk => hdist k (Nat.le_of_lt hk)) hgrow hnet
  have hdn : S n ≤ E n + delta n := hdist n (Nat.le_refl n)
  calc S n + n * g ≤ (E n + delta n) + n * g :=
        add_le_add hdn (le_refl _)
    _ ≤ (E 0 + delta n) := by
        have : E n + n * g ≤ E 0 := hdesc
        linarith

/-- **Гейт утечки**: если в цикле n+1 зазор дистилляции
не превосходит сертифицированный выигрыш роста
(`delta (n+1) ≤ c (n+1)` — чистый результат неотрицателен, утечки нет),
то следующий дистиллят не регрессирует относительно текущего:
`S (n+1) ≤ S n`. Когда зазор ПРЕВОСХОДИТ выигрыш,
гарантия пуста — цепочка может деградировать, и цикл должен
ОСТАНОВИТЬСЯ (время выполнения: η-гейт на цикл по эффективности
по натам дистилляции). -/
theorem distill_leak_gate (n : ℕ)
    (hdist : S (n + 1) ≤ E (n + 1) + delta (n + 1))
    (hgrow : E (n + 1) + c (n + 1) ≤ S n)
    (hnet : delta (n + 1) ≤ c (n + 1)) :
    S (n + 1) ≤ S n := by
  have h1 : E (n + 1) + delta (n + 1) ≤ E (n + 1) + c (n + 1) :=
    add_le_add_right hnet (E (n + 1))
  calc S (n + 1) ≤ E (n + 1) + delta (n + 1) := hdist
    _ ≤ E (n + 1) + c (n + 1) := h1
    _ ≤ S n := hgrow

/-! ## Исчерпание поля разногласия -/

variable {D gain : ℕ → ℝ}

/-- **Геометрический бюджет сбора**: если поле разногласия
D затухает на `ρ < 1` за каждый собранный цикл, а выигрыш цикла
не превосходит `γ·D_t`, то СУММАРНЫЙ выигрыш на любом горизонте n ограничен
геометрическим бюджетом `γ·D_0/(1−ρ)` — бесплатный рост конечен,
как бы долго ни работал цикл (`G* = D/(1−ρ)` из плана). -/
theorem harvest_budget {rho gamma : ℝ} (n : ℕ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hgamma : 0 ≤ gamma)
    (hD0 : 0 ≤ D 0)
    (hdecay : ∀ t < n, D (t + 1) ≤ rho * D t)
    (hgain : ∀ t < n, gain t ≤ gamma * D t) :
    ∑ t ∈ Finset.range n, gain t ≤ gamma * D 0 / (1 - rho) := by
  have hDbound : ∀ t ≤ n, D t ≤ rho ^ t * D 0 := by
    intro t
    induction t with
    | zero => simpa using hD0
    | succ t iht =>
        intro ht
        calc D (t + 1) ≤ rho * D t :=
            hdecay t (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht)
          _ ≤ rho * (rho ^ t * D 0) :=
              mul_le_mul_of_nonneg_left (iht (Nat.le_of_succ_le ht)) hrho
          _ = rho ^ (t + 1) * D 0 := by rw [pow_succ]; ring
  have hgeo := Hagi.Foundations.geom_sum_le_inv (rho := rho) n hrho hrho1
  have hsum : ∑ t ∈ Finset.range n, D t ≤ D 0 / (1 - rho) := by
    calc ∑ t ∈ Finset.range n, D t
        ≤ ∑ t ∈ Finset.range n, rho ^ t * D 0 :=
          Finset.sum_le_sum fun t ht => hDbound t (by
            have : t < n := Finset.mem_range.mp ht
            omega)
      _ = D 0 * ∑ t ∈ Finset.range n, rho ^ t := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ D 0 * (1 / (1 - rho)) := by
          exact mul_le_mul_of_nonneg_left hgeo hD0
      _ = D 0 / (1 - rho) := by field_simp
  calc ∑ t ∈ Finset.range n, gain t
      ≤ ∑ t ∈ Finset.range n, gamma * D t := by
        refine Finset.sum_le_sum fun t ht => ?_
        exact hgain t (Finset.mem_range.mp ht)
    _ = gamma * ∑ t ∈ Finset.range n, D t := by rw [← Finset.mul_sum]
    _ ≤ gamma * (D 0 / (1 - rho)) :=
        mul_le_mul_of_nonneg_left hsum hgamma
    _ = gamma * D 0 / (1 - rho) := by ring

/-- **Критерий исчерпания**: как только ОСТАТОЧНОЕ
поле разногласия `rho^n * D 0` опускается ниже порога на цикл
`ε/γ` (при `γ > 0`), ни один будущий цикл не может сертифицировать
выигрыш `ε` — рекурсия ИСЧЕРПАНА; следующий осмысленный
ход — новый КОРПУС (свежее разногласие), а не новые циклы. -/
theorem exhausted_when {rho gamma eps : ℝ} (n : ℕ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hgamma : 0 < gamma)
    (heps : 0 < eps) (hD0 : 0 ≤ D 0)
    (hdecay : ∀ t, D (t + 1) ≤ rho * D t)
    (hthin : rho ^ n * D 0 < eps / gamma) :
    gamma * D n < eps := by
  have hDall : ∀ m, D m ≤ rho ^ m * D 0 := by
    intro m
    induction m with
    | zero => simp [hD0]
    | succ m ihm =>
        calc D (m + 1) ≤ rho * D m := hdecay m
          _ ≤ rho * (rho ^ m * D 0) :=
              mul_le_mul_of_nonneg_left ihm hrho
          _ = rho ^ (m + 1) * D 0 := by rw [pow_succ]; ring
  have hDn : D n ≤ rho ^ n * D 0 := hDall n
  have hpos : (0:ℝ) ≤ gamma := hgamma.le
  calc gamma * D n ≤ gamma * (rho ^ n * D 0) :=
        mul_le_mul_of_nonneg_left hDn hpos
    _ < gamma * (eps / gamma) := mul_lt_mul_of_pos_left hthin hgamma
    _ = eps := by field_simp


/-! ## Оптимальное планирование сбора до шага n -/

/-- Поле никогда не уходит в минус: каждое извлечение ограничено
величиной `γ·D k`, так что оплата единица-за-единицу никогда не уходит в перерасход. -/
theorem field_nonneg {D h : ℕ → ℝ} {gamma : ℝ}
    (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) (hD0 : 0 ≤ D 0)
    (hextract : ∀ k, h k ≤ gamma * D k)
    (hpay : ∀ k, D (k + 1) = D k - h k) :
    ∀ t, 0 ≤ D t := by
  intro t
  induction t with
  | zero => exact hD0
  | succ t ih =>
      have he : h t ≤ gamma * D t := hextract t
      have hp : D (t + 1) = D t - h t := hpay t
      have : gamma * D t ≤ D t := by
        have := mul_le_of_le_one_right ih hgamma1
        linarith
      linarith

/-- **Тождество учёта сбора**: каждый цикл извлекает
`h t ≤ γ·D t` из поля разногласия, и поле платит
единица-за-единицу (`D (t+1) = D t − h t`). Полный сбор на
любом горизонте телескопируется к `D 0 − D n`: ВЕСЬ сертифицированный выигрыш
приходит из поля и ниоткуда больше. -/
theorem harvest_accounting_identity {D h : ℕ → ℝ} {gamma : ℝ} (n : ℕ)
    (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) (hD0 : 0 ≤ D 0)
    (hextract : ∀ k, h k ≤ gamma * D k)
    (hpay : ∀ k, D (k + 1) = D k - h k) :
    ∑ t ∈ Finset.range n, h t = D 0 - D n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hp := hpay n
      have hsplit : ∑ t ∈ Finset.range (n + 1), h t
          = ∑ t ∈ Finset.range n, h t + h n := by
        rw [Finset.sum_range_succ]
      rw [hsplit, ih, hp]
      ring

/-- **Жадное затухание поля**: при пределе извлечения на цикл
поле никогда не опускается ниже геометрического графика
`(1−γ)^t·D 0` — ни одно расписание не исчерпывает поле быстрее
ЖАДНОГО (извлекать максимум `γ·D t` каждый цикл). -/
theorem field_decay_lower {D h : ℕ → ℝ} {gamma : ℝ} (t : ℕ)
    (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) (hD0 : 0 ≤ D 0)
    (hextract : ∀ k, h k ≤ gamma * D k)
    (hpay : ∀ k, D (k + 1) = D k - h k) :
    (1 - gamma) ^ t * D 0 ≤ D t := by
  induction t with
  | zero => simp [hD0]
  | succ t iht =>
      have hp := hpay t
      have he := hextract t
      have hge : (0:ℝ) ≤ 1 - gamma := by linarith
      have hnn := field_nonneg hgamma hgamma1 hD0 hextract hpay t
      calc (1 - gamma) ^ (t + 1) * D 0
          = (1 - gamma) * ((1 - gamma) ^ t * D 0) := by rw [pow_succ]; ring
        _ ≤ (1 - gamma) * D t := mul_le_mul_of_nonneg_left iht hge
        _ = D t - gamma * D t := by ring
        _ ≤ D t - h t := by
            have : gamma * D t ≤ D t := by
              have := mul_le_of_le_one_right hnn hgamma1
              linarith
            linarith
        _ = D (t + 1) := hp.symm

/-- **Оптимальность жадного на горизонте**: для ЛЮБОГО расписания
извлечения, уважающего предел на цикл `h t ≤ γ·D t` и
оплату поля единица-за-единицу, полный сертифицированный сбор до
шага n не превосходит `D 0·(1 − (1−γ)^n)` — значения, достигаемого
ЖАДНЫМ расписанием (извлекать максимум каждый цикл).
На любом фиксированном горизонте n жадный циклический алгоритм
максимизирует собранный выигрыш качества; остаточное поле
после n жадных циклов равно ровно `(1−γ)^n·D 0`, что отвечает
критерию исчерпания `exhausted_when`. -/
theorem greedy_horizon_optimal {D h : ℕ → ℝ} {gamma : ℝ} (n : ℕ)
    (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) (hD0 : 0 ≤ D 0)
    (hextract : ∀ k, h k ≤ gamma * D k)
    (hpay : ∀ k, D (k + 1) = D k - h k) :
    ∑ t ∈ Finset.range n, h t ≤ D 0 * (1 - (1 - gamma) ^ n) := by
  have hid := harvest_accounting_identity n hgamma hgamma1 hD0 hextract hpay
  have hlow := field_decay_lower n hgamma hgamma1 hD0 hextract hpay
  rw [hid]
  have hge : (0:ℝ) ≤ 1 - gamma := by linarith
  have hexp : 0 ≤ (1 - gamma) ^ n := pow_nonneg hge n
  calc D 0 - D n
      ≤ D 0 - (1 - gamma) ^ n * D 0 := by
          have : (1 - gamma) ^ n * D 0 ≤ D n := hlow
          linarith
    _ = D 0 * (1 - (1 - gamma) ^ n) := by ring


end Hagi.Ensemble

set_option linter.style.header false

/-!
# BitAlloc: оптимальное распределение битов при бюджете параметров

Программа «максимум качества при минимуме размера»: при жёстком
пределе объёма модели единственная оставшаяся свобода — КУДА
идут биты. Корпус (arXiv:2609.38169 STEPQuant —
распределение битов с учётом времени жизни; arXiv:2607.16097 —
вычислительно-оптимальный фронтир: при фиксированных FLOPs оптимальное
распределение СУЩЕСТВУЕТ и СДВИГАЕТСЯ с бюджетом; классическая
линия water-filling из arXiv:2607.16600) сводится к одному
математическому ядру: минимизировать полную ошибку квантования
`Σ_l c_l · 2^(−b_l)` по битовым ширинам слоёв `b_l` при
бюджете объёма `Σ b_l ≤ B`. Модуль доказывает конечное
ядро этой оптимизации.

**Модель.** Слои индексированы через `Fin n`, каждый с чувствительностью
`c_l > 0` (коэффициент ошибки слоя — из оценки
QuantBridge `ΔE_l ≤ κ_l·√n_l·s_l/2`: шаг сетки
уменьшается вдвое с каждым лишним битом). Ошибка слоя
`e_l(b) = c_l · 2^(−b)`.

**Результаты.**

* `layerError_antitone` / `layerError_pred` — ещё один бит
  уменьшает ошибку слоя вдвое; на один бит меньше — удваивает.

* `transfer_exact` — ЛЕММА О ПЕРЕНОСЕ НА КРАЕВУЮ ЕДИНИЦУ: перенос одного
  бита от слоя k (у которого есть бит для отдачи) к другому
  слою j меняет полную ошибку РОВНО на
  `e_k − e_j/2` (снятие бита удваивает ошибку отдающего;
  добавление уменьшает вдвое ошибку получателя). В частности перенос
  не увеличивает полную ошибку ровно когда
  `e_k ≤ e_j/2` — текущая ошибка получателя минимум
  ВДВОЕ больше ошибки отдающего: биты хотят жить там, где ошибка
  ещё велика. Каждый жадный цикл перераспределения битов
  лицензируется этим тождеством.

* `two_layer_equalize` — ОПТИМУМ ДВУХ СЛОЁВ: для двух
  слоёв и разбиения бюджета `x + (x + 2d)` сбалансированное
  разбиение `x+d, x+d` даёт полную ошибку не больше исходного —
  по индукции выравнивание никогда не вредит, и форма
  water-filling (выровненные ошибки) оптимальна в своём
  простейшем экземпляре.

**Граница.** Целочисленный оптимум n слоёв и взвешивание по времени жизни
STEPQuant не утверждается; утверждение фронтира из 2607.16097 (оптимум
СДВИГАЕТСЯ с полным бюджетом) — эмпирическая подгонка.
-/

namespace Hagi.Budget

open Finset

/-- Ошибка квантования слоя: чувствительность, умноженная на
сеточный множитель — каждый лишний бит уменьшает сетку вдвое, а с ней и
ошибку. -/
noncomputable def layerError (c : ℝ) (b : ℕ) : ℝ := c / 2 ^ b

theorem layerError_pos (c : ℝ) (hc : 0 < c) (b : ℕ) :
    0 < layerError c b := by
  unfold layerError
  positivity

theorem layerError_antitone (c : ℝ) (b : ℕ) :
    layerError c (b + 1) = layerError c b / 2 := by
  unfold layerError
  rw [pow_succ]
  field_simp

theorem layerError_pred (c : ℝ) {b : ℕ} (hb : 0 < b) :
    layerError c (b - 1) = 2 * layerError c b := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hb
  subst hm
  rw [show (0 + m + 1 - 1 : ℕ) = m by omega, layerError_antitone]
  ring

/-- Полная ошибка распределения `f: layer → bits`. -/
noncomputable def totalError (c : Fin n → ℝ) (f : Fin n → ℕ) : ℝ :=
  ∑ l, layerError (c l) (f l)

/-- Разложение полного по двум точкам: полная ошибка любого
распределения — это его две отмеченные координаты плюс сумма по
дополнению `{j, k}`. -/
theorem totalError_two_point {n : ℕ} (c : Fin n → ℝ)
    (f : Fin n → ℕ) (j k : Fin n) (hjk : j ≠ k) :
    totalError c f = layerError (c j) (f j) + layerError (c k) (f k)
      + ∑ l ∈ (Finset.univ.erase j).erase k, layerError (c l) (f l) := by
  classical
  unfold totalError
  have h1 : ∑ l, layerError (c l) (f l)
      = ∑ l ∈ Finset.univ.erase j, layerError (c l) (f l) + layerError (c j) (f j) :=
    (Finset.sum_erase_add Finset.univ (fun l => layerError (c l) (f l))
      (Finset.mem_univ j)).symm
  have h2 : ∑ l ∈ Finset.univ.erase j, layerError (c l) (f l)
      = ∑ l ∈ (Finset.univ.erase j).erase k, layerError (c l) (f l)
        + layerError (c k) (f k) :=
    (Finset.sum_erase_add (Finset.univ.erase j) (fun l => layerError (c l) (f l))
      (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)).symm
  rw [h1, h2]
  ring

/-- **Тождество переноса на краевую единицу**: перенос одного бита от
слоя k (у которого есть бит для отдачи) к другому слою j
меняет полную ошибку РОВНО на
`e_k(b_k) − e_j(b_j)/2`: снятие бита удваивает ошибку отдающего
(потеря `e_k`), добавление уменьшает вдвое ошибку получателя (выигрыш
`e_j/2`). Перенос не увеличивает ошибку ровно когда
`e_k ≤ e_j/2` — текущая ошибка получателя минимум
вдвое больше ошибки отдающего. Это тождество лицензирует каждый жадный
цикл перераспределения битов («двигать биты к наибольшей текущей
ошибке»). -/
theorem transfer_exact {n : ℕ} (c : Fin n → ℝ)
    (f : Fin n → ℕ) (j k : Fin n) (hjk : j ≠ k) (hk : 0 < f k) :
    totalError c (fun l => if l = j then f j + 1 else if l = k then f k - 1 else f l)
      = totalError c f + (layerError (c k) (f k) - layerError (c j) (f j) / 2) := by
  classical
  set g : Fin n → ℕ :=
    fun l => if l = j then f j + 1 else if l = k then f k - 1 else f l with hg
  have hgpj : g j = f j + 1 := by simp [hg]
  have hgpk : g k = f k - 1 := by
    simp [hg, show ¬(k = j) from Ne.symm hjk]
  have hgr : ∀ l ∈ (Finset.univ.erase j).erase k, g l = f l := by
    intro l hl
    obtain ⟨hk2, hmem⟩ := Finset.mem_erase.mp hl
    obtain ⟨hj2, _⟩ := Finset.mem_erase.mp hmem
    simp [hg, hj2, hk2]
  rw [totalError_two_point c g j k hjk, totalError_two_point c f j k hjk, hgpj, hgpk]
  rw [Finset.sum_congr rfl (fun l hl => by rw [hgr l hl])]
  rw [layerError_antitone (c j) (f j), layerError_pred (c k) hk]
  ring

/-- Монотонное затухание ошибки слоя по битовой ширине (при
неотрицательной чувствительности). -/
theorem layerError_anti_mono (c : ℝ) (hc : 0 ≤ c) :
    ∀ b1 b2 : ℕ, b1 ≤ b2 → layerError c b2 ≤ layerError c b1 := by
  intro b1 b2 hle
  induction b2 with
  | zero => simp at hle; subst hle; exact le_refl _
  | succ b2 ih =>
      rcases Nat.lt_or_ge b1 (b2 + 1) with hlt | hge
      · have hb1 : b1 ≤ b2 := by omega
        have hpos : 0 ≤ layerError c b2 := by
          unfold layerError
          positivity
        calc layerError c (b2 + 1) = layerError c b2 / 2 :=
                layerError_antitone c b2
          _ ≤ layerError c b2 := by
              exact div_le_self hpos one_le_two
          _ ≤ layerError c b1 := ih hb1
      · have : b1 = b2 + 1 := Nat.le_antisymm hle hge
        subst this
        exact le_refl _

/-- **Закон выравнивания двух слоёв**: при неотрицательной
чувствительности любое разбиение бюджета `x + (x + 2d)` доминируется
сбалансированным разбиением `(x+d, x+d)` (чётный дисбаланс; нечётный случай
покрыт с точностью до инварианта фактора 2 из `stable_factor_two`). Жадный
цикл обмена ЗАВЕРШАЕТСЯ (`BitAllocTermination.
no_infinite_improving_chain`: конечное пространство распределений +
строгое улучшение ⟹ принцип Дирихле), а в точке остановки
`stable_factor_two` сертифицирует баланс с фактором 2. -/
theorem two_layer_equalize (c : ℝ) (hc : 0 ≤ c) (x d : ℕ) :
    layerError c x + layerError c (x + 2 * d)
      ≥ 2 * layerError c (x + d) := by
  induction d generalizing x with
  | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      exact le_of_eq (by ring)
  | succ d ih =>
      have hant1 : layerError c (x + 1) = layerError c x / 2 := by
        rw [show x + 1 = x + 1 from rfl]
        exact layerError_antitone c x
      have hant2 : layerError c (x + 2 * d + 1) = layerError c (x + 2 * d) / 2 := by
        rw [show x + 2 * d + 1 = (x + 2 * d) + 1 from rfl]
        exact layerError_antitone c (x + 2 * d)
      have h1 : layerError c (x + 2 * d + 2) = layerError c (x + 2 * d) / 4 := by
        rw [show x + 2 * d + 2 = (x + 2 * d + 1) + 1 from rfl,
          layerError_antitone c (x + 2 * d + 1), hant2]
        ring
      have hmono : layerError c (x + 2 * d) ≤ layerError c x :=
        layerError_anti_mono c hc x (x + 2 * d) (by omega)
      have hstep : layerError c x + layerError c (x + 2 * d + 2)
          ≥ layerError c (x + 1) + layerError c (x + 2 * d + 1) := by
        have hpos : 0 ≤ layerError c x := by
          unfold layerError
          positivity
        rw [hant1, hant2, h1]
        linarith
      have hih := ih (x + 1)
      have hshift : layerError c (x + 1) + layerError c ((x + 1) + 2 * d)
          = layerError c (x + 1) + layerError c (x + 2 * d + 1) := by
        rw [show (x + 1) + 2 * d = x + 2 * d + 1 from by omega]
      have hfinal : 2 * layerError c ((x + 1) + d)
          = 2 * layerError c (x + d + 1) := by
        rw [show (x + 1) + d = x + d + 1 from by omega]
      calc layerError c x + layerError c (x + 2 * d + 2)
          ≥ layerError c (x + 1) + layerError c (x + 2 * d + 1) := hstep
        _ = layerError c (x + 1) + layerError c ((x + 1) + 2 * d) := hshift.symm
        _ ≥ 2 * layerError c ((x + 1) + d) := hih
        _ = 2 * layerError c (x + d + 1) := hfinal
        _ = 2 * layerError c (x + (d + 1)) := by
            rw [show x + (d + 1) = x + d + 1 from by omega]


/-- **Дисбаланс влечёт улучшающий обмен**: всякий раз, когда два
слоя разбалансированы более чем на фактор 2 (ошибка
получателя более чем ВДВОЕ превышает ошибку отдающего) и отдающий
ещё держит бит, перенос этого бита СТРОГО уменьшает
полную ошибку. Контрапозиция: у стабильного распределения (нет
строго улучшающего переноса одного бита) каждая ошибка
находится в пределах фактора 2 от любой другой — форма
water-filling, сертифицированная в неподвижной точке жадного цикла. -/
theorem imbalance_yields_gain {n : ℕ} (c : Fin n → ℝ)
    (f : Fin n → ℕ) (j k : Fin n) (hjk : j ≠ k) (hk : 0 < f k)
    (himb : 2 * layerError (c k) (f k) < layerError (c j) (f j)) :
    totalError c (fun l => if l = j then f j + 1 else if l = k then f k - 1 else f l)
      < totalError c f := by
  have hchange := transfer_exact c f j k hjk hk
  rw [hchange]
  have : layerError (c k) (f k) - layerError (c j) (f j) / 2 < 0 := by
    rw [div_eq_mul_inv]
    have hinv : (2:ℝ)⁻¹ = 1/2 := by norm_num
    rw [hinv]
    nlinarith [himb]
  linarith

/-- **Сертификат баланса по фактору 2 в точке без выигрыша**: если НИКАКОЙ
перенос одного бита строго не улучшает распределение, то ошибка каждого слоя
в пределах фактора 2 от ошибки любого другого слоя, у которого ещё есть
бит для отдачи — контрапозиция `imbalance_yields_gain`. Требуются
неотрицательные чувствительности (для диагонали j = k). -/
theorem stable_factor_two {n : ℕ} (c : Fin n → ℝ)
    (f : Fin n → ℕ) (hc : ∀ i, 0 ≤ c i)
    (hnogain : ∀ j k : Fin n, j ≠ k → 0 < f k →
      ¬ totalError c (fun l => if l = j then f j + 1 else
        if l = k then f k - 1 else f l) < totalError c f) :
    ∀ j k : Fin n, f k ≠ 0 →
      layerError (c j) (f j) ≤ 2 * layerError (c k) (f k) := by
  intro j k hk
  by_cases hjk : j = k
  · subst hjk
    -- diagonal: e_j ≤ 2·e_j reduces to layerError nonneg
    have hnn : 0 ≤ layerError (c j) (f j) := by
      unfold layerError
      apply div_nonneg (hc j)
      positivity
    linarith
  · -- contrapositive of imbalance_yields_gain
    by_contra hviol
    have himb : 2 * layerError (c k) (f k) < layerError (c j) (f j) := by
      have : ¬ (layerError (c j) (f j) ≤ 2 * layerError (c k) (f k)) := hviol
      linarith
    have h0k : 0 < f k := Nat.pos_of_ne_zero hk
    exact hnogain j k hjk h0k (imbalance_yields_gain c f j k hjk h0k himb)



/-- **Сертификат качество-объём полного поколения**:
дистиллят поколения n при составном выигрыше
рекурсивной дистилляции (`distill_compound_gain`) И распределении битового
бюджета `f` с неотрицательными чувствительностями `c` (модель
BitAlloc) подчиняется АДДИТИВНОЙ составной оценке — дистиллят
лучше начального ансамбля на линейное накопление
`n·g` с точностью до собственного зазора дистилляции и полной
ошибки квантования развёрнутых битов. Одно неравенство
сертифицирует весь пайплайн рост-сжатие-квантование поколения
относительно бюджета параметров. -/
theorem distill_quant_composite {E S delta c_seq : ℕ → ℝ}
    {c : Fin m → ℝ} {f : Fin m → ℕ} {g : ℝ} (n : ℕ)
    (hc : ∀ l, 0 ≤ c l)
    (hdist : ∀ k ≤ n, S k ≤ E k + delta k)
    (hgrow : ∀ k < n, E (k + 1) + c_seq k ≤ S k)
    (hnet : ∀ k < n, g ≤ c_seq k - delta k) :
    S n + n * g ≤ E 0 + delta n + totalError c f := by
  have hcg := Hagi.Ensemble.distill_compound_gain (E := E) (S := S)
    (delta := delta) (c := c_seq) n hdist hgrow hnet
  have hq : 0 ≤ totalError c f := by
    refine Finset.sum_nonneg fun l _ => ?_
    have := hc l
    unfold layerError
    positivity
  linarith

/-!
### Непрерывный оптимум water-filling

В непрерывной релаксации (вещественные бюджеты битов)
распределение с ВЫРОВНЕННОЙ ОШИБКОЙ (все `c i / 2 ^ f i` равны) минимизирует
полную ошибку среди ВСЕХ распределений с тем же полным бюджетом.
-/

theorem jensen_exp_sum_le {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    n * Real.exp ((Finset.univ.sum y) / n)
      ≤ Finset.univ.sum (fun i => Real.exp (y i)) := by
  have hj := convexOn_exp.map_sum_le
    (t := Finset.univ) (w := fun _ : Fin n => (1:ℝ) / (n:ℝ)) (p := y)
    (fun i _ => by positivity) (by
      rw [← Finset.sum_div]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.smul_one_eq_cast]
      field_simp)
    (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul, mul_one_div] at hj
  have hleft : (Finset.univ.sum y) / (n:ℝ)
      = ∑ i, (1:ℝ)/(n:ℝ) * y i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_comm]
      field_simp
  rw [hleft]
  have hmul : (n:ℝ) * ∑ i, (1:ℝ)/(n:ℝ) * Real.exp (y i)
      = ∑ i, Real.exp (y i) := by
    rw [← Finset.mul_sum, ← mul_assoc]
    field_simp
  calc (n:ℝ) * Real.exp (∑ i, (1:ℝ)/(n:ℝ) * y i)
      ≤ (n:ℝ) * ∑ i, (1:ℝ)/(n:ℝ) * Real.exp (y i) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
    _ = ∑ i, Real.exp (y i) := hmul

noncomputable def totalErrorCont {n : ℕ} (c : Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, c i / 2 ^ (f i)

theorem water_filling_inner_optimum {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (B : ℝ)
    (f g : Fin n → ℝ)
    (hsumf : ∑ i, f i = B) (hsumg : ∑ i, g i = B)
    (halign : ∀ i j, c i / 2 ^ (f i) = c j / 2 ^ (f j)) :
    totalErrorCont c f ≤ totalErrorCont c g := by
  -- reduced to the shared exponential water-filling core
  -- `RankBudget.rankResidual_equalized` with κ = log 2 and unit
  -- budget weights (the dictionary 2^x = exp (x log 2)).
  have hlogtwo : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hkey : ∀ (hh : Fin n → ℝ) (i : Fin n),
      c i / 2 ^ (hh i) = c i * Real.exp (-(Real.log 2) * hh i) := by
    intro hh i
    rw [Real.rpow_def_of_pos two_pos, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring
  have hmu : (0:ℝ) < c ⟨0, hn⟩ / 2 ^ (f ⟨0, hn⟩) :=
    div_pos (hc _) (Real.rpow_pos_of_pos two_pos _)
  have heqf : ∀ j, c j * Real.exp (-(Real.log 2) * f j)
      = c ⟨0, hn⟩ / 2 ^ (f ⟨0, hn⟩) := by
    intro j
    rw [← hkey f j]
    exact halign j ⟨0, hn⟩
  have hcore := rankResidual_equalized
    (c := c) (κ := fun _ => Real.log 2)
    (m := fun _ => 0) (n := fun _ => 1)
    (rstar := f) (r := g)
    (lam := Real.log 2 * (c ⟨0, hn⟩ / 2 ^ (f ⟨0, hn⟩)))
    hc (fun _ => hlogtwo) (mul_pos hlogtwo hmu)
    (fun j => by
      have hj := heqf j
      have hassoc : c j * Real.log 2 * Real.exp (-(Real.log 2) * f j)
          = Real.log 2 * (c j * Real.exp (-(Real.log 2) * f j)) := by ring
      rw [hassoc, hj]
      ring)
    (by simp only [zero_add, mul_one]
        exact hsumf.trans hsumg.symm)
  unfold totalErrorCont
  have hf : ∑ i, c i / 2 ^ (f i)
      = ∑ i, c i * Real.exp (-(Real.log 2) * f i) :=
    Finset.sum_congr rfl (fun i _ => hkey f i)
  have hg : ∑ i, c i / 2 ^ (g i)
      = ∑ i, c i * Real.exp (-(Real.log 2) * g i) :=
    Finset.sum_congr rfl (fun i _ => hkey g i)
  rw [hf, hg]
  exact hcore

/-- **Угловая точка зажатого water-filling для двух слоёв**: при
ограничении неотрицательности `b ≥ 0`, когда даже ПОЛНЫЙ
бюджет на слое 2 оставляет его ошибку выше ошибки слоя 1 при нулевых
битах (`c₁ ≤ c₂/2^B` — выравнивание потребовало бы отрицательных
битов), угловое распределение `(0, B)` оптимально. Доказательство —
ТОЧНАЯ факторизация
`diff = (2^x − 1)·(c₂·2^x/2^B − c₁)/2^x ≥ 0`
— без матанализа. Вместе с `two_layer_equalize` (внутренность)
это завершает оптимум зажатого water-filling для 2 слоёв
(анализ активного множества для n = 2). -/
theorem two_layer_clamped_corner (c1 c2 B x : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hB : 0 ≤ B) (hx0 : 0 ≤ x)
    (hxB : x ≤ B) (hcorner : c1 ≤ c2 / (2:ℝ) ^ B) :
    c1 + c2 / (2:ℝ) ^ B ≤ c1 / (2:ℝ) ^ x + c2 / (2:ℝ) ^ (B - x) := by
  have h2pos : (0:ℝ) < (2:ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have h2B : (0:ℝ) < (2:ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
  have hadd : (2:ℝ) ^ x * (2:ℝ) ^ (B - x) = (2:ℝ) ^ B := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  -- rewrite c2 / 2^(B-x) = (c2 / 2^B) * 2^x
  have hsub : (2:ℝ) ^ (B - x) = (2:ℝ) ^ B / (2:ℝ) ^ x := by
    rw [div_eq_inv_mul, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) x,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [hsub, div_div_eq_mul_div]
  -- goal: c1/2^x + (c2 * 2^x)/2^B ≥ c1 + c2/2^B
  -- exact factorization: diff = (u-1)*(b*u - a)/u
  have hge1 : (1:ℝ) ≤ (2:ℝ) ^ x := by
    exact Real.one_le_rpow (by norm_num) hx0
  have hb : (0:ℝ) < c2 / (2:ℝ) ^ B := div_pos hc2 h2B
  have hinner : c1 ≤ c2 * (2:ℝ) ^ x / (2:ℝ) ^ B := by
    have hmono : c2 / (2:ℝ) ^ B
        ≤ c2 / (2:ℝ) ^ B * (2:ℝ) ^ x :=
      le_mul_of_one_le_right hb.le hge1
    have hform : c2 / (2:ℝ) ^ B * (2:ℝ) ^ x
        = c2 * (2:ℝ) ^ x / (2:ℝ) ^ B := by ring
    rw [hform] at hmono
    exact hcorner.trans hmono
  have hu : (0:ℝ) < (2:ℝ) ^ x := h2pos
  have hb : (0:ℝ) < c2 / (2:ℝ) ^ B := div_pos hc2 h2B
  -- key inequality via exact identity
  have hid : c1 / (2:ℝ) ^ x + c2 * (2:ℝ) ^ x / (2:ℝ) ^ B
      - (c1 + c2 / (2:ℝ) ^ B)
      = ((2:ℝ) ^ x - 1)
          * (c2 * (2:ℝ) ^ x / (2:ℝ) ^ B - c1) / (2:ℝ) ^ x := by
    field_simp
    ring
  have hprod : (0:ℝ) ≤ ((2:ℝ) ^ x - 1)
      * (c2 * (2:ℝ) ^ x / (2:ℝ) ^ B - c1) / (2:ℝ) ^ x := by
    have h1 : (0:ℝ) ≤ (2:ℝ) ^ x - 1 := by linarith
    have h2 : (0:ℝ) ≤ c2 * (2:ℝ) ^ x / (2:ℝ) ^ B - c1 := by
      rw [sub_nonneg]
      exact hinner
    exact div_nonneg (mul_nonneg h1 h2) (le_of_lt h2pos)
  linarith

/-- **Приоритетное выделение бит ранговой головке.** При бюджете `B = 256·d·b` бит на
головку байтовая головка (`256·d` параметров) получает `b` бит на параметр, а ранговая
головка Уолша (`8·d` параметров, `Hagi.Model.Logic.walsh_head_params`) — `32·b` бит;
ошибка слоя меньше в `2^(31·b)` раз. -/
theorem walsh_head_bits_advantage (c : ℝ) {d b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (B : ℕ) (hB : B = 256 * d * b) :
    layerError c (B / (8 * d)) = layerError c (B / (256 * d)) / 2 ^ (31 * b) := by
  have hd256 : (0 : ℕ) < 256 * d := by omega
  rw [hB]
  have h1 : 256 * d * b / (256 * d) = b := by
    rw [Nat.mul_comm (256 * d) b]
    exact Nat.mul_div_cancel _ hd256
  have h2 : 256 * d * b / (8 * d) = 32 * b := by
    rw [show 256 * d * b = 8 * d * (32 * b) by ring, Nat.mul_comm (8 * d) (32 * b)]
    exact Nat.mul_div_cancel _ (by omega)
  rw [h1, h2]
  unfold layerError
  rw [show (32 * b : ℕ) = b + 31 * b by omega, pow_add, div_div]

end Hagi.Budget
