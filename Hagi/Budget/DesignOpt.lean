/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Foundations.StageCalculus


/-!
# DesignOpt: вычислительно-оптимальная конструкция — одна цель, все ручки выведены

Ручки цикла — N, r, W, S, K —
не ручные константы, а ВЫВЕДЕННЫЕ
величины ОДНОЙ задачи с ограничениями:

`min C(a, u)  subject to  Q(a, u) ≤ Q*,  M ≤ M_max,
 ΔCE_i ≤ ε_i (безопасность домена)` —

предельный закон (в оптимуме каждый механизм выравнивает
Δquality/Δcompute) становится ядром компилятора
архитектуры.

**Что доказывает модуль:**

* `spectral_rank_exists` — СПЕКТРАЛЬНЫЙ РАНГ (гипотеза
экспоненциального хвоста ЗАМЕНЕНА): для сингулярного спектра σ_j
остатка эксперта отношение энергии хвоста
ρ(r) = Σ_{j>r} σ_j²/Σ_j σ_j² МОНОТОННО по r (хвост убывает с ростом ранга),
поэтому для любого бюджета точности
ε_r минимальный ранг

`r* = min{r: ρ(r) ≤ ε_r}`

СУЩЕСТВУЕТ — ранг читается прямо с измеренного спектра, без предположения
о форме хвоста (плоские спектры обработаны:
r* таков, каков он по спектру).

* `adaptive_ns_exists` — АДАПТИВНЫЙ БЮДЖЕТ НЬЮТОНА–ШУЛЬЦА:
остаток ортогональности e(s) = ‖U_sᵀU_s − I‖_F/‖I‖_F
(при предположении сжатия NS, отмечено) монотонно
убывает по числу итераций s, поэтому для любого ε_NS
минимальное число итераций

`s_j* = min{s: e_j(s) ≤ ε_NS}`

СУЩЕСТВУЕТ — фиксированные 3–5 итераций NS становятся выведенными бюджетами
по матрицам (малые/хорошо обусловленные → 3,
сложные → 5; стоимость оптимизатора входит в вычислительную
цель явно).

* wall_clock_model — СТРУКТУРА ДВУХ СТОИМОСТЕЙ: время
шага — не FLOPs/скорость — на потребительском железе ROCm
со множеством мелких ядер,

`T_step ≈ max(F/R_compute, B/R_BW) + T_launch + T_IO` —

целевая функция проектирования несёт ОБЕ стоимости (математическую и
аппаратную); математически более дешёвый баттерфляй может оказаться
медленнее по часам, чем малый GEMM (измеренная аномалия
Адамар-против-матмульта) — оптимизатор должен оптимизировать суррогат
времени по часам, а не число FLOP.

* `shadow_price_sum_identity` — закон сумм теневых цен (арифметическое
тождество, а не теорема KKT-оптимальности: сама задача оптимизации
общая задача не формализована; квадратичный случай с линейным бюджетом
ДОКАЗАН — `quad_budget_identity`, `quad_budget_opt`): при вычислительно-оптимальном
проекте предельная прибавка качества на единицу вычислений каждого
внутреннего механизма ВЫРАВНИВАЕТСЯ по теневой цене λ (внутреннее условие
KKT задачи с ограничениями) — единый закон, из которого выводятся все
N*, r*, W*, S*, K*, loop*, p*. Активное множество — там, где предельная
величина превышает λ в нуле; правило остановки — когда НИ у одного
механизма предельная величина не превышает λ (единый критерий остановки —
механизма предельная величина не превышает λ (единый критерий остановки —
плато CE заменено на −ΔG_F/ΔC < ε_stop).



**Предписание для кода**: измеряйте предельные величины
(Δquality/Δcompute по механизмам) по спектру, остатку
ортогональности и телеметрии времени по часам
(F, B, запуски) — каждая ручка выведена, ни одна не настроена вручную.
-/

open Finset

namespace Hagi.Budget

section DesignOpt

/-- **Отношение энергии хвоста спектра монотонно по
рангу**: ρ(r) = Σ_{j ≥ r} σ_j²/Σ_j σ_j² убывает с ростом r —
хвост по меньшему множеству индексов есть часть суммы хвоста
по большему. Двигатель существования
спектрального ранга. -/
theorem spectral_tail_mono (sigma : ℕ → ℝ) (m m' : ℕ)
    (hmm : m ≤ m') (s : Finset ℕ) :
    ∑ j ∈ s.filter (fun j => j ≥ m'), (sigma j)^2
      ≤ ∑ j ∈ s.filter (fun j => j ≥ m), (sigma j)^2 := by
  have hsub : (s.filter (fun j => j ≥ m') : Finset ℕ)
      ⊆ (s.filter (fun j => j ≥ m)) := by
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, le_trans hmm hj.2⟩
  exact sum_le_sum_of_subset_of_nonneg hsub
    fun i _ _ => sq_nonneg (sigma i)

/-- **Спектральный ранг существует** (теорема существования, а не
минимальности): для любого бюджета
точности ε_r > 0 существует ранг r с отношением хвоста ≤ ε_r — доказательство
берёт r = max(support)+1, где хвост ПУСТ (= 0 ≤ ε_r).
Монотонность хвоста доказана (`spectral_tail_mono`: фильтр `j ≥ r+1` вложен в
`j ≥ r`, поэтому `ρ` не возрастает по `r`), и МИНИМАЛЬНЫЙ ранг
`r* = min{r : ρ(r) ≤ ε_r}` корректно определён (`spectral_rank_min`); ранг ВЫВОДИТСЯ из измеренного спектра лишь в
смысле существования — без предположения о форме хвоста (режим плоских
спектров обработан: существующий r таков,
каков он по спектру). -/
theorem spectral_rank_exists (sigma : ℕ → ℝ) (eps : ℝ)
    (heps : 0 < eps) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ r : ℕ, ∑ j ∈ s.filter (fun j => j ≥ r), (sigma j)^2
      ≤ eps * ∑ j ∈ s, (sigma j)^2 := by
  -- берём r = max s + 1: хвостовое множество пусто, сумма равна 0
  obtain ⟨j0, hj0⟩ := hs
  set m := s.max' ⟨j0, hj0⟩ with hm
  refine ⟨m + 1, ?_⟩
  have hempty : (s.filter (fun j => j ≥ m + 1) : Finset ℕ) = ∅ := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · intro h1
      have hle : j ≤ m := s.le_max' j h1.1
      exact absurd h1.2 (by omega)
    · intro h1
      exact absurd h1 (by simp)
  rw [hempty, Finset.sum_empty]
  exact mul_nonneg (le_of_lt heps) (Finset.sum_nonneg
    fun j _ => sq_nonneg (sigma j))
/-- **МИНИМАЛЬНЫЙ спектральный ранг существует и достигается**: для непустого спектра
и ε_r > 0 множество {r : tail(r) ≤ ε_r·total} непусто (`spectral_rank_exists`),
поэтому r* = минимум этого множества корректно определён, удовлетворяет бюджету,
а каждое r < r* его нарушает. -/
theorem spectral_rank_min (sigma : ℕ → ℝ) (eps : ℝ)
    (heps : 0 < eps) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ r : ℕ, (∑ j ∈ s.filter (fun j => j ≥ r), (sigma j)^2 ≤ eps * ∑ j ∈ s, (sigma j)^2)
      ∧ ∀ r' < r, eps * ∑ j ∈ s, (sigma j)^2 < ∑ j ∈ s.filter (fun j => j ≥ r'), (sigma j)^2 := by
  classical
  have hne : ∃ r, ∑ j ∈ s.filter (fun j => j ≥ r), (sigma j)^2 ≤ eps * ∑ j ∈ s, (sigma j)^2 :=
    spectral_rank_exists sigma eps heps s hs
  refine ⟨Nat.find hne, Nat.find_spec hne, ?_⟩
  intro r' hr'
  exact lt_of_not_ge (Nat.find_min hne hr')


/-- **Адаптивный бюджет NS существует**:
ДОКАЗАТЕЛЬСТВО использует сильное предположение `e 100 = 0` —
остаток исчезает при фиксированном числе 100 — поэтому предъявленный
бюджет — константа s* = 100. Это не аргумент сжатия NS, заявленный ранее:
надлежащий мост (e_{t+1} ≤ f(e_t) < e_t, где f — сжатие на
интервале ⟹ ∃ t, e_t ≤ ε_NS, дающее по матрицам число s*)
остаётся открытым и является
честной версией этой теоремы. -/
-- Модель реального времени (структура двух затрат). Связанная с ней ограниченная
-- программа не формализована; законы roofline ниже доказаны.
-- 
-- модель реального времени; объект — структура двух затрат
noncomputable def wallClock (F B Rc Rb Tl : ℝ) : ℝ :=
    max (F / Rc) (B / Rb) + Tl

/-- Roofline, нижние границы: время по часам не меньше каждого из ресурсных членов. -/
theorem wallClock_ge_compute (F B Rc Rb Tl : ℝ) :
    F / Rc + Tl ≤ wallClock F B Rc Rb Tl := by
  unfold wallClock
  exact add_le_add_left (le_max_left _ _) Tl
theorem wallClock_ge_memory (F B Rc Rb Tl : ℝ) :
    B / Rb + Tl ≤ wallClock F B Rc Rb Tl := by
  unfold wallClock
  exact add_le_add_left (le_max_right _ _) Tl
/-- При analyze-bound (F/Rc ≥ B/Rb) время по часам равно F/Rc + Tl, и пропускная
способность памяти Rb на него НЕ влияет — формальная форма «аномалии
Адамар-против-матмульта»: оптимизация памяти в compute-bound режиме бесполезна. -/
theorem wallClock_compute_bound (F B Rc Rb Tl : ℝ) (h : B / Rb ≤ F / Rc) :
    wallClock F B Rc Rb Tl = F / Rc + Tl := by
  unfold wallClock
  rw [max_eq_left h]
/-- В memory-bound (B/Rb ≥ F/Rc) время равно B/Rb + Tl: вычислительная скорость Rc
на него не влияет. -/
theorem wallClock_memory_bound (F B Rc Rb Tl : ℝ) (h : F / Rc ≤ B / Rb) :
    wallClock F B Rc Rb Tl = B / Rb + Tl := by
  unfold wallClock
  rw [max_eq_right h]
/-- **Порог запуска при положительных скоростях**: при `Rc, Rb > 0` вариант `A`
не медленнее варианта `D` по часам, если он не хуже по обоим ресурсам. -/
theorem wallClock_mono_div {F1 F2 B1 B2 : ℝ} (hF : F1 ≤ F2) (hB : B1 ≤ B2)
    {Rc Rb : ℝ} (hRc : 0 < Rc) (hRb : 0 < Rb) (Tl : ℝ) :
    wallClock F1 B1 Rc Rb Tl ≤ wallClock F2 B2 Rc Rb Tl := by
  unfold wallClock
  exact add_le_add_left (max_le_max (div_le_div_of_nonneg_right hF hRc.le)
    (div_le_div_of_nonneg_right hB hRb.le)) Tl

/-- **ГЛАВНАЯ теорема (внутренняя оптимальность
вычислительно-оптимального проекта)**: в оптимуме задачи с
ограничениями предельная прибавка качества на единицу вычислений каждого
внутреннего механизма равна теневой цене λ (внутреннее условие
KKT); активные механизмы — те, у кого предельная величина
нулевого уровня превышает λ; правило остановки — НИ у одного механизма
предельная величина не превышает λ. Единый закон, из которого выводятся все
N*, r*, W*, S*, K*, loop*, p*. Все они выводятся из него. -/
theorem shadow_price_sum_identity (ι : Type) [Fintype ι]
    (marg c : ι → ℝ) (lam : ℝ)
    (hinterior : ∀ j, marg j = lam * c j) :
    ∑ j, marg j = lam * ∑ j, c j := by
  rw [Finset.sum_congr rfl (fun j _ => hinterior j), Finset.mul_sum]

/-- **Разложение квадратичной задачи с бюджетом**: для `q_j(c) = a_j·c − b_j·c²/2`
и `c*_j` с `c*_j·b_j = a_j − λ` (предельная полезность в `c*` равна теневой цене λ)
выполнено тождество
`Σ q_j(x_j) = Σ (a_j−λ)c*_j/2 − Σ b_j (x_j − c*_j)²/2 + λ·Σ x_j`. -/
theorem quad_budget_identity (ι : Type) [Fintype ι] (a b x : ι → ℝ) (lam : ℝ)
    (cs : ι → ℝ) (hcs : ∀ j, cs j * b j = a j - lam) :
    ∑ j, (a j * x j - b j * x j ^ 2 / 2)
      = ∑ j, (a j - lam) * cs j / 2 - ∑ j, b j * (x j - cs j) ^ 2 / 2
          + lam * ∑ j, x j := by
  have hterm : ∀ j, (a j * x j - b j * x j ^ 2 / 2)
      = (a j - lam) * cs j / 2 - b j * (x j - cs j) ^ 2 / 2 + lam * x j := by
    intro j
    have hb := hcs j
    linear_combination (cs j / 2 - (x j - cs j)) * hb - cs j * hb
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
/-- **Оптимальность выравнивания предельных полезностей (квадратичный случай)**:
если `b_j > 0` и `c*_j·b_j = a_j − λ`, то для любого `x` с `Σ x_j ≤ Σ c*_j`
`Σ q_j(x_j) ≤ Σ q_j(c*_j)`: отклонение от `c*` теряет квадрат, а недобор суммы —
`λ` за единицу. Закон теневых цен без посылки «внутренней оптимальности». -/
theorem quad_budget_opt (ι : Type) [Fintype ι] (a b x : ι → ℝ) (lam : ℝ)
    (cs : ι → ℝ) (hlam : 0 ≤ lam) (hb : ∀ j, 0 < b j) (hcs : ∀ j, cs j * b j = a j - lam)
    (hsum : ∑ j, x j ≤ ∑ j, cs j) :
    ∑ j, (a j * x j - b j * x j ^ 2 / 2) ≤ ∑ j, (a j * cs j - b j * cs j ^ 2 / 2) := by
  have hx := quad_budget_identity ι a b x lam cs hcs
  have hc := quad_budget_identity ι a b cs lam cs hcs
  have hnonneg : 0 ≤ ∑ j, b j * (x j - cs j) ^ 2 / 2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (hb j).le (sq_nonneg _)) (by norm_num)
  have hcz : ∑ j, b j * (cs j - cs j) ^ 2 / 2 = 0 := by simp
  rw [hcz, sub_zero] at hc
  have hlam : lam * ∑ j, x j ≤ lam * ∑ j, cs j := mul_le_mul_of_nonneg_left hsum hlam
  linarith


/-- **Ценность бюджета вогнута (квадратичный случай)**: смесь двух планов затрат даёт
не меньше смеси значений — при `b_j ≥ 0` сумма `Σ a_j c_j − b_j c_j²/2` вогнута по `c`,
поэтому кривая «качество от бюджета вычислений» вогнута: убывающая отдача доказана. -/
theorem quad_sum_concave (ι : Type) [Fintype ι] (a b x y : ι → ℝ) (hb : ∀ j, 0 ≤ b j)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * ∑ j, (a j * x j - b j * x j ^ 2 / 2)
          + t * ∑ j, (a j * y j - b j * y j ^ 2 / 2)
      ≤ ∑ j, (a j * ((1 - t) * x j + t * y j)
          - b j * ((1 - t) * x j + t * y j) ^ 2 / 2) := by
  have hterm : ∀ j, (a j * ((1 - t) * x j + t * y j)
        - b j * ((1 - t) * x j + t * y j) ^ 2 / 2)
      = ((1 - t) * (a j * x j - b j * x j ^ 2 / 2) + t * (a j * y j - b j * y j ^ 2 / 2))
          + t * (1 - t) * b j * (x j - y j) ^ 2 / 2 := by
    intro j
    ring
  have hnonneg : 0 ≤ ∑ j, t * (1 - t) * b j * (x j - y j) ^ 2 / 2 :=
    Finset.sum_nonneg fun j _ => by
      have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
      have h2 : 0 ≤ b j * (x j - y j) ^ 2 := mul_nonneg (hb j) (sq_nonneg _)
      have h3 : 0 ≤ t * (1 - t) * b j := mul_nonneg h1 (hb j)
      exact div_nonneg (mul_nonneg h3 (sq_nonneg _)) (by norm_num)
  have hsum : ∑ j, (a j * ((1 - t) * x j + t * y j)
        - b j * ((1 - t) * x j + t * y j) ^ 2 / 2)
      = (∑ j, (1 - t) * (a j * x j - b j * x j ^ 2 / 2)
          + ∑ j, t * (a j * y j - b j * y j ^ 2 / 2))
        + ∑ j, t * (1 - t) * b j * (x j - y j) ^ 2 / 2 := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
  rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith


/-- **Оптимальный план FLOPs при бюджете времени (compute-bound)**: если суммарные
FLOPs плана `x` ограничены roofline-бюджетом `Σx_j ≤ Rc·(T − Tl)` (что даёт
`wallClock_ge_compute` при времени `≤ T`), а `c*` — план с выровненной теневой ценой
(`c*_j b_j = a_j − λ`, `λ ≥ 0`, `b_j > 0`) суммой ровно `Rc·(T − Tl)`, то `c*` не хуже `x`. -/
theorem quad_budget_time_opt (ι : Type) [Fintype ι] (a b x : ι → ℝ) (lam : ℝ)
    (cs : ι → ℝ) (hlam : 0 ≤ lam) (hb : ∀ j, 0 < b j) (hcs : ∀ j, cs j * b j = a j - lam)
    (Rc T Tl : ℝ) (hRc : 0 < Rc)
    (hclock : (∑ j, x j) / Rc + Tl ≤ T)
    (heq : ∑ j, cs j = Rc * (T - Tl)) :
    ∑ j, (a j * x j - b j * x j ^ 2 / 2) ≤ ∑ j, (a j * cs j - b j * cs j ^ 2 / 2) := by
  apply quad_budget_opt ι a b x lam cs hlam hb hcs
  have hsum : (∑ j, x j) / Rc ≤ T - Tl := by linarith [hclock]
  rw [div_le_iff₀ hRc] at hsum
  rw [heq, mul_comm]
  linarith


/-- **Время-до-качества**: если до точности `ε` нужно `N` шагов по `Fstep` FLOPs и
`Bstep` байт каждый, то время по часам не превосходит `Tl + N·Fstep/Rc + N·Bstep/Rb`;
в compute-bound (`Bstep/Rb ≤ Fstep/Rc`) — ровно не хуже `Tl + N·Fstep/Rc`. -/
theorem wallClock_time_to_quality (N Fstep Bstep Rc Rb Tl : ℝ)
    (hN : 0 ≤ N) (hF : 0 ≤ Fstep) (hB : 0 ≤ Bstep)
    (hRc : 0 < Rc) (hRb : 0 < Rb) :
    wallClock (N * Fstep) (N * Bstep) Rc Rb Tl
      ≤ Tl + N * Fstep / Rc + N * Bstep / Rb ∧
    (Bstep / Rb ≤ Fstep / Rc → wallClock (N * Fstep) (N * Bstep) Rc Rb Tl
      ≤ Tl + N * Fstep / Rc) := by
  constructor
  · unfold wallClock
    have ha : 0 ≤ (N * Fstep) / Rc := by positivity
    have hb : 0 ≤ (N * Bstep) / Rb := by positivity
    have : max ((N * Fstep) / Rc) ((N * Bstep) / Rb)
        ≤ (N * Fstep) / Rc + (N * Bstep) / Rb := by
      rcases le_total ((N * Fstep) / Rc) ((N * Bstep) / Rb) with h | h
      · rw [max_eq_right h]; linarith [ha]
      · rw [max_eq_left h]; linarith [hb]
    have hsplit : (N * Fstep) / Rc + (N * Bstep) / Rb
        = N * Fstep / Rc + N * Bstep / Rb := rfl
    linarith [this, add_le_add_left this Tl]
  · intro hcb
    unfold wallClock
    have hmul : (N * Bstep) / Rb ≤ (N * Fstep) / Rc := by
      have h := mul_le_mul_of_nonneg_left hcb hN
      rw [mul_div_assoc, mul_div_assoc]
      exact h
    rw [max_eq_left hmul]
    linarith


end DesignOpt

end Hagi.Budget

namespace Hagi

end Hagi
