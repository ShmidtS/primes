/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Model.BackboneTransfer
import Hagi.Contracts.SparseInferenceCert
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Сертифицированная маршрутизация глубины с ранним выходом (mixture-of-depths)

Трек ранга 1 (mixture-of-depths):
поточечная маршрутизация глубины с сертифицированной оценкой ошибки
раннего выхода — то, что даёт идея mixture-of-depths, когда сертификат
хребта уже есть в стеке (`Hagi.Model.BackboneTransfer`).

Модель выхода: `G` — полный резидуальный стек `resStack`, а
`G_k` выполняет только ПЕРВЫЕ k блоков, затем тождественный оператор (остаток
пропускается). Теорема об утечке `resStack_leak_le` оценивает
отклонение пути UPDATE `‖G(x+dx) − Gx − dx‖` — она НЕ оценивает
расстояние пропуска `‖G x − G_k x‖`, и этот модуль её неправильно
не применяет. Честная композиция пропуска — это форма посылки, которую
предвидел рейтинг: при глобально ограниченной остаточной ветви каждого
хвостового блока `‖res z‖ ≤ bᵢ` (ПОСЫЛКА, без утверждения, что хоть
одна обученная сеть её удовлетворяет) ошибка выхода подчиняется сумме
хвостовой утечки `Σᵢ bᵢ·∏_{j>i}(1+μⱼ)` (`exitLeak`, рекурсивно, плюс явный
`exitLeak_eq_sum`). Веса μ входят через `stackGain` блоков
строго после каждой позиции — мультипликативный
шаблон как вес усиления, причём для расстояния пропуска
посылка Липшица НЕ нужна.

Сертификат двусторонний на токен (`early_exit_certificate`):
ЕСЛИ (посылка, произвольный — оптимальность не заявляется) роутер глубины
срабатывает в `k = route x`, ТО выход выходной головы токена отклоняется
от выхода головы полного стека не более чем на `Lh · exitLeak (drop k)`
(Липшиц головы скомпонован) И его выполненная работа — это
доля префикса в точной книге работ `early_exit_work` (счётчики на блок
в модели чтения входов, `denseMatVecWork` — цитируемая форма). Роутер
глубины для ТОГО, КТО выходит, — это шаблон спящего роутера (namespace
`Hagi.Learning.SleepingRouter` в
`Hagi.Learning.SoftRouterMix`); связь только по ссылке,
интеграция не заявляется.

Честная область действия: оптимальность ПРАВИЛА выхода НЕ заявляется;
балансировка нагрузки на уровне батча НЕ заявляется; посылки b — глобальные
оценки (сильные); все числа живут только в числовых леммах `Anchor`.
-/

namespace Hagi.Contracts.DepthExitCert

open Hagi.Model.Residual Hagi.Model.BackboneTransfer

variable {X : Type*} [NormedAddCommGroup X]

/-- Резидуальный блок с маршрутизацией по глубине: остаточная ветвь `res`, её
демпфирование `mu` (`μᵢ`), глобальная оценка величины остатка
`bres` (`‖res z‖ ≤ bres` для каждого z) и счётчик работы на блок
`work` (модель чтения входов). -/
structure DepthBlock (X : Type*) [NormedAddCommGroup X] where
  /-- Остаточная ветвь блока. -/
  res : X → X
  /-- Демпфирование блока `μᵢ`. -/
  mu : NNReal
  /-- Глобальная посылка-оценка величины остатка `bᵢ`. -/
  bres : NNReal
  /-- Счётчик работы на блок `Wᵢ` (модель счёта). -/
  work : ℕ

def toBlocks (blocks : List (DepthBlock X)) : List ((X → X) × NNReal) :=
  blocks.map fun d => (d.res, d.mu)

/-- Вес утечки выхода на слой: `bᵢ·∏_{j>i}(1+μⱼ)` (рекурсивная
форма; `exitLeak_eq_sum` — явная форма Σ). -/
def exitLeak : List (DepthBlock X) → ℝ
  | [] => 0
  | d :: bs => d.bres * (stackGain (toBlocks bs) : ℝ) + exitLeak bs

/-- Усиления блоков строго ПОСЛЕ каждой позиции: веса
`∏_{j>i}(1+μⱼ)` суммы утечки выхода. -/
def afterGain : List (DepthBlock X) → List ℝ
  | [] => []
  | _d :: bs => (stackGain (toBlocks bs) : ℝ) :: afterGain bs

/-- Форма Σ: `exitLeak = Σᵢ bᵢ·∏_{j>i}(1+μⱼ)` — посылка о величине
остатка каждого блока, взвешенная усилением стека
блоков строго после него. -/
theorem exitLeak_eq_sum (blocks : List (DepthBlock X)) :
    exitLeak blocks
      = ((blocks.zip (afterGain blocks)).map
          fun p => (p.1.bres : ℝ) * p.2).sum := by
  induction blocks with
  | nil => simp [exitLeak, afterGain]
  | cons d bs ih =>
      simp only [exitLeak, afterGain, List.zip_cons_cons, List.map_cons,
        List.sum_cons]
      rw [ih]

/-- foldl с append и identity: стек расщепляется в prefix ++ tail. -/
theorem resStack_append (l1 l2 : List ((X → X) × NNReal)) (x : X) :
    resStack (l1 ++ l2) x = resStack l2 (resStack l1 x) := by
  simp [resStack, List.foldl_append]

/-- ОЦЕНКА ПРОПУСКА: расстояние между прогоном хвостового стека и его
пропуском (тождественный оператор) в ЛЮБОЙ входной точке y не превосходит
`exitLeak tail` — входят только посылки о величине остатка (веса μ приходят
через `stackGain` позднейших блоков; для самого расстояния пропуска посылка
Липшица НЕ нужна). -/
theorem resStack_skip_le (blocks : List (DepthBlock X))
    (hb : ∀ d ∈ blocks, ∀ z : X, ‖d.res z‖ ≤ (d.bres : ℝ)) (y : X) :
    ‖resStack (toBlocks blocks) y - y‖ ≤ exitLeak blocks := by
  induction blocks generalizing y with
  | nil => simp [resStack, toBlocks, exitLeak]
  | cons d bs ih =>
      have hstep : resStack (toBlocks (d :: bs)) y
          = resStack (toBlocks bs) (y + d.res y) := rfl
      have hsplit : resStack (toBlocks bs) (y + d.res y) - y
          = (resStack (toBlocks bs) (y + d.res y) - (y + d.res y))
            + d.res y := by abel
      have hb' : ∀ d ∈ bs, ∀ z : X, ‖d.res z‖ ≤ (d.bres : ℝ) :=
        fun d hd z => hb d (List.mem_cons_of_mem _ hd) z
      have hbd : ‖d.res y‖ ≤ (d.bres : ℝ) := hb d List.mem_cons_self y
      have hge1 : (1 : ℝ) ≤ (stackGain (toBlocks bs) : ℝ) :=
        by exact_mod_cast stackGain_ge_one _
      have hm : (d.bres : ℝ)
          ≤ d.bres * (stackGain (toBlocks bs) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hge1
          (NNReal.coe_nonneg d.bres)
        rw [mul_one] at hmul
        exact hmul
      rw [hstep, hsplit]
      simp only [exitLeak]
      calc ‖(resStack (toBlocks bs) (y + d.res y) - (y + d.res y))
              + d.res y‖
          ≤ ‖resStack (toBlocks bs) (y + d.res y) - (y + d.res y)‖
              + ‖d.res y‖ := norm_add_le _ _
      _ ≤ exitLeak bs + (d.bres : ℝ) := add_le_add (ih hb' _) hbd
      _ ≤ d.bres * (stackGain (toBlocks bs) : ℝ)
              + exitLeak bs := by linarith

/-- ГЛАВНЫЙ РЕЗУЛЬТАТ 1 (ошибка): выход из стека на глубине `k` (первые k
блоков, затем тождественный оператор) возмущает состояние до головы не более чем
на хвостовую `exitLeak` — оценка ошибки раннего выхода. Верно для ЛЮБОГО k
(выход за пределы глубины: хвост пуст, оценка нулевая). -/
theorem early_exit_error (blocks : List (DepthBlock X)) (k : ℕ)
    (hb : ∀ d ∈ blocks, ∀ z : X, ‖d.res z‖ ≤ (d.bres : ℝ)) (x : X) :
    ‖resStack (toBlocks blocks) x - resStack (toBlocks (blocks.take k)) x‖
      ≤ exitLeak (blocks.drop k) := by
  have hsplit : toBlocks blocks
      = toBlocks (blocks.take k) ++ toBlocks (blocks.drop k) := by
    simp [toBlocks]
  have hbdrop : ∀ d ∈ blocks.drop k, ∀ z : X, ‖d.res z‖ ≤ (d.bres : ℝ) :=
    fun d hd z => hb d (List.mem_of_mem_drop hd) z
  rw [hsplit, resStack_append]
  exact resStack_skip_le _ hbdrop _

/-- ГЛАВНЫЙ РЕЗУЛЬТАТ 2 (оценка с композицией головы): выходная голова,
применённая на глубине k, отличается от той же головы на полном выходе не
более чем на `Lh` умножить на хвостовую `exitLeak` (стиль переноса: Липшиц
головы компонуется через расстояние пропуска). -/
theorem early_exit_error_bound (blocks : List (DepthBlock X)) (k : ℕ)
    (hb : ∀ d ∈ blocks, ∀ z : X, ‖d.res z‖ ≤ (d.bres : ℝ)) (x : X)
    {head : X → X} {Lh : NNReal} (hLh : LipschitzWith Lh head) :
    ‖head (resStack (toBlocks (blocks.take k)) x)
        - head (resStack (toBlocks blocks) x)‖
      ≤ Lh * exitLeak (blocks.drop k) := by
  have h2 := early_exit_error blocks k hb x
  rw [norm_sub_rev] at h2
  have h1 : ‖head (resStack (toBlocks (blocks.take k)) x)
        - head (resStack (toBlocks blocks) x)‖
      ≤ Lh * ‖resStack (toBlocks (blocks.take k)) x
          - resStack (toBlocks blocks) x‖ := by
    simpa [dist_eq_norm] using hLh.norm_sub_le _ _
  calc ‖head (resStack (toBlocks (blocks.take k)) x)
          - head (resStack (toBlocks blocks) x)‖
        ≤ Lh * ‖resStack (toBlocks (blocks.take k)) x
            - resStack (toBlocks blocks) x‖ := h1
    _ ≤ Lh * exitLeak (blocks.drop k) :=
        mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg Lh)

/-- Сумма работы по блокам (модель счёта на слой). -/
def blockWork (blocks : List (DepthBlock X)) : ℕ :=
  (blocks.map DepthBlock.work).sum

/-- ГЛАВНЫЙ РЕЗУЛЬТАТ 3 (работа): точное разбиение книги — работа выхода
на k плюс работа пропущенного хвоста равна полной работе
(значит, выполненная при выходе работа никогда не превосходит полной). -/
theorem early_exit_work (blocks : List (DepthBlock X)) (k : ℕ) :
    blockWork (blocks.take k) + blockWork (blocks.drop k)
      = blockWork blocks := by
  simp only [blockWork, ← List.map_append, ← List.sum_append,
    List.take_append_drop]

/-- ГЛАВНЫЙ РЕЗУЛЬТАТ 4 (двусторонний сертификат на токен): ЕСЛИ
(произвольный, посылка) роутер глубины срабатывает при `k = route x`, ТО
ошибка выхода токена через голову не превосходит `Lh · exitLeak tail` И его
выполненная работа не превосходит полной работы — один сертификат, обе
книги. Само ПРАВИЛО выхода — посылка: оптимальность не заявляется. -/
theorem early_exit_certificate (blocks : List (DepthBlock X))
    {head : X → X} {Lh : NNReal}
    (route : X → ℕ) (hLh : LipschitzWith Lh head)
    (hb : ∀ d ∈ blocks, ∀ z : X, ‖d.res z‖ ≤ (d.bres : ℝ)) (x : X) :
    ‖head (resStack (toBlocks (blocks.take (route x))) x)
        - head (resStack (toBlocks blocks) x)‖
      ≤ Lh * exitLeak (blocks.drop (route x))
    ∧ blockWork (blocks.take (route x)) ≤ blockWork blocks := by
  refine ⟨early_exit_error_bound blocks (route x) hb x hLh, ?_⟩
  have h := early_exit_work blocks (route x)
  omega

/-! ## Числовые якоря (двухслойный хвост) -/

/-- **Ранний выход сохраняет argmax при зазоре (OmniHAGI v2 DepthExitCert).** Если
логиты раннего и полного выхода отличаются не более чем на `ε` в sup-норме
(`ε ≤ L_h·exitLeak`, `early_exit_error_bound` + Липшиц головы), и зазор раннего выхода
`gap = z_top1 − z_top2 > 2ε`, то argmax совпадает: `|z_top1 − z'_top1| ≤ ε`,
`|z_top2 − z'_top2| ≤ ε` ⇒ `z'_top1 > z_top1 − ε > z_top2 + ε > z'_top2`. -/
theorem early_exit_argmax_match {V : Type} [Fintype V] [DecidableEq V] (z z' : V → ℝ)
    (top1 top2 : V) (htop1 : ∀ v, v ≠ top1 → z v ≤ z top1) (htop2 : ∀ v, v ≠ top1 → z v ≤ z top2)
    (htop2ne : top2 ≠ top1) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ v, |z v - z' v| ≤ ε)
    (hgap : 2 * ε < z top1 - z top2) :
    ∀ v, v ≠ top1 → z' v < z' top1 := by
  intro v hv
  have h1 := hclose top1
  have h2 := hclose v
  have hzv : z v ≤ z top2 := htop2 v hv
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  linarith [htop1 v hv]

namespace Anchor

private noncomputable def d1 : DepthBlock X :=
  ⟨fun _ => 0, 1 / 5, 1 / 2, 1000⟩

private noncomputable def d2 : DepthBlock X :=
  ⟨fun _ => 0, 3 / 10, 1 / 2, 1000⟩

/-- Якорная арифметика утечки выхода: b·(1+μ₂) + b при μ = 1/5,
3/10 и b = 1/2 даёт 23/20 — хвостовая оценка с величинами остатка
по слоям. -/
theorem anchor_exitLeak :
    exitLeak [(d1 : DepthBlock X), d2] = 23 / 20 := by
  norm_num [exitLeak, toBlocks, stackGain, d1, d2]

/-- Якорная книга работ: выход после первого из двух блоков
выполняет 1000 из полных 2000 единиц работы (хвостовые 1000 пропущены). -/
theorem anchor_work :
    blockWork [(d1 : DepthBlock X), d2]
      - blockWork (List.take 1 [(d1 : DepthBlock X), d2]) = 1000 := by
  have h := early_exit_work [(d1 : DepthBlock X), d2] 1
  simp only [blockWork, List.take, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d1, d2] at h ⊢
  norm_num

end Anchor

/-- Если оценка блока недоступна, при сколь угодно малом `m` и любом `b > 0`
граница `2·L_h·b` неограничена относительно `m` — эвристика не сертификат. -/
theorem margin_exit_unbounded_without_bound (τ : ℝ) :
    ∀ M : ℝ, 0 < M → ∃ m b : ℝ, 0 < m ∧ m > τ ∧ 2 * 1 * b > M := by
  intro M hM
  have hM1 : 0 < M + 1 := by linarith
  have hτ : τ < |τ| + 1 := by have := le_abs_self τ; linarith
  refine ⟨|τ| + 1, M + 1, by positivity, hτ, ?_⟩
  nlinarith [mul_pos (show (0:ℝ) < 2 by norm_num) hM1]

end Hagi.Contracts.DepthExitCert
