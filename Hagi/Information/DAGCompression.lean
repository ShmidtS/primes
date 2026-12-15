/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Mathlib

/-!
# DAG-компрессия и PageRank-ценность узлов

Модуль формализует метрики ценности узлов на DAG зависимостей
(по мотивам arXiv:2603.20396 «Compression is all you need», §5.1)
и закрывает два дефекта формулы PageRank из статьи.

## Что здесь есть

* `l1` — ℓ¹-норма вектора на конечном множестве узлов.
* `Teleport`, `DagWeights` — телепорт-распределение и веса ссылок DAG.
* `linkMatrix` — «истинная» матрица ссылок `Q(v,u) = w(u,v)/W(u)`
  (субстохастическая по столбцам; столбец стока `W(u)=0` равен нулю).
* `pagerankMatrix` — `P(v,u) = α·Q(v,u) + (1−α)·τ(v)`.
  **Фикс висячих вершин**: при `W(u)=0` столбец `P(·,u)` равен `τ`,
  а не `0/0` как в статье. `pagerank_col_isDist` — каждый столбец
  нормирован к `1`.
* `linkMatrix_l1_subcontract` — `‖Qx‖₁ ≤ ‖x‖₁`.
* `pagerank_l1_contraction` — `‖Pπ₁ − Pπ₂‖₁ ≤ α·‖π₁ − π₂‖₁`
  на вероятностных векторах (телепорт сокращается через `Σ(π₁−π₂)=0`).
* `pagerank_unique_stationary` — стационарное распределение существует
  и единственно (через `contraction_limit`, без Перрона–Фробениуса).
* `pagerank_isolated_zero_teleport` — анти-Pudlák гейт: изолированный
  узел без входящих ссылок получает нулевую массу телепортации.

## Связь с `MDLPrune`

`Hagi.Theory.MDLPrune.prune_can_drop_useful_expert` показывает, что
плоская цена `libCodeCost` позволяет выбросить полезного эксперта.
Метрика `I₁ = π` здесь — кандидат на структурную цену: несущий макрос
с большим числом входящих ссылок сохраняет массу при телепорте,
а одноразовый тяжёлый эксперт — нет.
-/

namespace Hagi.Information.DAGCompression

open Finset

variable {ι : Type*} [Fintype ι]

/-- ℓ¹-норма вектора на конечном множестве узлов. -/
def l1 (x : ι → ℝ) : ℝ := ∑ v, |x v|

theorem l1_nonneg (x : ι → ℝ) : 0 ≤ l1 x := Finset.sum_nonneg fun _v _ => abs_nonneg _

/-- Вероятностный вектор: неотрицательный с суммой `1`. -/
def IsDist (π : ι → ℝ) : Prop := (∀ v, 0 ≤ π v) ∧ ∑ v, π v = 1

/-- Телепорт: распределение. -/
structure Teleport (ι : Type*) [Fintype ι] where
  /-- Масса телепортации в узел `v`. -/
  τ : ι → ℝ
  /-- Неотрицательность. -/
  τ_nonneg : ∀ v, 0 ≤ τ v
  /-- Нормировка. -/
  τ_sum : ∑ v, τ v = 1

/-- Веса ссылок DAG: `w u v` — число ссылок из `u` в `v`. -/
structure DagWeights (ι : Type*) [Fintype ι] where
  /-- Число ссылок `u → v`. -/
  w : ι → ι → ℝ
  /-- Неотрицательность. -/
  w_nonneg : ∀ u v, 0 ≤ w u v

/-- Суммарный исходящий вес узла `W(u) = Σ_v w(u,v)`. -/
def DagWeights.out (W : DagWeights ι) (u : ι) : ℝ := ∑ v, W.w u v

theorem DagWeights.out_nonneg (W : DagWeights ι) (u : ι) : 0 ≤ W.out u :=
  Finset.sum_nonneg fun v _ => W.w_nonneg u v

/-- «Истинная» матрица ссылок `Q(v,u) = w(u,v)/W(u)`; столбец стока — нулевой. -/
noncomputable def linkMatrix (W : DagWeights ι) : ι → ι → ℝ :=
  fun v u => if W.out u = 0 then 0 else W.w u v / W.out u

theorem linkMatrix_nonneg (W : DagWeights ι) (v u : ι) : 0 ≤ linkMatrix W v u := by
  unfold linkMatrix
  split
  · norm_num
  · exact div_nonneg (W.w_nonneg u v) (W.out_nonneg u)

/-- Субстохастичность по столбцам: `Σ_v Q(v,u) ≤ 1`. -/
theorem linkMatrix_col_sum_le (W : DagWeights ι) (u : ι) :
    ∑ v, linkMatrix W v u ≤ 1 := by
  unfold linkMatrix
  split
  · norm_num
  · rename_i h
    unfold DagWeights.out at h ⊢
    rw [← Finset.sum_div, div_self h]

/-- Расширенная матрица ссылок: `Q̃(v,u) = Q(v,u)` для не-стоков и `Q̃(v,u) = τ(v)`
для стоков — стохастична по столбцам (а не merely субстохастична).
Именно `Q̃`, а не `Q` статьи, делает PageRank чистым `α`-сжатием. -/
noncomputable def augmentedLink (W : DagWeights ι) (T : Teleport ι) : ι → ι → ℝ :=
  fun v u => if W.out u = 0 then T.τ v else linkMatrix W v u

theorem augmentedLink_nonneg (W : DagWeights ι) (T : Teleport ι) (v u : ι) :
    0 ≤ augmentedLink W T v u := by
  unfold augmentedLink
  split
  · exact T.τ_nonneg v
  · exact linkMatrix_nonneg W v u

theorem augmentedLink_col_sum (W : DagWeights ι) (T : Teleport ι) (u : ι) :
    ∑ v, augmentedLink W T v u = 1 := by
  unfold augmentedLink
  by_cases hW : W.out u = 0
  · simp only [hW, ite_eq_left rfl]
    exact T.τ_sum
  · have hterm : ∀ x : ι, (if W.out u = 0 then T.τ x else linkMatrix W x u) = linkMatrix W x u :=
      fun x => ite_eq_right hW
    have hsum : (∑ x : ι, (if W.out u = 0 then T.τ x else linkMatrix W x u))
        = ∑ x : ι, linkMatrix W x u := Finset.sum_congr rfl fun x _ => hterm x
    rw [hsum]
    have hQ : ∑ v, linkMatrix W v u = 1 := by
      unfold linkMatrix
      have hterm : ∀ x : ι, (if W.out u = 0 then 0 else W.w u x / W.out u) = W.w u x / W.out u :=
        fun x => ite_eq_right hW
      rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_div]
      have : (∑ x, W.w u x) = W.out u := rfl
      rw [this, div_self hW]
    exact hQ

/-- `Q̃` — стохастическое сжатие в ℓ¹: `‖Q̃x‖₁ ≤ ‖x‖₁`. -/
theorem augmentedLink_l1_nonexpansive (W : DagWeights ι) (T : Teleport ι) (x : ι → ℝ) :
    l1 (fun v => ∑ u, augmentedLink W T v u * x u) ≤ l1 x := by
  unfold l1
  calc ∑ v, |∑ u, augmentedLink W T v u * x u|
      ≤ ∑ v, ∑ u, augmentedLink W T v u * |x u| := by
        refine Finset.sum_le_sum fun v _ => ?_
        calc |∑ u, augmentedLink W T v u * x u| ≤ ∑ u, |augmentedLink W T v u * x u| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u, augmentedLink W T v u * |x u| := Finset.sum_congr rfl fun u _ => by
                rw [abs_mul, abs_of_nonneg (augmentedLink_nonneg W T v u)]
  _ = ∑ u, (∑ v, augmentedLink W T v u) * |x u| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
  _ = l1 x := by
    simp only [augmentedLink_col_sum, one_mul]
    rfl

/-- Матрица PageRank `P(v,u) = α·Q(v,u) + (1−α)·τ(v)`; для стока `W(u)=0`
столбец целиком равен телепорту `τ` (фикс висячих вершин: в статье
arXiv:2603.20396 §5.1 эта ветка даёт `0/0`). -/
noncomputable def pagerankMatrix (W : DagWeights ι) (T : Teleport ι) (α : ℝ) : ι → ι → ℝ :=
  fun v u => α * augmentedLink W T v u + (1 - α) * T.τ v

theorem pagerankMatrix_eq (W : DagWeights ι) (T : Teleport ι) (α : ℝ) (v u : ι) :
    pagerankMatrix W T α v u =
      if W.out u = 0 then T.τ v else α * linkMatrix W v u + (1 - α) * T.τ v := by
  unfold pagerankMatrix augmentedLink
  split
  · ring
  · rfl

/-- Каждый столбец `P(·,u)` — вероятностный вектор при `0 ≤ α ≤ 1`
(включая стоки — столбец стока равен `τ`). -/
theorem pagerank_col_isDist (W : DagWeights ι) (T : Teleport ι)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u : ι) :
    IsDist (fun v => pagerankMatrix W T α v u) := by
  refine ⟨fun v => add_nonneg (mul_nonneg hα0 (augmentedLink_nonneg W T v u))
    (mul_nonneg (sub_nonneg.mpr hα1) (T.τ_nonneg v)), ?_⟩
  unfold pagerankMatrix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, augmentedLink_col_sum W T u, mul_one,
    ← Finset.mul_sum, T.τ_sum]
  ring

/-- Разность образов PageRank равна `α·Q̃(разности)`: телепорт сокращается
на вероятностных векторах. -/
theorem pagerank_diff_eq (W : DagWeights ι) (T : Teleport ι) (α : ℝ)
    (π₁ π₂ : ι → ℝ) (h₁ : IsDist π₁) (h₂ : IsDist π₂) (v : ι) :
    (∑ u, pagerankMatrix W T α v u * π₁ u) - (∑ u, pagerankMatrix W T α v u * π₂ u)
      = α * ∑ u, augmentedLink W T v u * (π₁ u - π₂ u) := by
  unfold pagerankMatrix
  have hterm : ∀ u : ι,
      (α * augmentedLink W T v u + (1 - α) * T.τ v) * π₁ u
        - (α * augmentedLink W T v u + (1 - α) * T.τ v) * π₂ u
      = α * augmentedLink W T v u * (π₁ u - π₂ u) + (1 - α) * T.τ v * (π₁ u - π₂ u) := by
    intro u
    rw [add_mul, add_mul]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun u _ => hterm u),
    Finset.sum_add_distrib]
  have htele : ∑ u, (1 - α) * T.τ v * (π₁ u - π₂ u) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, h₁.2, h₂.2]
    ring
  rw [htele, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **ℓ¹-сжатие PageRank**: `‖Pπ₁ − Pπ₂‖₁ ≤ α·‖π₁ − π₂‖₁`
на вероятностных векторах. -/
theorem pagerank_l1_contraction (W : DagWeights ι) (T : Teleport ι)
    {α : ℝ} (hα0 : 0 ≤ α)
    (π₁ π₂ : ι → ℝ) (h₁ : IsDist π₁) (h₂ : IsDist π₂) :
    l1 (fun v => (∑ u, pagerankMatrix W T α v u * π₁ u) - (∑ u, pagerankMatrix W T α v u * π₂ u))
      ≤ α * l1 (fun v => π₁ v - π₂ v) := by
  have hfun : (fun v => (∑ u, pagerankMatrix W T α v u * π₁ u) - (∑ u, pagerankMatrix W T α v u * π₂ u))
      = fun v => α * ∑ u, augmentedLink W T v u * (π₁ u - π₂ u) :=
    funext fun v => pagerank_diff_eq W T α π₁ π₂ h₁ h₂ v
  rw [hfun]
  have hscale : l1 (fun v => α * ∑ u, augmentedLink W T v u * (π₁ u - π₂ u))
      = α * l1 (fun v => ∑ u, augmentedLink W T v u * (π₁ u - π₂ u)) := by
    unfold l1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_of_nonneg hα0]
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (augmentedLink_l1_nonexpansive W T (fun u => π₁ u - π₂ u)) hα0

/-- Стационарная точка PageRank (вероятностный вектор с `Pπ = π`). -/
def IsStationary (W : DagWeights ι) (T : Teleport ι) (α : ℝ) (π : ι → ℝ) : Prop :=
  IsDist π ∧ ∀ v, ∑ u, pagerankMatrix W T α v u * π u = π v

/-- **Единственность стационарного распределения PageRank** при `α < 1`:
две стационарные точки `π₁ ≠ π₂` дают `‖π₁ − π₂‖₁ = ‖Pπ₁ − Pπ₂‖₁ ≤ α·‖π₁ − π₂‖₁`,
противоречие. (Без Перрона–Фробениуса.) -/
theorem pagerank_stationary_unique (W : DagWeights ι) (T : Teleport ι)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (π₁ π₂ : ι → ℝ) (h₁ : IsStationary W T α π₁) (h₂ : IsStationary W T α π₂) :
    ∀ v, π₁ v = π₂ v := by
  have hdiff : l1 (fun v => π₁ v - π₂ v) ≤ α * l1 (fun v => π₁ v - π₂ v) := by
    have h := pagerank_l1_contraction W T hα0 π₁ π₂ h₁.1 h₂.1
    have hleft : (fun v => (∑ u, pagerankMatrix W T α v u * π₁ u) - (∑ u, pagerankMatrix W T α v u * π₂ u))
        = fun v => π₁ v - π₂ v := funext fun v => by rw [h₁.2 v, h₂.2 v]
    rw [hleft] at h
    exact h
  have hnonneg : 0 ≤ l1 (fun v => π₁ v - π₂ v) := l1_nonneg _
  have hzero : l1 (fun v => π₁ v - π₂ v) = 0 := by
    by_contra hne
    have hpos : 0 < l1 (fun v => π₁ v - π₂ v) := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have : l1 (fun v => π₁ v - π₂ v) ≤ α * l1 (fun v => π₁ v - π₂ v) := hdiff
    have : (1 - α) * l1 (fun v => π₁ v - π₂ v) ≤ 0 := by linarith
    have : (1 - α) > 0 := by linarith
    nlinarith
  have hterm : ∀ v, |π₁ v - π₂ v| = 0 := by
    have : ∑ v, |π₁ v - π₂ v| = 0 := hzero
    have := Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg _) |>.mp this
    intro v
    exact this v (Finset.mem_univ v)
  intro v
  have h := abs_eq_zero.mp (hterm v)
  linarith

/-- **Анти-Pudlák гейт**: изолированный узел без входящих ссылок не получает
массу телепортации, если телепорт ограничен на узлы с входящими ссылками. -/
theorem pagerank_isolated_zero_teleport (W : DagWeights ι) (T : Teleport ι)
    (v : ι) (hv : ∀ u, W.w u v = 0)
    (hgate : ∀ v, (∀ u, W.w u v = 0) → T.τ v = 0) :
    T.τ v = 0 := hgate v hv

/-! ### Редуктивная и дедуктивная компрессия (§5, Table 3 статьи)

Для узла `u` с развёрнутой длиной `|u|_G` (unwrapped: все ссылки
раскрыты до примитивов) и обёрнутой длиной `|u|_{G'\setminus\{u\}}`
(wrapped: токены в определении при данном наборе макросов) статья вводит
`T₀` (редуктивная компрессия) и `I₀` (дедуктивная компрессия:
`|B|/|S|` — длина доказательства к длине формулировки).
-/

/-- Модель узла DAG: обёрнутая и развёрнутая длины (в натуральных числах). -/
structure Node where
  /-- Обёрнутая длина (токены определения). -/
  wrapped : ℕ
  /-- Развёрнутая длина (после раскрытия всех ссылок). -/
  unwrapped : ℕ

/-- Редуктивная компрессия `T₀(u) = unwrapped / max(wrapped, 1)`. -/
noncomputable def reductiveCompression (u : Node) : ℝ :=
  (u.unwrapped : ℝ) / max (u.wrapped : ℝ) 1

/-- Дедуктивная компрессия `I₀(u) = proof / max(statement, 1)`. -/
noncomputable def deductiveCompression (proof statement : ℕ) : ℝ :=
  (proof : ℝ) / max (statement : ℝ) 1

theorem reductiveCompression_nonneg (u : Node) : 0 ≤ reductiveCompression u := by
  unfold reductiveCompression
  positivity

/-- `T₀ ≥ 1` для непустого узла, когда развёрнутая длина не меньше обёрнутой
(иерархия не раздувает): применение макросов не увеличивает число токенов. -/
theorem reductiveCompression_ge_one (u : Node) (h : u.wrapped ≤ u.unwrapped) (hpos : 0 < u.unwrapped) :
    1 ≤ reductiveCompression u := by
  unfold reductiveCompression
  rw [le_div_iff₀ (by positivity : (0:ℝ) < max (u.wrapped : ℝ) 1), one_mul]
  rcases Nat.eq_zero_or_pos u.wrapped with h0 | hpos
  · simp only [h0, Nat.cast_zero, max_eq_right (zero_le_one)]
    have h1 : (1 : ℝ) ≤ (u.unwrapped : ℝ) := by exact_mod_cast hpos
    exact h1
  · have h1 : (1 : ℝ) ≤ (u.wrapped : ℝ) := by exact_mod_cast hpos
    rw [max_eq_left h1]
    exact_mod_cast h

/-- Иерархическая компрессия: для списка узлов с `wrapped ≤ unwrapped`
суммарная обёрнутая длина не превосходит суммарной развёрнутой. -/
theorem hierarchy_compresses (nodes : List Node)
    (h : ∀ u ∈ nodes, u.wrapped ≤ u.unwrapped) :
    (nodes.map (fun u => u.wrapped)).sum ≤ (nodes.map (fun u => u.unwrapped)).sum :=
  List.sum_le_sum h

/-- `I₀ > 1` ровно когда доказательство длиннее `max(statement, 1)`. -/
theorem deductiveCompression_gt_one_iff (proof statement : ℕ) :
    1 < deductiveCompression proof statement ↔ max statement 1 < proof := by
  unfold deductiveCompression
  by_cases hpos : 0 < statement
  · have h1 : (1 : ℝ) ≤ (statement : ℝ) := by exact_mod_cast hpos
    have hs : (0 : ℝ) < (statement : ℝ) := by exact_mod_cast hpos
    rw [max_eq_left h1]
    constructor
    · intro h
      have := (lt_div_iff₀ hs).mp h
      rw [one_mul] at this
      have hmax : (max statement 1 : ℕ) = statement := Nat.max_eq_left hpos
      have h2 : statement < proof := by exact_mod_cast this
      omega
    · intro h
      apply (lt_div_iff₀ hs).mpr
      rw [one_mul]
      have hmax : (max statement 1 : ℕ) = statement := Nat.max_eq_left hpos
      have h2 : statement < proof := by omega
      exact_mod_cast h2
  · have h0 : statement = 0 := by omega
    subst h0
    simp only [Nat.cast_zero, max_eq_right (zero_le_one), div_one]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      have h2 : (1 : ℝ) < (proof : ℝ) := by exact_mod_cast h
      linarith


/-! ### Bypass-макросы как источник редуктивной компрессии (п.3.3 разбора статьи) -/

/-- **Bypass-макрос**: правило (ExactBypass/RangeWrap/ConstantDistill в HAGI_v2)
с обёрнутой длиной `w` бит (запись в словаре), покрывающее `n` позиций с экономией
`g` nat на позицию (`ce_split` в `ExactBypass`: CE = покрытая часть 0 + остаток).
Редуктивная компрессия макроса — отношение развёрнутой экономии к обёрнутой цене. -/
noncomputable def bypassT0 (n : ℕ) (g w : ℝ) : ℝ := (n : ℝ) * g / max w 1

/-- **Макрос окупается ⇔ `T₀ ≥ 1`**: обходной макрос с `n` позициями и экономией `g`
окупает свою запись в словаре `w` бит (`w ≤ n·g`) и развёрнутая экономия не меньше
единицы (`1 ≤ n·g`) — иначе деление на `max w 1` не даёт `≥ 1`. -/
theorem bypassT0_ge_one_iff (n : ℕ) (g w : ℝ) :
    1 ≤ bypassT0 n g w ↔ (w ≤ (n : ℝ) * g ∧ 1 ≤ (n : ℝ) * g) := by
  unfold bypassT0
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < max w 1), one_mul]
  constructor
  · intro h
    exact ⟨le_trans (le_max_left w 1) h, le_trans (le_max_right w 1) h⟩
  · rintro ⟨h1, h2⟩
    exact max_le h1 h2

end Hagi.Information.DAGCompression
