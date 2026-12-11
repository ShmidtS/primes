/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Model.AttentionTransfer
import Hagi.Model.GatedCEDescent
import Hagi.Architecture.ManifoldHyperConn

set_option linter.style.header false

/-!
# Перенос блока GDN в композиции (гибридный выигрыш)

GDN-сторона гибридного остова attention+GDN подключена к стеку
остаточного переноса (`Hagi.Model.BackboneTransfer`), и теорема о
ГИБРИДНОМ выигрыше получена: стек, смешивающий блоки внимания и блоки
GDN, спускается с произведением выигрышей.

В репозитории GDN присутствует в трёх разных формах. (1) `Hagi.Model.GDNBridge` — это
one-hot адресация RAM (`gdn_lag1_alignment`, `gdn_ram_roundtrip`) —
семантика чтения/записи, без оператора пространства состояний для
подключения; (2) `Hagi.External.MemT.GDN2` — это обновление ПАМЯТИ
Gated DeltaNet-2 `M̃' = (I − UᵀU)·D·M̃ + Uᵀ(ω ⊙ V)` (arXiv:2610.26825),
аффинное по матрице памяти, ограниченное в `rowSumNorm` (`gdn2_step_bound`) —
пространство матриц, а не отображение состояний; (3) `Hagi.Architecture.
ManifoldHyperConn` is the mHC STATE MIXING `x ↦ M *ᵥ x`
— смешивание СОСТОЯНИЙ mHC с `M` дважды стохастической. Подключаемый
здесь БЛОК GDN — форма (3): ветка дважды стохастического смешивания
состояний, причём нелинейный гейт GDN (структура гейта δ/β/σ формы (2))
входит как `μg`-липшицева посылка пред-гейта, по образцу посылки пред-нормы.
Перенос носителя: `gdnMix M x = WithLp.toLp 2 (M *ᵥ ofLp x)` на
`EuclideanSpace ℝ n` (абстрактный носитель стека переноса), через тот же
перенос WithLp.

* `gdnMix_lipschitz` — ГЛАВНАЯ лемма GDN: `IsDoublyStochastic M ⇒
  LipschitzWith 1 (gdnMix M)` `doublyStochastic_sq_le` —
  сжатие (Йенсен/Коши по строке + перераспределение по столбцу),
  применённое к разности, поднято до евклидовой нормы через мост
  `real_norm_sq_eq` (`gdnMix_norm_sub_le`).
* `gdn_branch_lipschitz` — пред-гейт μg ∘ смешивание ⇒ `μg`-липшицево:
  форма гипотезы блока с честной посылкой гейта.
* `gdnGateTanh` / `gdnGateTanh_lipschitz` — семейство насыщающих
  покоординатно tanh-гейтов `1`-липшицево на евклидовом носителе
  (μg = 1 точно: покоординатно |tanh x − tanh y| ≤ |x − y| через
  маршрут Mathlib со средней теоремой, перенесённый через мост
  `real_norm_sq_eq`).
* `gdn_branch_lipschitz_tanh` / `gdn_block_transfer_tanh` — теоремы о
  гейте и блоке, конкретизированные на tanh-гейте (μg = 1).
* `gdn_block_transfer` — один блок GDN (гейт + дважды стохастическое
  смешивание + остаток) удовлетворяет оценке утечки `Lc·μg·‖dx‖`.
* `GdnBlock` / `gdnBlockList` / `gdnStack` / `gdnGain` /
  `gdn_stack_transfer_descent` (+ `_strict`) — паттерн стека
  внимания, отражённый на сторону GDN, выигрыш `∏ (1 + μgᵢ)`.
* `HybBlock` / `hybBlockList` / `hybStack` / `hybGain` /
  `hybrid_stack_transfer_descent` (+ `_strict`) — ГИБРИДНЫЙ стек:
  индуктивный тип по блокам внимания (`AttnBlock` на том же
  евклидовом носителе) и блокам GDN, каждый блок несёт свой
составной μᵢ (внимание `μn·μatt`, GDN `μg`); стек
конкретизирован на разнородном списке блоков с произведением
выигрышей.

Честная область действия: семантика чтения/записи RAM в GDNBridge и
обновление памяти GDN2 (проекция `I − UᵀU`, затухание `D`, запись
через гейт `ω ⊙ V`) НЕ заявлены как сжатия состояний — сертифицирована
только ветка дважды стохастического смешивания в стиле mHC, а нелинейный
гейт остаётся в форме посылки (μg); балансировка Синкорна НЕ заявлена
(`IsDoublyStochastic M` — посылка); отображение весов softmax остаётся
в форме посылки.
-/

namespace Hagi.Model.GDNTransfer

open Matrix Set Hagi.Model.Residual Hagi.Model.BackboneTransfer
  Hagi.Model.AttentionTransfer Hagi.Architecture.ManifoldHyperConn

variable {n : Type*} [Fintype n] [DecidableEq n]

/-!
## Ветка смешивания
-/

/-- Дважды стохастическое смешивание состояний на евклидовом носителе:
`gdnMix M x = M *ᵥ x` через перенос WithLp (форма потока mHC;
`M` — дважды стохастическая в форме посылки). -/
noncomputable def gdnMix (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp x)

theorem gdnMix_sub (M : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    gdnMix M x - gdnMix M y
      = WithLp.toLp 2 (M *ᵥ (WithLp.ofLp x - WithLp.ofLp y)) := by
  unfold gdnMix
  ext i
  rw [WithLp.ofLp_sub]
  simp only [WithLp.ofLp_toLp, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  congr 1 with j
  rw [Pi.sub_apply]
  ring

/-- Оценка разности смешивания: сжатие `doublyStochastic_sq_le`,
применённое к разности, поднято до евклидовой нормы через мост
`real_norm_sq_eq`. -/
theorem gdnMix_norm_sub_le {M : Matrix n n ℝ}
    (hM : IsDoublyStochastic M) (x y : EuclideanSpace ℝ n) :
    ‖gdnMix M x - gdnMix M y‖ ≤ ‖x - y‖ := by
  have h1 : ‖gdnMix M x - gdnMix M y‖ ^ 2
      = ∑ i, (M *ᵥ (WithLp.ofLp x - WithLp.ofLp y)) i ^ 2 := by
    rw [gdnMix_sub, EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp]
  have h2 := doublyStochastic_sq_le M hM (WithLp.ofLp x - WithLp.ofLp y)
  have h3 : ‖x - y‖ ^ 2
      = ∑ i, (WithLp.ofLp x - WithLp.ofLp y) i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp,
      show (WithLp.ofLp x - WithLp.ofLp y) = WithLp.ofLp (x - y) from
        (WithLp.ofLp_sub 2 x y).symm]
  have h4 : ‖gdnMix M x - gdnMix M y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [h1, h3]; exact h2
  exact le_of_sq_le_sq h4 (norm_nonneg _)

/-- ГЛАВНАЯ лемма GDN: дважды стохастическая матрица смешивания даёт
`1`-липшицево отображение смешивания состояний на евклидовом носителе —
механизм отсутствия роста (mHC `doublyStochastic_sq_le`), в форме
гипотезы блока. -/
theorem gdnMix_lipschitz {M : Matrix n n ℝ} (hM : IsDoublyStochastic M) :
    LipschitzWith 1 (gdnMix M) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := gdnMix_norm_sub_le hM x y
  simpa [dist_eq_norm] using h

/-!
## Ветка блока GDN с гейтом
-/

/-- Ветка смешивания с пред-гейтом: `μg`-липшицев гейт (нелинейный
гейт GDN в форме посылки — честная область действия этого уровня),
скомпонованный с `1`-липшицевым дважды стохастическим смешиванием,
`μg`-липшицев — форма гипотезы блока. -/
theorem gdn_branch_lipschitz {gate : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {μg : NNReal} (hg : LipschitzWith μg gate) {M : Matrix n n ℝ}
    (hM : IsDoublyStochastic M) :
    LipschitzWith μg (fun x => gdnMix M (gate x)) := by
  show LipschitzWith μg (gdnMix M ∘ gate)
  simpa [mul_one] using (gdnMix_lipschitz hM).comp hg

/-- Один блок GDN (гейт + дважды стохастическое смешивание + остаток)
удовлетворяет оценке утечки: потеря на реализованном выходе превышает
потерю задуманного выхода головы не более чем на `Lc·μg·‖dx‖`. -/
theorem gdn_block_transfer {gate : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {loss : EuclideanSpace ℝ n → ℝ} {μg Lc : NNReal}
    {M : Matrix n n ℝ} (hg : LipschitzWith μg gate)
    (hM : IsDoublyStochastic M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n) :
    loss (resStep (fun y => gdnMix M (gate y)) (x + dx))
      ≤ loss (resStep (fun y => gdnMix M (gate y)) x + dx)
        + Lc * μg * ‖dx‖ :=
  residual_transfer_le (gdn_branch_lipschitz hg hM) hloss x dx

/-!
## Разрядка гейта по экземплярам: семейство tanh-гейтов

Абстрактная посылка гейта `LipschitzWith μg gate` разряжается по
экземплярам для насыщающего покоординатно семейства tanh — скалярной
формы активации гейта δ/β/σ из GDN2 — с честной константой `μg = 1`.
Многоаргументные композиции гейта δ/β/σ НЕ заявлены 1-липшицевыми
(их константы остаются данными экземпляра).

Скалярный факт `|tanh x - tanh y| ≤ |x - y|` — это публичная
`Hagi.Model.GatedCEDescent.abs_tanh_sub_le`.
-/

/-- Насыщающий покоординатно tanh-гейт на евклидовом
 носителе (скалярная форма активации гейта δ/β/σ из GDN). -/
noncomputable def gdnGateTanh (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i => Real.tanh (WithLp.ofLp x i))

/-- Покоординатный tanh-гейт `1`-липшицев на евклидовом
носителе — честная константа `μg = 1`
(каждая координата 1-липшицева, перенесено
через мост `real_norm_sq_eq`). -/
theorem gdnGateTanh_lipschitz :
    LipschitzWith 1 (gdnGateTanh (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 : ‖gdnGateTanh x - gdnGateTanh y‖ ^ 2
      = ∑ i, (Real.tanh (WithLp.ofLp x i)
        - Real.tanh (WithLp.ofLp y i)) ^ 2 := by
    have hsub : gdnGateTanh x - gdnGateTanh y
        = WithLp.toLp 2 (fun i => Real.tanh (WithLp.ofLp x i)
          - Real.tanh (WithLp.ofLp y i)) := by
      unfold gdnGateTanh
      ext i
      simp [WithLp.ofLp_sub]
    rw [hsub, EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp]
  have h2 : ‖x - y‖ ^ 2
      = ∑ i, (WithLp.ofLp x i - WithLp.ofLp y i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sub]
    simp only [Pi.sub_apply]
  have h3 : ∀ i, (Real.tanh (WithLp.ofLp x i)
      - Real.tanh (WithLp.ofLp y i)) ^ 2
      ≤ (WithLp.ofLp x i - WithLp.ofLp y i) ^ 2 := fun i => by
    have h := GatedCEGradient.abs_tanh_sub_le (WithLp.ofLp x i) (WithLp.ofLp y i)
    have h1 : (Real.tanh (WithLp.ofLp x i) - Real.tanh (WithLp.ofLp y i)) ^ 2
        = |Real.tanh (WithLp.ofLp x i) - Real.tanh (WithLp.ofLp y i)|
          * |Real.tanh (WithLp.ofLp x i) - Real.tanh (WithLp.ofLp y i)| := by
      rw [abs_mul_abs_self]; ring_nf
    have h2 : (WithLp.ofLp x i - WithLp.ofLp y i) ^ 2
        = |WithLp.ofLp x i - WithLp.ofLp y i|
          * |WithLp.ofLp x i - WithLp.ofLp y i| := by
      rw [abs_mul_abs_self]; ring_nf
    rw [h1, h2]
    exact mul_le_mul h h (abs_nonneg _) (abs_nonneg _)
  have h4 : ‖gdnGateTanh x - gdnGateTanh y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [h1, h2]
    exact Finset.sum_le_sum fun i _ => h3 i
  rw [dist_eq_norm]
  have h5 := le_of_sq_le_sq h4 (norm_nonneg _)
  simpa [mul_one, dist_eq_norm] using h5

/-- Ветка с гейтом, конкретизированная на tanh-гейте: `1`-липшицева
(μg = 1 в композиции с `1`-липшицевым дважды стохастическим смешиванием). -/
theorem gdn_branch_lipschitz_tanh {M : Matrix n n ℝ}
    (hM : IsDoublyStochastic M) :
    LipschitzWith 1 (fun x => gdnMix M (gdnGateTanh x)) :=
  gdn_branch_lipschitz gdnGateTanh_lipschitz hM

/-- Один блок GDN с tanh-гейтом удовлетворяет оценке утечки с честной
константой `Lc·1·‖dx‖`. -/
theorem gdn_block_transfer_tanh {loss : EuclideanSpace ℝ n → ℝ}
    {Lc : NNReal} {M : Matrix n n ℝ}
    (hM : IsDoublyStochastic M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n) :
    loss (resStep (fun y => gdnMix M (gdnGateTanh y)) (x + dx))
      ≤ loss (resStep (fun y => gdnMix M (gdnGateTanh y)) x + dx)
        + Lc * 1 * ‖dx‖ :=
  gdn_block_transfer gdnGateTanh_lipschitz hM hloss x dx

/-!
## Стек блоков GDN
-/

/-- Запись одного блока GDN: нелинейный гейт (посылка Липшица `μg`)
и дважды стохастическая матрица смешивания `M` (посылка). -/
structure GdnBlock (n : Type*) [Fintype n] [DecidableEq n] where
  /-- Нелинейный гейт GDN (посылка `μg`-липшицевости). -/
  gate : EuclideanSpace ℝ n → EuclideanSpace ℝ n
  /-- Посылка Липшица для гейта. -/
  μg : NNReal
  /-- Дважды стохастическая матрица смешивания (в форме посылки). -/
  M : Matrix n n ℝ

/-- Ветка смешивания с пред-гейтом из записи блока. -/
noncomputable def gdnBlockBranch (b : GdnBlock n) :
    EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun x => gdnMix b.M (b.gate x)

/-- Список блоков из блоков GDN: каждый блок несёт своё затухание
гейта `μg` (смешивание даёт вклад `1`). -/
noncomputable def gdnBlockList (bs : List (GdnBlock n)) :
    List ((EuclideanSpace ℝ n → EuclideanSpace ℝ n) × NNReal) :=
  bs.map fun b => (gdnBlockBranch b, b.μg)

/-- Каждый блок GDN в хорошо задемпфированном списке удовлетворяет
гипотезе блока (липшицевость через затухание гейта). -/
theorem gdnBlockList_lipschitz (bs : List (GdnBlock n))
    (hg : ∀ b ∈ bs, LipschitzWith b.μg b.gate)
    (hM : ∀ b ∈ bs, IsDoublyStochastic b.M) :
    ∀ c ∈ gdnBlockList bs, LipschitzWith c.2 c.1 := by
  intro c hc
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hc
  exact gdn_branch_lipschitz (hg b₀ hb₀) (hM b₀ hb₀)

/-- Стек блоков GDN: остаточный стек по затуханиям
гейта. -/
noncomputable def gdnStack (bs : List (GdnBlock n)) :
    EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  resStack (gdnBlockList bs)

/-- Мультипликативный выигрыш стека GDN: `∏ (1 + μgᵢ)` (
`stackGain` по затуханиям гейта; дважды стохастическое смешивание
`1`-липшицево и не даёт роста — отсутствие роста). -/
noncomputable def gdnGain (bs : List (GdnBlock n)) : NNReal :=
  stackGain (gdnBlockList bs)

/-- Сертифицированный спуск головы переносится через стек блоков GDN:
теорема о стеке с затуханием гейта на блок — запас утечки
`Lc·(∏ (1 + μgᵢ) − 1)·‖dx‖`. -/
theorem gdn_stack_transfer_descent (bs : List (GdnBlock n))
    {loss : EuclideanSpace ℝ n → ℝ} {Lc : NNReal} {δ : ℝ}
    (hg : ∀ b ∈ bs, LipschitzWith b.μg b.gate)
    (hM : ∀ b ∈ bs, IsDoublyStochastic b.M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n)
    (hdrop : loss (gdnStack bs x + dx) ≤ loss (gdnStack bs x) - δ) :
    loss (gdnStack bs (x + dx))
      ≤ loss (gdnStack bs x) - δ
        + Lc * ((gdnGain bs : ℝ) - 1) * ‖dx‖ :=
  resStack_transfer_descent _ (gdnBlockList_lipschitz bs hg hM) hloss x dx hdrop

/-- Строгое составное убывание через стек GDN: сертифицированное
падение `δ` превосходит составной запас утечки стека. -/
theorem gdn_stack_transfer_descent_strict (bs : List (GdnBlock n))
    {loss : EuclideanSpace ℝ n → ℝ} {Lc : NNReal} {δ : ℝ}
    (hg : ∀ b ∈ bs, LipschitzWith b.μg b.gate)
    (hM : ∀ b ∈ bs, IsDoublyStochastic b.M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n)
    (hdrop : loss (gdnStack bs x + dx) ≤ loss (gdnStack bs x) - δ)
    (hstrict : (Lc : ℝ) * ((gdnGain bs : ℝ) - 1) * ‖dx‖ < δ) :
    loss (gdnStack bs (x + dx)) < loss (gdnStack bs x) := by
  have h := gdn_stack_transfer_descent bs hg hM hloss x dx hdrop
  linarith

/-!
## Гибридный стек
-/

variable {ι : Type*} [Fintype ι]

/-- Блок гибридного остова: либо блок внимания (на том же евклидовом
носителе), либо блок GDN (этот уровень) — каждый конструктор несёт
свои посылки блока. -/
inductive HybBlock (n : Type*) [Fintype n] [DecidableEq n]
    (ι : Type*) [Fintype ι] where
  /-- Блок внимания (пред-норма + ветка с softmax-весами). -/
  | att : AttnBlock (EuclideanSpace ℝ n) ι → HybBlock n ι
  /-- Блок GDN (гейт + дважды стохастическое смешивание). -/
  | gdn : GdnBlock n → HybBlock n ι

/-- Список блоков гибридного стека: блоки внимания несут своё
составное затухание `μn·μatt`, блоки GDN — затухание гейта
`μg` — разнородный список блоков, где каждый блок несёт
свой `μᵢ`. -/
noncomputable def hybBlockList (bs : List (HybBlock n ι)) :
    List ((EuclideanSpace ℝ n → EuclideanSpace ℝ n) × NNReal) :=
  bs.map fun b => match b with
    | .att a => (attnBlockBranch a, a.μn * a.μatt)
    | .gdn g => (gdnBlockBranch g, g.μg)

/-- Гибридный стек: остаточный стек по разнородному
списку блоков. -/
noncomputable def hybStack (bs : List (HybBlock n ι)) :
    EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  resStack (hybBlockList bs)

/-- Мультипликативный выигрыш гибридного стека: `∏ (1 + μᵢ)` по
составным затуханиям блоков (внимание `μn·μatt`, GDN `μg`). -/
noncomputable def hybGain (bs : List (HybBlock n ι)) : NNReal :=
  stackGain (hybBlockList bs)

/-- Каждый блок списка с корректными посылками удовлетворяет гипотезе
блока: блоки внимания через адаптер, блоки GDN — через адаптер
смешивания. -/
theorem hybBlockList_lipschitz (bs : List (HybBlock n ι))
    (hatt : ∀ a : AttnBlock (EuclideanSpace ℝ n) ι,
      HybBlock.att a ∈ bs → LipschitzWith a.μn a.n
        ∧ (∀ i, 0 ≤ a.p i) ∧ (∑ i, a.p i = 1)
        ∧ (∀ i, LipschitzWith a.μatt (a.v i)))
    (hgdn : ∀ g : GdnBlock n, HybBlock.gdn g ∈ bs →
      LipschitzWith g.μg g.gate ∧ IsDoublyStochastic g.M) :
    ∀ c ∈ hybBlockList bs, LipschitzWith c.2 c.1 := by
  intro c hc
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hc
  cases b₀ with
  | att a =>
      obtain ⟨h1, h2, h3, h4⟩ := hatt a hb₀
      exact attn_norm_branch_lipschitz h1 h2 h3 h4
  | gdn g =>
      obtain ⟨h1, h2⟩ := hgdn g hb₀
      exact gdn_branch_lipschitz h1 h2

/-- ГИБРИДНЫЙ выигрыш: сертифицированный спуск головы переносится через
стек, смешивающий блоки внимания И блоки GDN, — теорема о стеке,
конкретизированная на разнородном списке блоков, выигрыш-произведение
`∏ (1 + μᵢ)`, запас утечки
`Lc·(∏ (1 + μᵢ) − 1)·‖dx‖`. -/
theorem hybrid_stack_transfer_descent (bs : List (HybBlock n ι))
    {loss : EuclideanSpace ℝ n → ℝ} {Lc : NNReal} {δ : ℝ}
    (hatt : ∀ a : AttnBlock (EuclideanSpace ℝ n) ι,
      HybBlock.att a ∈ bs → LipschitzWith a.μn a.n
        ∧ (∀ i, 0 ≤ a.p i) ∧ (∑ i, a.p i = 1)
        ∧ (∀ i, LipschitzWith a.μatt (a.v i)))
    (hgdn : ∀ g : GdnBlock n, HybBlock.gdn g ∈ bs →
      LipschitzWith g.μg g.gate ∧ IsDoublyStochastic g.M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n)
    (hdrop : loss (hybStack bs x + dx) ≤ loss (hybStack bs x) - δ) :
    loss (hybStack bs (x + dx))
      ≤ loss (hybStack bs x) - δ
        + Lc * ((hybGain bs : ℝ) - 1) * ‖dx‖ :=
  resStack_transfer_descent _ (hybBlockList_lipschitz bs hatt hgdn)
    hloss x dx hdrop

/-- Строгое составное убывание через гибридный стек: сертифицированное
падение `δ` превосходит составной запас утечки гибрида. -/
theorem hybrid_stack_transfer_descent_strict (bs : List (HybBlock n ι))
    {loss : EuclideanSpace ℝ n → ℝ} {Lc : NNReal} {δ : ℝ}
    (hatt : ∀ a : AttnBlock (EuclideanSpace ℝ n) ι,
      HybBlock.att a ∈ bs → LipschitzWith a.μn a.n
        ∧ (∀ i, 0 ≤ a.p i) ∧ (∑ i, a.p i = 1)
        ∧ (∀ i, LipschitzWith a.μatt (a.v i)))
    (hgdn : ∀ g : GdnBlock n, HybBlock.gdn g ∈ bs →
      LipschitzWith g.μg g.gate ∧ IsDoublyStochastic g.M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n)
    (hdrop : loss (hybStack bs x + dx) ≤ loss (hybStack bs x) - δ)
    (hstrict : (Lc : ℝ) * ((hybGain bs : ℝ) - 1) * ‖dx‖ < δ) :
    loss (hybStack bs (x + dx)) < loss (hybStack bs x) := by
  have h := hybrid_stack_transfer_descent bs hatt hgdn hloss x dx hdrop
  linarith

/-!
## Якоря непустоты
-/

/-- Непустота посылки смешивания: единичная матрица дважды
стохастична (матрицы перестановок дают точный случай). -/
example : IsDoublyStochastic (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
      fun i => ?_⟩, fun j => ?_⟩
  · simp only [Matrix.one_apply, Finset.sum_ite_eq]; simp
  · simp only [Matrix.one_apply, Finset.sum_ite_eq']; simp

/-- Якорь: гибридный стек с одним блоком внимания (составное затухание
`3/10`) и одним блоком GDN (затухание гейта `2/10`) имеет фактор
утечки `(1 + 3/10)(1 + 2/10) − 1 = 14/25` на единичный шаг. -/
example : (1 + (3 / 10 : ℝ)) * (1 + 2 / 10) - 1 = 14 / 25 := by
  norm_num

/-- Якорь: мультипликативная гибридная композиция `14/25`
доминирует над аддитивной суммой затуханий `3/10 + 2/10` (форма Σ
слабее). -/
example : (3 / 10 + 2 / 10 : ℝ)
    ≤ (1 + 3 / 10) * (1 + 2 / 10) - 1 := by
  norm_num

/-- ЯКОРЬ: числовая композиция μg — блок GDN с tanh-гейтом
(μg = 1, `gdnGateTanh_lipschitz`) имеет утечку на единицу
`(1 + 1) − 1 = 1`, и мультипликативная форма доминирует над
аддитивной суммой затуханий (форма Σ слабее, как в якоре гибрида). -/
example : (1 + (1:ℝ)) - 1 = 1 := by norm_num

example : ((1:ℝ)) ≤ (1 + 1) - 1 := by norm_num

end Hagi.Model.GDNTransfer
