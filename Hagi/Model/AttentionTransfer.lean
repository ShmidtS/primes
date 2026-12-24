/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Model.BackboneTransfer
import Hagi.Core.Attention


/-!
# Композиция переноса для блока внимания

Ступень внимания лестницы хребта E4: сертификат гашения ошибки
softmax `Hagi.Core.attention_error_damped` встроен в стек
остаточного переноса (`Hagi.Model.BackboneTransfer`).

Ветка внимания — это композиция значений с весами softmax
`attnBranch p v x = ∑ i, p i • v i x`. Интерфейс гашения: носитель
ограничивает отклонение взвешенного выхода при возмущениях значений
`e i` величиной `max_i ‖e i‖`; подстановка вместо `e i` отклика
отображения значений `v i (x + dx) − v i x` даёт границу
возмущения ветки (`attn_branch_damped`), а единая посылка Липшица
по значениям (`LipschitzWith μatt`) превращает её в константу
Липшица ветки (`attn_branch_lipschitz`).

Преднорма `n` входит как посылка `LipschitzWith μn`, поэтому ветка
внимания с преднормой `fun x => attnBranch p v (n x)` липшицева с
константой `(μn·μatt)` (`attn_norm_branch_lipschitz`) — ровно вид
гипотезы блока, и один блок внимания (преднорма + ветка с весами
softmax + остаток) удовлетворяет границе утечки
(`attention_block_transfer`). Стеки блоков внимания (`AttnBlock`,
`attnStack`, `attnGain`) наследуют мультипликативную границу спуска
(`attention_stack_transfer_descent`, `_strict`).

Область действия: отображение весов softmax (p зависит от x через
оценки QK^T) — это посылка о фиксированных вероятностях; константа
Липшица для отображения softmax не утверждается; Липшицевость RMSNorm
задана в форме посылки (`μn`, снимается в
`Hagi.Model.RMSNormTransfer`); точность RoPE
(`Hagi.Core.RoPEMoments.rot_norm` сохраняет скалярное произведение
попарных блоков, а не норму в нормированном пространстве) и полный
сертификат прямого и обратного прохода FastArch3 здесь не утверждаются.
-/

namespace Hagi.Model.AttentionTransfer

open Hagi.Model.Residual Hagi.Model.BackboneTransfer Hagi.Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Fintype ι]

/-!
## Ветка внимания
-/

/-- Ветка внимания: композиция значений с весами softmax
`∑ i, p i • v i x` (веса в форме посылки: `p` — фиксированное
распределение вероятностей, в которое упакована структура
softmax/QK^T). -/
noncomputable def attnBranch (p : ι → ℝ) (v : ι → X → X) (x : X) : X :=
  ∑ i, p i • v i x

/-- Подключение гашения: возмущение ветки ограничено наибольшим
откликом отображения значений — это частный случай
`Hagi.Core.attention_error_damped` с ошибками значений
`e i = v i (x + dx) − v i x`. -/
theorem attn_branch_damped (p : ι → ℝ) (v : ι → X → X)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (x dx : X) :
    ‖attnBranch p v (x + dx) - attnBranch p v x‖
      ≤ Finset.univ.sup'
        (by
          by_contra h
          have h0 : ∑ i, p i = 0 :=
            Finset.sum_eq_zero fun i _ => (h ⟨i, Finset.mem_univ i⟩).elim
          rw [h0] at hp1
          exact zero_ne_one hp1)
        fun i => ‖v i (x + dx) - v i x‖ := by
  have hsplit : attnBranch p v (x + dx)
      = ∑ i, p i • (v i x + (v i (x + dx) - v i x)) := by
    unfold attnBranch
    simp only [add_sub_cancel]
  rw [hsplit]
  exact attention_error_damped p (fun i => v i x)
    (fun i => v i (x + dx) - v i x) hp hp1

/-- Единое гашение по значениям даёт константу Липшица ветки: если
каждое отображение значений липшицево с `μatt`, то ветка с весами
softmax липшицева с `μatt` (супремум границы с гашением не больше,
чем `μatt·‖dx‖`). -/
theorem attn_branch_lipschitz {p : ι → ℝ} {v : ι → X → X} {μatt : NNReal}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hv : ∀ i, LipschitzWith μatt (v i)) :
    LipschitzWith μatt (attnBranch p v) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd : ‖attnBranch p v (x + (y - x)) - attnBranch p v x‖
      ≤ Finset.univ.sup'
        (by
          by_contra h
          have h0 : ∑ i, p i = 0 :=
            Finset.sum_eq_zero fun i _ => (h ⟨i, Finset.mem_univ i⟩).elim
          rw [h0] at hp1
          exact zero_ne_one hp1)
        fun i => ‖v i (x + (y - x)) - v i x‖ :=
    attn_branch_damped p v hp hp1 x (y - x)
  have hkey : ∀ i : ι, ‖v i y - v i x‖ ≤ (μatt : ℝ) * ‖y - x‖ :=
    fun i => (hv i).norm_sub_le y x
  have hsup : (Finset.univ.sup'
        (by
          by_contra h
          have h0 : ∑ i, p i = 0 :=
            Finset.sum_eq_zero fun i _ => (h ⟨i, Finset.mem_univ i⟩).elim
          rw [h0] at hp1
          exact zero_ne_one hp1)
        fun i => ‖v i y - v i x‖) ≤ (μatt : ℝ) * ‖y - x‖ :=
    Finset.sup'_le _ _ fun i _ => hkey i
  rw [show x + (y - x) = y from by abel] at hd
  simpa [dist_eq_norm, norm_sub_rev] using le_trans hd hsup

/-!
## Блок внимания с преднормой
-/

/-- Композиция с преднормой: отображение нормы, липшицево с `μn`
(`μn` в форме посылки), в композиции с веткой внимания, липшицевой
с `μatt`, даёт ветку с преднормой, липшицеву с `(μn·μatt)`, — вид
гипотезы блока. -/
theorem attn_norm_branch_lipschitz {n : X → X} {p : ι → ℝ}
    {v : ι → X → X} {μn μatt : NNReal} (hn : LipschitzWith μn n)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hv : ∀ i, LipschitzWith μatt (v i)) :
    LipschitzWith (μn * μatt) (fun x => attnBranch p v (n x)) := by
  have hb := attn_branch_lipschitz hp hp1 hv
  rw [mul_comm]
  exact hb.comp hn

/-- Один блок внимания (преднорма + ветка с весами softmax +
остаток) удовлетворяет границе утечки: потери на реальном выходе
превышают потери на выходе головы не более чем на утечку
`Lc·(μn·μatt)·‖dx‖`. -/
theorem attention_block_transfer {n : X → X} {p : ι → ℝ} {v : ι → X → X}
    {loss : X → ℝ} {μn μatt Lc : NNReal} (hn : LipschitzWith μn n)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hv : ∀ i, LipschitzWith μatt (v i))
    (hloss : LipschitzWith Lc loss) (x dx : X) :
    loss (resStep (fun y => attnBranch p v (n y)) (x + dx))
      ≤ loss (resStep (fun y => attnBranch p v (n y)) x + dx)
        + Lc * (μn * μatt) * ‖dx‖ :=
  residual_transfer_le (attn_norm_branch_lipschitz hn hp hp1 hv) hloss x dx

/-!
## Стек блоков внимания
-/

/-- Запись одного блока внимания: преднорма `n` (посылка Липшица
`μn`), веса softmax `p` (посылка о вероятностях), отображения
значений `v` (посылка Липшица `μatt`). -/
structure AttnBlock (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ι : Type*) [Fintype ι] where
  /-- Отображение преднормы (посылка Липшица `μn`). -/
  n : X → X
  /-- Веса softmax (посылка о фиксированном распределении вероятностей). -/
  p : ι → ℝ
  /-- Отображения значений (посылка Липшица `μatt`). -/
  v : ι → X → X
  /-- Посылка Липшица для преднормы. -/
  μn : NNReal
  /-- Посылка Липшица для отображений значений. -/
  μatt : NNReal

/-- Ветка внимания с преднормой для записи блока. -/
noncomputable def attnBlockBranch (b : AttnBlock X ι) : X → X :=
  fun y => attnBranch b.p b.v (b.n y)

/-- Список блоков для блоков внимания: каждый блок несёт своё
составное гашение `μn·μatt`. -/
noncomputable def attnBlockList (bs : List (AttnBlock X ι)) : List ((X → X) × NNReal) :=
  bs.map fun b => (attnBlockBranch b, b.μn * b.μatt)

/-- Стек блоков внимания: остаточный стек над составными
гашениями. -/
noncomputable def attnStack (bs : List (AttnBlock X ι)) : X → X :=
  resStack (attnBlockList bs)

/-- Мультипликативный коэффициент стека внимания: `∏ (1 + μnᵢ·μattᵢ)`
(`stackGain` на составных гашениях). -/
noncomputable def attnGain (bs : List (AttnBlock X ι)) : NNReal :=
  stackGain (attnBlockList bs)

/-- Каждый блок внимания в хорошо заглушенном списке удовлетворяет
гипотезе блока (Липшиц через составное гашение). -/
theorem attnBlockList_lipschitz (bs : List (AttnBlock X ι))
    (hn : ∀ b ∈ bs, LipschitzWith b.μn b.n)
    (hp : ∀ b ∈ bs, ∀ i, 0 ≤ b.p i)
    (hp1 : ∀ b ∈ bs, ∑ i, b.p i = 1)
    (hv : ∀ b ∈ bs, ∀ i, LipschitzWith b.μatt (b.v i)) :
    ∀ c ∈ attnBlockList bs, LipschitzWith c.2 c.1 := by
  intro c hc
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hc
  exact attn_norm_branch_lipschitz (hn b₀ hb₀) (hp b₀ hb₀)
    (hp1 b₀ hb₀) (hv b₀ hb₀)

/-- Сертифицированный спуск головы переносится на стек блоков
внимания: теорема о стеке применена с составным гашением
`μnᵢ·μattᵢ` на блок — запас на утечку
`Lc·(∏ (1 + μnᵢ·μattᵢ) − 1)·‖dx‖`. -/
theorem attention_stack_transfer_descent (bs : List (AttnBlock X ι))
    {loss : X → ℝ} {Lc : NNReal} {δ : ℝ}
    (hn : ∀ b ∈ bs, LipschitzWith b.μn b.n)
    (hp : ∀ b ∈ bs, ∀ i, 0 ≤ b.p i)
    (hp1 : ∀ b ∈ bs, ∑ i, b.p i = 1)
    (hv : ∀ b ∈ bs, ∀ i, LipschitzWith b.μatt (b.v i))
    (hloss : LipschitzWith Lc loss) (x dx : X)
    (hdrop : loss (attnStack bs x + dx) ≤ loss (attnStack bs x) - δ) :
    loss (attnStack bs (x + dx))
      ≤ loss (attnStack bs x) - δ
        + Lc * ((attnGain bs : ℝ) - 1) * ‖dx‖ := by
  have hG : attnStack bs = resStack (attnBlockList bs) := rfl
  have hgain : (attnGain bs : ℝ)
      = (stackGain (attnBlockList bs) : ℝ) := rfl
  rw [hG, hgain]
  exact resStack_transfer_descent _ (attnBlockList_lipschitz bs hn hp hp1 hv)
    hloss x dx hdrop

/-- Строгое составное убывание сквозь стек внимания:
сертифицированное падение `δ` побеждает запас на утечку стека. -/
theorem attention_stack_transfer_descent_strict (bs : List (AttnBlock X ι))
    {loss : X → ℝ} {Lc : NNReal} {δ : ℝ}
    (hn : ∀ b ∈ bs, LipschitzWith b.μn b.n)
    (hp : ∀ b ∈ bs, ∀ i, 0 ≤ b.p i)
    (hp1 : ∀ b ∈ bs, ∑ i, b.p i = 1)
    (hv : ∀ b ∈ bs, ∀ i, LipschitzWith b.μatt (b.v i))
    (hloss : LipschitzWith Lc loss) (x dx : X)
    (hdrop : loss (attnStack bs x + dx) ≤ loss (attnStack bs x) - δ)
    (hstrict : (Lc : ℝ) * ((attnGain bs : ℝ) - 1) * ‖dx‖ < δ) :
    loss (attnStack bs (x + dx)) < loss (attnStack bs x) := by
  have h := attention_stack_transfer_descent bs hn hp hp1 hv hloss x dx hdrop
  linarith

/-!
## Скалярные якоря непустоты (μ_att = 3/10, μ_res = 2/10)
-/

/-- Якорь: два блока с составными гашениями `μ_att = 3/10` и
`μ_res = 2/10` имеют фактор утечки стека
`(1 + 3/10)(1 + 2/10) − 1 = 28/50` на единичный шаг. -/
example : (1 + (3 / 10 : ℝ)) * (1 + 2 / 10) - 1 = 28 / 50 := by
  norm_num

/-- Якорь: мультипликативная композиция `28/50` доминирует над
суммой гашений `3/10 + 2/10` (форма Σ слабее). -/
example : (3 / 10 + 2 / 10 : ℝ)
    ≤ (1 + 3 / 10) * (1 + 2 / 10) - 1 := by
  norm_num

end Hagi.Model.AttentionTransfer
