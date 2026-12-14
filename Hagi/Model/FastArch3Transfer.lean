/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Model.GDNTransfer
import Hagi.Model.RoPETransfer
import Hagi.Model.SoftmaxHead

set_option linter.style.header false

/-!
# Сквозная сборка переноса FastArch3

Теорема сквозного сертифицированного спуска для модели ВИДА FastArch3:
параметрический SoftmaxHead поверх гибридного стека
(внимание + RoPE-обёртка + снятие RMSNorm + GDN), собранная как
ТОЛЬКО КОМПОЗИЦИЯ существующих носителей, причём каждая оставшаяся
гипотеза вынесена явной строкой LEDGER ПОСЫЛОК.

Структура (тонкая конфигурация над существующими носителями — KISS):

* `FA3Block n ι` — один блок гибридного остова: `att a R`
  (`AttnBlock` на евклидовом носителе, при необходимости обёрнут в
  RoPE-подобную предротацию `R`; конкретизируется как `R = rotEuc θ m`,
  `Isometry`, с НЕИЗМЕНЁННЫМ демпфированием; без обёртки `R = id`) или
  `gdn g` (`GdnBlock`: посылка µg-липшицевости гейта +
  дважды стохастическое смешивание).
* `FastArch3Spec n ι β` — полный вид FastArch3: список гибридных
  блоков плюс `HeadConfig` (оси LogitMap / Reduction)
  параметрической головы.
* `fa3BlockList` / `fa3Stack` / `fa3Gain` — остаточный стек
  над неоднородным списком блоков, демпфирование на блок
  `μᵢ` (внимание `μn·μatt`, GDN `μg`), усиление `∏ (1 + μᵢ)`.
* `fa3BlockList_lipschitz` — гипотеза каждого
  блока выводится из посылок его носителя
  (адаптер в композиции с шаблоном изометрии для
  внимания; адаптер для GDN).
* `fa3HeadLoss` / `fastarch3_head_Lc` — headCE с ident-логитами на
  фиксированной метке `2`-липшицева на евклидовом носителе (`Lc = 2`, через
  `euclid_coord_abs_sub_le`, `‖·‖∞ ≤ ‖·‖₂` и оценку суп-нормы).
* `fa3Objective` — СКВОЗНАЯ цель: loss, вычисленный на выходе
  стека (loss головы в композиции через остов).
* `fastarch3_transfer_descent` (+ `_strict`) — ТЕОРЕМА СБОРКИ:
  при посылке каждого блока, сертифицированном спуске головы
  `δ` (форма посылки) и посылке липшицевости loss головы
  `Lc` составной гейт
  `Lc·(∏ (1 + μᵢ) − 1)·‖dx‖ < δ` даёт СТРОГОЕ убывание сквозной цели.
  Чистая композиция: теорема о стеке,
  применённая к списку блоков FastArch3.

ЖУРНАЛ ПОСЫЛОК (все гипотезы итоговой теоремы):

| id | посылка | источник | состояние |
|----|---------|--------|-------|
| P1 | карта весов softmax `p` — фиксированный симплекс | | принята |
| P2 | карты значений `v i` `μatt`-липшицевы | | per-instance |
| P3 | преднорма `μn`-липшицева | посылка | СНЯТА (область `2√n/r`, ε-форма `2/√ε`) |
| P4 | RoPE-обёртка `R` — `Isometry` | | СНЯТА (`rotEuc`) |
|P5|гейт GDN `μg`-липшицев||СНЯТА (`gdnGateTanh_lipschitz`, μg = 1; прочие гейты — per-instance)|
| P6 | матрица смешивания дважды стохастична | | принята |
| P7 | loss головы `Lc`-липшицев (евкл.) | сборка | СНЯТА (`fastarch3_head_Lc`, Lc = 2; |
| P8 | headCE с ident-логитами); спуск головы `δ` | | per-instance: `ceOneHot_next_le_param` |
| P9 | реализованный шаг `dx` по тождественному пути | форма | структурная |

Честная область действия: сертифицированный спуск для модели ВИДА FastArch3
ПРИ ПОСЫЛКАХ ИЗ ЖУРНАЛА — не утверждение об обученных весах или
Python-рантайме; нет полного сертификата прямого/обратного прохода;
карта весов softmax не снята (P1).
-/

namespace Hagi.Model.FastArch3Transfer

open Hagi.Model.Residual Hagi.Model.BackboneTransfer
  Hagi.Model.AttentionTransfer Hagi.Model.GDNTransfer
  Hagi.Model.RoPETransfer Hagi.Model.SoftmaxHead
  Hagi.Architecture.ManifoldHyperConn

variable {n : Type*} [Fintype n] [DecidableEq n]
  {ι : Type*} [Fintype ι] {β : Type} [Fintype β]

/-!
## Вид FastArch3 (тонкая конфигурация)
-/

/-- Один блок остова FastArch3: блок внимания с необязательной
RoPE-подобной предротацией `R` (посылка `Isometry`,
конкретизируется `rotEuc`; без обёртки — `id`) либо блок GDN
(гейт + дважды стохастическое смешивание). -/
inductive FA3Block (n : Type*) [Fintype n] [DecidableEq n]
    (ι : Type*) [Fintype ι] where
  /-- Блок внимания + карта rope-обёртки (посылка: `Isometry R`). -/
  | att (a : AttnBlock (EuclideanSpace ℝ n) ι)
      (R : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
  /-- Блок GDN (посылка гейта + посылка дважды стохастического смешивания). -/
  | gdn (g : GdnBlock n)

/-- Полный вид FastArch3: блоки гибридного остова плюс
конфигурация параметрической головы (`HeadConfig`: оси LogitMap и
Reduction семейства SoftmaxHead). -/
structure FastArch3Spec (n : Type*) [Fintype n] [DecidableEq n]
    (ι : Type*) [Fintype ι] (β : Type) [Fintype β] where
  /-- Гибридный остов: блоки внимания и GDN, снизу вверх. -/
  blocks : List (FA3Block n ι)
  /-- Конфигурация параметрической SoftmaxHead. -/
  head : HeadConfig β

/-!
## Конкретизация стека
-/

/-- Список блоков остова FastArch3: блоки внимания несут
составное демпфирование `μn·μatt` (rope-обёртка `R` не меняет
ни одной константы), блоки GDN — демпфирование гейта `μg`. -/
noncomputable def fa3BlockList (bs : List (FA3Block n ι)) :
    List ((EuclideanSpace ℝ n → EuclideanSpace ℝ n) × NNReal) :=
  bs.map fun b => match b with
    | .att a R => (fun x => attnBranch a.p a.v (a.n (R x)), a.μn * a.μatt)
    | .gdn g => (gdnBlockBranch g, g.μg)

/-- Стек остова FastArch3: остаточный стек над
списком гибридных блоков. -/
noncomputable def fa3Stack (bs : List (FA3Block n ι)) :
    EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  resStack (fa3BlockList bs)

/-- Усиление стека FastArch3: `∏ (1 + μᵢ)` по составным
демпфированиям блоков (внимание `μn·μatt` — rope-обёртка его не меняет,
— и GDN `μg`). -/
noncomputable def fa3Gain (bs : List (FA3Block n ι)) : NNReal :=
  stackGain (fa3BlockList bs)

/-- Каждый блок остова FastArch3 с выполненными посылками
 удовлетворяет гипотезе блока — диспетчеризация по ЖУРНАЛУ ПОСЫЛОК:
блоки внимания — через адаптер в композиции с шаблоном изометрии
(посылка `Isometry R`, константа не меняется), блоки GDN —
через адаптер. Каждая гипотеза ниже — одна посылка (P1–P6). -/
theorem fa3BlockList_lipschitz (bs : List (FA3Block n ι))
    (hatt : ∀ (a : AttnBlock (EuclideanSpace ℝ n) ι)
        (R : EuclideanSpace ℝ n → EuclideanSpace ℝ n),
      FA3Block.att a R ∈ bs → LipschitzWith a.μn a.n
        ∧ (∀ i, 0 ≤ a.p i) ∧ (∑ i, a.p i = 1)
        ∧ (∀ i, LipschitzWith a.μatt (a.v i)) ∧ Isometry R)
    (hgdn : ∀ g : GdnBlock n, FA3Block.gdn g ∈ bs →
      LipschitzWith g.μg g.gate ∧ IsDoublyStochastic g.M) :
    ∀ c ∈ fa3BlockList bs, LipschitzWith c.2 c.1 := by
  intro c hc
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hc
  cases b₀ with
  | att a R =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hatt a R hb₀
      have hcomp : LipschitzWith (a.μn * a.μatt)
          (fun x => attnBranch a.p a.v (a.n (R x))) := by
        have h6 := (attn_norm_branch_lipschitz h1 h2 h3 h4).comp
          h5.lipschitzWith
        rw [mul_one] at h6
        exact h6
      exact hcomp
  | gdn g =>
      obtain ⟨h1, h2⟩ := hgdn g hb₀
      exact gdn_branch_lipschitz h1 h2

/-!
## Теорема сквозной сборки
-/

/-- СКВОЗНАЯ цель: loss, вычисленный на выходе стека, —
loss головы в композиции через остов FastArch3
(цель обучения модели полного вида на входе стека). -/
noncomputable def fa3Objective (bs : List (FA3Block n ι))
    (loss : EuclideanSpace ℝ n → ℝ) : EuclideanSpace ℝ n → ℝ :=
  fun x => loss (fa3Stack bs x)

/-- ТЕОРЕМА СБОРКИ: сертифицированный спуск головы сквозь весь
остов FastArch3. Дано: (a) посылки каждого блока (P1–P6),
(b) сертифицированный спуск головы `δ` на выходе стека
(форма посылки — конкретизируется `ceOneHot_next_le_param`),
(c) посылка липшицевости loss головы `Lc` (P7); составной зазор
утечки равен `Lc·(∏ (1 + μᵢ) − 1)·‖dx‖` — теорема о стеке,
конкретизированная на списке блоков FastArch3, только композиция. -/
theorem fastarch3_transfer_descent (bs : List (FA3Block n ι))
    {loss : EuclideanSpace ℝ n → ℝ} {Lc : NNReal} {δ : ℝ}
    (hatt : ∀ (a : AttnBlock (EuclideanSpace ℝ n) ι)
        (R : EuclideanSpace ℝ n → EuclideanSpace ℝ n),
      FA3Block.att a R ∈ bs → LipschitzWith a.μn a.n
        ∧ (∀ i, 0 ≤ a.p i) ∧ (∑ i, a.p i = 1)
        ∧ (∀ i, LipschitzWith a.μatt (a.v i)) ∧ Isometry R)
    (hgdn : ∀ g : GdnBlock n, FA3Block.gdn g ∈ bs →
      LipschitzWith g.μg g.gate ∧ IsDoublyStochastic g.M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n)
    (hdrop : loss (fa3Stack bs x + dx) ≤ loss (fa3Stack bs x) - δ) :
    loss (fa3Stack bs (x + dx))
      ≤ loss (fa3Stack bs x) - δ
        + Lc * ((fa3Gain bs : ℝ) - 1) * ‖dx‖ :=
  resStack_transfer_descent _ (fa3BlockList_lipschitz bs hatt hgdn)
    hloss x dx hdrop

/-- СТРОГИЙ сквозной спуск: если сертифицированный спуск головы `δ`
превосходит составной зазор утечки `Lc·(∏ (1 + μᵢ) − 1)·‖dx‖`,
СКВОЗНАЯ цель (loss на выходе стека как функция входа стека)
СТРОГО убывает. -/
theorem fastarch3_transfer_descent_strict (bs : List (FA3Block n ι))
    {loss : EuclideanSpace ℝ n → ℝ} {Lc : NNReal} {δ : ℝ}
    (hatt : ∀ (a : AttnBlock (EuclideanSpace ℝ n) ι)
        (R : EuclideanSpace ℝ n → EuclideanSpace ℝ n),
      FA3Block.att a R ∈ bs → LipschitzWith a.μn a.n
        ∧ (∀ i, 0 ≤ a.p i) ∧ (∑ i, a.p i = 1)
        ∧ (∀ i, LipschitzWith a.μatt (a.v i)) ∧ Isometry R)
    (hgdn : ∀ g : GdnBlock n, FA3Block.gdn g ∈ bs →
      LipschitzWith g.μg g.gate ∧ IsDoublyStochastic g.M)
    (hloss : LipschitzWith Lc loss) (x dx : EuclideanSpace ℝ n)
    (hdrop : loss (fa3Stack bs x + dx) ≤ loss (fa3Stack bs x) - δ)
    (hstrict : (Lc : ℝ) * ((fa3Gain bs : ℝ) - 1) * ‖dx‖ < δ) :
    fa3Objective bs loss (x + dx) < fa3Objective bs loss x :=
  resStack_transfer_descent_strict _
    (fa3BlockList_lipschitz bs hatt hgdn) hloss x dx hdrop hstrict

/-!
## Loss головы на евклидовом
 носителе

Абстрактная посылка `LipschitzWith Lc loss` снимается по
экземпляру для параметрической головы при тождественной карте
логитов и фиксированной метке: оценка 2-липшицевости в суп-норме
`headCE_le_of_abs_sub_le` переносится на евклидов носитель через
покоординатную оценку `|x i − y i| ≤ ‖x − y‖`
(‖·‖∞ ≤ ‖·‖₂) и даёт честную константу `Lc = 2`. Карты логитов,
отличные от ident, потребовали бы собственной константы карты — не утверждается.
-/

/-- CE головы на выходе носителя при фиксированной метке `t`
(тождественная карта логитов). -/
noncomputable def fa3HeadLoss {n : Type} [Fintype n] [Nonempty n]
    (t : n) (x : EuclideanSpace ℝ n) : ℝ :=
  Hagi.Model.SoftmaxHead.headCE .ident t (WithLp.ofLp x)

/-- Покоординатная оценка на евклидовом носителе: суп-норма не
превосходит евклидовой нормы (`‖·‖∞ ≤ ‖·‖₂`). -/
theorem euclid_coord_abs_sub_le {n : Type} [Fintype n]
    (x y : EuclideanSpace ℝ n) (i : n) :
    |x i - y i| ≤ ‖x - y‖ := by
  have h : (x i - y i) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hs := Finset.single_le_sum
      (f := fun j : n => (x j - y j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have heq : ‖(x - y : EuclideanSpace ℝ n)‖ ^ 2
        = ∑ j, ((x - y : EuclideanSpace ℝ n) : n → ℝ) j ^ 2 :=
      EuclideanSpace.real_norm_sq_eq _
    rw [heq]
    simpa using hs
  have hb : 0 ≤ ‖(x - y : EuclideanSpace ℝ n)‖ := norm_nonneg _
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' h hb
  exact abs_le.2 ⟨h1, h2⟩

/-- CE головы при тождественной карте логитов и фиксированной метке
`2`-липшицева на евклидовом носителе — честная константа выхода
`Lc = 2` (оценка в суп-норме
при `r = ‖x − y‖`). -/
theorem fastarch3_head_Lc {n : Type} [Fintype n] [Nonempty n]
    (t : n) : LipschitzWith 2 (fa3HeadLoss t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hxy : ∀ i, |WithLp.ofLp x i - WithLp.ofLp y i| ≤ ‖x - y‖ :=
    fun i => euclid_coord_abs_sub_le x y i
  have hxy' : ∀ i, |Hagi.Model.SoftmaxHead.LogitMap.ident.apply
      (WithLp.ofLp x i) - Hagi.Model.SoftmaxHead.LogitMap.ident.apply
      (WithLp.ofLp y i)| ≤ ‖x - y‖ := fun i => hxy i
  have h1 := Hagi.Model.SoftmaxHead.headCE_le_of_abs_sub_le
    .ident t (WithLp.ofLp x) (WithLp.ofLp y) ‖x - y‖ hxy'
  have h2 := Hagi.Model.SoftmaxHead.headCE_le_of_abs_sub_le
    .ident t (WithLp.ofLp y) (WithLp.ofLp x) ‖x - y‖
    (fun i => by rw [abs_sub_comm]; exact hxy' i)
  have habs : |fa3HeadLoss t x - fa3HeadLoss t y| ≤ 2 * ‖x - y‖ := by
    simp only [fa3HeadLoss]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  simpa [dist_eq_norm, Real.dist_eq] using habs

/-!
## Якоря (непустота + числовой экземпляр)
-/

/-- Непустота посылки rope-обёртки (P4): ротация ЯВЛЯЕТСЯ
изометрией и конкретизирует посылку `R` блока `att`. -/
example : Isometry (rotEuc (fun _ : Fin 2 => Real.pi / 3) 1) :=
  rope_isometry _ _

/-- Непустота спецификации: вид FastArch3 существует — один блок
внимания (без обёртки, `R = id`), один блок GDN, классическая голова. -/
example : FastArch3Spec (Fin 2) (Fin 1) (Fin 1) where
  blocks := [.att ⟨fun x => x, fun _ => 1, fun _ _ => 0, 0, 0⟩ id,
    .gdn ⟨fun x => x, 0, 1⟩]
  head := ⟨.ident, .uniform⟩

/-- Числовой якорь (экземпляр из 2 блоков): составное демпфирование внимания
`μn·μatt = 1.4·0.4 = 0.56`, гейт GDN `μg = 0.2` — составной фактор
утечки `(1 + 0.56)(1 + 0.2) − 1 = 0.872` на единичный шаг. -/
example : (1 + ((1.4 : ℝ) * 0.4)) * (1 + 0.2) - 1 = 0.872 := by
  norm_num

/-- Числовой якорь guard: спуск головы `δ = 0.5` превосходит составной
зазор при `Lc = 0.5`, `‖dx‖ = 1` — `0.5·0.872·1 = 0.436 < 0.5`, поэтому
`fastarch3_transfer_descent_strict` применим к экземпляру. -/
example : ((0.5 : ℝ)) * ((1 + 1.4 * 0.4) * (1 + 0.2) - 1) * 1 < 0.5 := by
  norm_num

/-- **P6 конструктивно: mHC-lite снимает внешнюю посылку дважды стохастичности**
(внешний аудит, P3). В `fa3BlockList_lipschitz` посылка `hgdn` требует
`IsDoublyStochastic g.M` для каждого GDN-блока. Если матрица смешивания блока —
`mhcLite w σs` (выпуклая комбинация матриц перестановок из многогранника Биркгофа),
дважды стохастичность выполняется точно за один прямой проход, без Sinkhorn-итераций
(`mhcLite_doubly_stochastic`), и посылка сводится к липшицевости одного гейта. -/
theorem gdnBlock_mhcLite_premise {n : Type} [Fintype n] [DecidableEq n] {m : ℕ} (hm : 0 < m)
    (gate : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (μg : NNReal)
    (hgate : LipschitzWith μg gate) (w : Fin m → ℝ) (σs : Fin m → Equiv.Perm n) :
    LipschitzWith ({ gate := gate, μg := μg, M := mhcLite w σs } : GdnBlock n).μg
        ({ gate := gate, μg := μg, M := mhcLite w σs } : GdnBlock n).gate
      ∧ IsDoublyStochastic ({ gate := gate, μg := μg, M := mhcLite w σs } : GdnBlock n).M := by
  refine ⟨hgate, ?_⟩
  exact mhcLite_doubly_stochastic w σs hm

end Hagi.Model.FastArch3Transfer
