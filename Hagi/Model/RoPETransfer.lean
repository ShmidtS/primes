/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Hagi.Model.AttentionTransfer
import Hagi.Core.RoPEMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option linter.style.header false

/-!
# Композиция переноса изометрии вращения RoPE

Роторный факт `Hagi.Core.RoPEMoments.rot_norm` сохраняет
скалярное произведение блоков `pairInner x x` (только форма одного
вектора), а эта ступень поднимает его до настоящей изометрии
НОРМИРОВАННОГО пространства и встраивает в стек переноса.

Маршрут подъёма (проверен пробой):

* `rope_pair_inner` — ПОЛНОЕ билинейное сохранение:
  `pairInner (rotVec θ m x) (rotVec θ m y) = pairInner x y` (блочное
  вращение 2×2 ортогонально; `rot_norm` — диагональный частный случай
  y = x). Это точный мост, который поддерживает носитель: одного
  `rot_norm` (один вектор) НЕ достаточно для изометрии нормированного
  пространства; билинейная форма даёт.
* `toEuc`/`fromEuc` — перенос носителя: `Fin d → ℝ × ℝ` переносится
  в `EuclideanSpace ℝ (Fin d ⊕ Fin d)` (норма, по которой квантифицирует
  стек переноса), причём
  `‖toEuc x‖ ^ 2 = pairInner x x` (`toEuc_norm_sq`).
* `rotEuc` + `rope_isometry` — перенесённое вращение
  `toEuc ∘ rotVec θ m ∘ fromEuc` — `Isometry` евклидова носителя:
  билинейное сохранение на векторе разности даёт
  `‖R a − R b‖ = ‖a − b‖`.
* `rope_block_transfer` / `rope_block_post_transfer` — пред- и пост-композиция
  с изометрией сохраняет константу Липшица
  (`LipschitzWith μ (f ∘ R)` из `LipschitzWith μ f`).
* `attention_block_rope_transfer` — блок внимания pre-norm
  с обёрткой RoPE удовлетворяет ТОЙ ЖЕ оценке утечки при
  неизменном составном затухании `μn·μatt`.
* `attnRopeBlockList`, `attnRopeStack`, `attnRopeGain` — стеки
  блоков с обёрткой rope: выигрыш НЕ МЕНЯЕТСЯ (`attnRopeGain_eq`,
  `stackGain_wrap`), а теорема спуска стека применяется
  дословно (`attention_rope_stack_transfer_descent`, `_strict`).

Якорь: конкретное 4-мерное вращение на π/3 (d = 2) сохраняет норму
на конкретном векторе.

Честная область действия: изометрия — на евклидовом носителе
`EuclideanSpace ℝ (Fin d ⊕ Fin d)` через перенос `toEuc` —
нет утверждения об операторной норме, нет утверждения об
ортогональности матрицы (форма `RᵀR = I`), нет Липшица для
softmax-отображения и нет константы RMSNorm;
они остаются в форме посылок (см. `Hagi.Model.FastArch3Transfer`). -/

namespace Hagi.Model.RoPETransfer

open Finset Hagi.Core Hagi.Model.Residual Hagi.Model.BackboneTransfer
  Hagi.Model.AttentionTransfer

variable {d : ℕ}
variable {ι : Type*} [Fintype ι]

/-!
## Полное билинейное сохранение
-/

/-- Вращение RoPE сохраняет скалярное произведение блоков в ПОЛНОЙ
билинейной форме: в каждом блоке вращение 2×2 ортогонально
(`cos² + sin² = 1`), поэтому `pairInner` сохраняется для любой пары
векторов. `Hagi.Core.RoPEMoments.rot_norm` — диагональный частный
случай `y = x`. -/
theorem rope_pair_inner (θ : Fin d → ℝ) (m : ℕ) (x y : Fin d → ℝ × ℝ) :
    pairInner (rotVec θ m x) (rotVec θ m y) = pairInner x y := by
  unfold pairInner rotVec
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Real.cos (θ j * m)) ^ 2 + (Real.sin (θ j * m)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  linear_combination (norm := ring_nf)
    h * ((x j).1 * (y j).1 + (x j).2 * (y j).2)

/-- Вращение аддитивно по вектору: `R (x − y) = R x − R y`
(матрица блочного вращения линейна). -/
theorem rotVec_sub (θ : Fin d → ℝ) (m : ℕ) (x y : Fin d → ℝ × ℝ) :
    rotVec θ m (x - y) = rotVec θ m x - rotVec θ m y := by
  funext j
  unfold rotVec
  simp only [Pi.sub_apply]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

/-!
## Перенос носителя в евклидову норму
-/

/-- Перенести вектор попарных блоков в евклидов носитель (первые
компоненты в `Sum.inl`, вторые в `Sum.inr`). -/
def toEuc (x : Fin d → ℝ × ℝ) : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim (fun j => (x j).1) (fun j => (x j).2))

/-- Перенос обратно из евклидова носителя. -/
def fromEuc (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : Fin d → ℝ × ℝ :=
  fun j => ((WithLp.ofLp z) (Sum.inl j), (WithLp.ofLp z) (Sum.inr j))

theorem fromEuc_toEuc (x : Fin d → ℝ × ℝ) : fromEuc (toEuc x) = x := by
  funext j
  unfold fromEuc toEuc
  simp

theorem toEuc_fromEuc (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    toEuc (fromEuc z) = z := by
  unfold fromEuc toEuc
  ext i
  cases i <;> rfl

theorem toEuc_sub (u v : Fin d → ℝ × ℝ) :
    toEuc (u - v) = toEuc u - toEuc v := by
  unfold toEuc
  rw [← WithLp.toLp_sub]
  ext i
  cases i <;> simp

/-- Евклидова норма переноса — в точности норма `pairInner`:
норма: `‖toEuc x‖ ^ 2 = pairInner x x`. -/
theorem toEuc_norm_sq (x : Fin d → ℝ × ℝ) :
    ‖toEuc x‖ ^ 2 = pairInner x x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold toEuc pairInner
  rw [show (univ : Finset (Fin d ⊕ Fin d)) = univ.disjSum univ from
      Finset.univ_disjSum_univ.symm, Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, sq]
  rw [← Finset.sum_add_distrib]

/-!
## Изометрия
-/

/-- Вращение RoPE на евклидовом носителе: перенести, повернуть,
перенести обратно. -/
noncomputable def rotEuc (θ : Fin d → ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  fun z => toEuc (rotVec θ m (fromEuc z))

/-- Вращение RoPE — изометрия евклидова носителя: билинейное
сохранение `pairInner` на векторе разности даёт
`‖R a − R b‖ = ‖a − b‖`. -/
theorem rope_isometry (θ : Fin d → ℝ) (m : ℕ) : Isometry (rotEuc θ m) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : rotEuc θ m a - rotEuc θ m b
      = toEuc (rotVec θ m (fromEuc a - fromEuc b)) := by
    unfold rotEuc
    rw [rotVec_sub, ← toEuc_sub]
  have h1 : ‖toEuc (rotVec θ m (fromEuc a - fromEuc b))‖ ^ 2
      = ‖toEuc (fromEuc a - fromEuc b)‖ ^ 2 := by
    rw [toEuc_norm_sq, toEuc_norm_sq, rope_pair_inner]
  have h2 : toEuc (fromEuc a - fromEuc b) = a - b := by
    rw [toEuc_sub, toEuc_fromEuc, toEuc_fromEuc]
  rw [hsub, ← h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-!
## Встраивание композиции изометрий
-/

/-- Пред-композиция с вращением RoPE сохраняет константу Липшица:
`μ`-Липшицево отображение на rope-повёрнутых входах остаётся
`μ`-Липшицевым. -/
theorem rope_block_transfer {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    {f : EuclideanSpace ℝ (Fin d ⊕ Fin d) → X} {μ : NNReal}
    (hf : LipschitzWith μ f) (θ : Fin d → ℝ) (m : ℕ) :
    LipschitzWith μ (fun x => f (rotEuc θ m x)) := by
  have h3 := hf.comp ((rope_isometry θ m).lipschitzWith)
  rw [mul_one] at h3
  exact h3

/-- Пост-композиция с вращением RoPE сохраняет константу Липшица:
rope-поворот выхода `μ`-Липшицева отображения остаётся
`μ`-Липшицевым. -/
theorem rope_block_post_transfer {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    {f : X → EuclideanSpace ℝ (Fin d ⊕ Fin d)} {μ : NNReal}
    (hf : LipschitzWith μ f) (θ : Fin d → ℝ) (m : ℕ) :
    LipschitzWith μ (fun x => rotEuc θ m (f x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (rotEuc θ m (f x)) (rotEuc θ m (f y))
      = dist (f x) (f y) := (rope_isometry θ m).dist_eq _ _
    _ ≤ μ * dist x y := hf.dist_le_mul x y

/-!
## Встраивание внимания
-/

/-- Блок внимания pre-norm с обёрткой RoPE (вращение применяется
ко входу блока) удовлетворяет ТОЙ ЖЕ оценке утечки при неизменном
составном затухании `μn·μatt`. -/
theorem attention_block_rope_transfer
    {n : EuclideanSpace ℝ (Fin d ⊕ Fin d) →
      EuclideanSpace ℝ (Fin d ⊕ Fin d)} {p : ι → ℝ}
    {v : ι → EuclideanSpace ℝ (Fin d ⊕ Fin d) →
      EuclideanSpace ℝ (Fin d ⊕ Fin d)}
    {loss : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ}
    {μn μatt Lc : NNReal} {θ : Fin d → ℝ} {m : ℕ}
    (hn : LipschitzWith μn n)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hv : ∀ i, LipschitzWith μatt (v i))
    (hloss : LipschitzWith Lc loss)
    (x dx : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    loss (resStep (fun y => attnBranch p v (n (rotEuc θ m y))) (x + dx))
      ≤ loss (resStep (fun y => attnBranch p v (n (rotEuc θ m y))) x + dx)
        + Lc * (μn * μatt) * ‖dx‖ := by
  have hcomp : LipschitzWith (μn * μatt)
      (fun y => attnBranch p v (n (rotEuc θ m y))) := by
    have h1 := attn_norm_branch_lipschitz hn hp hp1 hv
    have h2 := (rope_isometry θ m).lipschitzWith
    have h3 := h1.comp h2
    rw [mul_one] at h3
    exact h3
  exact residual_transfer_le hcomp hloss x dx

/-!
## Стек блоков внимания с обёрткой rope
-/

/-- Оборачивание каждой ветви списка блоков одним отображением не
меняет мультипликативный выигрыш стека. -/
theorem stackGain_wrap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l : List ((X → X) × NNReal)) (R : X → X) :
    stackGain (l.map fun p => (fun x => p.1 (R x), p.2)) = stackGain l := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    simp only [stackGain, List.map_cons, List.map_map, List.prod_cons] at ih ⊢
    rw [← ih]

/-- Список блоков с обёрткой rope: каждая ветвь внимания
скомпонована спереди с вращением RoPE, затухания НЕ МЕНЯЮТСЯ. -/
noncomputable def attnRopeBlockList (bs : List (AttnBlock
    (EuclideanSpace ℝ (Fin d ⊕ Fin d)) ι)) (θ : Fin d → ℝ) (m : ℕ) :
    List ((EuclideanSpace ℝ (Fin d ⊕ Fin d) →
      EuclideanSpace ℝ (Fin d ⊕ Fin d)) × NNReal) :=
  (attnBlockList bs).map fun c => (fun x => c.1 (rotEuc θ m x), c.2)

/-- Стек с обёрткой rope: остаточный стек над обёрнутым
списком. -/
noncomputable def attnRopeStack (bs : List (AttnBlock
    (EuclideanSpace ℝ (Fin d ⊕ Fin d)) ι)) (θ : Fin d → ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) →
      EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  resStack (attnRopeBlockList bs θ m)

/-- Выигрыш стека с обёрткой rope: НЕ МЕНЯЕТСЯ
(`stackGain` игнорирует отображения ветвей). -/
noncomputable def attnRopeGain (bs : List (AttnBlock
    (EuclideanSpace ℝ (Fin d ⊕ Fin d)) ι)) (θ : Fin d → ℝ) (m : ℕ) :
    NNReal :=
  stackGain (attnRopeBlockList bs θ m)

/-- Выигрыш с обёрткой rope равен обычному выигрышу внимания: обёртка
RoPE оставляет неизменным каждое затухание, а значит и фактор утечки. -/
theorem attnRopeGain_eq (bs : List (AttnBlock
    (EuclideanSpace ℝ (Fin d ⊕ Fin d)) ι)) (θ : Fin d → ℝ) (m : ℕ) :
    attnRopeGain bs θ m = attnGain bs := by
  unfold attnRopeGain attnGain attnRopeBlockList attnBlockList
  exact stackGain_wrap _ _

/-- Каждый блок с обёрткой rope удовлетворяет гипотезе блока при
НЕИЗМЕННОМ составном затухании. -/
theorem attnRopeBlockList_lipschitz (bs : List (AttnBlock
    (EuclideanSpace ℝ (Fin d ⊕ Fin d)) ι)) (θ : Fin d → ℝ) (m : ℕ)
    (hn : ∀ b ∈ bs, LipschitzWith b.μn b.n)
    (hp : ∀ b ∈ bs, ∀ i, 0 ≤ b.p i)
    (hp1 : ∀ b ∈ bs, ∑ i, b.p i = 1)
    (hv : ∀ b ∈ bs, ∀ i, LipschitzWith b.μatt (b.v i)) :
    ∀ c ∈ attnRopeBlockList bs θ m, LipschitzWith c.2 c.1 := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  have h0 := attnBlockList_lipschitz bs hn hp hp1 hv c₀ hc₀
  have h3 := h0.comp ((rope_isometry θ m).lipschitzWith)
  rw [mul_one] at h3
  exact h3

/-- Сертифицированный спуск головы переносится через стек блоков
внимания с обёрткой rope при НЕИЗМЕННОМ факторе утечки
`Lc·(∏ (1 + μnᵢ·μattᵢ) − 1)·‖dx‖` — теорема стека, применённая
дословно. -/
theorem attention_rope_stack_transfer_descent (bs : List (AttnBlock
    (EuclideanSpace ℝ (Fin d ⊕ Fin d)) ι)) (θ : Fin d → ℝ) (m : ℕ)
    {loss : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ} {Lc : NNReal}
    {δ : ℝ}
    (hn : ∀ b ∈ bs, LipschitzWith b.μn b.n)
    (hp : ∀ b ∈ bs, ∀ i, 0 ≤ b.p i)
    (hp1 : ∀ b ∈ bs, ∑ i, b.p i = 1)
    (hv : ∀ b ∈ bs, ∀ i, LipschitzWith b.μatt (b.v i))
    (hloss : LipschitzWith Lc loss)
    (x dx : EuclideanSpace ℝ (Fin d ⊕ Fin d))
    (hdrop : loss (attnRopeStack bs θ m x + dx)
      ≤ loss (attnRopeStack bs θ m x) - δ) :
    loss (attnRopeStack bs θ m (x + dx))
      ≤ loss (attnRopeStack bs θ m x) - δ
        + Lc * ((attnRopeGain bs θ m : ℝ) - 1) * ‖dx‖ := by
  have hG : attnRopeStack bs θ m = resStack (attnRopeBlockList bs θ m) :=
    rfl
  have hgain : (attnRopeGain bs θ m : ℝ)
      = (stackGain (attnRopeBlockList bs θ m) : ℝ) := rfl
  rw [hG, hgain]
  exact resStack_transfer_descent _
    (attnRopeBlockList_lipschitz bs θ m hn hp hp1 hv) hloss x dx hdrop

/-- Строгое составное убывание через стек с обёрткой rope:
сертифицированное падение `δ` побеждает НЕИЗМЕННЫЙ люфт утечки. -/
theorem attention_rope_stack_transfer_descent_strict (bs : List (AttnBlock
    (EuclideanSpace ℝ (Fin d ⊕ Fin d)) ι)) (θ : Fin d → ℝ) (m : ℕ)
    {loss : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ} {Lc : NNReal}
    {δ : ℝ}
    (hn : ∀ b ∈ bs, LipschitzWith b.μn b.n)
    (hp : ∀ b ∈ bs, ∀ i, 0 ≤ b.p i)
    (hp1 : ∀ b ∈ bs, ∑ i, b.p i = 1)
    (hv : ∀ b ∈ bs, ∀ i, LipschitzWith b.μatt (b.v i))
    (hloss : LipschitzWith Lc loss)
    (x dx : EuclideanSpace ℝ (Fin d ⊕ Fin d))
    (hdrop : loss (attnRopeStack bs θ m x + dx)
      ≤ loss (attnRopeStack bs θ m x) - δ)
    (hstrict : (Lc : ℝ) * ((attnRopeGain bs θ m : ℝ) - 1) * ‖dx‖ < δ) :
    loss (attnRopeStack bs θ m (x + dx))
      < loss (attnRopeStack bs θ m x) := by
  have h := attention_rope_stack_transfer_descent bs θ m hn hp hp1 hv
    hloss x dx hdrop
  linarith

/-!
## Скалярные якоря непустоты
-/

/-- Якорь: конкретное 4-мерное вращение на π/3 (d = 2,
θ ≡ π/3, m = 1) сохраняет норму конкретного вектора
`![(3, 4), (0, 0)]` (‖·‖ = 5). -/
example : ‖rotEuc (fun _ : Fin 2 => Real.pi / 3) 1
    (toEuc (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ))‖
    = ‖toEuc (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ)‖ := by
  have h0 : rotEuc (fun _ : Fin 2 => Real.pi / 3) 1
      (toEuc (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ))
      = toEuc (rotVec (fun _ : Fin 2 => Real.pi / 3) 1
          (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ)) := by
    unfold rotEuc
    rw [fromEuc_toEuc]
  have h : ‖toEuc (rotVec (fun _ : Fin 2 => Real.pi / 3) 1
      (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ))‖ ^ 2
      = ‖toEuc (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ)‖ ^ 2 := by
    rw [toEuc_norm_sq, toEuc_norm_sq, rope_pair_inner]
  rw [h0]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Якорь: перенесённая норма того же вектора равна ровно 5
(треугольник 3-4-5), поэтому повернутая норма тоже 5. -/
example : ‖toEuc (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ)‖ = 5 := by
  have h : ‖toEuc (![(3, 4), (0, 0)] : Fin 2 → ℝ × ℝ)‖ ^ 2 = 25 := by
    rw [toEuc_norm_sq]
    unfold pairInner
    norm_num [Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (h.trans (by norm_num : (25 : ℝ) = (5 : ℝ) ^ 2))

/-! ### Диадическая аппроксимация RoPE (без cos/sin в исполнении) -/

section DyadicRoPE
open Real
theorem abs_sub_round_le_half (x : ℝ) : abs (x - round x) ≤ 1 / 2 := by
  rw [round_eq]
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- 2D-поворот на угол `θ`. -/
noncomputable def rot2 (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * cos θ - v.2 * sin θ, v.1 * sin θ + v.2 * cos θ)

theorem rot2_sub_le (θ θ' : ℝ) (v : ℝ × ℝ) :
    (rot2 θ v - rot2 θ' v).1 ^ 2 + (rot2 θ v - rot2 θ' v).2 ^ 2
      ≤ 4 * (θ - θ') ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
  have hcs : abs (cos θ - cos θ') ≤ abs (θ - θ') := abs_cos_sub_cos_le θ θ'
  have hss : abs (sin θ - sin θ') ≤ abs (θ - θ') := abs_sin_sub_sin_le θ θ'
  have h1 : (rot2 θ v - rot2 θ' v).1 = v.1 * (cos θ - cos θ') - v.2 * (sin θ - sin θ') := by
    simp [rot2]; ring
  have h2 : (rot2 θ v - rot2 θ' v).2 = v.1 * (sin θ - sin θ') + v.2 * (cos θ - cos θ') := by
    simp [rot2]; ring
  have ha1 : abs (rot2 θ v - rot2 θ' v).1 ≤ abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ') := by
    rw [h1]
    calc abs (v.1 * (cos θ - cos θ') - v.2 * (sin θ - sin θ'))
        ≤ abs (v.1 * (cos θ - cos θ')) + abs (v.2 * (sin θ - sin θ')) := abs_sub _ _
      _ = abs v.1 * abs (cos θ - cos θ') + abs v.2 * abs (sin θ - sin θ') := by rw [abs_mul, abs_mul]
      _ ≤ abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ') := by
          exact add_le_add (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)) (mul_le_mul_of_nonneg_left hss (abs_nonneg _))
  have ha2 : abs (rot2 θ v - rot2 θ' v).2 ≤ abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ') := by
    rw [h2]
    calc abs (v.1 * (sin θ - sin θ') + v.2 * (cos θ - cos θ'))
        ≤ abs (v.1 * (sin θ - sin θ')) + abs (v.2 * (cos θ - cos θ')) := abs_add_le _ _
      _ = abs v.1 * abs (sin θ - sin θ') + abs v.2 * abs (cos θ - cos θ') := by rw [abs_mul, abs_mul]
      _ ≤ abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ') := by
          exact add_le_add (mul_le_mul_of_nonneg_left hss (abs_nonneg _)) (mul_le_mul_of_nonneg_left hcs (abs_nonneg _))
  have hsq1 : (rot2 θ v - rot2 θ' v).1 ^ 2 ≤ (abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ')) ^ 2 :=
    by rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha1
  have hsq2 : (rot2 θ v - rot2 θ' v).2 ^ 2 ≤ (abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ')) ^ 2 :=
    by rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha2
  have habs : (abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ')) ^ 2 ≤ 2 * (v.1 ^ 2 + v.2 ^ 2) * (θ - θ') ^ 2 := by
    have h1 : abs v.1 ^ 2 = v.1 ^ 2 := sq_abs _
    have h2 : abs v.2 ^ 2 = v.2 ^ 2 := sq_abs _
    have h3 : abs (θ - θ') ^ 2 = (θ - θ') ^ 2 := sq_abs _
    have hsq : (abs v.1 * abs (θ - θ') + abs v.2 * abs (θ - θ')) ^ 2
        = (abs v.1 + abs v.2) ^ 2 * abs (θ - θ') ^ 2 := by ring
    rw [hsq, h3]
    nlinarith [sq_nonneg (abs v.1 - abs v.2), sq_abs v.1, sq_abs v.2]
  nlinarith [hsq1, hsq2, habs]

/-- **Диадическая аппроксимация RoPE**: для любого `θ` найдётся целое `k` с
`|θ − kπ/2^q| ≤ π/2^(q+1)`; ошибка 2D-поворота ≤ `4·(π/2^(q+1))²·‖v‖²`. -/
theorem exists_dyadic_angle (θ : ℝ) (q : ℕ) :
    ∃ k : ℤ, abs (θ - k * π / 2 ^ q) ≤ π / 2 ^ (q + 1) := by
  have h := abs_sub_round_le_half (θ * 2 ^ q / π)
  have hπ : (0 : ℝ) < π := Real.pi_pos
  refine ⟨round (θ * 2 ^ q / π), ?_⟩
  have hconv : θ - (round (θ * 2 ^ q / π)) * π / 2 ^ q = (θ * 2 ^ q / π - round (θ * 2 ^ q / π)) * (π / 2 ^ q) := by
    field_simp [hπ.ne']
  rw [hconv, abs_mul, abs_of_pos (by positivity : 0 < π / 2 ^ q)]
  calc abs (θ * 2 ^ q / π - round (θ * 2 ^ q / π)) * (π / 2 ^ q)
      ≤ (1 / 2) * (π / 2 ^ q) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = π / 2 ^ (q + 1) := by
        rw [pow_succ]
        field_simp [hπ.ne']

end DyadicRoPE

end Hagi.Model.RoPETransfer
