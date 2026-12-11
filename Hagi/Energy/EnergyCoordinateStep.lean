/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Math.Info.InfoCore
import Hagi.Energy.PairwiseCategorical

set_option linter.style.header false

/-!
# Координатная минимизация как точный KL-сертификат

Свободная энергия одной переменной (CRAM / arXiv:2611.17309) и ТОЧНЫЙ монотонный
сертификат мягких координатных обновлений — дискретная альтернатива шагам
Эйлера непрерывного потока (они не несут гарантии монотонности;
собственная оговорка статьи).

* `log_softDef` — `log (softDef z a) = z a − log (Σ exp z)` (логарифм
  softmax; общий вспомогательный факт, переиспользуется в `Hagi.Energy.EnergyFlow`).
* `singleCellFreeEnergy` — `F_i(p) = (1/β)·Σ p log p + Σ hz p + c`,
  свободная энергия одной переменной CRAM при локальном поле `hz = h_i` и
  зависящей от `y_{-i}` константе `c` (сокращается в каждой разности).
* `coordinate_kl_identity` — (E2b ГЛАВНОЕ) `F_i(p) − F_i(q_i) =
  (1/β)·klDef p q_i` with `q_i = softDef (−β·hz)` — локальный гиббсовский
  минимизатор: ТОЧНО для каждого вектора вероятностей `p`, без приближений.
* `coordinate_kl_nonneg` — при `β > 0`: `0 ≤ F_i(p) − F_i(q_i)` — мягкие
  координатные обновления никогда не увеличивают свободную энергию ячейки.

## Честные границы

Тождество относится к одной ячейке, остальная часть состояния ЗАМОРОЖЕНА (`hz` и `c` —
константы шага); оно сертифицирует только спуск по одной координате,
а не совместную сходимость, а `q_i > 0` автоматически (softmax), поэтому
для `klDef p q_i` не нужны формальности с носителем. Константа `c`
сокращается в точности — она оставлена в формулировке лишь для
соответствия форме CRAM `F_i(p_i) + C(y_{-i})`.

Полный мост (раздел FullBridge ниже): сертификат одной ячейки
связывается с ПОЛНОЙ свободной энергией среднего поля
`meanFieldFreeEnergy` из `Hagi.Energy.PairwiseCategorical`:
`meanField_coordinate_update_eq_singleCell` (обновление одной координаты
меняет ПОЛНУЮ энергию ровно на дельту ячейки при локальном поле
`meanFieldField`), затем следствия
`meanField_coordinate_gibbs_nonincreasing` и
`meanField_coordinate_strict_drop_of_ne` (строго при p i != q_i, через
лемму строгой положительности `kl_pos_of_ne`).
-/

namespace Hagi.Energy

open Hagi.Prelude (softDef klDef softDef_pos softDef_sum_one
  kl_nonneg_of_nonneg)

section SingleCell

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

omit [DecidableEq α] in
/-- Перепаковка логарифма softmax: `log (softDef z a) = z a − log (Σ exp z)`
(нормализатор положителен на непустом носителе). -/
theorem log_softDef (z : α → ℝ) (a : α) :
    Real.log (softDef z a) = z a - Real.log (∑ b, Real.exp (z b)) := by
  have hZ : 0 < ∑ b, Real.exp (z b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [softDef, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ),
    Real.log_exp]

omit [Nonempty α] [DecidableEq α] in
theorem sum_mul_right_eq (f : α → ℝ) (r : ℝ) :
    (∑ a, f a * r) = (∑ a, f a) * r :=
  (Finset.sum_mul Finset.univ f r).symm

/-- Свободная энергия одной переменной CRAM при локальном поле `hz` и
константе `c` по `y_{-i}`: `F_i(p) = (1/β)·Σ p log p + Σ hz p + c`. -/
noncomputable def singleCellFreeEnergy (β : ℝ) (hz : α → ℝ) (c : ℝ)
    (p : α → ℝ) : ℝ :=
  (1 / β) * (∑ a, p a * Real.log (p a)) + (∑ a, hz a * p a) + c

omit [DecidableEq α] in
/-- (E2b ГЛАВНОЕ) Точное координатное KL-тождество: для каждого вектора
вероятностей `p` и `β ≠ 0` разность свободных энергий ячейки до локального
гиббсовского минимизатора `q_i = softDef (−β·hz)` — РОВНО `(1/β)·KL(p ‖ q_i)`. -/
theorem coordinate_kl_identity (β : ℝ) (hβ : β ≠ 0) (hz : α → ℝ) (c : ℝ)
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    singleCellFreeEnergy β hz c p
        - singleCellFreeEnergy β hz c (softDef (fun a => -β * hz a))
      = (1 / β) * klDef p (softDef (fun a => -β * hz a)) := by
  have hqpos : ∀ a, 0 < softDef (fun a => -β * hz a) a :=
    fun a => softDef_pos (fun a => -β * hz a) a
  have hqsum : ∑ a, softDef (fun a => -β * hz a) a = 1 := softDef_sum_one _
  have hqlog : ∀ a, Real.log (softDef (fun a => -β * hz a) a)
      = -β * hz a - Real.log (∑ b, Real.exp (-β * hz b)) :=
    fun a => log_softDef (fun a => -β * hz a) a
  have hFq : singleCellFreeEnergy β hz c (softDef (fun a => -β * hz a))
      = c - (1 / β) * Real.log (∑ b, Real.exp (-β * hz b)) := by
    rw [singleCellFreeEnergy]
    have h1 : ∀ a, softDef (fun a => -β * hz a) a
          * Real.log (softDef (fun a => -β * hz a) a)
        = softDef (fun a => -β * hz a) a * (-β * hz a)
          - Real.log (∑ b, Real.exp (-β * hz b))
            * softDef (fun a => -β * hz a) a := by
      intro a; rw [hqlog a]; ring
    rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_sub_distrib,
      ← Finset.mul_sum, hqsum, mul_one]
    have e2 : (∑ a, softDef (fun a => -β * hz a) a * (-β * hz a))
        = -β * (∑ a, hz a * softDef (fun a => -β * hz a) a) := by
      have h : ∀ a, softDef (fun a => -β * hz a) a * (-β * hz a)
          = (hz a * softDef (fun a => -β * hz a) a) * (-β) := fun a => by ring
      rw [Finset.sum_congr rfl (fun a _ => h a), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e2]
    field_simp
    ring
  have hterm : ∀ a, p a * Real.log (p a / softDef (fun a => -β * hz a) a)
      = p a * (Real.log (p a) + β * hz a
          + Real.log (∑ b, Real.exp (-β * hz b))) := by
    intro a
    rcases lt_or_eq_of_le (hp a) with h | h
    · rw [Real.log_div (ne_of_gt h) (ne_of_gt (hqpos a)), hqlog a]
      ring
    · have h0 : p a = 0 := h.symm
      rw [h0]
      ring
  have step : (∑ a, p a * (Real.log (p a) + β * hz a
        + Real.log (∑ b, Real.exp (-β * hz b))))
      = (∑ a, p a * Real.log (p a)) + β * (∑ a, hz a * p a)
        + Real.log (∑ b, Real.exp (-β * hz b)) := by
    have h2 : ∀ a, p a * (Real.log (p a) + β * hz a
        + Real.log (∑ b, Real.exp (-β * hz b)))
        = p a * Real.log (p a) + (hz a * p a) * β
          + p a * Real.log (∑ b, Real.exp (-β * hz b)) := fun a => by ring
    rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have eB : (∑ a, (hz a * p a) * β) = β * (∑ a, hz a * p a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have eC : (∑ a, p a * Real.log (∑ b, Real.exp (-β * hz b)))
        = Real.log (∑ b, Real.exp (-β * hz b)) := by
      rw [sum_mul_right_eq, hsum, one_mul]
    rw [eB, eC]
  have hfin : ∀ x y z : ℝ, β ≠ 0 →
      (1 / β) * (x + β * y + z) = (1 / β) * x + y + (1 / β) * z := by
    intro x y z h; field_simp
  calc singleCellFreeEnergy β hz c p
          - singleCellFreeEnergy β hz c (softDef (fun a => -β * hz a))
      = ((1 / β) * (∑ a, p a * Real.log (p a)) + (∑ a, hz a * p a) + c)
          - singleCellFreeEnergy β hz c (softDef (fun a => -β * hz a)) := by
        rw [singleCellFreeEnergy]
    _ = ((1 / β) * (∑ a, p a * Real.log (p a)) + (∑ a, hz a * p a))
          + (1 / β) * Real.log (∑ b, Real.exp (-β * hz b)) := by
        rw [hFq]
        ring
    _ = (1 / β) * klDef p (softDef (fun a => -β * hz a)) := by
        rw [klDef, Finset.sum_congr rfl (fun a _ => hterm a), step, hfin _ _ _ hβ]

omit [DecidableEq α] in
/-- Мягкие координатные обновления никогда не увеличивают свободную энергию ячейки:
при `β > 0` зазор KL неотрицателен (`q_i > 0` автоматически, поэтому
`kl_nonneg_of_nonneg` применим без формальностей с носителем). -/
theorem coordinate_kl_nonneg (β : ℝ) (hβ : 0 < β) (hz : α → ℝ) (c : ℝ)
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    0 ≤ singleCellFreeEnergy β hz c p
        - singleCellFreeEnergy β hz c (softDef (fun a => -β * hz a)) := by
  have hpos : 0 ≤ 1 / β := by positivity
  rw [coordinate_kl_identity β (ne_of_gt hβ) hz c p hp hsum]
  exact mul_nonneg hpos
    (kl_nonneg_of_nonneg p (softDef (fun a => -β * hz a)) hp
      (fun a => softDef_pos (fun a => -β * hz a) a) hsum
      (softDef_sum_one _))

end SingleCell

section FullBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Вспомогательные факты: разбиение сумм при координатном обновлении -/

omit [Fintype ι] [Fintype α] [DecidableEq α] in
/-- Разбиение суммы по элементу: `∑ x ∈ s, f x = f a + ∑ x ∈ s \ {a}, f x`. -/
private theorem sum_split_at (s : Finset ι) (a : ι) (h : a ∈ s) (f : ι → ℝ) :
    (∑ x ∈ s, f x) = f a + ∑ x ∈ s \ {a}, f x := by
  have he : s = insert a (s \ {a}) := by ext x; simp [h]
  conv_lhs => rw [he]
  exact Finset.sum_insert (by simp)

omit [Fintype α] [DecidableEq α] in
/-- Разбиение внешней суммы по ячейкам для `r`, совпадающего с фоном
`p` вне ячейки `i`: член с `i` несёт `r i`, остальные видят `p`. -/
private theorem sum_split (f : ι → (α → ℝ) → ℝ) (p : ι → (α → ℝ)) (i : ι)
    (r : ι → (α → ℝ)) (hr : ∀ k ≠ i, r k = p k) :
    (∑ k, f k (r k)) = f i (r i) + ∑ k ∈ Finset.univ \ {i}, f k (p k) := by
  rw [sum_split_at Finset.univ i (Finset.mem_univ i) (fun k => f k (r k))]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk
    rw [hr k hk.2]

omit [DecidableEq α] in
/-- Разбиение суммы упорядоченных парных взаимодействий в сдвигаемой ячейке
`i`: строка (`k = i`), столбец (`j = i`, `k ≠ i`) и инвариантный остаток
(оба индекса вне `i`). Это несущий шаг инвариантности моста: остаток —
буквально одна и та же сумма для `r` и `p`. -/
private theorem interact_split (K : ι → ι → α → α → ℝ) (p : ι → (α → ℝ))
    (i : ι) (r : ι → (α → ℝ)) (hr : ∀ k ≠ i, r k = p k) :
    (∑ k, ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b, K k j a b * (r k a * r j b))
      = (∑ k ∈ Finset.univ \ {i},
            ∑ j ∈ (Finset.univ \ {i}) \ {k}, ∑ a, ∑ b,
              K k j a b * (p k a * p j b))
        + (∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (r i a * p j b))
        + (∑ k ∈ Finset.univ \ {i}, ∑ a, ∑ b, K k i a b * (p k a * r i b)) := by
  classical
  have hset : ∀ k : ι, (Finset.univ \ {k}) \ {i} = (Finset.univ \ {i}) \ {k} :=
    fun k => by ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]; tauto
  have hrow : (∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (r i a * r j b))
      = ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (r i a * p j b) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
      rw [hr j hj.2]
  have hinner : ∀ k ∈ Finset.univ \ {i},
      (∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b, K k j a b * (r k a * r j b))
      = (∑ j ∈ (Finset.univ \ {i}) \ {k}, ∑ a, ∑ b, K k j a b * (p k a * p j b))
        + (∑ a, ∑ b, K k i a b * (p k a * r i b)) := by
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk
    have hmem : i ∈ Finset.univ \ {k} := by simp [Ne.symm hk.2]
    have hrest : (∑ j ∈ (Finset.univ \ {i}) \ {k},
          ∑ a, ∑ b, K k j a b * (p k a * r j b))
        = ∑ j ∈ (Finset.univ \ {i}) \ {k},
            ∑ a, ∑ b, K k j a b * (p k a * p j b) :=
      Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
        rw [hr j hj.1.2]
    rw [sum_split_at (Finset.univ \ {k}) i hmem
        (fun j => ∑ a, ∑ b, K k j a b * (r k a * r j b)), hset k, hr k hk.2,
      hrest]
    ring
  rw [sum_split_at Finset.univ i (Finset.mem_univ i)
      (fun k => ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b, K k j a b * (r k a * r j b)),
    hrow, Finset.sum_congr rfl (fun k hk => hinner k hk), Finset.sum_add_distrib]
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
/-- Вынести множитель по индексу `a` из тройной суммы (строчная форма). -/
private theorem pull1 (s : Finset ι) (d : α → ℝ) (F : ι → α → α → ℝ) :
    (∑ j ∈ s, ∑ a, ∑ b, d a * F j a b)
      = ∑ a, d a * (∑ j ∈ s, ∑ b, F j a b) := by
  rw [show (∑ j ∈ s, ∑ a, ∑ b, d a * F j a b)
        = ∑ a, ∑ j ∈ s, ∑ b, d a * F j a b from Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
/-- Вынести множитель по индексу `b` из тройной суммы (столбцовая форма). -/
private theorem pull2 (s : Finset ι) (d : α → ℝ) (F : ι → α → α → ℝ) :
    (∑ j ∈ s, ∑ a, ∑ b, d b * F j a b)
      = ∑ b, d b * (∑ j ∈ s, ∑ a, F j a b) := by
  have e1 : ∀ j : ι, (∑ a, ∑ b, d b * F j a b)
      = ∑ b, d b * (∑ a, F j a b) := by
    intro j
    rw [show (∑ a, ∑ b, d b * F j a b) = ∑ b, ∑ a, d b * F j a b from
        Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => e1 j),
    show (∑ j ∈ s, ∑ b, d b * (∑ a, F j a b)) = ∑ b, ∑ j ∈ s, d b * (∑ a, F j a b) from
      Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]

/-! ### Локальное поле среднего поля -/

/-- Локальное поле среднего поля в ячейке `i` по маргинальному фону `p`:
`hz(a) = B i a + (1/2)·Σ_{j≠i} Σ_b (K i j a b + K j i b a)·p j b`.
Множитель `1/2` стоит ВНЕ упорядоченного двойного счёта (соглашение),
поэтому ОБА упорядоченных направления входят с весом `1/2` каждое; при
симметричном `K` это сворачивается к классическому `L_i(a) = B_i(a) + Σ_{j≠i} Σ_b
K i j a b·p j b` (the marginal analogue of the discrete `localField` /
`transposeLocalField` из `Hagi.Energy.SingleCellDescent`). -/
noncomputable def meanFieldField (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (p : ι → (α → ℝ)) (i : ι) : α → ℝ :=
  fun a => B i a + (1 / 2) * (∑ j ∈ Finset.univ \ {i}, ∑ b,
    (K i j a b * p j b + K j i b a * p j b))

/-! ### Строгая положительность KL (без формальностей с носителем: q > 0) -/

omit [Fintype ι] in
/-- Строгость зазора Гиббса: `t > 0`, `t ≠ 1 ⟹ 0 < t·log t − t + 1`
(через `log (1/t) < 1/t − 1`; проба P4). -/
private theorem strict_log_term (t : ℝ) (ht0 : 0 < t) (ht1 : t ≠ 1) :
    0 < t * Real.log t - t + 1 := by
  have hinv : 0 < 1 / t := by positivity
  have hne : 1 / t ≠ 1 := by
    intro h; field_simp at h; exact ht1 h.symm
  have h1 : Real.log (1 / t) < 1 / t - 1 :=
    Real.log_lt_sub_one_of_pos hinv hne
  have h2 : Real.log (1 / t) = -Real.log t := by
    rw [show (1 / t) = t⁻¹ from by field_simp, Real.log_inv]
  rw [h2] at h1
  have h3 : t * (-Real.log t) < t * (1 / t - 1) :=
    mul_lt_mul_of_pos_left h1 ht0
  have h4 : t * (1 / t - 1) = 1 - t := by field_simp
  rw [h4] at h3
  linarith

omit [Fintype ι] [DecidableEq α] in
/-- СТРОГАЯ положительность KL: для векторов вероятностей `q ≥ 0`
(сумма равна единице) и `p > 0` при `q ≠ p` дивергенция `klDef q p`
строго положительна. Спутник леммы `kl_nonneg` из прелюдии (дающей лишь
`0 ≤`): доказывается через зазор Гиббса почленно:
`g a = q a·log (q a / p a) − (q a − p a) ≥ 0` с `g a = 0 ↔ q a = p a`
(случай `q a = 0` в точности строгий: полная семантика `Real.log`
обнуляет член, оставляя зазор `p a > 0`). -/
theorem kl_pos_of_ne (q p : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hqsum : ∑ a, q a = 1)
    (hp : ∀ a, 0 < p a) (hpsum : ∑ a, p a = 1) (hne : q ≠ p) :
    0 < klDef q p := by
  classical
  set g : α → ℝ := fun a => q a * Real.log (q a / p a) - (q a - p a) with hg
  have hgpos : ∀ a, 0 ≤ g a := by
    intro a
    by_cases hq0 : q a = 0
    · simp only [hg, hq0, zero_div, Real.log_zero, mul_zero,
        zero_sub, neg_neg]
      exact le_of_lt (hp a)
    · have hqa : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm hq0)
      have ht0 : 0 < q a / p a := div_pos hqa (hp a)
      have hqt : q a = (q a / p a) * p a := by
        rw [div_mul_cancel₀ (q a) (hp a).ne']
      have hkey : g a = p a * ((q a / p a) * Real.log (q a / p a)
          - (q a / p a) + 1) := by
        simp only [hg]
        linear_combination (Real.log (q a / p a) - 1) * hqt
      by_cases h1 : (q a / p a) = 1
      · have hqap : q a = p a := by
          have e : q a = (q a / p a) * p a := by
            rw [div_mul_cancel₀ (q a) (hp a).ne']
          rw [h1, one_mul] at e
          exact e
        have hga : g a = 0 := by
          simp only [hg, hqap, div_self (hp a).ne', Real.log_one, mul_zero,
            sub_self]
        rw [hga]
      · rw [hkey]
        exact (mul_pos (hp a) (strict_log_term _ ht0 h1)).le
  have hgeq : ∀ a, g a = 0 → q a = p a := by
    intro a h0
    by_cases hq0 : q a = 0
    · simp only [hg, hq0, zero_div, Real.log_zero, mul_zero,
        zero_sub, neg_neg] at h0
      exact absurd h0 (ne_of_gt (hp a))
    · have hqa : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm hq0)
      have ht0 : 0 < q a / p a := div_pos hqa (hp a)
      have hqt : q a = (q a / p a) * p a := by
        rw [div_mul_cancel₀ (q a) (hp a).ne']
      have hkey : g a = p a * ((q a / p a) * Real.log (q a / p a)
          - (q a / p a) + 1) := by
        simp only [hg]
        linear_combination (Real.log (q a / p a) - 1) * hqt
      rw [hkey] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (ne_of_gt (hp a))
      · have ht1 : q a / p a = 1 := by
          by_contra hc
          exact absurd h (strict_log_term _ ht0 hc).ne'
        have e : q a = (q a / p a) * p a := by
          rw [div_mul_cancel₀ (q a) (hp a).ne']
        rw [ht1, one_mul] at e
        exact e
  have hsumg : ∑ a, g a = klDef q p := by
    have hexp : klDef q p = ∑ a, (g a + (q a - p a)) := by
      simp only [klDef]
      exact Finset.sum_congr rfl fun a _ => by simp only [hg]; ring
    rw [hexp]
    have hd : (∑ a : α, (g a + (q a - p a)))
        = (∑ a : α, g a) + (∑ a : α, (q a - p a)) := Finset.sum_add_distrib
    have h1 : ∑ a, (q a - p a) = 0 := by
      have e : ∑ a, (q a - p a) = (∑ a : α, q a) - (∑ a : α, p a) :=
        Finset.sum_sub_distrib q p
      rw [e, hqsum, hpsum]
      norm_num
    linarith
  by_contra hcon
  have hz : klDef q p = 0 :=
    le_antisymm (le_of_not_gt hcon) (kl_nonneg_of_nonneg q p hq hp hqsum hpsum)
  rw [← hsumg] at hz
  have hall : ∀ a, g a = 0 := by
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hgpos a)).mp hz a
      (Finset.mem_univ a)
    exact this
  exact hne (funext fun a => hgeq a (hall a))

/-! ### Тождество моста -/

omit [DecidableEq α] in
/-- (B1 ГЛАВНОЕ) Обновление ровно одной координаты `i` глобального
произведения убеждений `p` меняет ПОЛНУЮ свободную энергию среднего поля
РОВНО на разность свободных энергий ячейки при локальном поле среднего поля
`meanFieldField B K p i` (фон ЗАМОРОЖЕН — поле вычисляется на `p` до
обновления). Чистая линейность: без вероятностных посылок, точно для
любых `q`, `p`, `B`, `K`, `β`. Все слагаемые энергии без ячейки `i` —
энтропийные ячейки `j ≠ i`, унарные поля `j ≠ i` и пары взаимодействия
с обоими индексами вне `i` — инвариантны при обновлении; перекрёстные
члены линейны по `p i`, и именно здесь несущим оказывается соглашение «`1/2` снаружи»
для упорядоченных пар (числовой якорь: несимметричный `K` на `Fin 2 × Bool`,
проба). -/
theorem meanField_coordinate_update_eq_singleCell (β : ℝ) (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (p : ι → (α → ℝ)) (i : ι) (q : α → ℝ) :
    meanFieldFreeEnergy β B K (Function.update p i q)
        - meanFieldFreeEnergy β B K p
      = singleCellFreeEnergy β (meanFieldField B K p i) 0 q
        - singleCellFreeEnergy β (meanFieldField B K p i) 0 (p i) := by
  classical
  set r := Function.update p i q with hrdef
  have hr : ∀ k ≠ i, r k = p k := fun k hk => by
    rw [hrdef, Function.update_apply]
    simp [hk]
  have hri : r i = q := by rw [hrdef, Function.update_self]
  -- entropy difference
  have hE : (∑ k, ∑ a, r k a * Real.log (r k a))
        - (∑ k, ∑ a, p k a * Real.log (p k a))
      = (∑ a, q a * Real.log (q a)) - (∑ a, p i a * Real.log (p i a)) := by
    rw [sum_split (fun k u => ∑ a, u a * Real.log (u a)) p i r hr, hri,
      sum_split (fun k u => ∑ a, u a * Real.log (u a)) p i p (fun k _ => rfl)]
    ring
  -- unary field difference
  have hB : (∑ k, ∑ a, B k a * r k a) - (∑ k, ∑ a, B k a * p k a)
      = (∑ a, B i a * q a) - (∑ a, B i a * p i a) := by
    rw [sum_split (fun k u => ∑ a, B k a * u a) p i r hr, hri,
      sum_split (fun k u => ∑ a, B k a * u a) p i p (fun k _ => rfl)]
    ring
  -- interaction difference: row form
  have hSrow : (∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (q a * p j b))
        - (∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (p i a * p j b))
      = ∑ a, (q a - p i a)
          * (∑ j ∈ Finset.univ \ {i}, ∑ b, K i j a b * p j b) := by
    have hj : ∀ j ∈ Finset.univ \ {i}, (∑ a, ∑ b, K i j a b * (q a * p j b))
        = (∑ a, ∑ b, K i j a b * (p i a * p j b))
          + (∑ a, ∑ b, (q a - p i a) * (K i j a b * p j b)) := by
      intro j _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib,
      pull1 _ (fun a => q a - p i a) (fun j a b => K i j a b * p j b)]
    ring
  -- interaction difference: column form
  have hScol : (∑ k ∈ Finset.univ \ {i}, ∑ a, ∑ b, K k i a b * (p k a * q b))
        - (∑ k ∈ Finset.univ \ {i}, ∑ a, ∑ b, K k i a b * (p k a * p i b))
      = ∑ a, (q a - p i a)
          * (∑ j ∈ Finset.univ \ {i}, ∑ b, K j i b a * p j b) := by
    have hk : ∀ k ∈ Finset.univ \ {i}, (∑ a, ∑ b, K k i a b * (p k a * q b))
        = (∑ a, ∑ b, K k i a b * (p k a * p i b))
          + (∑ a, ∑ b, (q b - p i b) * (K k i a b * p k a)) := by
      intro k _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib,
      pull2 _ (fun b => q b - p i b) (fun k a b => K k i a b * p k a)]
    ring
  -- interaction difference: invariant rest cancels (interact_split ×2)
  have hS : (∑ k, ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b, K k j a b * (r k a * r j b))
        - (∑ k, ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b, K k j a b * (p k a * p j b))
      = ((∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (q a * p j b))
          - (∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (p i a * p j b)))
        + ((∑ k ∈ Finset.univ \ {i}, ∑ a, ∑ b, K k i a b * (p k a * q b))
          - (∑ k ∈ Finset.univ \ {i}, ∑ a, ∑ b, K k i a b * (p k a * p i b))) := by
    rw [interact_split K p i r hr, hri, interact_split K p i p (fun k _ => rfl)]
    ring
  rw [hSrow, hScol] at hS
  -- the cross-term bookkeeping: unary + (1/2)·(row + column) = hz
  have hcross : ((∑ a, B i a * q a) - (∑ a, B i a * p i a))
        + (1 / 2) * ((∑ a, (q a - p i a)
              * (∑ j ∈ Finset.univ \ {i}, ∑ b, K i j a b * p j b))
            + (∑ a, (q a - p i a)
              * (∑ j ∈ Finset.univ \ {i}, ∑ b, K j i b a * p j b)))
      = ∑ a, meanFieldField B K p i a * (q a - p i a) := by
    have hBd : (∑ a, B i a * q a) - (∑ a, B i a * p i a)
        = ∑ a, B i a * (q a - p i a) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsum : (∑ a, (q a - p i a)
            * (∑ j ∈ Finset.univ \ {i}, ∑ b, K i j a b * p j b))
          + (∑ a, (q a - p i a)
            * (∑ j ∈ Finset.univ \ {i}, ∑ b, K j i b a * p j b))
        = ∑ a, (∑ j ∈ Finset.univ \ {i},
              ∑ b, (K i j a b * p j b + K j i b a * p j b)) * (q a - p i a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_add_distrib]
    rw [hBd, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [meanFieldField]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- final assembly
  simp only [meanFieldFreeEnergy, singleCellFreeEnergy]
  have hE0 : (∑ k, ∑ a, r k a * Real.log (r k a))
      = (∑ k, ∑ a, p k a * Real.log (p k a))
        + ((∑ a, q a * Real.log (q a))
          - (∑ a, p i a * Real.log (p i a))) := by
    linarith [hE]
  have hE' : (1 / β) * (∑ k, ∑ a, r k a * Real.log (r k a))
      = (1 / β) * ((∑ k, ∑ a, p k a * Real.log (p k a))
        + ((∑ a, q a * Real.log (q a))
          - (∑ a, p i a * Real.log (p i a)))) := by
    rw [hE0]
  have hB' : (∑ k, ∑ a, B k a * r k a) = (∑ k, ∑ a, B k a * p k a)
      + ((∑ a, B i a * q a) - (∑ a, B i a * p i a)) := by linarith [hB]
  have hS0 : (∑ k, ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b,
          K k j a b * (r k a * r j b))
      = (∑ k, ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b, K k j a b * (p k a * p j b))
        + ((∑ a, (q a - p i a)
              * (∑ j ∈ Finset.univ \ {i}, ∑ b, K i j a b * p j b))
            + (∑ a, (q a - p i a)
              * (∑ j ∈ Finset.univ \ {i}, ∑ b, K j i b a * p j b))) := by
    linarith [hS]
  have hS' : (1 / 2) * (∑ k, ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b,
          K k j a b * (r k a * r j b))
      = (1 / 2) * ((∑ k, ∑ j ∈ Finset.univ \ {k}, ∑ a, ∑ b,
            K k j a b * (p k a * p j b))
        + ((∑ a, (q a - p i a)
              * (∑ j ∈ Finset.univ \ {i}, ∑ b, K i j a b * p j b))
            + (∑ a, (q a - p i a)
              * (∑ j ∈ Finset.univ \ {i}, ∑ b, K j i b a * p j b)))) := by
    rw [hS0]
  have hSCd : (∑ a, meanFieldField B K p i a * q a)
        - (∑ a, meanFieldField B K p i a * p i a)
      = ∑ a, meanFieldField B K p i a * (q a - p i a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hE', hB', hS']
  linear_combination hcross - hSCd

omit [DecidableEq α] in
/-- (B1 следствие 1) Мягкие координатные обновления Гиббса никогда не
увеличивают ПОЛНУЮ свободную энергию среднего поля: при `β > 0` и векторе
вероятностей `p i` обновление координаты `i` до локального гиббсовского
минимизатора `q_i = softDef (−β·hz)` меняет `F` на дельту ячейки, которая
 доказанно равна `(1/β)·KL ≥ 0` (переиспользуется дословно через
`coordinate_kl_nonneg`; положительность здесь НЕ перепроверяется). -/
theorem meanField_coordinate_gibbs_nonincreasing [Nonempty α] (β : ℝ)
    (hβ : 0 < β) (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (p : ι → (α → ℝ)) (i : ι) (hp : ∀ a, 0 ≤ p i a) (hsum : ∑ a, p i a = 1) :
    meanFieldFreeEnergy β B K
        (Function.update p i (softDef (fun a => -β * meanFieldField B K p i a)))
      ≤ meanFieldFreeEnergy β B K p := by
  have hid := meanField_coordinate_update_eq_singleCell β B K p i
    (softDef (fun a => -β * meanFieldField B K p i a))
  have h := coordinate_kl_nonneg β hβ (meanFieldField B K p i) 0
    (p i) hp hsum
  calc meanFieldFreeEnergy β B K
        (Function.update p i (softDef (fun a => -β * meanFieldField B K p i a)))
      = (meanFieldFreeEnergy β B K
            (Function.update p i (softDef (fun a => -β * meanFieldField B K p i a)))
          - meanFieldFreeEnergy β B K p)
        + meanFieldFreeEnergy β B K p := by ring
    _ = (singleCellFreeEnergy β (meanFieldField B K p i) 0
            (softDef (fun a => -β * meanFieldField B K p i a))
          - singleCellFreeEnergy β (meanFieldField B K p i) 0 (p i))
        + meanFieldFreeEnergy β B K p := by rw [hid]
    _ = meanFieldFreeEnergy β B K p
        - (singleCellFreeEnergy β (meanFieldField B K p i) 0 (p i)
          - singleCellFreeEnergy β (meanFieldField B K p i) 0
              (softDef (fun a => -β * meanFieldField B K p i a))) := by ring
    _ ≤ meanFieldFreeEnergy β B K p := sub_le_self _ h

omit [DecidableEq α] in
/-- (B1 следствие 2) СТРОГИЙ спуск: если обновляемая координата ещё не
находится в своём гиббсовском минимизаторе (`p i ≠ q_i`), ПОЛНАЯ свободная
энергия среднего поля строго убывает — по тождеству моста и
`coordinate_kl_identity` спуск равен ровно `(1/β)·KL(p i ‖ q_i)`,
строго положительный по `kl_pos_of_ne`. -/
theorem meanField_coordinate_strict_drop_of_ne [Nonempty α] (β : ℝ)
    (hβ : 0 < β) (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (p : ι → (α → ℝ)) (i : ι) (hp : ∀ a, 0 ≤ p i a) (hsum : ∑ a, p i a = 1)
    (hne : p i ≠ softDef (fun a => -β * meanFieldField B K p i a)) :
    meanFieldFreeEnergy β B K
        (Function.update p i (softDef (fun a => -β * meanFieldField B K p i a)))
      < meanFieldFreeEnergy β B K p := by
  have hid := meanField_coordinate_update_eq_singleCell β B K p i
    (softDef (fun a => -β * meanFieldField B K p i a))
  have hkl := coordinate_kl_identity β (ne_of_gt hβ) (meanFieldField B K p i) 0
    (p i) hp hsum
  have hpos : 0 < (1 / β) * klDef (p i)
      (softDef (fun a => -β * meanFieldField B K p i a)) :=
    mul_pos (by positivity) (kl_pos_of_ne (p i)
      (softDef (fun a => -β * meanFieldField B K p i a)) hp hsum
      (fun a => softDef_pos (fun a => -β * meanFieldField B K p i a) a)
      (softDef_sum_one (fun a => -β * meanFieldField B K p i a)) hne)
  calc meanFieldFreeEnergy β B K
        (Function.update p i (softDef (fun a => -β * meanFieldField B K p i a)))
      = (meanFieldFreeEnergy β B K
            (Function.update p i (softDef (fun a => -β * meanFieldField B K p i a)))
          - meanFieldFreeEnergy β B K p)
        + meanFieldFreeEnergy β B K p := by ring
    _ = (singleCellFreeEnergy β (meanFieldField B K p i) 0
            (softDef (fun a => -β * meanFieldField B K p i a))
          - singleCellFreeEnergy β (meanFieldField B K p i) 0 (p i))
        + meanFieldFreeEnergy β B K p := by rw [hid]
    _ = meanFieldFreeEnergy β B K p
        - (singleCellFreeEnergy β (meanFieldField B K p i) 0 (p i)
          - singleCellFreeEnergy β (meanFieldField B K p i) 0
              (softDef (fun a => -β * meanFieldField B K p i a))) := by ring
    _ = meanFieldFreeEnergy β B K p
          - (1 / β) * klDef (p i)
              (softDef (fun a => -β * meanFieldField B K p i a)) := by rw [hkl]
    _ < meanFieldFreeEnergy β B K p := sub_lt_self _ hpos

end FullBridge

end Hagi.Energy
