import Mathlib.Tactic

/-!
# Фазы GDN-3: отражение, унипотентный сдвиг, контракция (слой 0)

Оператор GDN-3 `T w = w − β(v·w)u` -- **одноранговое возмущение единицы**. Его
собственное направление `u` масштабируется множителем `λ = 1 − β(u·v)`, а ядро --
ортогональное дополнение `v` (там `v·w = 0` и `T w = w`). Отсюда три фазы по `λ`:

* `β(u·v) = 2` ⇒ `λ = −1`: **отражение** (Кокстер, `O(d)`; при `u = v`, `‖u‖ = 1`,
  `β = 2` это в точности GDN-2);
* `u·v = 0` ⇒ `λ = 1`: **унипотентный сдвиг** (нильпотентная часть `SL_d`,
  алгебра Гейзенберга: `(T − I)² = 0`, то есть `T²w = 2Tw − w`);
* `0 < β(u·v) < 2` ⇒ `|λ| < 1`: **контрактивная** фаза (IFS).

Блок вынесен из `External/MemT/GDN2Spectral.lean`, где лежал плоским куском рядом с
матричной спектральной нормой, хотя содержит только скалярные операции над `d → ℝ`
(скалярное произведение и `•`) -- ни `Matrix`, ни `specNorm`, ни одного обращения к
`gdn2_*`. Разрезать файл слоя 2 на файлы слоя 2 запрещено `LayerLint`, поэтому
содержание уходит **вниз** -- в слой 0, откуда его видят все слои 1…8.
-/

namespace Hagi.Math.Foundations.GDN3Phase

variable {d : Type} [Fintype d]

noncomputable def gdn3Step (β : ℝ) (u v : d → ℝ) (w : d → ℝ) : d → ℝ :=
  w - (β * (v ⬝ᵥ w)) • u

/-- **Собственное направление `u`:** `T u = (1 − β(u·v))·u` — фазовый множитель
`λ = 1 − β(u·v)` (GDN-2: `u = v`, `‖u‖=1`, `β=2` ⇒ `λ = −1`, отражение). -/
theorem gdn3_eigenvector (β : ℝ) (u v : d → ℝ) :
    gdn3Step β u v u = (1 - β * (v ⬝ᵥ u)) • u := by
  show u - (β * (v ⬝ᵥ u)) • u = (1 - β * (v ⬝ᵥ u)) • u
  rw [sub_eq_iff_eq_add, ← add_smul]
  have : (1 - β * (v ⬝ᵥ u)) + β * (v ⬝ᵥ u) = 1 := by ring
  rw [this, one_smul]

/-- **Ядро — ортогональное дополнение `v`:** `v·w = 0 ⇒ T w = w`. -/
theorem gdn3_fixes_complement (β : ℝ) (u v w : d → ℝ)
    (hv : v ⬝ᵥ w = 0) : gdn3Step β u v w = w := by
  simp only [gdn3Step, hv, mul_zero, zero_smul, sub_zero]

/-- **Фазы GDN-3 по множителю `λ = 1 − β(u·v)`.** `β(u·v) = 2` ⇒ `λ = −1` (отражение,
Кокстер `O(d)`, GDN-2 при `β = 2`); `u·v = 0` ⇒ `λ = 1` (унипотентный сдвиг SLd,
Гейзенберг); `0 < β(u·v) < 2` ⇒ `|λ| < 1` (контрактивная фаза, IFS). -/
theorem gdn3_lambda_reflection (β c : ℝ) (h : β * c = 2) : 1 - β * c = -1 := by linarith

theorem gdn3_lambda_unipotent (β c : ℝ) (h : c = 0) : 1 - β * c = 1 := by rw [h, mul_zero, sub_zero]

theorem gdn3_lambda_contraction (β c : ℝ) (h1 : 0 < β * c) (h2 : β * c < 2) :
    |1 - β * c| < 1 := by rw [abs_lt]; constructor <;> linarith

/-- **Унипотентность при `u·v = 0` (`λ = 1`):** `(T − I)² = 0`, т.е. `T²w = 2Tw − w` —
один и тот же сдвиг `−β(v·w)u` на каждом шаге (нильпотентная часть SLd, Гейзенберг). -/
theorem gdn3_unipotent (β : ℝ) (u v : d → ℝ) (huv : v ⬝ᵥ u = 0) :
    ∀ w, gdn3Step β u v (gdn3Step β u v w)
      = (2 : ℝ) • gdn3Step β u v w - w := by
  intro w
  have hvw : v ⬝ᵥ gdn3Step β u v w = v ⬝ᵥ w := by
    have hsum : (∑ i, v i * u i) = 0 := huv
    show (∑ i, v i * (w i - β * (v ⬝ᵥ w) * u i)) = ∑ i, v i * w i
    have hp : ∀ i, v i * (w i - β * (v ⬝ᵥ w) * u i)
        = v i * w i - (β * (v ⬝ᵥ w)) * (v i * u i) := by intro i; ring
    rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_zero, sub_zero]
  show (w - (β * (v ⬝ᵥ w)) • u) - (β * (v ⬝ᵥ gdn3Step β u v w)) • u
      = (2 : ℝ) • (w - (β * (v ⬝ᵥ w)) • u) - w
  rw [hvw]
  module

/-- **Обратные пары (Гейзенберг):** при `v·u = 0` шаги `+β` и `−β` взаимно обратны:
`T_{−β}(T_β w) = w` и `T_β(T_{−β} w) = w` — авто-блокировка пар `(X, X⁻¹)` даёт нулевой дрейф. -/
theorem gdn3_inverse_pair (β : ℝ) (u v w : d → ℝ) (huv : v ⬝ᵥ u = 0) :
    gdn3Step (-β) u v (gdn3Step β u v w) = w
      ∧ gdn3Step β u v (gdn3Step (-β) u v w) = w := by
  have hvw : v ⬝ᵥ gdn3Step β u v w = v ⬝ᵥ w := by
    have hsum : (∑ i, v i * u i) = 0 := huv
    show (∑ i, v i * (w i - (β * (v ⬝ᵥ w)) * u i)) = ∑ i, v i * w i
    have hp : ∀ i, v i * (w i - (β * (v ⬝ᵥ w)) * u i)
        = v i * w i - (β * (v ⬝ᵥ w)) * (v i * u i) := by intro i; ring
    rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_zero, sub_zero]
  have hvw' : v ⬝ᵥ gdn3Step (-β) u v w = v ⬝ᵥ w := by
    have hsum : (∑ i, v i * u i) = 0 := huv
    show (∑ i, v i * (w i - (-β * (v ⬝ᵥ w)) * u i)) = ∑ i, v i * w i
    have hp : ∀ i, v i * (w i - (-β * (v ⬝ᵥ w)) * u i)
        = v i * w i - (-β * (v ⬝ᵥ w)) * (v i * u i) := by intro i; ring
    rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_zero, sub_zero]
  constructor
  · show (w - (β * (v ⬝ᵥ w)) • u) - ((-β) * (v ⬝ᵥ gdn3Step β u v w)) • u = w
    rw [hvw]
    module
  · show (w - ((-β) * (v ⬝ᵥ w)) • u) - (β * (v ⬝ᵥ gdn3Step (-β) u v w)) • u = w
    rw [hvw']
    module


end Hagi.Math.Foundations.GDN3Phase
