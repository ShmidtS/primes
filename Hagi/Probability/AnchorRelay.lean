import Mathlib.Tactic
import Hagi.Math.Info.InfoCore

/-!
# AnchorRelay — телескоп дрейфа для эстафеты якорей M₀ → M₁ → … → M_K

Схема: `M_k` проверяет/учит `M_{k+1}`, затем «отпускается», и `M_{k+1}` становится якорем.
Для любой функции расстояния `d` с аксиомами рефлексивности и неравенства треугольника
(`Dist` ниже; `tvDef` — пример через `tvDef_dist`):
* `relay_telescope` — `d(M_K, P*) ≤ Σ_{j<K} ε_j + ε_K`, где `ε_j = d(M_j, M_{j+1})`,
  `ε_K = d(M_K, P*)`: без внешнего якоря сумма дрейфов — единственная граница;
* `relay_floor` — если каждый шаг `≥ ε`, то `max(d(M_K,P*), d(M_{K+1},P*)) ≥ ε/2`:
  якорь не может быть ближе к истине, чем полшага; накапливать близость нельзя;
* `relay_reset` — если на уровне `m ≤ K` есть внешний сертификатор/данные с
  `d(M_m, P*) ≤ δ_m`, то `d(M_K, P*) ≤ δ_m + Σ_{j=m}^{K-1} ε_j`: сброс дрейфа;
* `relay_geometric_budget` — при `ε_j ≤ c·q^j`, `q < 1`: `Σ_{j<K} ε_j ≤ c/(1−q)`
  (сумма ограничена независимо от глубины лестницы).
-/

set_option relaxedAutoImplicit false
set_option linter.style.header false

namespace Hagi.Probability.AnchorRelay

open Hagi.Prelude

/-- Функция расстояния: рефлексивность, симметрия, неравенство треугольника. -/
structure Dist (X : Type*) where
  d : X → X → ℝ
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

namespace Dist

theorem nonneg {X : Type*} (D : Dist X) (x y : X) : 0 ≤ D.d x y := by
  have := D.triangle x y x
  rw [D.refl] at this
  have := D.symm y x
  linarith

end Dist

variable {X : Type*} (D : Dist X) (M : ℕ → X) (Pstar : X)

/-- Дрейф пересадки якоря `M_j → M_{j+1}`. -/
noncomputable def drift (D : Dist X) (M : ℕ → X) (j : ℕ) : ℝ := D.d (M j) (M (j + 1))

/-- Дрейф `M_0 → M_K` по лестнице не превосходит суммы шагов. -/
theorem chain_le_sum (K : ℕ) :
    D.d (M 0) (M K) ≤ ∑ j ∈ Finset.range K, drift D M j := by
  induction K with
  | zero => rw [D.refl]; simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h := D.triangle (M 0) (M K) (M (K + 1))
      simp only [drift] at ih ⊢
      linarith

/-- **Телескоп дрейфа**: `d(M_K, P*) ≤ d(M_0, P*) + Σ_{j<K} drift j`.
Без внешнего якоря сумма дрейфов — единственная граница, и она только растёт. -/
theorem relay_telescope (K : ℕ) :
    D.d (M K) Pstar ≤ D.d (M 0) Pstar + ∑ j ∈ Finset.range K, drift D M j := by
  have h1 := D.triangle (M K) (M 0) Pstar
  have h2 := chain_le_sum D M K
  rw [D.symm (M K) (M 0)] at h1
  linarith

/-- **Пол дрейфа**: если каждый шаг `d(M_j, M_{j+1}) ≥ ε`, то на любой паре соседних
уровней хотя бы один не ближе к истине, чем `ε/2` — якорь не может быть ближе, чем полшага. -/
theorem relay_floor (ε : ℝ) (hstep : ∀ j, ε ≤ drift D M j) (K : ℕ) :
    ε / 2 ≤ max (D.d (M K) Pstar) (D.d (M (K + 1)) Pstar) := by
  have h2 := hstep K
  simp only [drift] at h2
  have h3 := D.triangle (M K) Pstar (M (K + 1))
  rw [D.symm Pstar (M (K + 1))] at h3
  by_contra hcon
  have h1 : D.d (M K) Pstar < ε / 2 := by
    by_contra hc
    exact hcon (le_trans (not_lt.mp hc) (le_max_left _ _))
  have h2' : D.d (M (K + 1)) Pstar < ε / 2 := by
    by_contra hc
    exact hcon (le_trans (not_lt.mp hc) (le_max_right _ _))
  linarith

/-- **Сброс дрейфа внешним сертификатором**: если на уровне `m ≤ K` данные или
верификатор дают `d(M_m, P*) ≤ δ`, то `d(M_K, P*) ≤ δ + Σ_{j=m}^{K−1} drift j`. -/
theorem relay_reset (m K : ℕ) (hmK : m ≤ K) (δ : ℝ)
    (hcert : D.d (M m) Pstar ≤ δ) :
    D.d (M K) Pstar ≤ δ + ∑ j ∈ Finset.range (K - m), drift D M (m + j) := by
  have hkey : ∀ K, m ≤ K → D.d (M m) (M K) ≤ ∑ j ∈ Finset.range (K - m), drift D M (m + j) := by
    intro K hmK
    induction K, hmK using Nat.le_induction with
    | base => rw [D.refl]; simp
    | succ K hmK ih =>
        rw [show (K + 1) - m = (K - m) + 1 by omega, Finset.sum_range_succ]
        have h := D.triangle (M m) (M K) (M (K + 1))
        simp only [drift] at ih ⊢
        have hK : m + (K - m) = K := by omega
        rw [hK]
        linarith
  have h1 := D.triangle (M K) (M m) Pstar
  have h2 := hkey K hmK
  rw [D.symm (M K) (M m)] at h1
  linarith

theorem pow_le_one_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) (K : ℕ) : q ^ K ≤ 1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [pow_succ]; have := mul_le_mul_of_nonneg_right ih hq0; nlinarith

/-- **Геометрический бюджет**: при `drift j ≤ c·q^j`, `0 ≤ q < 1`:
`Σ_{j<K} drift j ≤ c/(1−q)` — суммарный дрейф ограничен независимо от глубины. -/
theorem relay_geometric_budget (c q : ℝ) (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq : q < 1)
    (hbound : ∀ j, drift D M j ≤ c * q ^ j) (K : ℕ) :
    (∑ j ∈ Finset.range K, drift D M j) ≤ c / (1 - q) := by
  have hgeo : (∑ j ∈ Finset.range K, q ^ j) = (1 - q ^ K) / (1 - q) := by
    have h1q' : (1 : ℝ) - q ≠ 0 := by linarith
    rw [geom_sum_eq (by intro h; apply h1q'; linarith : q ≠ 1)]
    rw [show (q ^ K - 1) = -(1 - q ^ K) by ring, show (q - 1) = -(1 - q) by ring]
    field_simp [h1q']
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hqK : (0 : ℝ) ≤ q ^ K := pow_nonneg hq0 K
  calc (∑ j ∈ Finset.range K, drift D M j)
      ≤ ∑ j ∈ Finset.range K, c * q ^ j := Finset.sum_le_sum (fun j _ => hbound j)
    _ = c * ∑ j ∈ Finset.range K, q ^ j := by rw [Finset.mul_sum]
    _ = c * ((1 - q ^ K) / (1 - q)) := by rw [hgeo]
    _ ≤ c / (1 - q) := by
        have hqK0 : (0:ℝ) ≤ 1 - q ^ K := by linarith [pow_le_one_of_lt_one hq0 hq.le K]
        calc c * ((1 - q ^ K) / (1 - q)) = (c * (1 - q ^ K)) / (1 - q) := by ring
          _ ≤ (c * (1 : ℝ)) / (1 - q) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) - q ^ K ≤ 1) hc) h1q.le
          _ = c / (1 - q) := by ring

/-- `tvDef` — пример `Dist` (рефлексивность, симметрия, неравенство треугольника). -/
noncomputable def tvDist {V : Type*} [Fintype V] : Dist (V → ℝ) where
  d := tvDef
  refl := by intro p; simp [tvDef]
  symm := by intro p q; simp [tvDef, abs_sub_comm]
  triangle := by
    intro p q r
    unfold tvDef
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by norm_num : (0:ℝ) ≤ 2)
    intro v _
    have : p v - r v = (p v - q v) + (q v - r v) := by ring
    rw [this]
    exact abs_add_le _ _

end Hagi.Probability.AnchorRelay
