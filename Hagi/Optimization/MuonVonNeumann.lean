import Hagi.Optimization.LowRankPolar
import Hagi.External.Flywheel.MuonIsometry

/-!
# Устойчивость полярного сертификата Muon (фон Нейман, устойчивая форма)

Шаг Muon идёт вдоль полярного фактора `O(m)` (`OᵀO = 1`), для которого
`⟨m, O(m)⟩ = ‖m‖_*` — ядерная норма (вариационное определение фон Неймана;
`m = 0` случай исключается гвардом `g ≠ 0`). Сертификат спуска нужен для
**другого** градиента `G` (`m` — момент, `G` — сырой градиент):

`⟨G, O⟩ = ⟨m, O⟩ + ⟨G − m, O⟩ ≥ ‖m‖_* − ‖G − m‖_F · ‖O‖_F`.

Для ортогональной `O` имеем `‖O‖_F² = n`, поэтому тяга положительна, пока
`‖G − m‖_F < ‖m‖_* / √n`; при `G = m` — точное равенство. Деления на
`σ_max` нет, поэтому контрпример `PolarLemmaCounterexample` (ложная скалярная
оценка `⟨g, O(m)⟩ ≥ ⟨g, m⟩ / σ_max`) не применим.
-/

namespace Hagi.Optimization.MuonVonNeumann

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Скалярное произведение Фробениуса `⟨A, B⟩ = ∑ Aᵢⱼ Bᵢⱼ`. -/
def frobInner (A B : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Ортогональность: `OᵀO = 1`. -/
def IsOrtho (O : Matrix n n ℝ) : Prop := Oᵀ * O = 1

/-- Линейность `frobInner` по первому аргументу (аддитивность). -/
theorem frobInner_add (A B C : Matrix n n ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Линейность `frobInner` по первому аргументу (вычитание). -/
theorem frobInner_sub (A B C : Matrix n n ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Неравенство Коши–Буняковского для `frobInner`. -/
theorem frobInner_le (A B : Matrix n n ℝ) :
    frobInner A B ≤ (Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)) * Real.sqrt (∑ i, ∑ j, (B i j) ^ 2) := by
  classical
  unfold frobInner
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : n × n => A p.1 p.2) (fun p : n × n => B p.1 p.2)
  have hp : ∀ f : (n × n) → ℝ, (∑ p, f p) = ∑ i, ∑ j, f (i, j) := by
    intro f
    rw [Fintype.sum_prod_type]
  rw [hp (fun p => A p.1 p.2 * B p.1 p.2), hp (fun p => A p.1 p.2 ^ 2),
    hp (fun p => B p.1 p.2 ^ 2)] at h
  simp only [Prod.fst, Prod.snd] at h
  have hA : 0 ≤ ∑ i, ∑ j, (A i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, ∑ j, (B i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hprod : 0 ≤ (∑ i, ∑ j, (A i j) ^ 2) * ∑ i, ∑ j, (B i j) ^ 2 := mul_nonneg hA hB
  by_cases hS : 0 ≤ ∑ i, ∑ j, A i j * B i j
  · have h2 : (∑ i, ∑ j, A i j * B i j)
        ≤ Real.sqrt ((∑ i, ∑ j, (A i j) ^ 2) * ∑ i, ∑ j, (B i j) ^ 2) := by
      apply (Real.le_sqrt hS hprod).2
      exact h
    rwa [Real.sqrt_mul hA] at h2
  · have hlt : ∑ i, ∑ j, A i j * B i j < 0 := lt_of_not_ge hS
    have hnn : 0 ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) * Real.sqrt (∑ i, ∑ j, (B i j) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith

/-- **Устойчивость тяги Muon (форма Коши–Буняковского, не фон Нейман).** Если
`⟨m, O⟩ = s` (посылка: `s = ‖m‖_*` — ядровая норма — здесь НЕ доказывается, Mathlib не
содержит ядерной нормы), `O` ортогональна, то `⟨G, O⟩ ≥ s − ‖G − m‖_F·‖O‖_F`.
Аудит code-agent: точная ядрово-норменная граница `⟨G, O(m)⟩ ≥ ‖m‖_* − ‖G − m‖_*`
(в `√rank` раз теснее, для прямоугольных матриц) доказана в
`Hagi.External.MuonIsometry.nuclear_pullback_lower` (перенесена в слой External, чтобы
была доступна Optimization); мост — `polar_pullback_nuclear` ниже. -/
theorem polar_pullback_stability (G m O : Matrix n n ℝ) (s : ℝ)
    (hO : IsOrtho O) (hm : frobInner m O = s) :
    frobInner G O ≥ s - Real.sqrt (∑ i, ∑ j, (G - m) i j ^ 2) *
      Real.sqrt (∑ i, ∑ j, (O : Matrix n n ℝ) i j ^ 2) := by
  have hdecomp : frobInner G O = frobInner m O + frobInner (G - m) O := by
    rw [show G = m + (G - m) by abel, frobInner_add, add_sub_cancel]
  have hcauchy := frobInner_le (-(G - m)) O
  have hneg : frobInner (-(G - m)) O = -frobInner (G - m) O := by
    unfold frobInner
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hnn : 0 ≤ Real.sqrt (∑ i, ∑ j, ((G - m) i j) ^ 2) := Real.sqrt_nonneg _
  rw [hdecomp, hm]
  simp only [Matrix.neg_apply, neg_sq] at hcauchy
  linarith

/-- **Ортогональная матрица имеет `‖O‖_F² = n`.** -/
theorem frobSq_of_ortho (O : Matrix n n ℝ) (hO : IsOrtho O) :
    ∑ i, ∑ j, (O i j) ^ 2 = Fintype.card n := by
  classical
  have hdiag : ∀ k : n, ∑ j, O j k * O j k = 1 := by
    intro k
    have hk := congrFun (congrFun hO k) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hk
  calc ∑ i, ∑ j, (O i j) ^ 2
      = ∑ i, ∑ j, O i j * O i j := Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring_nf
    _ = ∑ j, ∑ i, O i j * O i j := Finset.sum_comm
    _ = ∑ j, 1 := Finset.sum_congr rfl fun j _ => hdiag j
    _ = Fintype.card n := by simp

/-- **Итог: тяга Muon для градиента `G` вдоль `O(m)`.** Если `‖O‖_F = √n` и
`‖G − m‖_F < ‖m‖_*/√n`, то `⟨G, O(m)⟩ > 0`: шаг не «взрывается» (гвар
`⟨g, d⟩ > 0` из `guards_sound`). -/
theorem muon_pullback_pos (G m O : Matrix n n ℝ) (s : ℝ) (hO : IsOrtho O)
    (hm : frobInner m O = s) (_hs : 0 < s)
    (hsmall : Real.sqrt (∑ i, ∑ j, (G - m) i j ^ 2) * Real.sqrt (Fintype.card n) < s) :
    0 < frobInner G O := by
  have h := polar_pullback_stability G m O s hO hm
  rw [frobSq_of_ortho O hO] at h
  linarith


variable {n : Type} [Fintype n] [DecidableEq n]
open Hagi.External.MuonIsometry

/-- **Тяга Muon в ядерной норме (фон Нейман) — мост к `MuonIsometry` (аудит 2.4, TO-CODE A2).**
`frobInner` = `fdot`, `IsOrtho` = `Isometry`; если `O` — полярный фактор `m`
(`⟨m, O⟩ = ‖m‖_*`), то `⟨G, O⟩ ≥ ‖m‖_* − ‖G − m‖_*`. Закрывает «отдельную задачу»
из docstring `polar_pullback_stability`; в `√rank` раз теснее фробениусовой формы. -/
theorem polar_pullback_nuclear (G m O : Matrix n n ℝ) (hO : IsOrtho O)
    (hm : frobInner m O = ssum m) :
    ssum m - ssum (G - m) ≤ frobInner G O := by
  have h := Hagi.External.MuonIsometry.nuclear_pullback_lower G m O hO hm
  exact h
/-- Положительность тяги при малом возмущении в ядерной норме. -/
theorem polar_pullback_nuclear_pos (G m O : Matrix n n ℝ) (hO : IsOrtho O)
    (hm : frobInner m O = ssum m) (hsmall : ssum (G - m) < ssum m) :
    0 < frobInner G O := by
  have h := polar_pullback_nuclear G m O hO hm
  linarith
end Hagi.Optimization.MuonVonNeumann
