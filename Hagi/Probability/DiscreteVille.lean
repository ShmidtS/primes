import Hagi.Probability.Azuma
import Hagi.Probability.CertifiedEstimator

/-!
# DiscreteVille — Ville/Doob для произведения iid в конечном носителе

Без Measure/Filtration: процесс L_t(ω) = ∏_{i<t} e^{X(ω_i)} на `Fin t → V`,
E_q e^X ≤ 1. Остановленный процесс S_t (заморозка при первом L_t ≥ a) —
супермартингал: E[S_{t+1}] ≤ E[S_t]; отсюда P[∃ t ≤ n, L_t ≥ a] ≤ 1/a
(Doob max / Ville) — anytime-граница без log T (в отличие от union bound).
Здесь доказан супермартингальный шаг E[S_{t+1}] ≤ E[S_t]; финальная связка
P[hit] ≤ 1/a — в работе (NOTES). Потребитель: AnytimeHoldoutStop.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Probability.DiscreteVille

open Hagi.Probability
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V]

/-- Произведение экспонент: L_0 = 1, L_{t+1}(ω) = L_t(префикс)·e^{X(последний)}. -/
noncomputable def L (X : V → ℝ) : ∀ t : ℕ, (Fin t → V) → ℝ
  | 0, _ => 1
  | (t + 1), ω => L X t (fun j => ω j.castSucc) * Real.exp (X (ω (Fin.last t)))

/-- Остановленный процесс: если уже остановлен (S_t ≠ L_t) или L_t ≥ a — заморозка;
иначе S_{t+1} = L_{t+1}. -/
noncomputable def S (X : V → ℝ) (a : ℝ) : ∀ t : ℕ, (Fin t → V) → ℝ
  | 0, _ => 1
  | (t + 1), ω =>
      if a ≤ L X t (fun j => ω j.castSucc) ∨ S X a t (fun j => ω j.castSucc) ≠ L X t (fun j => ω j.castSucc)
      then S X a t (fun j => ω j.castSucc) else L X (t + 1) ω

/-- Супермартингальный шаг: E[S_{t+1}] ≤ E[S_t] при E_q e^X ≤ 1 и 0 ≤ S_t. -/
theorem S_exp_nonincreasing (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : V → ℝ) (a : ℝ) (hX : ∑ v, q v * Real.exp (X v) ≤ 1) (t : ℕ) :
    prodE (fun _ : Fin (t + 1) => q) (S X a (t + 1))
      ≤ prodE (fun _ : Fin t => q) (S X a t) := by
  classical
  have hsplit := prodE_snoc (fun _ : Fin (t + 1) => q) (S X a (t + 1))
  rw [hsplit]
  have hLnn : ∀ (t : ℕ) (ω : Fin t → V), 0 ≤ L X t ω := by
    intro t ω; induction t with
    | zero => simp [L]
    | succ t ih => simp only [L]; exact mul_nonneg (ih _) (Real.exp_pos _).le
  have hnn : ∀ (t : ℕ) (ω : Fin t → V), 0 ≤ S X a t ω := by
    intro t
    induction t with
    | zero => intro _; simp [S]
    | succ t ih =>
        intro ω
        simp only [S]
        split
        · exact ih _
        · exact mul_nonneg (hLnn t _) (Real.exp_pos _).le
  have hstep : ∀ ω : Fin t → V,
      (∑ x, q x * S X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)) ≤ S X a t ω := by
    intro ω
    by_cases h : a ≤ L X t ω ∨ S X a t ω ≠ L X t ω
    · have e : ∀ x, S X a (t + 1) (Fin.snoc (α := fun _ => V) ω x) = S X a t ω := by
        intro x
        simp only [S, Fin.snoc_castSucc]
        rw [if_pos h]
      simp only [e, ← Finset.sum_mul, hq1, one_mul, le_refl]
    · have hS : S X a t ω = L X t ω := not_not.mp (not_or.mp h).2
      have e : ∀ x, S X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)
          = L X t ω * Real.exp (X x) := by
        intro x
        have hpref : (fun j => Fin.snoc (α := fun _ => V) ω x j.castSucc) = ω := by
          funext j; simp
        simp only [S, Fin.snoc_castSucc]
        rw [if_neg h, L, Fin.snoc_last, hpref]
      have e2 : ∑ x, q x * (L X t ω * Real.exp (X x)) = L X t ω * ∑ x, q x * Real.exp (X x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl (fun x _ => by rw [e x]), e2, hS]
      calc L X t ω * ∑ x, q x * Real.exp (X x) ≤ L X t ω * 1 := mul_le_mul_of_nonneg_left hX (hLnn t ω)
        _ = L X t ω := mul_one _
  calc (∑ ω : Fin t → V, (∏ i, q (ω i)) * ∑ x, q x * S X a (t + 1) (Fin.snoc (α := fun _ => V) ω x))
      ≤ ∑ ω : Fin t → V, (∏ i, q (ω i)) * S X a t ω :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstep ω) (Finset.prod_nonneg fun i _ => hq0 _)
    _ = prodE (fun _ : Fin t => q) (S X a t) := rfl
-- Финальная Ville-связка (P[hit] ≤ 1/a) требует явного флага остановки: S здесь
-- определён через «S ≠ L», что численно ненадёжно (S t может совпасть с L t). План:
-- S' : ℕ → (Fin t → V) → ℝ × Bool с флагом; индукция hit ↔ флаг = true ∧ a ≤ знач.
-- Записано в docs/NOTES-verification.md; здесь — доказанный супермартингальный шаг.

end Hagi.Probability.DiscreteVille
