import Mathlib.Tactic

/-!
# GradCentralization: центрированный градиент строки

`gc(g) = g − (⟪g, 1⟫ / n) · 1` для `g : Fin n → ℝ`.

* `gc(g)` ортогонален `1`: обновление `w ← w − η·gc(g)` не сдвигает все веса
  строки на одну константу (не меняет «разделяющую константу» строки).
* Энергия: `‖gc(g)‖² = ‖g‖² − (Σ g)² / n` — центрирование никогда не увеличивает
  квадрат нормы шага (равенство ⟺ `g` уже постоянна).

Сообщённый code-agent эффект (`fgt = −0.034` при A→B без replay) этими двумя
фактами не объясняется — здесь формализованы только инварианты оператора.
-/

namespace Hagi.Optimization.GradCentralization

variable {n : ℕ}

/-- Центрирование: вычитание среднего по строке. -/
noncomputable def gc (g : Fin n → ℝ) : Fin n → ℝ :=
  fun i => g i - (∑ j, g j) / n

theorem sum_div_card (g : Fin n → ℝ) (hn : 0 < n) : ∑ i : Fin n, ((∑ j, g j) / (n : ℝ)) = ∑ j, g j := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_fin]
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hN)

/-- `gc(g)` ортогонален константному вектору. -/
theorem gc_orth_one (g : Fin n → ℝ) (hn : 0 < n) : ∑ i, gc g i = 0 := by
  have h := sum_div_card g hn
  simp only [gc, Finset.sum_sub_distrib]
  rw [h, sub_self]

/-- Центрирование не увеличивает квадрат нормы. -/
theorem gc_sq_sub (g : Fin n → ℝ) (hn : 0 < n) :
    ∑ i, (gc g i) ^ 2 = (∑ i, (g i) ^ 2) - (∑ i, g i) ^ 2 / n := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := sum_div_card g hn
  simp only [gc]
  have hexp : ∀ i : Fin n, (g i - (∑ j, g j) / (n:ℝ)) ^ 2
      = (g i) ^ 2 - 2 * g i * ((∑ j, g j) / (n:ℝ)) + ((∑ j, g j) / (n:ℝ)) ^ 2 := by
    intro i; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_fin]
  rw [show ((∑ j, g j) / (n:ℝ)) ^ 2 = ((∑ j, g j) / (n:ℝ)) * ((∑ j, g j) / (n:ℝ)) by ring,
    ← mul_assoc, ← h]
  field_simp
  ring

end Hagi.Optimization.GradCentralization
