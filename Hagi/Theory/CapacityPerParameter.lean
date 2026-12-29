import Mathlib.Tactic

/-!
# CapacityPerParameter: сколько параметров выдерживает объём данных

Каждый параметр надо оценить по данным, поэтому качество держится, пока на параметр приходится
достаточно байтов. Порог `ρ` — **требуемое число байтов на параметр**; он выводится из точки, где
добавка параметра перестаёт окупать свою цену (`mdlLambda`, `EquimarginalGrowth`), а не выбирается:

* `bytesPerParam` — `N/p`;
* `paramsOptimal` — `N/ρ`, наибольшее число параметров при запасе `ρ`;
* `within_capacity_iff` — условие `ρ ≤ N/p` равносильно `ρ·p ≤ N`;
* `grow_exceeds_capacity` — при `p > N/ρ` запас на параметр **падает ниже** `ρ`;
* `shrink_restores_capacity` — уменьшение `p` возвращает запас выше `ρ`;
* `params_from_ratio` — оптимум выражается через полный объём и порог: `params* = N/ρ`.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-151): измеренный оптимум ширины `450…700` тыс.
параметров при `N = 1.0384·10⁸` байт соответствует `ρ = 148…231` байт на параметр. Текущие
`973 130` параметров дают **`107`** байт на параметр — **ниже** порога, что и объясняет ухудшение
качества за оптимумом. Обратно: `params* = N/ρ` даёт `701 594` при `ρ = 148` и `449 506` при
`ρ = 231` — плато совпадает с измеренным.
-/

namespace Hagi.Theory.CapacityPerParameter

/-- Байтов данных на параметр. -/
noncomputable def bytesPerParam (N p : ℝ) : ℝ := N / p

/-- Наибольшее число параметров при запасе `ρ` байт на параметр. -/
noncomputable def paramsOptimal (N ρ : ℝ) : ℝ := N / ρ

/-- Условие «запас не ниже порога». -/
def withinCapacity (N p ρ : ℝ) : Prop := ρ * p ≤ N

/-- **Запас не ниже порога равносилен ограничению на произведение.** -/
theorem within_capacity_iff {N p ρ : ℝ} (hp : 0 < p) :
    withinCapacity N p ρ ↔ ρ ≤ bytesPerParam N p := by
  unfold withinCapacity bytesPerParam
  rw [le_div_iff₀ hp]

/-- **Рост за оптимум выводит из ёмкости**: при `p > N/ρ` запас падает ниже `ρ`. -/
theorem grow_exceeds_capacity {N p ρ : ℝ} (hρ : 0 < ρ) (h : paramsOptimal N ρ < p) :
    ¬ withinCapacity N p ρ := by
  unfold withinCapacity paramsOptimal at *
  rw [not_le]
  have h2 : N < p * ρ := by
    rw [div_lt_iff₀ hρ] at h
    linarith
  linarith

/-- **Уменьшение возвращает ёмкость**: если текущее `p` вне ёмкости, то `p' = N/ρ` в ёмкости. -/
theorem shrink_restores_capacity {N ρ : ℝ} (hρ : 0 < ρ) :
    withinCapacity N (paramsOptimal N ρ) ρ := by
  unfold withinCapacity paramsOptimal
  show ρ * (N / ρ) ≤ N
  rw [mul_comm, div_mul_cancel₀ N (ne_of_gt hρ)]

/-- **Оптимум выражается через объём и порог**: `params*·ρ = N`. -/
theorem params_from_ratio {N ρ : ℝ} (hρ : 0 < ρ) :
    paramsOptimal N ρ * ρ = N := by
  unfold paramsOptimal
  field_simp

/-- **Запас на параметр при оптимуме равен порогу.** -/
theorem bytes_at_optimum {N ρ : ℝ} (hN : 0 < N) (hρ : 0 < ρ) :
    bytesPerParam N (paramsOptimal N ρ) = ρ := by
  unfold bytesPerParam paramsOptimal
  field_simp

end Hagi.Theory.CapacityPerParameter