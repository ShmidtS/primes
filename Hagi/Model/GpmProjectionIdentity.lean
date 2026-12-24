import Mathlib
open scoped BigOperators
/-! Парирование Фробениуса и тождество проекции GPM — что именно измеряет `rho_free`.
HAGI_v2 `hagi/selfdev/unified.py::_rho_free`: для каждой защищённой матрицы весов берутся
градиент `G` и базис GPM `U`; `rho_free = ‖G − (GU)Uᵀ‖² / ‖G‖²` — доля энергии градиента вне
защищённого подпространства. Шаг обучения (`optimal_lm.py`, `_proj_out`) идёт вдоль
спроецированного градиента. `frob_proj_self`: для симметричного идемпотентного `Q`
выполнено `⟨G, QG⟩ = ‖QG‖²`. Отсюда `rho_free_is_realised_descent`: спроецированный шаг
реализует ровно долю `rho_free` от непроецированного спуска первого порядка. По журналу
(172 приёма ствола): `rho_free` лежит в узкой полосе 0.29–0.46 и НЕ предсказывает
выигрыш CE за приём (Пирсон 0.030; выигрыш объясняется начальным CE, 0.896).
Тождество — утверждение об ОДНОМ шаге градиента; приём состоит из многих нелинейных шагов.
Использовать `rho_free` как датчик насыщения (сколько спуска достижимо без трогания
защищённого знания), а не как прогноз выигрыша. -/
namespace Hagi.Model
variable {m n : ℕ}
/-- Парирование Фробениуса `⟨A, B⟩ = ∑ i j, A i j * B i j`. -/
noncomputable def frob (A B : Matrix (Fin n) (Fin m) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

theorem frob_eq_trace (A B : Matrix (Fin n) (Fin m) ℝ) :
    frob A B = Matrix.trace (Matrix.transpose A * B) := by
  unfold frob Matrix.trace
  simp [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm
theorem frob_smul_right (c : ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) :
    frob A (c • B) = c * frob A B := by
  simp [frob, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem frob_comm (A B : Matrix (Fin n) (Fin m) ℝ) : frob A B = frob B A := by
  unfold frob; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

/-- Ключевое тождество за `rho_free` (HAGI_v2 `unified.py::_rho_free`): для симметричного
идемпотентного `Q` выполнено `⟨G, QG⟩ = ‖QG‖²`. -/
theorem frob_proj_self (G : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsSymm) (hid : Q * Q = Q) :
    frob G (Q * G) = frob (Q * G) (Q * G) := by
  rw [frob_eq_trace, frob_eq_trace]
  rw [Matrix.transpose_mul, hQ, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q G, hid]
/-- Следствие (почему `rho_free` — это реализованная доля спуска). При `Q = 1 − P` шаг по
спроецированному градиенту `Δ = −η · QG` меняет функцию потерь в первом порядке на
`⟨G, Δ⟩ = −η · ‖QG‖²`, то есть от непроецированного спуска первого порядка `η‖G‖²`
остаётся ровно доля `rho_free · η‖G‖²`. -/

theorem rho_free_is_realised_descent (G : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsSymm) (hid : Q * Q = Q) (η : ℝ) :
    frob G ((-η) • (Q * G)) = (-η) * frob (Q * G) (Q * G) := by
  rw [frob_smul_right, frob_proj_self G Q hQ hid]

end Hagi.Model
