import Mathlib
open scoped BigOperators
/-! Frobenius pairing and the GPM projection identity - what `rho_free` measures.
HAGI_v2 `hagi/selfdev/unified.py::_rho_free`: for each protected matrix weight, the gradient `G`
and the GPM basis `U`; `rho_free = ‖G − (GU)Uᵀ‖² / ‖G‖²`, the share of gradient energy outside
the protected subspace. The training step (`optimal_lm.py`, `_proj_out`) moves along the projected
gradient. `frob_proj_self`: for a symmetric idempotent `Q`, `⟨G, QG⟩ = ‖QG‖²`. Hence
`rho_free_is_realised_descent`: the projected step realises exactly the `rho_free` share of the
unprojected first-order decrease. Measured on the ledger (172 trunk ingests): `rho_free` lies in
a narrow band 0.29-0.46 and does NOT
predict the per-ingest CE gain (Pearson 0.030; the gain is explained by the starting CE,
0.896).
The identity is a statement about ONE gradient step; an ingest is many nonlinear steps. Use
`rho_free` as a saturation gauge (how much descent is reachable without touching protected
knowledge), not as a forecast of the gain. 
-/
namespace Hagi.Model
variable {m n : ℕ}
/-- Frobenius pairing `⟨A, B⟩ = ∑ i j, A i j * B i j`. -/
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

/-- The key identity behind `rho_free` (HAGI_v2 `unified.py::_rho_free`): for a symmetric
idempotent `Q`, `⟨G, QG⟩ = ‖QG‖²`. -/
theorem frob_proj_self (G : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsSymm) (hid : Q * Q = Q) :
    frob G (Q * G) = frob (Q * G) (Q * G) := by
  rw [frob_eq_trace, frob_eq_trace]
  rw [Matrix.transpose_mul, hQ, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q G, hid]
/-- Corollary (why `rho_free` is the realised fraction of descent). With `Q = 1 − P` the
projected gradient step `Δ = −η · QG` changes the loss linearly by `⟨G, Δ⟩ = −η · ‖QG‖²`, i.e.
exactly `rho_free · η‖G‖²` of the unprojected first-order decrease `η‖G‖²` is kept. -/

theorem rho_free_is_realised_descent (G : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsSymm) (hid : Q * Q = Q) (η : ℝ) :
    frob G ((-η) • (Q * G)) = (-η) * frob (Q * G) (Q * G) := by
  rw [frob_smul_right, frob_proj_self G Q hQ hid]

end Hagi.Model
