import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# GraphTikhonov — графовый лапласиан PSD и тихоновский фильтр (Shuman et al. 2013, arXiv:1211.0053)

`lap W = diag(rowsum W) − W`; для симметричного `W` с неотрицательными весами
`vᵀLv = ½ Σ_ij W_ij (v_i − v_j)² ≥ 0` (форма Дирихле), а тихоновский фильтр
`(I + γL)⁻¹` при `γ ≥ 0` удовлетворяет `vᵀ(I+γL)v ≥ ‖v‖²` — сглаживание внутри
кластеров доменов без усиления (negative-transfer guard для AdapterBank).
-/

namespace Hagi.Model.GraphTikhonov
open scoped Matrix
open Matrix Finset
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Графовый лапласиан `L = diag(rowsum W) − W`. -/
noncomputable def lap (W : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i => ∑ j, W i j) - W

theorem lap_quad (W : Matrix n n ℝ) (hW : Wᵀ = W) (v : n → ℝ) :
    v ⬝ᵥ (lap W *ᵥ v) = (∑ i, ∑ j, W i j * (v i - v j) * (v i - v j)) / 2 := by
  have hs : ∑ i, ∑ j, W i j * (v i - v j) * v j = -∑ i, ∑ j, W i j * (v i - v j) * v i := by
    have hcomm : ∀ (g : n → n → ℝ), ∑ a, ∑ b, g a b = ∑ b, ∑ a, g a b := fun g => Finset.sum_comm
    have hn : ∀ (g : n → ℝ), -∑ j, g j = ∑ j, -(g j) := fun g => (Finset.sum_neg_distrib (s := Finset.univ) (f := g)).symm
    rw [hcomm, hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hn]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hij : W x i = W i x := by rw [show W x i = Wᵀ i x from rfl, hW]
    rw [hij]; ring
  have hL : v ⬝ᵥ (lap W *ᵥ v) = ∑ i, ∑ j, W i j * (v i - v j) * v i := by
    have h0 : v ⬝ᵥ (lap W *ᵥ v) = ∑ i, v i * (v i * (∑ j, W i j) - ∑ j, W i j * v j) := by
      simp [lap, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Matrix.diagonal_apply,
        Finset.mul_sum, sub_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine Eq.trans h0 (Finset.sum_congr rfl fun i _ => ?_)
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hL, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  have hopen : ∀ i j : n, W i j * (v i - v j) * (v i - v j)
      = W i j * (v i - v j) * v i - W i j * (v i - v j) * v j := by
    intro i j; ring
  simp only [hopen, Finset.sum_sub_distrib]
  rw [hs, sub_neg_eq_add]
  ring

theorem lap_psd (W : Matrix n n ℝ) (hW : Wᵀ = W) (hnn : ∀ i j, 0 ≤ W i j) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ (lap W *ᵥ v) := by
  rw [lap_quad W hW v]
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by norm_num)
  nlinarith [sq_nonneg (v i - v j), hnn i j]

/-- **Тихонов (I + γL)**: `v ⬝ᵥ ((1 + γL) v) ≥ ‖v‖²` при `γ ≥ 0` — регрессия на графе доменов
`(I + γL)⁻¹ y` — контрактивна и не усиливает сигнал (Shuman et al., III-A1). -/
theorem tikhonov_lower (W : Matrix n n ℝ) (hW : Wᵀ = W) (hnn : ∀ i j, 0 ≤ W i j)
    (γ : ℝ) (hγ : 0 ≤ γ) (v : n → ℝ) :
    (∑ i, v i * v i) ≤ v ⬝ᵥ ((1 + γ • lap W) *ᵥ v) := by
  have hsplit : v ⬝ᵥ ((1 + γ • lap W) *ᵥ v)
      = v ⬝ᵥ v + γ * (v ⬝ᵥ (lap W *ᵥ v)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hvv : v ⬝ᵥ v = ∑ i, v i * v i := rfl
  rw [hsplit, hvv]
  exact le_add_of_nonneg_right (mul_nonneg hγ (lap_psd W hW hnn v))

/-- **Обобщённый лапласиан (оператор Шрёдингера)** `L + diag V`: при неотрицательном
потенциале `V` — PSD; при знакопеременном `V ≥ vmin` — `vᵀ(L + diag V)v ≥ vmin·‖v‖²`.
Для MDLPruneRank потенциал `V_e = bits(e) − λ·π(e)`: несущие макросы (`V_e ≤ 0`)
получают отрицательный потенциал — «яму», в которой локализуется низкоэнергетическое
состояние (сохраняемый после прунинга Core), а `vmin` — граница отсечения. -/
theorem schrodinger_psd (W : Matrix n n ℝ) (hW : Wᵀ = W) (hnn : ∀ i j, 0 ≤ W i j)
    (V : n → ℝ) (hV : ∀ i, 0 ≤ V i) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ ((lap W + Matrix.diagonal V) *ᵥ v) := by
  have hsplit : v ⬝ᵥ ((lap W + Matrix.diagonal V) *ᵥ v)
      = v ⬝ᵥ (lap W *ᵥ v) + ∑ i, V i * v i * v i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit]
  exact add_nonneg (lap_psd W hW hnn v)
    (Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (v i), hV i])

theorem schrodinger_lower (W : Matrix n n ℝ) (hW : Wᵀ = W) (hnn : ∀ i j, 0 ≤ W i j)
    (V : n → ℝ) (vmin : ℝ) (hV : ∀ i, vmin ≤ V i) (v : n → ℝ) :
    vmin * (∑ i, v i * v i) ≤ v ⬝ᵥ ((lap W + Matrix.diagonal V) *ᵥ v) := by
  have hsplit : v ⬝ᵥ ((lap W + Matrix.diagonal V) *ᵥ v)
      = v ⬝ᵥ (lap W *ᵥ v) + ∑ i, V i * v i * v i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit]
  calc vmin * (∑ i, v i * v i) = ∑ i, vmin * (v i * v i) := by rw [Finset.mul_sum]
    _ ≤ ∑ i, V i * v i * v i := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [mul_le_mul_of_nonneg_right (hV i) (sq_nonneg (v i))]
    _ ≤ _ := le_add_of_nonneg_left (lap_psd W hW hnn v)

/-- **K-хоп локализация полиномиального фильтра** (Shuman III-A2): если носитель
`L` — рёбра графа (`E`), то `(L^k) i j ≠ 0` влечёт существование пути длины `k` из `i` в `j`
по рёбрам `E`. Поэтому полином Чебышёва порядка `K` — строго `K`-хоп локализован:
смешивание радиуса `K` за `O(K·|E|)` без диагонализации. -/
def graphPath (E : n → n → Prop) : ℕ → n → n → Prop
  | 0, i, j => i = j
  | k + 1, i, j => ∃ m, graphPath E k i m ∧ E m j

theorem pow_support_path (E : n → n → Prop) (L : Matrix n n ℝ) (hL : ∀ i j, L i j ≠ 0 → E i j)
    (k : ℕ) (i j : n) (h : (L ^ k) i j ≠ 0) : graphPath E k i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply] at h
    by_cases hij : i = j
    · exact hij
    · rw [ite_eq_right hij] at h; exact (h rfl).elim
  | succ k ih =>
    rw [pow_succ] at h
    simp only [Matrix.mul_apply] at h
    by_contra hcon
    have hz : ∀ m, (L ^ k) i m * L m j = 0 := by
      intro m
      by_cases hk : (L ^ k) i m = 0
      · rw [hk, zero_mul]
      · have hpath : graphPath E k i m := ih i m hk
        have hL0 : L m j = 0 := by
          by_contra h1
          exact hcon ⟨m, hpath, hL m j h1⟩
        rw [hL0, mul_zero]
    rw [Finset.sum_eq_zero fun m _ => hz m] at h
    exact (h rfl).elim

/-- Частный случай: `L^2 i j ≠ 0` ⇒ `∃ m, E i m ∧ E m j` (2-хоп соседство). -/
theorem sq_support_two_hop (E : n → n → Prop) (L : Matrix n n ℝ) (hL : ∀ i j, L i j ≠ 0 → E i j)
    (i j : n) (h : (L ^ 2) i j ≠ 0) : ∃ m, E i m ∧ E m j := by
  obtain ⟨m, ⟨m', hm', hmE⟩, hmj⟩ := pow_support_path E L hL 2 i j h
  subst hm'
  exact ⟨m, hmE, hmj⟩

/-- Полиномиальный графовый фильтр порядка `K`: `polyFilter a K L = Σ_{k ≤ K} a k • L^k`. -/
noncomputable def polyFilter (a : ℕ → ℝ) (K : ℕ) (L : Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range (K + 1), a k • (L ^ k)

/-- **K-хоп локализация полиномиального фильтра** (SGWT с полиномиальным ядром,
Shuman III-C): `polyFilter a K L i j ≠ 0` ⇒ существует путь длины `≤ K` из `i` в `j`.
Вейвлет-банк `T_n g(s L)` с полиномиальным/чебышёвским `g` порядка `K` строго
локализован радиусом `K`; масштаб `s` меняет коэффициенты, не радиус. -/
theorem polyFilter_support (E : n → n → Prop) (L : Matrix n n ℝ)
    (hL : ∀ i j, L i j ≠ 0 → E i j) (a : ℕ → ℝ) (K : ℕ) (i j : n)
    (h : polyFilter a K L i j ≠ 0) : ∃ k ≤ K, graphPath E k i j := by
  unfold polyFilter at h
  rw [Matrix.sum_apply] at h
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  by_contra hcon
  have hz : ∀ k ∈ Finset.range (K + 1), a k * (L ^ k) i j = 0 := by
    intro k hk
    by_cases hk0 : (L ^ k) i j = 0
    · rw [hk0, mul_zero]
    · exact absurd ⟨k, Finset.mem_range_succ_iff.mp hk, pow_support_path E L hL k i j hk0⟩ hcon
  rw [Finset.sum_eq_zero hz] at h
  exact (h rfl).elim

/-- Радиус локализации не зависит от масштаба: для любого `a` носитель `polyFilter a K L`
лежит в `K`-хоп окрестности (следствие `polyFilter_support`). -/
theorem polyFilter_radius (E : n → n → Prop) (L : Matrix n n ℝ)
    (hL : ∀ i j, L i j ≠ 0 → E i j) (a b : ℕ → ℝ) (K : ℕ) (i j : n)
    (h : polyFilter a K L i j ≠ 0) (hb : polyFilter b K L i j ≠ 0) :
    ∃ k ≤ K, ∃ k' ≤ K, graphPath E k i j ∧ graphPath E k' i j :=
  let ⟨k, hk, hp⟩ := polyFilter_support E L hL a K i j h
  let ⟨k', hk', hp'⟩ := polyFilter_support E L hL b K i j hb
  ⟨k, hk, k', hk', hp, hp'⟩

end Hagi.Model.GraphTikhonov
