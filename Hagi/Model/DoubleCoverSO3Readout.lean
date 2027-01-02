import Mathlib.Tactic
import Hagi.External.MemT.GDN2Spectral

/-!
# Двойное накрытие `SU(2) → SO(3)`: чтение спинора матрицей вращения

HAGI v13.0: спинорная рекуррентная память `q_t = q_tok · q_{t−1}` (16–32 байта) с
линейным чтением `W·q` ломает гомоморфизм на `S₃`, `S₄`, `A₅` (`r³ = −1 ∈ SU(2)` при
`r³ = +1 ∈ SO(3)`: на `S₄` `L=64` даёт `4.5%`, на `A₅` `2.5%`). Замена **только чтения** на
`φ(q) = vec(R(q)) ∈ ℝ⁹` даёт `100%` на `L = 8..64` для всех четырёх групп (`loss = 0`),
без добавления байтов состояния.

Алгебраическая причина — `R(−q) = R(q)`: матрица вращения квадратична по компонентам
кватерниона и не различает антиподы (ядро двойного накрытия `{±1}`). Линейное чтение
анти-инвариантно (см. `Hagi/Model/SpinorAntipodeReadout.lean`). Численные результаты
v13.0 (углы, `100%`, точность `0.1°`) не формализуются.
-/

namespace Hagi.Model.DoubleCoverSO3Readout

open scoped Matrix

/-- Матрица вращения `R(q)` для кватерниона `q = w + xi + yj + zk` (явная формула). -/
noncomputable def rotM (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match (i, j) with
    | (0, 0) => 1 - 2 * (y * y + z * z)
    | (0, 1) => 2 * (x * y - z * w)
    | (0, 2) => 2 * (x * z + y * w)
    | (1, 0) => 2 * (x * y + z * w)
    | (1, 1) => 1 - 2 * (x * x + z * z)
    | (1, 2) => 2 * (y * z - x * w)
    | (2, 0) => 2 * (x * z - y * w)
    | (2, 1) => 2 * (y * z + x * w)
    | (_, _) => 1 - 2 * (x * x + y * y)

/-- **Антипод-инвариантность `SO(3)`-чтения.** `R(−q) = R(q)`: квадратичная матрица
вращения не различает `q` и `−q` (двойное накрытие `SU(2) → SO(3)`), тогда как линейное
чтение `W·q` меняет знак. -/
theorem rotM_antipode (w x y z : ℝ) : rotM (-w) (-x) (-y) (-z) = rotM w x y z := by
  unfold rotM
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> ring

/-- Умножение кватернионов (Гамильтон). -/
noncomputable def qmul (w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (w₁*w₂ - x₁*x₂ - y₁*y₂ - z₁*z₂,
   w₁*x₂ + x₁*w₂ + y₁*z₂ - z₁*y₂,
   w₁*y₂ - x₁*z₂ + y₁*w₂ + z₁*x₂,
   w₁*z₂ + x₁*y₂ - y₁*x₂ + z₁*w₂)

/-- **Гомоморфизм `SU(2) → SO(3)`**: `R(q₁ q₂) = R(q₁) · R(q₂)`. -/
theorem rotM_mul (w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ)
    (h1 : w₁ ^ 2 + x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1)
    (h2 : w₂ ^ 2 + x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    rotM (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).1
         (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).2.1
         (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).2.2.1
         (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).2.2.2
      = rotM w₁ x₁ y₁ z₁ * rotM w₂ x₂ y₂ z₂ := by
  unfold rotM qmul
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  · linear_combination (-2 * (y₂ ^ 2 + z₂ ^ 2)) * h1 + (-2 * (y₁ ^ 2 + z₁ ^ 2)) * h2
  · linear_combination (2 * (-w₂ * z₂ + x₂ * y₂)) * h1 + (2 * (-w₁ * z₁ + x₁ * y₁)) * h2
  · linear_combination (2 * (w₂ * y₂ + x₂ * z₂)) * h1 + (2 * (w₁ * y₁ + x₁ * z₁)) * h2
  · linear_combination (2 * (w₂ * z₂ + x₂ * y₂)) * h1 + (2 * (w₁ * z₁ + x₁ * y₁)) * h2
  · linear_combination (-2 * (x₂ ^ 2 + z₂ ^ 2)) * h1 + (-2 * (x₁ ^ 2 + z₁ ^ 2)) * h2
  · linear_combination (-2 * (w₂ * x₂ - y₂ * z₂)) * h1 + (-2 * (w₁ * x₁ - y₁ * z₁)) * h2
  · linear_combination (2 * (-w₂ * y₂ + x₂ * z₂)) * h1 + (2 * (-w₁ * y₁ + x₁ * z₁)) * h2
  · linear_combination (2 * (w₂ * x₂ + y₂ * z₂)) * h1 + (2 * (w₁ * x₁ + y₁ * z₁)) * h2
  · linear_combination (-2 * (x₂ ^ 2 + y₂ ^ 2)) * h1 + (-2 * (x₁ ^ 2 + y₁ ^ 2)) * h2
/-- Единичный кватернион читается единичной матрицей. -/
theorem rotM_one : rotM 1 0 0 0 = 1 := by
  unfold rotM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]

/-- `-1` читается единичной матрицей (антипод-ядро `{±1}`). -/
theorem rotM_neg_one : rotM (-1) 0 0 0 = 1 := by
  have := rotM_antipode 1 0 0 0
  simpa [rotM_one] using this


/-- Кватернион как 4-вектор `(w, x, y, z)`. -/
abbrev Quat := ℝ × ℝ × ℝ × ℝ

/-- Умножение кватернионов на 4-векторах. -/
noncomputable def qmulv (p q : Quat) : Quat :=
  qmul p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2

/-- Квадрат нормы кватерниона. -/
noncomputable def qnormSq (q : Quat) : ℝ :=
  q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2

/-- Матрица вращения кватерниона (формула `rotM`). -/
noncomputable def rotQ (q : Quat) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotM q.1 q.2.1 q.2.2.1 q.2.2.2

/-- Норма мультипликативна: `‖pq‖² = ‖p‖²·‖q‖²`. -/
theorem qnormSq_qmulv (p q : Quat) :
    qnormSq (qmulv p q) = qnormSq p * qnormSq q := by
  simp only [qnormSq, qmulv, qmul]
  ring

/-- Гомоморфизм для единичных кватернионов (обёртка `rotM_mul`). -/
theorem rotQ_mul (p q : Quat) (hp : qnormSq p = 1) (hq : qnormSq q = 1) :
    rotQ (qmulv p q) = rotQ p * rotQ q := by
  simp only [qnormSq] at hp hq
  simp only [rotQ, qmulv]
  exact rotM_mul p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2 hp hq

/-- Единичный кватернион. -/
noncomputable def qone : Quat := (1, 0, 0, 0)

/-- `-1` в кватернионах. -/
noncomputable def qneg : Quat := (-1, 0, 0, 0)

theorem rotQ_qone : rotQ qone = 1 := by
  simp only [rotQ, qone]
  exact rotM_one

theorem rotQ_qneg : rotQ qneg = 1 := by
  simp only [rotQ, qneg]
  exact rotM_neg_one

theorem qnormSq_qone : qnormSq qone = 1 := by
  simp [qnormSq, qone]

/-- Степень кватерниона: `q⁰ = 1`, `qⁿ⁺¹ = q · qⁿ`. -/
noncomputable def qpow : ℕ → Quat → Quat
  | 0, _ => qone
  | n + 1, q => qmulv q (qpow n q)

theorem qnormSq_qpow (q : Quat) (h : qnormSq q = 1) :
    ∀ n, qnormSq (qpow n q) = 1 := by
  intro n
  induction n with
  | zero => exact qnormSq_qone
  | succ n ih =>
    rw [qpow, qnormSq_qmulv, h, ih, mul_one]

theorem rotQ_qpow (q : Quat) (h : qnormSq q = 1) :
    ∀ n, rotQ (qpow n q) = rotQ q ^ n := by
  intro n
  induction n with
  | zero =>
    simp only [qpow, pow_zero]
    exact rotQ_qone
  | succ n ih =>
    rw [qpow, rotQ_mul q (qpow n q) h (qnormSq_qpow q h n), ih, pow_succ']

/-- Соотношение `q⁵ = −1` у единичного `q` даёт `R(q)⁵ = 1` в `SO(3)` (порядок делит 5). -/
theorem rotQ_pow_five_of_relation (q : Quat) (h : qnormSq q = 1) (h5 : qpow 5 q = qneg) :
    rotQ q ^ 5 = 1 := by
  rw [← rotQ_qpow q h 5, h5, rotQ_qneg]

/-- Соотношение `q² = −1` даёт `R(q)² = 1` в `SO(3)` (порядок делит 2). -/
theorem rotQ_pow_two_of_relation (q : Quat) (h : qnormSq q = 1) (h2 : qpow 2 q = qneg) :
    rotQ q ^ 2 = 1 := by
  rw [← rotQ_qpow q h 2, h2, rotQ_qneg]

/-- Соотношение `q³ = −1` даёт `R(q)³ = 1` в `SO(3)` (порядок делит 3). -/
theorem rotQ_pow_three_of_relation (q : Quat) (h : qnormSq q = 1) (h3 : qpow 3 q = qneg) :
    rotQ q ^ 3 = 1 := by
  rw [← rotQ_qpow q h 3, h3, rotQ_qneg]

/-- **Ядро штрафа замыкания `F5`**: нули `R₂ᴵ(q₀,q₁) = ‖q₀⁵+1‖² + ‖q₁²+1‖² + ‖(q₀q₁)³+1‖²`
(соотношения `q₀⁵ = q₁² = (q₀q₁)³ = −1` у единичных кватернионов) переносятся в `SO(3)`:
`R(q₀)⁵ = 1`, `R(q₁)² = 1`, `R(q₀q₁)³ = 1` — представление `A₅` порядками `5, 2, 3`
(`⟨a, b | a⁵ = b² = (ab)³ = 1⟩`). -/
theorem f5_relations_orders (q₀ q₁ : Quat) (h0 : qnormSq q₀ = 1) (h1 : qnormSq q₁ = 1)
    (h5 : qpow 5 q₀ = qneg) (h2 : qpow 2 q₁ = qneg)
    (h3 : qpow 3 (qmulv q₀ q₁) = qneg) :
    rotQ q₀ ^ 5 = 1 ∧ rotQ q₁ ^ 2 = 1 ∧ rotQ (qmulv q₀ q₁) ^ 3 = 1
      ∧ rotQ (qmulv q₀ q₁) = rotQ q₀ * rotQ q₁ := by
  have hp : qnormSq (qmulv q₀ q₁) = 1 := by rw [qnormSq_qmulv, h0, h1, mul_one]
  exact ⟨rotQ_pow_five_of_relation q₀ h0 h5, rotQ_pow_two_of_relation q₁ h1 h2,
    rotQ_pow_three_of_relation (qmulv q₀ q₁) hp h3, rotQ_mul q₀ q₁ h0 h1⟩


/-- Евклидова длина кватерниона: `qrad q = √(qnormSq q)`. -/
noncomputable def qrad (q : Quat) : ℝ := Real.sqrt (qnormSq q)

theorem qnormSq_nonneg (q : Quat) : 0 ≤ qnormSq q := by
  simp only [qnormSq]; positivity

theorem qrad_nonneg (q : Quat) : 0 ≤ qrad q := Real.sqrt_nonneg _

theorem qrad_mul (p q : Quat) : qrad (qmulv p q) = qrad p * qrad q := by
  rw [qrad, qrad, qrad, qnormSq_qmulv, Real.sqrt_mul (qnormSq_nonneg p)]

theorem qrad_eq_one (q : Quat) (h : qnormSq q = 1) : qrad q = 1 := by
  rw [qrad, h, Real.sqrt_one]

theorem qnormSq_add (x y : Quat) :
    qnormSq (x + y) = qnormSq x + qnormSq y
      + 2 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2) := by
  simp only [qnormSq, Prod.fst_add, Prod.snd_add]
  ring

theorem inner_sq_le (a b c d e f g h : ℝ) :
    (a * e + b * f + c * g + d * h) ^ 2
      ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) := by
  nlinarith [sq_nonneg (a * f - b * e), sq_nonneg (a * g - c * e),
    sq_nonneg (a * h - d * e), sq_nonneg (b * g - c * f),
    sq_nonneg (b * h - d * f), sq_nonneg (c * h - d * g)]

theorem inner_le_qrad (x y : Quat) :
    x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2 ≤ qrad x * qrad y := by
  have hsq : (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2) ^ 2
      ≤ (qrad x * qrad y) ^ 2 := by
    have h := inner_sq_le x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2
    have hx : qnormSq x = (qrad x) ^ 2 := by
      rw [qrad]; exact (Real.sq_sqrt (qnormSq_nonneg x)).symm
    have hy : qnormSq y = (qrad y) ^ 2 := by
      rw [qrad]; exact (Real.sq_sqrt (qnormSq_nonneg y)).symm
    have hprod : qnormSq x * qnormSq y = (qrad x * qrad y) ^ 2 := by
      rw [hx, hy]; ring
    calc (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2) ^ 2
        ≤ qnormSq x * qnormSq y := h
      _ = (qrad x * qrad y) ^ 2 := hprod
  exact le_of_sq_le_sq hsq (mul_nonneg (qrad_nonneg x) (qrad_nonneg y))

theorem qrad_add_le (x y : Quat) : qrad (x + y) ≤ qrad x + qrad y := by
  have h := qnormSq_add x y
  have hI := inner_le_qrad x y
  have hx : qnormSq x = (qrad x) ^ 2 := by
    rw [qrad]; exact (Real.sq_sqrt (qnormSq_nonneg x)).symm
  have hy : qnormSq y = (qrad y) ^ 2 := by
    rw [qrad]; exact (Real.sq_sqrt (qnormSq_nonneg y)).symm
  have hsq : qnormSq (x + y) ≤ (qrad x + qrad y) ^ 2 := by
    rw [h, hx, hy]; nlinarith [hI]
  calc qrad (x + y) = Real.sqrt (qnormSq (x + y)) := rfl
    _ ≤ Real.sqrt ((qrad x + qrad y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = qrad x + qrad y := Real.sqrt_sq (by linarith [qrad_nonneg x, qrad_nonneg y])

theorem qmulv_add_right (p a b : Quat) : qmulv p (a + b) = qmulv p a + qmulv p b := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [qmulv, qmul, Prod.fst_add, Prod.snd_add] <;> ring

theorem qmulv_sub_right (p a b : Quat) : qmulv p (a - b) = qmulv p a - qmulv p b := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [qmulv, qmul, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem qmulv_add_left (a b q : Quat) : qmulv (a + b) q = qmulv a q + qmulv b q := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [qmulv, qmul, Prod.fst_add, Prod.snd_add] <;> ring

theorem qmulv_sub_left (a b q : Quat) : qmulv (a - b) q = qmulv a q - qmulv b q := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [qmulv, qmul, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem qnormSq_qzero : qnormSq (0 : Quat) = 0 := by simp [qnormSq]

theorem qrad_zero : qrad (0 : Quat) = 0 := by rw [qrad, qnormSq_qzero, Real.sqrt_zero]

/-- **Дрейф на горизонте `L`: линейный рост ошибки** — для единичных кватернионов
`‖q̂^k − q^k‖ ≤ k·‖q̂ − q‖` (ошибка на шаг ε копится как `L·ε`). -/
theorem qrad_qpow_sub_le (q₁ q₀ : Quat) (h₁ : qnormSq q₁ = 1) (h₀ : qnormSq q₀ = 1) :
    ∀ k : ℕ, qrad (qpow k q₁ - qpow k q₀) ≤ k * qrad (q₁ - q₀) := by
  intro k
  induction k with
  | zero =>
    rw [qpow, qpow, sub_self, qrad_zero]
    simp
  | succ k ih =>
    have hstep : qpow (k + 1) q₁ - qpow (k + 1) q₀
        = qmulv q₁ (qpow k q₁ - qpow k q₀) + qmulv (q₁ - q₀) (qpow k q₀) := by
      rw [qpow, qpow]
      have h1 : qmulv q₁ (qpow k q₁ - qpow k q₀)
          = qmulv q₁ (qpow k q₁) - qmulv q₁ (qpow k q₀) := qmulv_sub_right q₁ _ _
      have hsub : q₁ - (q₁ - q₀) = q₀ := by abel
      have h2 : qmulv (q₁ - q₀) (qpow k q₀)
          = qmulv q₁ (qpow k q₀) - qmulv q₀ (qpow k q₀) := by
        have := qmulv_sub_left q₁ (q₁ - q₀) (qpow k q₀)
        rw [hsub] at this
        rw [this]; abel
      rw [h1, h2]; abel
    rw [hstep]
    calc qrad (qmulv q₁ (qpow k q₁ - qpow k q₀) + qmulv (q₁ - q₀) (qpow k q₀))
        ≤ qrad (qmulv q₁ (qpow k q₁ - qpow k q₀)) + qrad (qmulv (q₁ - q₀) (qpow k q₀)) :=
          qrad_add_le _ _
      _ = qrad q₁ * qrad (qpow k q₁ - qpow k q₀)
            + qrad (q₁ - q₀) * qrad (qpow k q₀) := by rw [qrad_mul, qrad_mul]
      _ = 1 * qrad (qpow k q₁ - qpow k q₀) + qrad (q₁ - q₀) * 1 := by
          rw [qrad_eq_one q₁ h₁, qrad_eq_one (qpow k q₀) (qnormSq_qpow q₀ h₀ k)]
      _ ≤ 1 * (k * qrad (q₁ - q₀)) + qrad (q₁ - q₀) * 1 := by
          have hk := ih
          nlinarith [qrad_nonneg (q₁ - q₀)]
      _ = ↑(k + 1) * qrad (q₁ - q₀) := by push_cast; ring

/-- **Изометрия `S³ → SO(3)`**: для единичного кватерниона (`w²+x²+y²+z² = 1`)
матрица вращения `rotM` сохраняет евклидову длину: `‖R(q)·v‖² = ‖v‖²`. -/
theorem rotM_isometry (w x y z : ℝ) (hq : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (v : Fin 3 → ℝ) :
    (rotM w x y z *ᵥ v) ⬝ᵥ (rotM w x y z *ᵥ v) = v ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, rotM, Matrix.of_apply, Fin.sum_univ_three]
  linear_combination 4 * (v 0 ^ 2 * y ^ 2 + v 0 ^ 2 * z ^ 2 - 2 * v 0 * v 1 * x * y
      - 2 * v 0 * v 2 * x * z + v 1 ^ 2 * x ^ 2 + v 1 ^ 2 * z ^ 2 - 2 * v 1 * v 2 * y * z
      + v 2 ^ 2 * x ^ 2 + v 2 ^ 2 * y ^ 2) * hq

/-- **Итерационная нерастягиваемость** (`dotProduct`-форма): если отображение `T`
не растягивает квадрат длины, то и любая его итерация `T^[t]` — нет. -/
theorem nonexpansive_iterate {n : Type*} [Fintype n] (T : (n → ℝ) → (n → ℝ))
    (hT : ∀ v, T v ⬝ᵥ T v ≤ v ⬝ᵥ v) :
    ∀ (t : ℕ) (v : n → ℝ), (T^[t] v) ⬝ᵥ (T^[t] v) ≤ v ⬝ᵥ v := by
  intro t
  induction t with
  | zero => intro v; simp
  | succ t ih =>
    intro v
    rw [Function.iterate_succ_apply']
    exact le_trans (hT _) (ih v)

/-- **Композитный шаг TBPTT нерастяжим** (III.6): GDN-2 forget (`β ∈ [0,2]`,
`gdn2_forget_nonexpansive`) после вращения `rotM` (изометрия `S³`, `rotM_isometry`)
не растягивает длину. -/
theorem tbptt_step_nonexpansive (w x y z : ℝ) (hq : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (k : Fin 3 → ℝ) (hk : k ⬝ᵥ k = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (v : Fin 3 → ℝ) :
    (fun i => (rotM w x y z *ᵥ v) i - β * (k ⬝ᵥ (rotM w x y z *ᵥ v)) * k i) ⬝ᵥ
        (fun i => (rotM w x y z *ᵥ v) i - β * (k ⬝ᵥ (rotM w x y z *ᵥ v)) * k i)
      ≤ v ⬝ᵥ v := by
  have hiso := rotM_isometry w x y z hq v
  have hforget := Hagi.External.MemT.gdn2_forget_nonexpansive k (rotM w x y z *ᵥ v) hk β hβ0 hβ2
  exact le_trans hforget (le_of_eq hiso)

end Hagi.Model.DoubleCoverSO3Readout
