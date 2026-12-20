/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic



/-!
# Матрицы Адамара Сильвестра (Уолша)

Матрица Адамара Сильвестра порядка `2^k` в форме характеров Уолша
на битовых векторах `Fin k → ZMod 2` (эквивалентна рекурсивному
определению `H_1 = [1]`, `H_{2n} = [[H_n, H_n], [H_n, -H_n]]`, с точностью до
канонической переиндексации `Fin (2^k) ≃ (Fin k → ZMod 2)`):

* `sylvester_mul_transpose` — `H * Hᵀ = 2^k • 1`;
* `hadamardOrthonormal_mul_transpose` — следовательно,
  `H / √(2^k)` ортонормирована.
-/

open scoped Matrix

namespace Hagi.Core

/-! ## Мелкие факты о `ZMod 2` -/

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by exact mod_cast rfl
  calc a + a = 2 * a := by ring
    _ = 0 := by rw [h2, zero_mul]

theorem zmod2_neg_eq_self (a : ZMod 2) : -a = a :=
  neg_eq_of_add_eq_zero_left (zmod2_add_self a)

theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hv : a.val < 2 := ZMod.val_lt a
  rw [← ZMod.natCast_zmod_val a]
  interval_cases a.val <;> simp

/-! ## Знаковый характер `ZMod 2` -/

/-- Знаковый характер `χ : ZMod 2 → ℤ`, `0 ↦ 1`, `1 ↦ -1`.
Он мультипликативен: `χ a * χ b = χ (a + b)`. -/
def chi2 (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem chi2_zero : chi2 0 = 1 := rfl

theorem chi2_one : chi2 1 = -1 := ite_eq_right (by decide)

theorem chi2_sq (a : ZMod 2) : chi2 a * chi2 a = 1 := by
  rcases zmod2_cases a with h | h <;> simp [chi2, h]

theorem chi2_mul (a b : ZMod 2) : chi2 a * chi2 b = chi2 (a + b) := by
  rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb <;>
    simp [chi2, ha, hb, zmod2_one_add_one]

/-! ## Матрица Адамара Сильвестра -/

variable (k : ℕ)

/-- Матрица Адамара Сильвестра порядка `2^k` в форме Уолша (характеров):
`H i j = chi2 (∑ l, i l * j l)`. Эквивалентна рекурсивному определению
`H_{2n} = [[H_n, H_n], [H_n, -H_n]]` (с точностью до канонической
переиндексации `Fin (2^k) ≃ (Fin k → ZMod 2)`). -/
def sylvester : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℤ :=
  fun i j => chi2 (∑ l, i l * j l)

variable {k}

theorem sylvester_apply (i j : Fin k → ZMod 2) :
    sylvester k i j = chi2 (∑ l, i l * j l) := rfl

@[simp]
theorem sylvester_transpose : (sylvester k)ᵀ = sylvester k := by
  ext i j
  rw [Matrix.transpose_apply, sylvester_apply, sylvester_apply]
  exact congrArg chi2
    (Finset.sum_congr rfl fun l _ => mul_comm (j l) (i l))

theorem sylvester_mem : ∀ i j, sylvester k i j = 1 ∨ sylvester k i j = -1 := by
  intro i j
  rw [sylvester_apply]
  rcases zmod2_cases (∑ l, i l * j l) with h | h <;> simp [chi2, h]

/-- Правая дистрибутивность скалярного произведения по первому аргументу. -/
theorem inner2_add_left (i j c : Fin k → ZMod 2) :
    (∑ l : Fin k, (i + j) l * c l) = (∑ l : Fin k, i l * c l) + (∑ l : Fin k, j l * c l) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [Pi.add_apply, add_mul]

/-- **Ортогональность нетривиального характера.** Для `w ≠ 0` сумма
характеров `∑ c, χ ⟨w, c⟩` обращается в нуль (спаривание `c ↔ c + e_{l₀}` по
координате `l₀`, где `w` равно `1`, переворачивает каждый знак). -/
theorem sum_chi2_eq_zero {w : Fin k → ZMod 2} (hw : w ≠ 0) :
    ∑ c : Fin k → ZMod 2, chi2 (∑ l, w l * c l) = 0 := by
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, w l₀ = 1 := by
    by_contra hcon
    push Not at hcon
    refine hw (funext fun l => ?_)
    rcases zmod2_cases (w l) with h | h
    · exact h
    · exact absurd h (hcon l)
  classical
  set s : Fin k → ZMod 2 := Pi.single l₀ (1 : ZMod 2) with hs
  set e : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun c => c + s with he
  have hss : s + s = 0 := by
    funext l
    by_cases hl : l = l₀
    · simp [hs, hl, zmod2_one_add_one]
    · simp [hs, hl]
  have hbij : Function.Bijective e := by
    constructor
    · intro x y h
      exact add_right_cancel h
    · intro y
      refine ⟨y + s, ?_⟩
      simp only [he, add_assoc, hss, add_zero]
  have hflip : ∀ c : Fin k → ZMod 2,
      chi2 (∑ l, w l * (e c) l) = -chi2 (∑ l, w l * c l) := by
    intro c
    have h1 : (∑ l, w l * (e c) l)
        = (∑ l, w l * c l) + (∑ l, w l * s l) := by
      simp only [he, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have h2 : (∑ l, w l * s l) = w l₀ := by
      rw [Finset.sum_eq_single l₀]
      · simp [hs, hl₀]
      · intro l _ hl
        rw [hs, Pi.single_apply, ite_eq_right hl, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ l₀) h
    rw [h1, h2, hl₀, ← chi2_mul, chi2_one]
    ring
  have hpair : ∑ c : Fin k → ZMod 2, chi2 (∑ l, w l * (e c) l)
      = ∑ c : Fin k → ZMod 2, chi2 (∑ l, w l * c l) :=
    Finset.sum_bijective e hbij (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_congr rfl (fun c _ => hflip c)] at hpair
  rw [Finset.sum_neg_distrib] at hpair
  have hzero : (2 : ℤ) * (∑ c : Fin k → ZMod 2, chi2 (∑ l, w l * c l)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- Ортогональность Сильвестра: `sylvester k * (sylvester k)ᵀ =
(2 ^ k : ℤ) • 1`, so `H / √(2^k)` ортонормирована. -/
theorem sylvester_mul_transpose :
    sylvester k * (sylvester k)ᵀ = (2 ^ k : ℤ) • 1 := by
  ext i j
  have h1 : ((sylvester k) * (sylvester k)ᵀ) i j
      = ∑ c : Fin k → ZMod 2, chi2 (∑ l, i l * c l) * chi2 (∑ l, j l * c l) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sylvester_apply]
  rw [h1]
  by_cases h : i = j
  · subst h
    have hsum : ∑ c : Fin k → ZMod 2,
        chi2 (∑ l, i l * c l) * chi2 (∑ l, i l * c l) = (2 ^ k : ℤ) := by
      rw [Finset.sum_congr rfl (fun c _ => chi2_sq _), Finset.sum_const,
        Finset.card_univ, Fintype.card_fun]
      simp
    rw [hsum]
    simp [Matrix.smul_apply]
  · have h2 : ∀ c : Fin k → ZMod 2,
        chi2 (∑ l, i l * c l) * chi2 (∑ l, j l * c l)
          = chi2 (∑ l, (i + j) l * c l) := by
      intro c
      rw [chi2_mul, ← inner2_add_left]
    rw [Finset.sum_congr rfl (fun c _ => h2 c)]
    rw [sum_chi2_eq_zero (by
      intro hcon
      apply h
      funext l
      have hl := congrFun hcon l
      simp only [Pi.add_apply, Pi.zero_apply] at hl
      rw [eq_neg_of_add_eq_zero_left hl, zmod2_neg_eq_self])]
    simp [Matrix.smul_apply, h]

/-! ## Ортонормированное преобразование `H / √(2^k)` -/

variable (k)

/-- Вещественная матрица Сильвестра, приведённая из `ℤ`. -/
def hadamardReal : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℝ :=
  (sylvester k).map (algebraMap ℤ ℝ)

/-- Ортонормированное преобразование Адамара `Q = H / √(2^k)`, используемое как
фиксированная часть кросс-экспертного смесителя Адамара. -/
noncomputable def hadamardOrthonormal : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℝ :=
  (Real.sqrt (2 ^ k : ℝ))⁻¹ • hadamardReal k

variable {k}

theorem hadamardReal_mul_transpose :
    hadamardReal k * (hadamardReal k)ᵀ = (2 ^ k : ℝ) • 1 := by
  have h1 : hadamardReal k * (hadamardReal k)ᵀ
      = ((sylvester k) * (sylvester k)ᵀ).map (algebraMap ℤ ℝ) := by
    rw [hadamardReal, ← Matrix.transpose_map, ← Matrix.map_mul]
  rw [h1, sylvester_mul_transpose]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split <;> simp

/-- Общая лемма о масштабировании: если `A * Aᵀ = d • 1`, то `(c • A)`
ортонормирована, как только `c² * d = 1`. -/
theorem smul_orthonormal {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {d : ℝ} (hd : A * Aᵀ = d • 1) {c : ℝ}
    (hc : c * c * d = 1) : (c • A) * (c • A)ᵀ = 1 := by
  rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul,
    hd, smul_smul, hc, one_smul]

/-- Масштабированная матрица `H / √(2^k)` ортонормирована:
`hadamardOrthonormal k * (hadamardOrthonormal k)ᵀ = 1`. -/
theorem hadamardOrthonormal_mul_transpose :
    hadamardOrthonormal k * (hadamardOrthonormal k)ᵀ = 1 := by
  have hpos : 0 < (2 ^ k : ℝ) := pow_pos (by norm_num) _
  have hc2 : ((Real.sqrt (2 ^ k : ℝ))⁻¹) * ((Real.sqrt (2 ^ k : ℝ))⁻¹)
      * (2 ^ k : ℝ) = 1 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (le_of_lt hpos),
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  exact smul_orthonormal hadamardReal_mul_transpose hc2

section PerRowScales


/-- **Per-row масштабы до вращения увеличивают ошибку каждой строки до `√n·s_i` (weak spot
«Hadamard rotation with per-row scales»).** Если ошибка квантования строки `i` ограничена
`|E_ik| ≤ s_i` (масштаб по строке `X` **до** вращения), а вращение `H` равномерно
(`|H_kj| ≤ 1/√n`, Адамар), то после вращения `|(E·H)_ij| ≤ s_i·√n` для каждого `j`:
строка собирает ошибки всех `n` своих координат с равными весами. Вращение помогает только
когда масштаб применяется к уже вращённой строке (ccff82d, +6.8 nat против +1.0). -/
theorem perRow_error_after_rotation_le (E : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ i k, |E i k| ≤ s i) (hs : ∀ i, 0 ≤ s i)
    (hH : ∀ k j, |H k j| ≤ 1 / Real.sqrt n) (hn : 0 < n) (i j : Fin n) :
    |(E * H) i j| ≤ s i * Real.sqrt n := by
  have hpos : 0 < 1 / Real.sqrt n := by positivity
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have habs : ∀ k, |E i k * H k j| ≤ s i * (1 / Real.sqrt n) := by
    intro k
    calc |E i k * H k j| = |E i k| * |H k j| := abs_mul _ _
      _ ≤ s i * (1 / Real.sqrt n) :=
          mul_le_mul (hE i k) (hH k j) (abs_nonneg _) (hs i)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn0)
  have hsq : Real.sqrt n * Real.sqrt n = n := by nlinarith [Real.sq_sqrt hn0.le]
  have hnn : (n : ℝ) * (1 / Real.sqrt n) = Real.sqrt n := by
    field_simp [hsqrt]
    nlinarith [Real.sq_sqrt hn0.le]
  have hsum0 : (∑ k : Fin n, s i * (1 / Real.sqrt n)) = s i * ((n : ℝ) * (1 / Real.sqrt n)) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ k : Fin n, s i * (1 / Real.sqrt n)) = s i * Real.sqrt n := by
    rw [hsum0, hnn]
  have hbound : ∀ k : Fin n, -(s i * (1 / Real.sqrt n)) ≤ E i k * H k j ∧
      E i k * H k j ≤ s i * (1 / Real.sqrt n) := by
    intro k
    exact abs_le.mp (habs k)
  rw [Matrix.mul_apply, abs_le, ← hsum]
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => (hbound k).1
  · exact Finset.sum_le_sum fun k _ => (hbound k).2

end PerRowScales













section EnergyInvariance

/-- **Вращение Адамара сохраняет энергию:** `(H x) ⬝ᵥ (H x) = x ⬝ᵥ x`. Поэтому выигрыш
от вращения перед квантованием — только в перераспределении энергии по координатам
(выравнивание концентрированного вектора), а не в её величине: гейт cohSq обязан
смотреть на концентрацию (квадрат когерентности), иначе он ничего не различает. -/
theorem hadamardOrthonormal_energy_inv (x : (Fin k → ZMod 2) → ℝ) :
    (hadamardOrthonormal k *ᵥ x) ⬝ᵥ (hadamardOrthonormal k *ᵥ x) = x ⬝ᵥ x := by
  have hkey : ∀ (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℝ) (y z : (Fin k → ZMod 2) → ℝ),
      (A *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (Aᵀ *ᵥ z) := by
    intro A y z
    rw [dotProduct_comm (A *ᵥ y) z, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
      dotProduct_comm]
  rw [hkey, Matrix.mulVec_mulVec]
  have hHt : (hadamardOrthonormal k)ᵀ * hadamardOrthonormal k = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).2 (hadamardOrthonormal_mul_transpose (k := k))
  rw [hHt, Matrix.one_mulVec]

end EnergyInvariance



/-- **Тождество Уолша–Адамара ↔ XOR (диадическая копия тензора `D₁₂₃`).**
Тройная свёртка строк матрицы Сильвестра по столбцу — характер дизъюнктного
объединения индексов: `∑_j H_{aj} H_{bj} H_{cj} = d·[a ⊕ b ⊕ c = 0]`, `d = 2^k`.
Следствие для архитектуры: `√d·H (s ⊙ H x ⊙ H y)` вычисляет все парные
XOR-взаимодействия за `O(d log d)` операций вместо `O(d³)` (диадический
аналог свёртки с диагональным тензором `D₁₂₃(d) = ∑_j e_j⊗e_j⊗e_j`). -/
theorem sylvester_triple_convolution (a b c : Fin k → ZMod 2) :
    ∑ j : Fin k → ZMod 2,
        sylvester k a j * sylvester k b j * sylvester k c j
      = if a + b + c = 0 then (2 ^ k : ℤ) else 0 := by
  have hterm : ∀ j : Fin k → ZMod 2,
      sylvester k a j * sylvester k b j * sylvester k c j
        = chi2 (∑ l, (a + b + c) l * j l) := by
    intro j
    rw [sylvester_apply, sylvester_apply, sylvester_apply, chi2_mul, chi2_mul]
    congr 1
    rw [← inner2_add_left, ← inner2_add_left, add_assoc]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  by_cases h : a + b + c = 0
  · rw [h]
    have hz : ∀ j : Fin k → ZMod 2, chi2 (∑ l, (0 : Fin k → ZMod 2) l * j l) = 1 := by
      intro j; simp [chi2]
    simp_rw [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    simp
  · rw [sum_chi2_eq_zero h]; simp [h]


/-- **Ортогональное вращение сохраняет ковариацию (спектрально).** Для матрицы
признаков `X : m×n` и ортогональной `Q` (`Q Qᵀ = 1`, например `hadamardOrthonormal`)
ковариации `XᵀX` и `(XQ)ᵀ(XQ)` сопряжены (`Qᵀ (XᵀX) Q`), значит имеют одинаковый
спектр и эффективный ранг. Следствие для регуляризации латента: вращение
Адамара само по себе не лечит коллапс скрытого состояния (erank не меняется) —
нужна неортогональная перенормировка (диагональная `D⁻¹`, CM-SADL) или изменение
целевой функции, а не базиса. -/
theorem covariance_conj_of_orthogonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    (X * Q)ᵀ * (X * Q) = Qᵀ * (Xᵀ * X) * Q := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- **Изотропная ковариация инвариантна к любому вращению.** Если `XᵀX = σ² • 1`
(столбцы равной нормы и попарно ортогональны), то для ортогональной `Q` (`Q Qᵀ = 1`)
ковариация `(XQ)ᵀ(XQ)` та же. Следствие для гейта вращения (куртозис-условие):
при изотропном спектре (`kurt < τ_k`) вращение Адамара/Пэли **не меняет** ковариацию —
не даёт выигрыша по MSE квантования, но платит паддинг до `2^k` или `q + 1`
(измерено code-agent: без вращения 2.72 bpw против паддинга до 32 — 4.17 bpw). Поэтому вращение
обоих стадий RVQ включается только при анизотропии (`kurt ≥ τ_k`). -/
theorem isotropic_cov_invariant {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (Q : Matrix n n ℝ) (σ : ℝ) (hQ : Q * Matrix.transpose Q = 1)
    (hX : Matrix.transpose X * X = σ • 1) :
    Matrix.transpose (X * Q) * (X * Q) = σ • 1 := by
  rw [covariance_conj_of_orthogonal X Q, hX]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [(Matrix.mul_eq_one_comm_of_card_eq n n ℝ rfl).mp hQ]


/-- **Идеальное размазывание диагональной ковариации.** Если `Q` равномодульна
(`Q j i ^ 2 = 1/d` для всех `i j` — нормированные Адамар `H/√d`, Пэли `H₁₂/√12`,
`H₂₀/√20`, Сильвестр), то для диагональной ковариации `C = diag(s)` каждая
диагональная запись `Qᵀ C Q` равна среднему `s̄ = (∑ s_j)/d`: после вращения все
координаты имеют одинаковую дисперсию независимо от `s`. Это точное обоснование
выгоды вращения при анизотропии: поэлементная ошибка равномерного квантования
пропорциональна дисперсии координаты, и `max_i (QᵀCQ)_{ii} = s̄ ≤ max s`
(с равенством только при изотропном `s`). -/
theorem diag_smear_of_unimodular {d : Type*} [Fintype d] [DecidableEq d]
    (Q : Matrix d d ℝ) (s : d → ℝ) (c : ℝ)
    (hQ : ∀ j i, (Q j i) ^ 2 = c) :
    ∀ i, ∑ j, Matrix.transpose Q i j * (s j * Q j i) = c * ∑ j, s j := by
  intro i
  have h : ∀ j, Matrix.transpose Q i j * (s j * Q j i) = c * s j := by
    intro j
    have hj := hQ j i
    rw [Matrix.transpose_apply, mul_left_comm, ← sq, hj, mul_comm]
  rw [Finset.sum_congr rfl (fun j _ => h j), ← Finset.mul_sum]

/-- Скалярное произведение характеров расщепляется по `snoc`-координате. -/
theorem snoc_dot (i : Fin k → ZMod 2) (b : ZMod 2) (j : Fin k → ZMod 2) (c : ZMod 2) :
    (∑ l, Fin.snoc i b l * Fin.snoc j c l) = (∑ l, i l * j l) + b * c := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
/-- `(Fin k → ZMod 2) × ZMod 2 ≃ (Fin (k+1) → ZMod 2)` через `Fin.snoc`. -/
def snocEquiv (k : ℕ) : (Fin k → ZMod 2) × ZMod 2 ≃ (Fin (k + 1) → ZMod 2) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => ZMod 2))
@[simp] theorem snocEquiv_apply (k : ℕ) (p : (Fin k → ZMod 2) × ZMod 2) :
    snocEquiv k p = Fin.snoc p.1 p.2 := rfl
theorem sum_snocEquiv {M : Type*} [AddCommMonoid M] (f : (Fin (k + 1) → ZMod 2) → M) :
    (∑ x, f x) = ∑ p : (Fin k → ZMod 2) × ZMod 2, f (Fin.snoc p.1 p.2) :=
  (Fintype.sum_equiv (snocEquiv k) (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)).symm
/-- **Рекурсия FWHT (бабочка).** Строка `(i, b)` матрицы Сильвестра порядка `k+1`,
применённая к вектору `x`, равна сумме по `j` строки `i` порядка `k`, умноженной на
`x (j, 0) + (−1)^b · x (j, 1)`: одна бабочка сводит преобразование порядка `2n`
к двум порядка `n` (число операций `n log n` вместо `n²`). -/
theorem sylvester_snoc_mulVec (x : (Fin (k + 1) → ZMod 2) → ℤ) (i : Fin k → ZMod 2) (b : ZMod 2) :
    (sylvester (k + 1) *ᵥ x) (Fin.snoc i b)
      = ∑ j, chi2 (∑ l, i l * j l)
          * (chi2 (0 : ZMod 2) * x (Fin.snoc j 0) + chi2 b * x (Fin.snoc j 1)) := by
  have hz : ({0, 1} : Finset (ZMod 2)) = Finset.univ := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact zmod2_cases c
  rw [Matrix.mulVec, dotProduct, sum_snocEquiv, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  simp only []
  rw [← hz, Finset.sum_pair (by simp : (0:ZMod 2) ≠ 1)]
  simp only [sylvester_apply, snoc_dot, mul_add, mul_zero, mul_one, add_zero]
  rw [← chi2_mul, chi2_zero]
  ring

/-! ## FWHT: рекурсивный алгоритм, его корректность и стоимость -/

/-- **FWHT (быстрое преобразование Уолша–Адамара).** Рекурсия по числу бит `k`
индекса: порядок `2n` раскладывается в два преобразования порядка `n` по
чётности последней координаты входа. `fwht 0 x = x` (матрица 1×1);
шаг: `fwht (k+1) x (p, b) = lo p + (−1)^b · hi p`, где
`lo = fwht k (x ∘ (·, 0))`, `hi = fwht k (x ∘ (·, 1))`. -/
def fwht : (k : ℕ) → ((Fin k → ZMod 2) → ℤ) → ((Fin k → ZMod 2) → ℤ)
  | 0, x => x
  | k + 1, x =>
    fun i => fwht k (fun j => x (Fin.snoc j 0)) ((snocEquiv k).symm i).1
      + chi2 ((snocEquiv k).symm i).2 * fwht k (fun j => x (Fin.snoc j 1)) ((snocEquiv k).symm i).1

/-- Стоимость FWHT в «бабочках» (одна бабочка = одно сложение и одно вычитание):
`k` уровней, на каждом уровне `2^(k−1)` бабочек. -/
def fwhtCost : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * fwhtCost k + 2 ^ k

theorem fwhtCost_zero : fwhtCost 0 = 0 := rfl

theorem fwhtCost_succ (k : ℕ) : fwhtCost (k + 1) = 2 * fwhtCost k + 2 ^ k := rfl

/-- Стоимость FWHT для входа длины `n = 2^k`: `k · n / 2` бабочек, тогда как
прямое умножение на матрицу порядка `n` стоит `n²` умножений. При `k = 10`
(`n = 1024`): `5120` против `1048576`, выигрыш 205×. -/
theorem fwhtCost_eq (k : ℕ) : fwhtCost k = k * 2 ^ (k - 1) := by
  match k with
  | 0 => rfl
  | k + 1 =>
    have h : ∀ m : ℕ, fwhtCost (m + 1) = (m + 1) * 2 ^ m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [fwhtCost_succ, ih]
        simp only [Nat.pow_succ]
        ring
    exact h k

theorem fwhtCost_succ_eq (k : ℕ) : fwhtCost (k + 1) = (k + 1) * 2 ^ k := by
  rw [fwhtCost_eq, Nat.add_sub_cancel]

/-- **Корректность FWHT**: рекурсивный алгоритм в точности равен умножению
на матрицу Сильвестра — та же бабочка `sylvester_snoc_mulVec`, прочитанная
как программа. -/
theorem fwht_eq_mulVec (k : ℕ) (x : (Fin k → ZMod 2) → ℤ) :
    fwht k x = (sylvester k) *ᵥ x := by
  induction k with
  | zero =>
    funext i
    show x i = ∑ j, sylvester 0 i j * x j
    rw [Fintype.sum_subsingleton _ i, sylvester_apply]
    simp [chi2]
  | succ k ih =>
    funext i
    obtain ⟨q, rfl⟩ : (∃ q, snocEquiv k q = i) := ⟨_, Equiv.apply_symm_apply _ _⟩
    obtain ⟨p, b⟩ := q
    rw [fwht]
    simp only [-snocEquiv_apply, Equiv.symm_apply_apply]
    simp only [ih]
    rw [snocEquiv_apply, Matrix.mulVec, sylvester_snoc_mulVec]
    simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [sylvester_apply]
    simp only [chi2_zero]
    ring

/-- Строка `i` вещественной матрицы `A` с `A * Aᵀ = 1` имеет единичную
евклидову норму: диагональный элемент `A * Aᵀ` — это скалярный квадрат строки. -/
theorem row_norm_sq_eq_one {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A * Aᵀ = 1) (i : m) :
    ∑ j, A i j * A i j = 1 := by
  have h : (A * Aᵀ) i i = (1 : Matrix m m ℝ) i i := by rw [hA]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] using h

/-- **Каждая координата ортогонального образа не превосходит нормы вектора.**
Для вещественной ортогональной матрицы `A` (`A * Aᵀ = 1`) и любого `x`:
`|(A *ᵥ x) i| ≤ ‖x‖₂` — неравенство Коши–Буняковского для строки единичной
нормы. Безусловная некогерентность с `μ = 1` (без множителя `1/√d`:
матрица Адамара не подавляет ∞-норму универсально, см.
`hadamard_not_universally_incoherent`). -/
theorem abs_mulVec_le_norm {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A * Aᵀ = 1) (x : m → ℝ) (i : m) :
    |(A *ᵥ x) i| ≤ Real.sqrt (∑ j, x j * x j) := by
  have hrow : ∑ j, A i j * A i j = 1 := row_norm_sq_eq_one A hA i
  have hcs : (∑ j, A i j * x j) * (∑ j, A i j * x j) ≤ ∑ j, x j * x j := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m) (A i) x
    simpa only [sq, hrow, one_mul] using h
  rw [Matrix.mulVec, dotProduct]
  have e : Real.sqrt ((∑ j, A i j * x j) * (∑ j, A i j * x j)) = |∑ j, A i j * x j| := by
    rw [← sq]
    exact Real.sqrt_sq_eq_abs _
  calc |∑ j, A i j * x j|
      ≤ Real.sqrt ((∑ j, A i j * x j) * (∑ j, A i j * x j)) := le_of_eq e.symm
    _ ≤ Real.sqrt (∑ j, x j * x j) := Real.sqrt_le_sqrt hcs

/-- **Энергия при любой ортогональной матрице.** `‖Qy‖² = ‖y‖²` для `Q * Qᵀ = 1`
(общая форма `hadamardOrthonormal_energy_inv`). -/
theorem ortho_energy_inv {n : Type} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) (y : n → ℝ) :
    (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := by
  have hkey : ∀ (A : Matrix n n ℝ) (y z : n → ℝ), (A *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (Aᵀ *ᵥ z) := by
    intro A y z
    rw [dotProduct_comm (A *ᵥ y) z, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
  rw [hkey, Matrix.mulVec_mulVec, show Qᵀ * Q = 1 from
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).2 hQ, Matrix.one_mulVec]

end Hagi.Core

