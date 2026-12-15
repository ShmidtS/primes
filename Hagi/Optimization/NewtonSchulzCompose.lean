/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Hagi.Optimization.PolarExpressCert

/-!
# NewtonSchulzCompose — параметрическая композиция шагов Newton–Schulz

`PolarExpressCert` сертифицирует 3 шага с фиксированными коэффициентами
(`polar_express_cycle_cert`). Для переноса на любое расписание из `K` шагов
(например 10-шаговое с `σ ∈ [10⁻⁵, 1]`) достаточно пошаговых интервалов:
если каждый шаг `fₖ` переводит `[loₖ, hiₖ]` в `[loₖ₊₁, hiₖ₊₁]`, то композиция переводит
`[lo₀, hi₀]` в `[lo_K, hi_K]`. Это делает сертификацию любого расписания механической.
-/

namespace Hagi.Optimization.NewtonSchulzCompose

/-- Последовательность шагов с пошаговыми сертификатами. -/
structure Chain (α : Type*) [LE α] where
  f : ℕ → α → α
  lo : ℕ → α
  hi : ℕ → α
  step : ∀ k x, lo k ≤ x → x ≤ hi k → lo (k + 1) ≤ f k x ∧ f k x ≤ hi (k + 1)

/-- Итерация по `k` шагам. -/
def iter {α : Type*} [LE α] (C : Chain α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => C.f k (iter C k x)

/-- **Композиция сертификатов**: `K` шагов переводят `[lo 0, hi 0]` в `[lo K, hi K]`. -/
theorem compose_cert {α : Type*} [LE α] (C : Chain α) : ∀ K x, C.lo 0 ≤ x → x ≤ C.hi 0 →
    C.lo K ≤ iter C K x ∧ iter C K x ≤ C.hi K := by
  intro K
  induction K with
  | zero => intro x h1 h2; exact ⟨h1, h2⟩
  | succ K ih =>
      intro x h1 h2
      obtain ⟨a, b⟩ := ih x h1 h2
      exact C.step K (iter C K x) a b

/-- Чисто монотонный шаг (Q >= 0 на всём [lo, hi], левее вершины параболы). -/
theorem polar_express_step_bound_up_left (a b c lo hi BL BH : ℝ)
    (hc : 0 ≤ c) (hlo : 0 ≤ lo) (hleh : lo ≤ hi)
    (hv : 3 * b + 10 * c * (hi * hi) ≤ 0) (hQ : 0 ≤ polarQ a b c (hi * hi))
    (hn : BL ≤ p5 a b c lo) (hx : p5 a b c hi ≤ BH)
    {x : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi) : BL ≤ p5 a b c x ∧ p5 a b c x ≤ BH := by
  have hQA : ∀ z ∈ Set.Ioo lo hi, 0 ≤ polarQ a b c (z * z) := by
    intro z ⟨hz1, hz2⟩
    have hz0 : 0 ≤ z := by linarith
    exact polarQ_nonneg_left a b c (z * z) (hi * hi) hc (by nlinarith) (by nlinarith) hv hQ
  have hmono := p5_monotoneOn_of_Q a b c lo hi hQA
  exact ⟨le_trans hn (hmono ⟨le_refl lo, hleh⟩ ⟨hxlo, hxhi⟩ hxlo),
         le_trans (hmono ⟨hxlo, hxhi⟩ ⟨hleh, le_refl hi⟩ hxhi) hx⟩

/-- Чисто монотонный шаг (Q >= 0 на всём [lo, hi], правее вершины параболы). -/
theorem polar_express_step_bound_up_right (a b c lo hi BL BH : ℝ)
    (hc : 0 ≤ c) (hlo : 0 ≤ lo) (hleh : lo ≤ hi)
    (hv : 0 ≤ 3 * b + 10 * c * (lo * lo)) (hQ : 0 ≤ polarQ a b c (lo * lo))
    (hn : BL ≤ p5 a b c lo) (hx : p5 a b c hi ≤ BH)
    {x : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi) : BL ≤ p5 a b c x ∧ p5 a b c x ≤ BH := by
  have hQC : ∀ z ∈ Set.Ioo lo hi, 0 ≤ polarQ a b c (z * z) := by
    intro z ⟨hz1, _⟩
    exact polarQ_nonneg_right a b c (z * z) (lo * lo) hc (by nlinarith) hv hQ
  have hmono := p5_monotoneOn_of_Q a b c lo hi hQC
  exact ⟨le_trans hn (hmono ⟨le_refl lo, hleh⟩ ⟨hxlo, hxhi⟩ hxlo),
         le_trans (hmono ⟨hxlo, hxhi⟩ ⟨hleh, le_refl hi⟩ hxhi) hx⟩

/-- Чисто монотонный шаг при `9b² ≤ 20ac` (Q >= 0 всюду, нет критических точек). -/
theorem polar_express_step_bound_disc_nonpos (a b c lo hi BL BH : ℝ)
    (hc : 0 < c) (hdisc : 9 * b ^ 2 ≤ 20 * a * c) (hleh : lo ≤ hi)
    (hn : BL ≤ p5 a b c lo) (hx : p5 a b c hi ≤ BH)
    {x : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi) : BL ≤ p5 a b c x ∧ p5 a b c x ≤ BH := by
  have hQ : ∀ z ∈ Set.Ioo lo hi, 0 ≤ polarQ a b c (z * z) := by
    intro z _
    have hmul : 0 ≤ 20 * c * polarQ a b c (z * z) := by
      have hid : 20 * c * polarQ a b c (z * z) =
          (10 * c * (z * z) + 3 * b) ^ 2 + (20 * a * c - 9 * b ^ 2) := by
        unfold polarQ; ring
      rw [hid]
      nlinarith [sq_nonneg (10 * c * (z * z) + 3 * b)]
    exact nonneg_of_mul_nonneg_right hmul (by linarith)
  have hmono := p5_monotoneOn_of_Q a b c lo hi hQ
  exact ⟨le_trans hn (hmono ⟨le_refl lo, hleh⟩ ⟨hxlo, hxhi⟩ hxlo),
         le_trans (hmono ⟨hxlo, hxhi⟩ ⟨hleh, le_refl hi⟩ hxhi) hx⟩

/-- Шаг `DOWN -> gap G2 -> UP` (когда `lo` уже правее первого корня). -/
theorem polar_express_step_bound_down_up (a b c lo hi e2 d1 BL BH : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 ≤ c) (hlo : 0 ≤ lo)
    (hg0 : lo ≤ e2) (hg1 : e2 ≤ d1) (hg2 : d1 ≤ hi)
    (hB1 : polarQ a b c (lo * lo) ≤ 0) (hB2 : polarQ a b c (e2 * e2) ≤ 0)
    (hC1 : 0 ≤ 3 * b + 10 * c * (d1 * d1)) (hC2 : 0 ≤ polarQ a b c (d1 * d1))
    (hn1 : BL ≤ p5 a b c e2) (hn2 : BL ≤ p5 a b c d1)
    (hn3 : BL ≤ a * e2 + b * d1 ^ 3 + c * e2 ^ 5)
    (hx1 : p5 a b c lo ≤ BH) (hx2 : p5 a b c hi ≤ BH)
    (hx3 : a * d1 + b * e2 ^ 3 + c * d1 ^ 5 ≤ BH)
    {x : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi) : BL ≤ p5 a b c x ∧ p5 a b c x ≤ BH := by
  have hQB : ∀ z ∈ Set.Ioo lo e2, polarQ a b c (z * z) ≤ 0 := by
    intro z ⟨hz1, hz2⟩
    exact polarQ_nonpos_mid a b c (z * z) (lo * lo) (e2 * e2)
      (by nlinarith) (by nlinarith) hB1 hB2 hc
  have hQC : ∀ z ∈ Set.Ioo d1 hi, 0 ≤ polarQ a b c (z * z) := by
    intro z ⟨hz1, _⟩
    exact polarQ_nonneg_right a b c (z * z) (d1 * d1) hc (by nlinarith) hC1 hC2
  rcases le_or_gt x e2 with hxB | hxB
  · have hanti := p5_antitoneOn_of_Q a b c lo e2 hQB
    exact ⟨le_trans hn1 (hanti ⟨hxlo, hxB⟩ ⟨hg0, le_refl e2⟩ hxB),
           le_trans (hanti ⟨le_refl lo, hg0⟩ ⟨hxlo, hxB⟩ hxlo) hx1⟩
  rcases le_or_gt x d1 with hxG2 | hxG2
  · have hbox := p5_monomial_box a b c e2 d1 x ha hb hc (by linarith [hlo, hg0]) (le_of_lt hxB) hxG2
    exact ⟨le_trans hn3 hbox.1, le_trans hbox.2 hx3⟩
  · have hmono := p5_monotoneOn_of_Q a b c d1 hi hQC
    exact ⟨le_trans hn2 (hmono ⟨le_refl d1, hg2⟩ ⟨le_of_lt hxG2, hxhi⟩ (le_of_lt hxG2)),
           le_trans (hmono ⟨le_of_lt hxG2, hxhi⟩ ⟨hg2, le_refl hi⟩ hxhi) hx2⟩


/-- Последовательная композиция многочленов `p5` по списку `(a, b, c)`. -/
def p5Chain : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], x => x
  | (a, b, c) :: rest, x => p5Chain rest (p5 a b c x)

@[simp] theorem p5Chain_nil (x : ℝ) : p5Chain [] x = x := rfl

@[simp] theorem p5Chain_cons (a b c : ℝ) (rest : List (ℝ × ℝ × ℝ)) (x : ℝ) :
    p5Chain ((a, b, c) :: rest) x = p5Chain rest (p5 a b c x) := rfl

theorem p5Chain_append (s₁ s₂ : List (ℝ × ℝ × ℝ)) (x : ℝ) :
    p5Chain (s₁ ++ s₂) x = p5Chain s₂ (p5Chain s₁ x) := by
  induction s₁ generalizing x with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      simp only [List.cons_append, p5Chain_cons]
      exact ih (p5 a b c x)

/-- Пошаговый интервальный сертификат для одного многочлена `p5 a b c`. -/
def PolarStepCert (a b c lo hi BL BH : ℝ) : Prop :=
  ∀ {x : ℝ}, lo ≤ x → x ≤ hi → BL ≤ p5 a b c x ∧ p5 a b c x ≤ BH

/-- Индуктивная цепочка сертификатов: переводит `[lo, hi]` в `[BL, BH]`. -/
inductive PolarChainCert : ℝ → ℝ → List (ℝ × ℝ × ℝ) → ℝ → ℝ → Prop where
  | nil {lo hi BL BH : ℝ} (hlo : BL ≤ lo) (hhi : hi ≤ BH) : PolarChainCert lo hi [] BL BH
  | cons {a b c lo hi midL midH BL BH : ℝ} {rest : List (ℝ × ℝ × ℝ)}
      (hstep : PolarStepCert a b c lo hi midL midH)
      (hrest : PolarChainCert midL midH rest BL BH) :
      PolarChainCert lo hi ((a, b, c) :: rest) BL BH

/-- **Шаговой сертификат на `[0, hi]`** (низ окна = 0): если `Q ≥ 0` на `[0, hi]`
(проверяется по правому концу: `polarQ_nonneg_left`) и `p5 hi ≤ BH`, то шаг переводит
`[0, hi]` в `[0, BH]` — `p5` нечётна и монотонна на этом куске. -/
theorem polar_step_box_zero (a b c hi BH : ℝ) (hc : 0 ≤ c) (hhi : 0 ≤ hi)
    (hv : 3 * b + 10 * c * (hi * hi) ≤ 0) (hQ : 0 ≤ polarQ a b c (hi * hi))
    (hx : p5 a b c hi ≤ BH) : PolarStepCert a b c 0 hi 0 BH := by
  intro x hx0 hx1
  have hmono : MonotoneOn (p5 a b c) (Set.Icc 0 hi) :=
    p5_monotoneOn_of_Q a b c 0 hi (fun z hz =>
      polarQ_nonneg_left a b c (z * z) (hi * hi) hc (mul_self_nonneg z)
        (by nlinarith [hz.1, hz.2]) hv hQ)
  have hm := hmono (Set.mem_Icc.2 ⟨hx0, hx1⟩) (Set.mem_Icc.2 ⟨hhi, le_rfl⟩) hx1
  constructor
  · have h0 : p5 a b c 0 = 0 := by simp [p5]
    have hm0 := hmono (Set.mem_Icc.2 ⟨le_rfl, hhi⟩) (Set.mem_Icc.2 ⟨hx0, hx1⟩) hx0
    rw [h0] at hm0
    simpa using hm0
  · exact hm.trans hx

/-- **Объединение двух сертификатов по разбиению домена**: цепочка `s` переводит
`[lo, mid]` в `[BL, BH]` и `[mid, hi]` в `[BL, BH]` ⇒ она переводит `[lo, hi]` в `[BL, BH]`. -/
theorem polar_chain_union {lo mid hi BL BH : ℝ} {s : List (ℝ × ℝ × ℝ)}
    (_hlo : lo ≤ mid) (_hmid : mid ≤ hi)
    (h₁ : ∀ {x : ℝ}, lo ≤ x → x ≤ mid → BL ≤ p5Chain s x ∧ p5Chain s x ≤ BH)
    (h₂ : ∀ {x : ℝ}, mid ≤ x → x ≤ hi → BL ≤ p5Chain s x ∧ p5Chain s x ≤ BH) :
    ∀ {x : ℝ}, lo ≤ x → x ≤ hi → BL ≤ p5Chain s x ∧ p5Chain s x ≤ BH := by
  intro x hx1 hx2
  by_cases hxm : x ≤ mid
  · exact h₁ hx1 hxm
  · exact h₂ (le_of_lt (lt_of_not_ge hxm)) hx2

/-- **Основная теорема композиции**: любая цепочка сертифицированных шагов `p5`
переводит `[lo, hi]` в `[BL, BH]`. -/
theorem polar_express_compose_cert {lo hi BL BH : ℝ} {steps : List (ℝ × ℝ × ℝ)}
    (hcert : PolarChainCert lo hi steps BL BH) {x : ℝ} (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    BL ≤ p5Chain steps x ∧ p5Chain steps x ≤ BH := by
  induction hcert generalizing x with
  | nil hlo hhi => exact ⟨le_trans hlo hx1, le_trans hx2 hhi⟩
  | cons hstep _ ih =>
      have hm := hstep hx1 hx2
      exact ih hm.1 hm.2

/-- Конкатенация двух сертифицированных сегментов цепочки. -/
theorem PolarChainCert.append {lo hi mL mH BL BH : ℝ} {s₁ s₂ : List (ℝ × ℝ × ℝ)}
    (h₁ : PolarChainCert lo hi s₁ mL mH) (h₂ : PolarChainCert mL mH s₂ BL BH) :
    PolarChainCert lo hi (s₁ ++ s₂) BL BH := by
  induction h₁ with
  | nil hlo hhi =>
      cases h₂ with
      | nil hlo2 hhi2 => exact .nil (le_trans hlo2 hlo) (le_trans hhi hhi2)
      | cons hstep hrest =>
          refine .cons (fun hx1 hx2 => hstep (le_trans hlo hx1) (le_trans hx2 hhi)) hrest
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Повторение одного шага `k` раз внутри инвариантного бокса `[lo, hi]`. -/
theorem polar_express_iterate_invariant {a b c lo hi : ℝ}
    (hstep : PolarStepCert a b c lo hi lo hi)
    (k : ℕ) {x : ℝ} (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    lo ≤ (p5 a b c)^[k] x ∧ (p5 a b c)^[k] x ≤ hi := by
  induction k generalizing x with
  | zero => exact ⟨hx1, hx2⟩
  | succ k ih =>
      have hm := hstep hx1 hx2
      simpa [Function.iterate_succ_apply] using ih hm.1 hm.2

theorem p5Chain_replicate (k : ℕ) (a b c x : ℝ) :
    p5Chain (List.replicate k (a, b, c)) x = (p5 a b c)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, Function.iterate_succ_apply, ih]

theorem PolarChainCert.replicate_invariant {a b c lo hi : ℝ}
    (hstep : PolarStepCert a b c lo hi lo hi) (k : ℕ) :
    PolarChainCert lo hi (List.replicate k (a, b, c)) lo hi := by
  induction k with
  | zero => exact .nil le_rfl le_rfl
  | succ k ih => exact .cons hstep ih


open Matrix

/-- Прямоугольный PolarExpress-3mm для матрицы любой формы `m × n`. -/
theorem polar_3mm_rect_eq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    X * Xᵀ * (X * Xᵀ * X) = X * (Xᵀ * X) * (Xᵀ * X) := by
  simp only [Matrix.mul_assoc]

/-- Факторизация через левый грамм без ограничений на размерность. -/
theorem polar_3mm_rect_gram_left {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    (X * Xᵀ) * (X * Xᵀ) * X = X * (Xᵀ * X) * (Xᵀ * X) := by
  simp only [Matrix.mul_assoc]

/-- Факторизация через правый грамм. -/
theorem polar_3mm_rect_gram_right {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    (Xᵀ * X) * (Xᵀ * X) = Xᵀ * (X * Xᵀ) * X := by
  simp only [Matrix.mul_assoc]

/-- Многочлен матричного шага на `Matrix m n ℝ`. -/
def p5Mat {m n : Type*} [Fintype m] [Fintype n] (a b c : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  a • X + b • (X * (Xᵀ * X)) + c • (X * (Xᵀ * X) * (Xᵀ * X))

/-- Левая грамм-форма `P_L * X`, где `P_L = aI + b(XXᵀ) + c(XXᵀ)²` (`m×m`, лучше при `m ≤ n`). -/
theorem p5Mat_eq_left_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (a b c : ℝ) (X : Matrix m n ℝ) :
    p5Mat a b c X =
      (a • (1 : Matrix m m ℝ) + b • (X * Xᵀ) + c • ((X * Xᵀ) * (X * Xᵀ))) * X := by
  unfold p5Mat
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- Правая грамм-форма `X * P_R`, где `P_R = aI + b(XᵀX) + c(XᵀX)²` (`n×n`, лучше при `n ≤ m`). -/
theorem p5Mat_eq_right_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) (X : Matrix m n ℝ) :
    p5Mat a b c X =
      X * (a • (1 : Matrix n n ℝ) + b • (Xᵀ * X) + c • ((Xᵀ * X) * (Xᵀ * X))) := by
  unfold p5Mat
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]

/-- Совместимость с транспонированием (мост к высокой ветке `MuonDescentW1Rect`). -/
theorem p5Mat_transpose {m n : Type*} [Fintype m] [Fintype n] (a b c : ℝ) (X : Matrix m n ℝ) :
    (p5Mat a b c X)ᵀ = p5Mat a b c Xᵀ := by
  unfold p5Mat
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Композиция матричного шага по списку коэффициентов. -/
def p5MatChain {m n : Type*} [Fintype m] [Fintype n] :
    List (ℝ × ℝ × ℝ) → Matrix m n ℝ → Matrix m n ℝ
  | [], X => X
  | (a, b, c) :: rest, X => p5MatChain rest (p5Mat a b c X)

theorem p5MatChain_transpose {m n : Type*} [Fintype m] [Fintype n]
    (steps : List (ℝ × ℝ × ℝ)) (X : Matrix m n ℝ) :
    (p5MatChain steps X)ᵀ = p5MatChain steps Xᵀ := by
  induction steps generalizing X with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      rw [p5MatChain, p5MatChain]
      have h := ih (p5Mat a b c X)
      rw [h, p5Mat_transpose]


/-- **Шаг на `X·M`** (ядро матричной композиции Table 3): если `M` симметричен, то
`p5Mat a b c (X * M) = X * (M * P(a, b, c, M * Xᵀ * X * M))`, где
`P(a, b, c, K) = a·I + b·K + c·K²` — правый грамм-полином нового шага выражается через
`K' = M·(XᵀX)·M`; при `M = Q(K)` (полином от `K = XᵀX`) `K'` — снова полином от `K`
(степень ≤ 2·deg Q + 1), и `p5MatChain steps X = X·Q_steps(K)`. -/
theorem p5Mat_mul_symm_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) (X : Matrix m n ℝ) (M : Matrix n n ℝ) (hM : Mᵀ = M) :
    p5Mat a b c (X * M) =
      X * (M * (a • (1 : Matrix n n ℝ) + b • (M * (Xᵀ * X) * M)
        + c • ((M * (Xᵀ * X) * M) * (M * (Xᵀ * X) * M)))) := by
  have hK : (X * M)ᵀ * (X * M) = M * (Xᵀ * X) * M := by
    rw [Matrix.transpose_mul, hM]
    simp only [Matrix.mul_assoc]
  rw [p5Mat_eq_right_gram a b c (X * M), hK]
  -- (X*M) * (a + b K' + c K'²) = X * (M * (a + b K' + c K'²))
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]

/-- Композиция через правый грамм: `p5MatChain (a,b,c) :: rest X = p5MatChain rest (X * P(a,b,c,K))`. -/
theorem p5MatChain_cons_right_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) (rest : List (ℝ × ℝ × ℝ)) (X : Matrix m n ℝ) :
    p5MatChain ((a, b, c) :: rest) X =
      p5MatChain rest (X * (a • (1 : Matrix n n ℝ) + b • (Xᵀ * X)
        + c • ((Xᵀ * X) * (Xᵀ * X)))) := by
  show p5MatChain rest (p5Mat a b c X) = _
  rw [p5Mat_eq_right_gram a b c X]

/-- Симметричность правого грамм-полинома. -/
theorem right_gram_symm {n : Type*} [Fintype n] [DecidableEq n] (a b c : ℝ) (X : Matrix n n ℝ) :
    Matrix.transpose (a • (1 : Matrix n n ℝ) + b • (Xᵀ * X) + c • ((Xᵀ * X) * (Xᵀ * X))) =
      a • (1 : Matrix n n ℝ) + b • (Xᵀ * X) + c • ((Xᵀ * X) * (Xᵀ * X)) := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose]

open Polynomial in
/-- Правый грамм-многочлен шага: `P(a,b,c) = a + b·X + c·X²`. -/
noncomputable def stepPoly (t : ℝ × ℝ × ℝ) : Polynomial ℝ :=
  C t.1 + C t.2.1 * X + C t.2.2 * X ^ 2

open Polynomial in
/-- Правый грамм-многочлен цепочки: `Q [] = 1`,
`Q (h :: s) = P h * (Q s).comp (P h ^ 2 * X)` — после шага `h` правый грамм
`K₁ = M K M = P h(K)² K`, затем `s`. -/
noncomputable def chainPoly : List (ℝ × ℝ × ℝ) → Polynomial ℝ
  | [] => 1
  | h :: s => stepPoly h * (chainPoly s).comp (stepPoly h ^ 2 * X)

open Polynomial in
theorem aeval_stepPoly {n : Type*} [Fintype n] [DecidableEq n] (t : ℝ × ℝ × ℝ) (K : Matrix n n ℝ) :
    Polynomial.aeval K (stepPoly t) =
      t.1 • (1 : Matrix n n ℝ) + t.2.1 • K + t.2.2 • (K * K) := by
  simp [stepPoly, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    pow_succ, pow_zero, Algebra.algebraMap_eq_smul_one]

open Polynomial in
theorem aeval_symm {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) (hK : Kᵀ = K)
    (p : Polynomial ℝ) : (Polynomial.aeval K p)ᵀ = Polynomial.aeval K p := by
  have hKpow : ∀ k : ℕ, (K ^ k)ᵀ = K ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc (K ^ (k + 1))ᵀ = (K ^ k * K)ᵀ := by rw [pow_succ]
          _ = Kᵀ * (K ^ k)ᵀ := Matrix.transpose_mul _ _
          _ = K ^ k * K := by rw [hK, ih, ← pow_succ K k]; exact (pow_succ' K k).symm
          _ = K ^ (k + 1) := (pow_succ K k).symm
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Matrix.transpose_add, hp, hq]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.transpose_mul, hKpow,
        Matrix.transpose_smul, Matrix.smul_mul]
      simp [Matrix.mul_apply, Matrix.one_apply]

set_option maxHeartbeats 1000000 in
open Polynomial in
/-- **Цепочка = `X · Q(K)`**: `p5MatChain s X = X * aeval (XᵀX) (chainPoly s)` — матричная
композиция Table 3 сведена к одному многочлену `chainPoly s` от правого грамма. -/
theorem comm_sq {n : Type*} [Fintype n] [DecidableEq n] (K A : Matrix n n ℝ) (hA : A * K = K * A) :
    K * A * A = A ^ 2 * K := by
  rw [pow_two]
  calc K * A * A = (A * K) * A := by rw [← hA]
    _ = A * (K * A) := Matrix.mul_assoc A K A
    _ = A * (A * K) := by rw [hA]
    _ = (A * A) * K := (Matrix.mul_assoc A A K).symm

theorem aeval_comm {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval K p * K = K * Polynomial.aeval K p := by
  have hKpow : ∀ k : ℕ, K ^ k * K = K * K ^ k := fun k => by
    rw [← pow_succ K k, pow_succ' K k]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
      simp [Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hKpow n]

set_option maxHeartbeats 1000000 in
open Polynomial in
/-- **Цепочка = `X · Q(K)`**: `p5MatChain s X = X * aeval (XᵀX) (chainPoly s)` — матричная
композиция Table 3 сведена к одному многочлену `chainPoly s` от правого грамма. -/
theorem p5MatChain_eq_right_poly {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : List (ℝ × ℝ × ℝ)) (X : Matrix m n ℝ) :
    p5MatChain s X = X * Polynomial.aeval (Xᵀ * X) (chainPoly s) := by
  induction s generalizing X with
  | nil => simp [p5MatChain, chainPoly]
  | cons h rest ih =>
      rw [p5MatChain_cons_right_gram h.1 h.2.1 h.2.2 rest X]
      rw [← aeval_stepPoly h (Xᵀ * X), ih (X * Polynomial.aeval (Xᵀ * X) (stepPoly h))]
      have hsymm : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      have hMsymm := aeval_symm (Xᵀ * X) hsymm (stepPoly h)
      have hK : (X * Polynomial.aeval (Xᵀ * X) (stepPoly h))ᵀ *
          (X * Polynomial.aeval (Xᵀ * X) (stepPoly h)) =
          Polynomial.aeval (Xᵀ * X) (stepPoly h ^ 2 * Polynomial.X) := by
        rw [Matrix.transpose_mul, hMsymm, map_mul, map_pow, Polynomial.aeval_X]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Xᵀ X (Polynomial.aeval (Xᵀ * X) (stepPoly h)),
          ← Matrix.mul_assoc (Polynomial.aeval (Xᵀ * X) (stepPoly h)) (Xᵀ * X)
            (Polynomial.aeval (Xᵀ * X) (stepPoly h)),
          aeval_comm (Xᵀ * X) (stepPoly h)]
        have hA := aeval_comm (Xᵀ * X) (stepPoly h)
        exact comm_sq (Xᵀ * X) (Polynomial.aeval (Xᵀ * X) (stepPoly h)) hA
      simp only [chainPoly]
      rw [hK]
      conv_rhs => rw [map_mul, Polynomial.aeval_comp]
      rw [← Matrix.mul_assoc]

/-- Перенос правого грамма налево: `X · K^n = (K')^n · X`, `K = XᵀX`, `K' = XXᵀ`. -/
theorem mul_K_pow_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℝ) (k : ℕ) :
    X * (Xᵀ * X) ^ k = ((X * Xᵀ) ^ k) * X := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ← pow_succ]
      calc X * ((Xᵀ * X) ^ k * (Xᵀ * X)) = (X * (Xᵀ * X) ^ k) * (Xᵀ * X) :=
            (Matrix.mul_assoc X ((Xᵀ * X) ^ k) (Xᵀ * X)).symm
        _ = ((X * Xᵀ) ^ k * X) * (Xᵀ * X) := by rw [ih]
        _ = (X * Xᵀ) ^ k * (X * (Xᵀ * X)) := Matrix.mul_assoc ((X * Xᵀ) ^ k) X (Xᵀ * X)
        _ = (X * Xᵀ) ^ k * ((X * Xᵀ) * X) := by rw [(Matrix.mul_assoc X Xᵀ X).symm]
        _ = ((X * Xᵀ) ^ k * (X * Xᵀ)) * X := (Matrix.mul_assoc ((X * Xᵀ) ^ k) (X * Xᵀ) X).symm
        _ = (X * Xᵀ) ^ k * (X * Xᵀ) * X := by rfl
/-- `X · aeval K p = aeval K' p · X` — правая грамм-форма ⇔ левая. -/
theorem aeval_right_eq_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ)
    (p : Polynomial ℝ) :
    X * Polynomial.aeval (Xᵀ * X) p = Polynomial.aeval (X * Xᵀ) p * X := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
      rw [mul_K_pow_left X k]

open Polynomial in
/-- `stepPoly` на `σ²` равен `p5` на `σ`: `a + bσ² + cσ⁴ = p5 a b c σ`. -/
theorem stepPoly_eval (t : ℝ × ℝ × ℝ) (σ : ℝ) :
    σ * (stepPoly t).eval (σ ^ 2) = p5 t.1 t.2.1 t.2.2 σ := by
  simp [stepPoly, p5, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

open Polynomial in
/-- **Скалярный мост**: `σ · eval (σ²) (chainPoly s) = p5Chain s σ` — матричная цепочка на
сингулярном числе `σ` равна скалярной `p5Chain` (поэтому `Q(λ)² = p5Chain s √λ²/λ`). -/
theorem chainPoly_eval (s : List (ℝ × ℝ × ℝ)) (σ : ℝ) :
    σ * (chainPoly s).eval (σ ^ 2) = p5Chain s σ := by
  induction s generalizing σ with
  | nil => simp [p5Chain, chainPoly]
  | cons h rest ih =>
      obtain ⟨a, b, c⟩ := h
      simp only [p5Chain_cons, chainPoly, eval_mul, eval_comp, eval_pow, eval_X]
      rw [← mul_assoc, stepPoly_eval]
      have e : (stepPoly (a, b, c)).eval (σ ^ 2) ^ 2 * σ ^ 2 =
          (σ * (stepPoly (a, b, c)).eval (σ ^ 2)) ^ 2 := by ring
      rw [e, stepPoly_eval, ih]

end Hagi.Optimization.NewtonSchulzCompose

