/-
  `Hagi/Core/PovmGram.lean` — закон `√d` для НЕ-коммутирующего POVM.

  `P2-311` (осевой POVM) и `P2-357` (коммутирующий POVM) давали границу `d` в
  предположении, что `A_k` одновременно диагонализуемы. Здесь граница снята:
  любой POVM в грамовой форме `A_k = Σ_α v_α v_αᵀ` (`Σ_k A_k = I`) даёт
  `(Σ_k ‖A_k u‖)² ≤ d·‖u‖²`.

  Ключ — две Коши–Буняковские без спектральной теории:
  `‖A_k u‖ ≤ √(tr A_k)·√(⟨u, A_k u⟩)` (канальная оценка, `gram_channel`), затем
  `Σ_k √(tr A_k)√(⟨u,A_k u⟩) ≤ √(Σ_k tr A_k)·√(Σ_k ⟨u,A_k u⟩) = √d·‖u‖`.

  Внимание (измерено `P2-358`): граница требует `Σ_k A_k = I` ТОЧНО. Ненормированный
  набор (`|Σ A_k − I| ≤ 0.15`) даёт `Σ‖A_k u‖ = 1.4767` при `d = 2` — это
  не контрпример, а неправильно собранный POVM.
-/
import Mathlib.Tactic

open scoped BigOperators

namespace Hagi.Core



def sqn {d : Type*} [Fintype d] (x : d → ℝ) : ℝ := ∑ i, (x i) ^ 2

theorem cs_row_norm_sq {d ι : Type*} [Fintype d] [Fintype ι] (c : ι → ℝ) (w : ι → d → ℝ) :
    sqn (fun j => ∑ a, c a * w a j) ≤ (∑ a, c a ^ 2) * (∑ a, sqn (w a)) := by
  have h1 : ∀ j, (∑ a, c a * w a j) ^ 2 ≤ (∑ a, c a ^ 2) * (∑ a, (w a j) ^ 2) :=
    fun j => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc sqn (fun j => ∑ a, c a * w a j)
      = ∑ j, (∑ a, c a * w a j) ^ 2 := rfl
    _ ≤ ∑ j, (∑ a, c a ^ 2) * (∑ a, (w a j) ^ 2) := Finset.sum_le_sum fun j _ => h1 j
    _ = (∑ a, c a ^ 2) * (∑ j, ∑ a, (w a j) ^ 2) := by
        rw [Finset.mul_sum]
    _ = (∑ a, c a ^ 2) * (∑ a, ∑ j, (w a j) ^ 2) := by rw [Finset.sum_comm]
    _ = (∑ a, c a ^ 2) * (∑ a, sqn (w a)) := rfl

/-- Канальная оценка. -/
theorem gram_channel {d κ α : Type*} [Fintype d] [Fintype α]
    (v : κ → α → d → ℝ) (u : d → ℝ) (k : κ) :
    sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i))
      ≤ (∑ a, (∑ i, v k a i * u i) ^ 2) * (∑ a, sqn (v k a)) := by
  have h := cs_row_norm_sq (fun a => ∑ i, v k a i * u i) (v k)
  calc sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i))
      = sqn (fun j => ∑ a, (∑ i, v k a i * u i) * v k a j) := by
        congr 1; funext j; refine Finset.sum_congr rfl fun a _ => ?_; ring
    _ ≤ _ := h

/-- Сумма квадратов по каналам равна `‖u‖²` при `Σ_k Σ_a v_a v_aᵀ = I`. -/
theorem gram_sum_P {d κ α : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [Fintype α]
    (v : κ → α → d → ℝ)
    (hI : ∀ i j : d, ∑ k, ∑ a, v k a i * v k a j = if i = j then (1 : ℝ) else 0)
    (u : d → ℝ) :
    ∑ k, ∑ a, (∑ i, v k a i * u i) ^ 2 = sqn u := by
  have key : ∀ k a, (∑ i, v k a i * u i) ^ 2
      = ∑ i, ∑ j, (v k a i * v k a j) * (u i * u j) := by
    intro k a
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [key]
  set f : κ → α → d → d → ℝ := fun k a i j => (v k a i * v k a j) * (u i * u j) with hf
  have hperm : (∑ k, ∑ a, ∑ i, ∑ j, f k a i j) = ∑ i, ∑ j, ∑ k, ∑ a, f k a i j := by
    calc ∑ k, ∑ a, ∑ i, ∑ j, f k a i j
        = ∑ a, ∑ k, ∑ i, ∑ j, f k a i j := Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ k, f k a i j := by
          refine Finset.sum_congr rfl fun a _ => ?_
          calc ∑ k, ∑ i, ∑ j, f k a i j
              = ∑ i, ∑ k, ∑ j, f k a i j := Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ k, f k a i j := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ k, f k a i j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ k, f k a i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ a, f k a i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hperm]
  -- факторизация по k,a
  have hfac : ∀ i j : d, (∑ k, ∑ a, f k a i j)
      = (∑ k, ∑ a, v k a i * v k a j) * (u i * u j) := by
    intro i j
    simp only [hf]
    have h1 : ∀ k, (∑ a, (v k a i * v k a j) * (u i * u j))
        = (∑ a, v k a i * v k a j) * (u i * u j) := fun k =>
      (Finset.sum_mul Finset.univ (fun a => v k a i * v k a j) (u i * u j)).symm
    rw [Finset.sum_congr rfl fun k _ => h1 k]
    exact (Finset.sum_mul Finset.univ (fun k => ∑ a, v k a i * v k a j) (u i * u j)).symm
  simp_rw [hfac, hI]
  -- осталось: Σ i Σ j (if i=j then 1 else 0) * (u i * u j) = Σ i (u i)^2
  have hfin : ∀ i : d, (∑ j, (if i = j then (1 : ℝ) else 0) * (u i * u j)) = (u i) ^ 2 := by
    intro i
    have step : ∀ j : d, (if i = j then (1 : ℝ) else 0) * (u i * u j)
        = if i = j then (u i * u j) else 0 := by
      intro j
      split_ifs with h <;> simp
    simp_rw [step]
    rw [Finset.sum_ite_eq]
    simp [sq]
  simp_rw [hfin]
  rfl

/-- **Не-коммутирующий закон `√d` (грамова форма).** Если `Σ_k Σ_a v_{ka} v_{ka}ᵀ = I`
    (то есть `A_k = Σ_a v_{ka} v_{ka}ᵀ` — произвольный POVM в грамовом виде), то
    `(Σ_k ‖A_k u‖)² ≤ d · ‖u‖²`. Это ядро границы `‖Σ_k A_k v_k‖² ≤ d`. -/
theorem gram_povm_sum_norms_le {d κ α : Type*} [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype α]
    (v : κ → α → d → ℝ)
    (hI : ∀ i j : d, ∑ k, ∑ a, v k a i * v k a j = if i = j then (1 : ℝ) else 0)
    (u : d → ℝ) :
    (∑ k, Real.sqrt (sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i)))) ^ 2
      ≤ Fintype.card d * sqn u := by
  set P : κ → ℝ := fun k => ∑ a, (∑ i, v k a i * u i) ^ 2 with hP
  set T : κ → ℝ := fun k => ∑ a, sqn (v k a) with hT
  have hPnn : ∀ k, 0 ≤ P k := fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hTnn : ∀ k, 0 ≤ T k := fun k =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  -- канальная оценка + корень
  have hch : ∀ k, Real.sqrt (sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i)))
      ≤ Real.sqrt (T k) * Real.sqrt (P k) := by
    intro k
    have h1 := gram_channel v u k
    calc Real.sqrt (sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i)))
        ≤ Real.sqrt (P k * T k) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (T k) * Real.sqrt (P k) := by
          rw [Real.sqrt_mul (hPnn k), mul_comm]
  -- сумма по каналам: Коши–Буняковский
  have hsum_le : (∑ k, Real.sqrt (sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i))))
      ≤ ∑ k, Real.sqrt (T k) * Real.sqrt (P k) :=
    Finset.sum_le_sum fun k _ => hch k
  have hCS : (∑ k, Real.sqrt (T k) * Real.sqrt (P k)) ^ 2
      ≤ (∑ k, T k) * (∑ k, P k) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ)
      (fun k => Real.sqrt (T k)) (fun k => Real.sqrt (P k))
    have e1 : ∀ k, (Real.sqrt (T k)) ^ 2 = T k := fun k => Real.sq_sqrt (hTnn k)
    have e2 : ∀ k, (Real.sqrt (P k)) ^ 2 = P k := fun k => Real.sq_sqrt (hPnn k)
    simpa only [e1, e2] using h
  have hcard : ∑ k, T k = Fintype.card d := by
    have hre : ∑ k, ∑ a, ∑ i : d, (v k a i) ^ 2 = ∑ i : d, ∑ k, ∑ a, (v k a i) ^ 2 := by
      calc ∑ k, ∑ a, ∑ i : d, (v k a i) ^ 2
          = ∑ a, ∑ k, ∑ i : d, (v k a i) ^ 2 := Finset.sum_comm
        _ = ∑ a, ∑ i : d, ∑ k, (v k a i) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : d, ∑ a, ∑ k, (v k a i) ^ 2 := Finset.sum_comm
        _ = ∑ i : d, ∑ k, ∑ a, (v k a i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    calc ∑ k, T k = ∑ k, ∑ a, ∑ i : d, (v k a i) ^ 2 := rfl
      _ = ∑ i : d, ∑ k, ∑ a, (v k a i) ^ 2 := hre
      _ = ∑ i : d, ∑ k, ∑ a, v k a i * v k a i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            exact Finset.sum_congr rfl fun a _ => (sq _)
      _ = ∑ i : d, (if i = i then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ => hI i i
      _ = Fintype.card d := by simp
  have hPs : ∑ k, P k = sqn u := by
    simp only [hP]; exact gram_sum_P v hI u
  calc (∑ k, Real.sqrt (sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i)))) ^ 2
      ≤ (∑ k, Real.sqrt (T k) * Real.sqrt (P k)) ^ 2 := by
        have h0 : 0 ≤ ∑ k, Real.sqrt (sqn (fun j => ∑ a, v k a j * (∑ i, v k a i * u i))) :=
          Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
        have hB : 0 ≤ ∑ k, Real.sqrt (T k) * Real.sqrt (P k) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith [hsum_le, h0, hB]
    _ ≤ (∑ k, T k) * (∑ k, P k) := hCS
    _ = Fintype.card d * sqn u := by rw [hcard, hPs]

/-- Скалярная Коши–Буняковская: `Σ x y ≤ √(Σx²)·√(Σy²)`. -/
theorem dot_le_sqrt {n : Type*} [Fintype n] (x y : n → ℝ) :
    (∑ i, x i * y i) ≤ Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2) := by
  have hA : 0 ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ) x y
  have hsq : ((∑ i, x i * y i)) ^ 2
      ≤ (Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact h
  have hC : 0 ≤ Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 := abs_le_of_sq_le_sq hsq hC
  exact le_trans (le_abs_self _) h2

/-- **Симметрия грамова оператора**: `⟨A_k x, y⟩ = ⟨x, A_k y⟩`, где
    `(A_k x) j = Σ a, v k a j * (Σ i, v k a i * x i)`. -/
theorem gram_symm {d κ α : Type*} [Fintype d] [Fintype α]
    (v : κ → α → d → ℝ) (k : κ) (x y : d → ℝ) :
    (∑ j, (∑ a, v k a j * (∑ i, v k a i * x i)) * y j)
      = ∑ i, x i * (∑ a, v k a i * (∑ j, v k a j * y j)) := by
  have hL : (∑ j, (∑ a, v k a j * (∑ i, v k a i * x i)) * y j)
      = ∑ j, ∑ a, ∑ i, x i * (v k a i * (v k a j * y j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hh : (∑ i, v k a i * x i) * (v k a j * y j)
        = ∑ i, x i * (v k a i * (v k a j * y j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    calc (v k a j * (∑ i, v k a i * x i)) * y j
        = (∑ i, v k a i * x i) * (v k a j * y j) := by ring
      _ = ∑ i, x i * (v k a i * (v k a j * y j)) := hh
  have hR : (∑ i, x i * (∑ a, v k a i * (∑ j, v k a j * y j)))
      = ∑ i, ∑ a, ∑ j, x i * (v k a i * (v k a j * y j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL, hR]
  -- перестановка j,a,i -> i,a,j
  calc ∑ j, ∑ a, ∑ i, x i * (v k a i * (v k a j * y j))
      = ∑ a, ∑ j, ∑ i, x i * (v k a i * (v k a j * y j)) := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, x i * (v k a i * (v k a j * y j)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, x i * (v k a i * (v k a j * y j)) := Finset.sum_comm

/-- **Амплитудный закон `√d` для любого POVM (грамова форма).**
    Если `Σ_k A_k = I` (`A_k x = Σ_a v_ka ⟨v_ka, x⟩`) и `‖w_k‖ ≤ 1`, то
    `‖Σ_k A_k w_k‖² ≤ d`. Это и есть нужная коду оценка: сумма матричных каналов
    усиливает вектор значения не более чем в `√d` раз. -/
theorem gram_povm_amplify_sq_le_card {d κ α : Type*} [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype α]
    (v : κ → α → d → ℝ)
    (hI : ∀ i j : d, ∑ k, ∑ a, v k a i * v k a j = if i = j then (1 : ℝ) else 0)
    (w : κ → d → ℝ) (hw : ∀ k, sqn (w k) ≤ 1) :
    sqn (fun j => ∑ k, ∑ a, v k a j * (∑ i, v k a i * w k i)) ≤ Fintype.card d := by
  set Op : κ → (d → ℝ) → d → ℝ :=
    fun k x j => ∑ a, v k a j * (∑ i, v k a i * x i) with hOp
  set W : d → ℝ := fun j => ∑ k, Op k (w k) j with hW
  -- шаг 1: sqn W = Σ_k Σ_j (Op k (w k)) j * W j
  have hWj : ∀ j, W j = ∑ k, Op k (w k) j := fun j => rfl
  have hstep1 : sqn W = ∑ k, ∑ j, Op k (w k) j * W j := by
    have hA : sqn W = ∑ j, W j * W j := Finset.sum_congr rfl fun j _ => sq (W j)
    have hB : ∑ j, W j * W j = ∑ j, W j * (∑ k, Op k (w k) j) :=
      Finset.sum_congr rfl fun j _ => by rw [hWj j]
    have hC : ∑ j, W j * (∑ k, Op k (w k) j)
        = ∑ j, ∑ k, W j * Op k (w k) j :=
      Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have hD : ∑ j, ∑ k, W j * Op k (w k) j
        = ∑ k, ∑ j, W j * Op k (w k) j := Finset.sum_comm
    have hE : ∑ k, ∑ j, W j * Op k (w k) j
        = ∑ k, ∑ j, Op k (w k) j * W j :=
      Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun j _ => mul_comm (W j) (Op k (w k) j)
    calc sqn W = ∑ j, W j * W j := hA
      _ = ∑ j, W j * (∑ k, Op k (w k) j) := hB
      _ = ∑ j, ∑ k, W j * Op k (w k) j := hC
      _ = ∑ k, ∑ j, W j * Op k (w k) j := hD
      _ = ∑ k, ∑ j, Op k (w k) j * W j := hE
  -- шаг 2: симметрия
  have hstep2 : ∀ k, (∑ j, Op k (w k) j * W j) = ∑ i, w k i * Op k W i := by
    intro k
    have h := gram_symm v k (w k) W
    simpa [hOp, mul_comm] using h
  -- шаг 3: C-S по координатам, шаг 4: ‖w k‖ ≤ 1
  have hstep34 : ∀ k, ∑ i, w k i * Op k W i
      ≤ Real.sqrt (sqn (Op k W)) := by
    intro k
    have h1 := dot_le_sqrt (w k) (Op k W)
    have h2 : Real.sqrt (sqn (w k)) ≤ 1 := by
      have := Real.sqrt_le_sqrt (hw k)
      rwa [Real.sqrt_one] at this
    have h3 : Real.sqrt (sqn (w k)) * Real.sqrt (sqn (Op k W))
        ≤ 1 * Real.sqrt (sqn (Op k W)) :=
      mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    calc ∑ i, w k i * Op k W i
        ≤ Real.sqrt (sqn (w k)) * Real.sqrt (sqn (Op k W)) := h1
      _ ≤ Real.sqrt (sqn (Op k W)) := by linarith
  -- шаг 5: сумма по каналам
  have hstep5 : ∑ k, Real.sqrt (sqn (Op k W)) ≤ Real.sqrt (Fintype.card d * sqn W) := by
    have h := gram_povm_sum_norms_le v hI W
    have hnn : 0 ≤ ∑ k, Real.sqrt (sqn (Op k W)) :=
      Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    have hsq : (∑ k, Real.sqrt (sqn (Op k W))) ^ 2 ≤ Fintype.card d * sqn W := by
      simpa [hOp] using h
    have hc : 0 ≤ Fintype.card d * sqn W := by
      have : 0 ≤ sqn W := Finset.sum_nonneg fun i _ => sq_nonneg _
      positivity
    have hsq' : (∑ k, Real.sqrt (sqn (Op k W))) ^ 2
        ≤ (Real.sqrt (Fintype.card d * sqn W)) ^ 2 := by
      rw [Real.sq_sqrt hc]; exact hsq
    have := abs_le_of_sq_le_sq hsq' (Real.sqrt_nonneg (Fintype.card d * sqn W))
    exact le_trans (le_abs_self _) this
  -- шаг 6: заключение
  have hmain : sqn W ≤ Real.sqrt (Fintype.card d * sqn W) := by
    calc sqn W = ∑ k, ∑ j, Op k (w k) j * W j := hstep1
      _ = ∑ k, ∑ i, w k i * Op k W i := Finset.sum_congr rfl fun k _ => hstep2 k
      _ ≤ ∑ k, Real.sqrt (sqn (Op k W)) := Finset.sum_le_sum fun k _ => hstep34 k
      _ ≤ Real.sqrt (Fintype.card d * sqn W) := hstep5
  have ht : 0 ≤ sqn W := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases h0 : sqn W = 0
  · rw [h0]; exact Nat.cast_nonneg _
  · have hpos : 0 < sqn W := lt_of_le_of_ne ht (Ne.symm h0)
    have hc : 0 ≤ Fintype.card d * sqn W := by positivity
    have hsq : (sqn W) ^ 2 ≤ Fintype.card d * sqn W := by
      have := Real.sq_sqrt hc
      nlinarith [hmain]
    nlinarith


/-- **GQA-обобщение: `R` голов запроса, каждая со своим POVM, действующим на общие
    векторы значения.** Суммарный (конкатенированный по головам) выход имеет
    `‖·‖² ≤ card σ · d`; для `2:1-GQA` (`card σ = 2`) это `√(2d)` — деление голов
    запроса на группу не меняет границу на голову и не улучшает её. -/
theorem gram_povm_heads_amplify_sq_le_card {d σ κ α : Type*} [Fintype d] [DecidableEq d]
    [Fintype σ] [Fintype κ] [Fintype α]
    (v : σ → κ → α → d → ℝ)
    (hI : ∀ h : σ, ∀ i j : d, ∑ k, ∑ a, v h k a i * v h k a j = if i = j then (1 : ℝ) else 0)
    (w : σ → κ → d → ℝ) (hw : ∀ h k, sqn (w h k) ≤ 1) :
    ∑ h : σ, ∑ j : d, (∑ k, ∑ a, v h k a j * (∑ i, v h k a i * w h k i)) ^ 2
      ≤ Fintype.card σ * Fintype.card d := by
  have hper : ∀ h : σ, ∑ j : d, (∑ k, ∑ a, v h k a j * (∑ i, v h k a i * w h k i)) ^ 2
      ≤ Fintype.card d :=
    fun h => gram_povm_amplify_sq_le_card (v h) (hI h) (w h) (hw h)
  calc ∑ h : σ, ∑ j : d, (∑ k, ∑ a, v h k a j * (∑ i, v h k a i * w h k i)) ^ 2
      ≤ ∑ h : σ, (Fintype.card d : ℝ) := Finset.sum_le_sum fun h _ => hper h
    _ = Fintype.card σ * Fintype.card d := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Hagi.Core
