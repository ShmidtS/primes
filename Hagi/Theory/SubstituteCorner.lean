import Mathlib.Tactic

/-!
# SubstituteCorner — субституты и угловое решение: что доказано, а что нет

Измеренное замещение «память или ширина» (`docs/THEORY-BOOK.md` `P2-325`, `P2-326`) подводило
к гипотезе: **если полезность `V(i,j)` субмодулярна (субституты), оптимум на бюджетной прямой
лежит в углу, то есть «не покупать оба»**. Здесь эта гипотеза **опровергнута** и найдено
настоящее условие.

* `diag_convex_max_endpoint` — **достаточное условие**: если диагональная последовательность
  `i ↦ V(i, K−i)` **выпукла** (разности неубывающие), её максимум на `[0,K]` — в углу;
* `submodular_not_corner` — **контрпример**: аддитивная `V(i,j) = f(i) + f(j)` с вогнутой `f`
  субмодулярна (даже модулярна), но на `i + j = 2` внутренняя точка `(1,1)` строго лучше обоих
  углов.

Практический смысл: условие «субституты» **не даёт** углового оптимума; проверять надо
**выпуклость диагонали** (вторые разности), а не знак перекрёстной разности. Замеры `P2-325`
сравнивали **два угла** между собой и внутренние смеси не тестировали — то есть угловое
решение было гипотезой, а не наблюдением.
-/


namespace Hagi.Theory.SubstituteCorner

/-- Субмодулярность: перекрёстная разность не положительна (субституты). -/
def Submodular (V : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, V i j + V (i + 1) (j + 1) ≤ V (i + 1) j + V i (j + 1)

/-- Разность по первой оси. -/
def d (a : ℕ → ℝ) (i : ℕ) : ℝ := a (i + 1) - a i

/-- Выпуклость последовательности: разности неубывающие. -/
def ConvexSeq (a : ℕ → ℝ) : Prop := ∀ i, d a i ≤ d a (i + 1)

lemma d_mono {a : ℕ → ℝ} (hc : ConvexSeq a) {i j : ℕ} (h : i ≤ j) : d a i ≤ d a j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans ih (hc n)

lemma mono_of_diff_nonneg (a : ℕ → ℝ) {i K : ℕ} (h : i ≤ K)
    (hd : ∀ j, i ≤ j → j < K → 0 ≤ d a j) : a i ≤ a K := by
  induction K, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      have h1 : a i ≤ a n := ih (fun j hj hjn => hd j hj (by omega))
      have h2 : 0 ≤ d a n := hd n hn (by omega)
      simp only [d] at h2
      linarith

lemma anti_of_diff_nonpos (a : ℕ → ℝ) {i K : ℕ} (h : K ≤ i)
    (hd : ∀ j, K ≤ j → j < i → d a j ≤ 0) : a i ≤ a K := by
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      have h1 : a n ≤ a K := ih (fun j hj hjn => hd j hj (by omega))
      have h2 : d a n ≤ 0 := hd n hn (by omega)
      simp only [d] at h2
      linarith

/-- **Угол: достаточное условие.** Если диагональная последовательность выпукла
    (разности неубывающие), её максимум на `[0,K]` достигается в углу. -/
theorem diag_convex_max_endpoint (a : ℕ → ℝ) (hc : ConvexSeq a) (K i : ℕ) (h : i ≤ K) :
    a i ≤ max (a 0) (a K) := by
  by_cases hpos : 0 ≤ d a i
  · have hd : ∀ j, i ≤ j → j < K → 0 ≤ d a j := fun j hj _ => le_trans hpos (d_mono hc hj)
    exact le_trans (mono_of_diff_nonneg a h hd) (le_max_right _ _)
  · have hneg : d a i < 0 := not_le.mp hpos
    have hd : ∀ j, 0 ≤ j → j < i → d a j ≤ 0 := fun j _ hji =>
      le_trans (d_mono hc (le_of_lt hji)) (le_of_lt hneg)
    exact le_trans (anti_of_diff_nonpos a (Nat.zero_le i) hd) (le_max_left _ _)

/-- `f`: `0 → 0`, `1 → 1`, `2 → 0`, дальше `0` — вогнутая на своём носителе. -/
def fEx : ℕ → ℝ := fun k => if k = 1 then 1 else 0

/-- Аддитивная (модулярная) полезность: `V(i,j) = f i + f j`. -/
def VEx : ℕ → ℕ → ℝ := fun i j => fEx i + fEx j

theorem VEx_submodular : Submodular VEx := by
  intro i j; simp only [VEx]; ring_nf; exact le_rfl

/-- **Субмодулярности НЕДОСТАТОЧНО для угла.** `VEx` модулярна (тем более субмодулярна),
    но на бюджетной прямой `i + j = 2` внутренняя точка `(1,1)` строго лучше обоих углов. -/
theorem submodular_not_corner :
    Submodular VEx ∧ VEx 0 2 < VEx 1 1 ∧ VEx 2 0 < VEx 1 1 := by
  refine ⟨VEx_submodular, ?_, ?_⟩ <;> simp only [VEx, fEx] <;> norm_num

end Hagi.Theory.SubstituteCorner
