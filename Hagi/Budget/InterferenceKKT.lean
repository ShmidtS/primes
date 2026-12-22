/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Budget.MarginalValueKKT

/-!
# InterferenceKKT — теневая цена при интерференции механизмов (мост II.2 × II.3)

Синтез V12 (п. II.2–II.3): наивный KKT по собственному забыванию проигрывает,
когда механизмы интерферируют (`naive_kkt_suboptimal_of_interf`). Здесь
интерференция встроена в закон теневой цены.

* `trueObjective_eq_sum` — истинная цель `Σ e_i(x_i) − Σ_j S_j x_j`
  (`S_j = interfSum I j`) — это сепарабельная задача с эффективной функцией
  `ẽ_i(x) = e_i(x) − S_i·x`;
* `RightDerivAt.sub_lin`, `LeftDerivAt.sub_lin` — линейный сдвиг переносит
  односторонние производные: `d̃_i = d_i − S_i`;
* `shadow_price_law_with_interference` — во внутреннем оптимуме истины
  `Σ (d_i − S_i) = λ·Σ c_i`, `λ = (d_k − S_k)/c_k`: интерференция входит в
  теневую цену как вычитаемое, наравне с собственной ценностью;
* `naive_price_gap` — если эталон `k` не интерферирует, наивный закон
  `Σ d_i = λ·Σ c_i` нарушается ровно на `Σ S_i ≥ 0`: наивная цена
  недооценивает потерю на суммарную интерференцию.

Тем самым `DesignOpt.shadow_price_sum_identity` (тривиальная арифметика)
заменяется содержательным законом, а планировщик бюджета обязан учитывать
`Σ_i I i j / c j` наравне с `d_j / c_j`.
-/


namespace Hagi.Budget.MarginalValueKKT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Линейный сдвиг `f ↦ f − S·x` сохраняет односторонние производные (со сдвигом `d ↦ d − S`). -/
theorem RightDerivAt.sub_lin (f : ℝ → ℝ) (a d S : ℝ) (h : RightDerivAt f a d) :
    RightDerivAt (fun x => f x - S * x) a (d - S) := by
  intro η ηpos
  obtain ⟨ε₀, hε₀, hf⟩ := h η ηpos
  refine ⟨ε₀, hε₀, fun ε hε hε₀ => ?_⟩
  have key : (fun x => f x - S * x) (a + ε) - (fun x => f x - S * x) a - ε * (d - S)
      = (f (a + ε) - f a - ε * d) := by simp only []; ring
  rw [key]
  exact hf ε hε hε₀
theorem LeftDerivAt.sub_lin (f : ℝ → ℝ) (a d S : ℝ) (h : LeftDerivAt f a d) :
    LeftDerivAt (fun x => f x - S * x) a (d - S) := by
  intro η ηpos
  obtain ⟨ε₀, hε₀, hf⟩ := h η ηpos
  refine ⟨ε₀, hε₀, fun ε hε hε₀ => ?_⟩
  have key : (fun x => f x - S * x) (a - ε) - (fun x => f x - S * x) a + ε * (d - S)
      = (f (a - ε) - f a + ε * d) := by simp only []; ring
  rw [key]
  exact hf ε hε hε₀
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section Interference
/-- Истинная цель с интерферением — сепарабельная задача с эффективной функцией
`ẽ_i(x) = e_i(x) − (Σ_k I k i)·x`. -/
theorem trueObjective_eq_sum (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (x : ι → ℝ) :
    trueObjective e I x = ∑ i, (e i (x i) - interfSum I i * x i) := by
  simp only [trueObjective, Finset.sum_sub_distrib]
/-- **Закон теневой цены с интерференцией (мост II.2 × II.3).** Во внутреннем
оптимуме истинной (несепарабельной) цели
`∑ (d_i − S_i) = λ·∑ c_i`, где `S_i = interfSum I i`, `λ = (d_k − S_k)/c_k`:
интерференция входит в теневую цену как вычитаемое — так же, как и
собственная маржинальная ценность. -/
theorem shadow_price_law_with_interference
    (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) (d : ι → ℝ) (k : ι)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) →
        trueObjective e I y ≤ trueObjective e I x)
    (hpos : ∀ i, 0 < x i)
    (hd : ∀ i, RightDerivAt (e i) (x i) (d i))
    (hdl : ∀ i, LeftDerivAt (e i) (x i) (d i)) :
    ∑ i, (d i - interfSum I i) = ((d k - interfSum I k) / c k) * ∑ i, c i := by
  have hmax' : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) →
      (∑ i, (e i (y i) - interfSum I i * y i)) ≤ ∑ i, (e i (x i) - interfSum I i * x i) := by
    intro y hy hcy
    rw [← trueObjective_eq_sum, ← trueObjective_eq_sum]
    exact hmax y hy hcy
  exact shadow_price_law_of_interior (fun i => fun t => e i t - interfSum I i * t) c B x
    (fun i => d i - interfSum I i) k hc hx hcost hmax' hpos
    (fun i => RightDerivAt.sub_lin (e i) (x i) (d i) (interfSum I i) (hd i))
    (fun i => LeftDerivAt.sub_lin (e i) (x i) (d i) (interfSum I i) (hdl i))
/-- **Следствие: наивная теневая цена завышена.** Если механизм `k` (эталон
теневой цены) не интерферирует (`S_k = 0`), то наивный закон `∑ d_i = λ·∑ c_i` с
`λ = d_k / c k` превращается в `∑ d_i − ∑ S_i = λ·∑ c_i`: сумма собственных
производных превышает бюджетную стоимость на `∑ S_i ≥ 0` — наивная цена
недооценивает потерю ровно на суммарную интерференцию. -/
theorem naive_price_gap (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (c : ι → ℝ) (B : ℝ) (x d : ι → ℝ) (k : ι)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) →
        trueObjective e I y ≤ trueObjective e I x)
    (hpos : ∀ i, 0 < x i)
    (hd : ∀ i, RightDerivAt (e i) (x i) (d i))
    (hdl : ∀ i, LeftDerivAt (e i) (x i) (d i))
    (hIk : interfSum I k = 0) (_hI : ∀ i, 0 ≤ interfSum I i) :
    ∑ i, d i = (d k / c k) * ∑ i, c i + ∑ i, interfSum I i := by
  have h := shadow_price_law_with_interference e I c B x d k hc hx hcost hmax hpos hd hdl
  rw [hIk, sub_zero] at h
  have hsum : ∑ i, (d i - interfSum I i) = ∑ i, d i - ∑ i, interfSum I i := by
    rw [Finset.sum_sub_distrib]
  rw [hsum] at h
  linarith


/-- **Интерференция сдвигает оптимум доли вниз.** Отдача `e` строго вогнута на `[0,1]` с
внутренним максимумом `x*`; интерференция вычитает `S·x` из цели (`trueObjective_eq_sum`).
Тогда оптимум `x_S` с интерференцией не выше `x*`: при `x_S > x*` цель в `x_S` не меньше цели в
`x*` даёт `S·(x_S − x*) ≤ e(x_S) − e(x*) ≤ 0`, т.е. `S = 0`, а тогда строгая вогнутость запрещает
два разных максимумов. Мост между `RepairShare.waterfill_rstar_closed` (без интерференции) и
`shadow_price_law_with_interference`: водонапорение применимо к `ẽ(x) = e(x) − S·x`, доли не больше. -/
theorem interference_lowers_argmax {e : ℝ → ℝ} {xstar xS S : ℝ}
    (hstrict : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Ioo a b,
      e c > e a + (e b - e a) * ((c - a) / (b - a)))
    (hxstar : 0 < xstar) (hxstar1 : xstar < 1)
    (hmax : ∀ y ∈ Set.Icc 0 1, e y ≤ e xstar)
    (hS : 0 ≤ S) (hxS : xS ∈ Set.Icc 0 1)
    (hmaxS : ∀ y ∈ Set.Icc 0 1, e y - S * y ≤ e xS - S * xS) :
    xS ≤ xstar := by
  by_contra h
  have hx : (0:ℝ) < xS - xstar := by linarith
  have hxS1 : xS ≤ 1 := hxS.2
  have hxstar1' : xstar ≤ 1 := hxstar1.le
  have hmid : xstar ∈ Set.Icc (0:ℝ) 1 := ⟨hxstar.le, hxstar1.le⟩
  have h1 : e xstar - S * xstar ≤ e xS - S * xS := hmaxS xstar hmid
  have h2 : e xS ≤ e xstar := hmax xS hxS
  have hprod : S * (xS - xstar) ≤ 0 := by nlinarith [mul_sub S xS xstar]
  have hnn : 0 ≤ S * (xS - xstar) := mul_nonneg hS hx.le
  have hS0 : S * (xS - xstar) = 0 := le_antisymm hprod hnn
  have hS0' : S = 0 := by
    rcases mul_eq_zero.mp hS0 with hz | hz
    · exact hz
    · exact absurd hz (by linarith)
  subst hS0'
  simp only [zero_mul, sub_zero] at h1
  have heq : e xS = e xstar := by linarith
  have hmid' : (xstar + xS) / 2 ∈ Set.Ioo xstar xS := by
    constructor
    · have : xstar < (xstar + xS) / 2 := by apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).2; nlinarith
      exact this
    · have : (xstar + xS) / 2 < xS := by apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).2; nlinarith
      exact this
  have hmidIcc : (xstar + xS) / 2 ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · have : 0 ≤ (xstar + xS) / 2 := div_nonneg (by linarith) (by norm_num)
      exact this
    · have : (xstar + xS) / 2 ≤ 1 := (div_le_one₀ (by norm_num : (0:ℝ) < 2)).2 (by nlinarith)
      exact this
  have hst := hstrict xstar hmid xS hxS _ hmid'
  have hfrac : ((xstar + xS) / 2 - xstar) / (xS - xstar) = 1 / 2 := by field_simp; ring
  rw [hfrac, heq] at hst
  have h4 : e ((xstar + xS) / 2) ≤ e xstar := hmax _ hmidIcc
  linarith


end Interference

section InterfOfGrad

/-- **Матрица интерференции по градиентам:** `I_ij = max(0, −cos(g_i, g_j))` — доля
конфликта между направлениями `i` и `j` (отчёт v10: ремонт памяти по измеренной
интерференции). -/
noncomputable def interfOfGrad {n : ℕ} {ι : Type*} (g : ι → Fin n → ℝ) (i j : ι) : ℝ :=
    max 0 (-(∑ a, g i a * g j a) / (Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2)))

theorem interfOfGrad_nonneg {n : ℕ} {ι : Type*} (g : ι → Fin n → ℝ) (i j : ι) :
    0 ≤ interfOfGrad g i j := le_max_left _ _

theorem interfOfGrad_symm {n : ℕ} {ι : Type*} (g : ι → Fin n → ℝ) (i j : ι) :
    interfOfGrad g i j = interfOfGrad g j i := by
  unfold interfOfGrad
  congr 1
  simp [mul_comm]

/-- **Диагональ свободна:** `I_ii = 0` при ненулевом градиенте (угол с самим собой нулевой). -/
theorem interfOfGrad_self_eq_zero {n : ℕ} {ι : Type*} (g : ι → Fin n → ℝ) (i : ι)
    (hg : ∑ a, g i a ^ 2 ≠ 0) : interfOfGrad g i i = 0 := by
  have hnn : 0 ≤ ∑ a, g i a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hpos : 0 < ∑ a, g i a ^ 2 := lt_of_le_of_ne hnn (Ne.symm hg)
  have hs : (0 : ℝ) < Real.sqrt (∑ a, g i a ^ 2) := Real.sqrt_pos.2 hpos
  unfold interfOfGrad
  rw [show (∑ a, g i a * g i a) = ∑ a, g i a ^ 2 by
      exact Finset.sum_congr rfl fun a _ => by ring]
  rw [show Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g i a ^ 2) = ∑ a, g i a ^ 2 by
      rw [Real.mul_self_sqrt hnn], neg_div, div_self (ne_of_gt hpos), max_eq_left (by linarith)]

/-- **Сумма интерференции ограничена числом направлений:** `∑_i I_ij ≤ card ι`
(каждое слагаемое ≤ 1 по Коши–Буняковскому). В `shadow_price_law_with_interference`
теневая цена `d_k − S_k` учитывает не более `card ι` конфликтов. -/
theorem interfOfGrad_le_one {n : ℕ} {ι : Type*} (g : ι → Fin n → ℝ) (i j : ι) :
    interfOfGrad g i j ≤ 1 := by
  have hni : 0 ≤ Real.sqrt (∑ a, g i a ^ 2) := Real.sqrt_nonneg _
  have hnj : 0 ≤ Real.sqrt (∑ a, g j a ^ 2) := Real.sqrt_nonneg _
  by_cases hz : Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2) = 0
  · unfold interfOfGrad
    rw [hz]
    simp
  · have hnn : 0 < Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2) := lt_of_le_of_ne
      (mul_nonneg hni hnj) (Ne.symm hz)
    have hi : Real.sqrt (∑ a, g i a ^ 2) ^ 2 = ∑ a, g i a ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg (g i a))
    have hj : Real.sqrt (∑ a, g j a ^ 2) ^ 2 = ∑ a, g j a ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg (g j a))
    have hsq : (∑ a, g i a * g j a) ^ 2
        ≤ (∑ a, g i a ^ 2) * (∑ a, g j a ^ 2) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => g i a) (fun a => g j a)
      simpa [sq] using this
    have hprod : (∑ a, g i a ^ 2) * (∑ a, g j a ^ 2)
        = (Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2)) ^ 2 := by
      rw [mul_pow, hi, hj]
    have habs : |∑ a, g i a * g j a|
        ≤ Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2) :=
      (sq_le_sq₀ (abs_nonneg _) hnn.le).mp (by rw [← hprod, sq_abs]; exact hsq)
    have hcs : (∑ a, g i a * g j a)
        ≤ Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2) := (abs_le.1 habs).2
    have hcs' : -(Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2))
        ≤ ∑ a, g i a * g j a := (abs_le.1 habs).1
    have h1 : (∑ a, g i a * g j a) / (Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2)) ≤ 1 :=
      (div_le_one hnn).2 (by linarith [hcs])
    have h2 : -1 ≤ (∑ a, g i a * g j a) / (Real.sqrt (∑ a, g i a ^ 2) * Real.sqrt (∑ a, g j a ^ 2)) :=
      (le_div_iff₀ hnn).2 (by rw [neg_one_mul]; exact hcs')
    unfold interfOfGrad
    rw [neg_div]
    exact max_le (by linarith) (by linarith [h2])

/-- **Сумма интерференции ограничена числом направлений:** `∑_i I_ij ≤ card ι`. В
`shadow_price_law_with_interference` теневая цена `d_k − S_k` учитывает не более
`card ι` конфликтов. -/
theorem interfOfGrad_sum_le_card {n : ℕ} {ι : Type*} [Fintype ι] (g : ι → Fin n → ℝ) (j : ι) :
    Hagi.Budget.MarginalValueKKT.interfSum (interfOfGrad g) j ≤ Fintype.card ι := by
  unfold Hagi.Budget.MarginalValueKKT.interfSum
  calc ∑ i, interfOfGrad g i j ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => interfOfGrad_le_one g i j
    _ = Fintype.card ι := by simp

end InterfOfGrad
/-- **Билинейная (парная) цель интерференции:** `Σ e_i(x_i) − Σ_i Σ_j I_ij·x_i·x_j` —
интерференция механизма `i` на `j` пропорциональна обеим долям. -/
noncomputable def pairObjective (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, e i (x i) - ∑ i, ∑ j, I i j * x i * x j

omit [DecidableEq ι] in
/-- **Rank-one интерференция `I_ij = c_i·w_j`:** билинейная цель —
`Σ e_i(x_i) − (Σ_i c_i x_i)·(Σ_j w_j x_j)`; линейная `trueObjective` совпадает с ней только
при `Σ c_i x_i = Σ c_i`, вообще же `trueObjective` — касательная модель. -/
theorem pairObjective_rank_one (e : ι → ℝ → ℝ) (c w x : ι → ℝ) :
    pairObjective e (fun i j => c i * w j) x
      = (∑ i, e i (x i)) - (∑ i, c i * x i) * (∑ j, w j * x j) := by
  have h : (∑ i, ∑ j, c i * w j * x i * x j)
      = (∑ i, c i * x i) * (∑ j, w j * x j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  show (∑ i, e i (x i)) - (∑ i, ∑ j, c i * w j * x i * x j) = _
  rw [h]

omit [DecidableEq ι] in
/-- **Стягивание перекрёстного члена:** `Σ_j (Σ_i I_ij y_i)·δ_j = Σ_i Σ_j I_ij y_i δ_j`. -/
theorem cross_term_pull (I : ι → ι → ℝ) (y δ : ι → ℝ) :
    (∑ j, (∑ i, I i j * y i) * δ j) = (∑ i, ∑ j, I i j * y i * δ j) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
/-- **Касательная модель.** В точке `y + δ` билинейная цель равна цели с линейной
интерференцией `S_j(y) = Σ_i I_ij y_i` (действующей и на `y_j`, и на `δ_j`), минус
перекрёстный член `Σ I_ij δ_i y_j` и квадратичную поправку `Σ I_ij δ_i δ_j`. Итак,
`trueObjective` (линейная по `x` с `S_j = Σ_i I_ij`) — первая производная парной цели по `x`
при `I`-весах, зафиксированных в `y`, а не «истинная несепарабельная» цель. -/
theorem pairObjective_tangent (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (y δ : ι → ℝ) :
    pairObjective e I (fun i => y i + δ i)
      = (∑ i, e i (y i + δ i)) - ∑ j, (∑ i, I i j * y i) * (y j + δ j)
        - (∑ i, ∑ j, I i j * δ i * y j) - (∑ i, ∑ j, I i j * δ i * δ j) := by
  have hpull : (∑ j, (∑ i, I i j * y i) * (y j + δ j))
      = (∑ i, ∑ j, I i j * y i * y j) + (∑ i, ∑ j, I i j * y i * δ j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [cross_term_pull I y y, cross_term_pull I y δ]
  simp only [pairObjective]
  have h : (∑ i, ∑ j, I i j * (y i + δ i) * (y j + δ j))
      = (∑ i, ∑ j, I i j * y i * y j) + (∑ i, ∑ j, I i j * y i * δ j)
        + (∑ i, ∑ j, I i j * δ i * y j) + (∑ i, ∑ j, I i j * δ i * δ j) := by
    have hp : ∀ i j, I i j * (y i + δ i) * (y j + δ j)
        = I i j * y i * y j + I i j * y i * δ j + I i j * δ i * y j + I i j * δ i * δ j := by
      intro i j; ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hp i j]
    simp only [Finset.sum_add_distrib]
  rw [h, hpull]
  ring

end Hagi.Budget.MarginalValueKKT
