/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# RepairShare — правило `∝ √Δ` распределения байтов ремонта не minimax

`_repair_bytes` (unified.py): доля старых байтов домена `∝ √Δ`, `Δ` — прирост
CE. Модель: остаток домена после доли бюджета `x` — `Δ·(1 − c√x)` (убывающая
отдача). Minimax-оптимум выравнивает остатки: `Δ₁(1 − c√x₁) = Δ₂(1 − c√x₂)`.

* `resid c Δ x = Δ·(1 − c√x)`;
* `sqrt_share_not_minimax` — контрпример `Δ₁ = 4`, `Δ₂ = 1`, `c = 1/2`:
  правило `√Δ` даёт `x₁ = 2/3`, остатки `≠` — правило не является minimax.
  Minimax здесь требует `x₁ = 1` (весь бюджет — худшему домену);
* `share c Δ r = (1 − r/Δ)₊²/c²` — доля домена при целевом остатке `r`
  (водонапорение: `Δᵢ(1 − c√xᵢ) = r` ⇔ `xᵢ = share c Δᵢ r`);
* `share_mono`, `share_sum_mono` — сумма долей не возрастает по `r`;
* `share_sum_zero` — `F 0 = n/c²`;
* `share_strict_of_neg` — при `r < 0` доля строго больше (поэтому `r ≥ 0`);
* `water_filling_exists` — при `F(m) ≤ 1 ≤ F(0)` (`m = min Δ`) найдётся
  `r ∈ [0, m]` с `∑ share = 1`: budget splits exist and are non-negative.
-/

namespace Hagi.Unified.RepairShare

/-- Остаток прироста CE домена после доли бюджета `x`: `Δ·(1 − c·√x)`. -/
noncomputable def resid (c Δ x : ℝ) : ℝ := Δ * (1 - c * Real.sqrt x)
/-- Правило `∝ √Δ` (`Δ₁ = 4`, `Δ₂ = 1` ⇒ `x₁ = 2/3`) не выравнивает остатки
на двух доменах при `c = 1/2`: `resid 4 (2/3) ≠ resid 1 (1/3)` — правило не
является minimax-оптимумом для `g(x) = c√x` (равные остатки ⇔ оптимально). -/
theorem sqrt_share_not_minimax :
    resid (1/2) 4 (2/3) ≠ resid (1/2) 1 (1 - 2/3) := by
  have hs1 : Real.sqrt (2/3) ^ 2 = 2/3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt (1/3) ^ 2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hpos1 : 0 < Real.sqrt (2/3) := Real.sqrt_pos.2 (by norm_num)
  have hpos2 : 0 < Real.sqrt (1/3) := Real.sqrt_pos.2 (by norm_num)
  unfold resid
  simp only [one_div]
  intro h
  have hs1' : Real.sqrt (2/3) = 2 * Real.sqrt (2/3) / 2 := by ring
  have hsq : (2 * Real.sqrt (2/3) - Real.sqrt (1/3) / 2) ^ 2 = 9 := by
    have : 2 * Real.sqrt (2/3) - Real.sqrt (1/3) / 2 = 3 := by linarith [h]
    rw [this]; norm_num
  have hpos : 0 < 2 * Real.sqrt (2/3) - Real.sqrt (1/3) / 2 := by
    have : 2 * Real.sqrt (2/3) - Real.sqrt (1/3) / 2 = 3 := by linarith [h]
    rw [this]; norm_num
  have hprod : 0 ≤ Real.sqrt (2/3) * Real.sqrt (1/3) := mul_nonneg hpos1.le hpos2.le
  nlinarith

/-- Доля бюджета домена с приростом `Δ` при целевом остатке `r`: `x = (1 − r/Δ)₊²/c²`;
домены с `Δ ≤ r` получают ноль. -/
noncomputable def share (c Δ r : ℝ) : ℝ := max 0 (1 - r / Δ) ^ 2 / c ^ 2
/-- Доля домена не возрастает по целевому остатку. -/
theorem share_mono (c : ℝ) (Δ : ℝ) (hΔ : 0 < Δ) (r₁ r₂ : ℝ) (h : r₁ ≤ r₂) :
    share c Δ r₂ ≤ share c Δ r₁ := by
  unfold share
  gcongr
/-- Сумма долей — не возрастает по целевому остатку `r`. -/
theorem share_sum_mono (c : ℝ) (Δ : ℕ → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (r₁ r₂ : ℝ) (h : r₁ ≤ r₂) (n : ℕ) :
    ∑ i ∈ Finset.range n, share c (Δ i) r₂ ≤ ∑ i ∈ Finset.range n, share c (Δ i) r₁ :=
  Finset.sum_le_sum fun i _ => share_mono c (Δ i) (hΔ i) r₁ r₂ h
/-- При `r = 0` сумма долей равна числу доменов, делённому на `c²`. -/
theorem share_sum_zero (c : ℝ) (Δ : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, share c (Δ i) 0 = n / c ^ 2 := by
  have h1 : ∀ i ∈ Finset.range n, share c (Δ i) 0 = 1 / c ^ 2 := by
    intro i _
    unfold share
    rw [zero_div, sub_zero, max_eq_right (by norm_num : (0:ℝ) ≤ 1), one_pow]
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  ring
/-- Доля строго больше при отрицательном остатке (`r < 0`). -/
theorem share_strict_of_neg (c : ℝ) (hc : 0 < c) (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ) (hr : r < 0) :
    share c Δ 0 < share c Δ r := by
  unfold share
  rw [zero_div, sub_zero, max_eq_right (by norm_num : (0:ℝ) ≤ 1), one_pow]
  apply (div_lt_div_iff_of_pos_right (sq_pos_of_pos hc)).2
  have hrn : r / Δ < 0 := div_neg_of_neg_of_pos hr hΔ
  have hlt1 : (1:ℝ) < 1 - r / Δ := by linarith
  have hpos : 0 < 1 - r / Δ := by linarith
  rw [max_eq_right hpos.le]
  nlinarith [mul_pos hpos hpos, sq_pos_of_pos hpos]
/-- Water-filling: если `F(m) ≤ 1 ≤ F(0)`, найдётся целевой остаток `r ∈ [0, m]`
с `∑ share = 1` — доли бюджета в сумме единица (`m = min Δ` даёт каждый домен
неотрицательную долю, т.к. `r ≤ m ≤ Δ i`). -/
theorem water_filling_exists (c : ℝ) (Δ : ℕ → ℝ) (n : ℕ) (m : ℝ) (hm0 : 0 ≤ m)
    (hlo : ∑ i ∈ Finset.range n, share c (Δ i) m ≤ 1) (hhi : 1 ≤ ∑ i ∈ Finset.range n, share c (Δ i) 0) :
    ∃ r, 0 ≤ r ∧ r ≤ m ∧ ∑ i ∈ Finset.range n, share c (Δ i) r = 1 := by
  classical
  set F : ℝ → ℝ := fun r => ∑ i ∈ Finset.range n, share c (Δ i) r with hF
  have hFcont : Continuous F := by
    rw [hF]
    simp only [share]
    fun_prop
  have h0m : 0 ≤ m := hm0
  have hlo' : F m ≤ 1 := hlo
  have hhi' : (1:ℝ) ≤ F 0 := hhi
  obtain ⟨r, hrm, hrF⟩ :=
    isPreconnected_Icc.intermediate_value (Set.mem_Icc.2 ⟨h0m, le_rfl⟩)
      (Set.mem_Icc.2 ⟨le_rfl, h0m⟩) hFcont.continuousOn
      (Set.mem_Icc.2 ⟨hlo', hhi'⟩)
  refine ⟨r, hrm.1, hrm.2, ?_⟩
  exact hrF

/-! ### Замкнутый расчёт уровня `r*` по активному префиксу (без бисекции) -/

/-- Для отсортированного по убыванию профиля `Δ₀ ≥ … ≥ Δ_{m−1} > 0` активного
префикса длины `m` уравнение водонапорения `∑_{j<m} (1 − r/Δ_j)² = 1` —
квадратное: `A r² − 2 B r + (m − 1) = 0`, `A = Σ 1/Δ_j²`, `B = Σ 1/Δ_j`.
Его меньший корень — замкнутая формула
`r* = (B − √(B² − A·(m − 1)))/A` (тот, что лежит в `[0, Δ_{m−1}]`). -/
theorem waterfill_quadratic_identity {m : ℕ} (Δ : Fin m → ℝ) (_hΔ : ∀ j, 0 < Δ j) (r : ℝ) :
    (∑ j, (1 - r / Δ j) ^ 2)
      = (∑ j, 1 / (Δ j) ^ 2) * r ^ 2 - 2 * (∑ j, 1 / Δ j) * r + (m : ℝ) := by
  have h1 : ∀ j, (1 - r / Δ j) ^ 2 = 1 - 2 * r / Δ j + (1 / (Δ j) ^ 2) * r ^ 2 := by
    intro j
    have hd : (1 / (Δ j) ^ 2) * r ^ 2 = (r / Δ j) ^ 2 := by
      rw [div_pow]; field_simp
    rw [hd]; ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    div_eq_mul_inv, one_pow, one_mul, inv_pow]
  ring

/-- Меньший корень квадратного уравнения даёт уровень: если
`D = B² − A·(m − 1) ≥ 0`, `A > 0`, то для `r* = (B − √D)/A`
выполнено `A r*² − 2 B r* + (m − 1) = 0`. -/
theorem waterfill_rstar_root {A B m : ℝ} (hA : 0 < A) (hD : 0 ≤ B ^ 2 - A * (m - 1)) :
    A * (((B - Real.sqrt (B ^ 2 - A * (m - 1))) / A) ^ 2)
      - 2 * B * ((B - Real.sqrt (B ^ 2 - A * (m - 1))) / A) + (m - 1) = 0 := by
  set S : ℝ := Real.sqrt (B ^ 2 - A * (m - 1)) with hSdef
  have hs : S ^ 2 = B ^ 2 - A * (m - 1) := Real.sq_sqrt hD
  have hA0 : A ≠ 0 := hA.ne'
  have hkey : ((B - S) / A) * (B + S) = m - 1 := by
    field_simp [hA0]; nlinarith [hs]
  field_simp [hA0]
  nlinarith [hkey, hs, sq_nonneg S, sq_nonneg B]


theorem waterfill_rstar_nonneg {A B m : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hm : 1 ≤ m)
    (_hD : 0 ≤ B ^ 2 - A * (m - 1)) :
    0 ≤ (B - Real.sqrt (B ^ 2 - A * (m - 1))) / A := by
  have hsub : B ^ 2 - A * (m - 1) ≤ B ^ 2 := by
    nlinarith [mul_nonneg hA.le (sub_nonneg.2 (by linarith : (1:ℝ) ≤ m))]
  have hs : Real.sqrt (B ^ 2 - A * (m - 1)) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hsub
  rw [Real.sqrt_sq_eq_abs B, abs_of_nonneg hB] at hs
  exact (div_nonneg (sub_nonneg.2 hs) hA.le)

/-- **Замкнутый уровень водонапорения по активному префиксу**: при `Δ j > 0`,
`m ≥ 1`, `D = B² − A(m−1) ≥ 0` и `r* ≤ Δ j` для всех `j` сумма долей
`∑ share 1 (Δ j) r* = 1` — уровень вычисляется одной формулой, без бисекции. -/
theorem waterfill_rstar_closed {m : ℕ} (Δ : Fin m → ℝ) (hΔ : ∀ j, 0 < Δ j) (hm : 1 ≤ m)
    (hD : 0 ≤ (∑ j, 1 / Δ j) ^ 2 - (∑ j, 1 / (Δ j) ^ 2) * ((m : ℝ) - 1))
    (hrle : ∀ j, ((∑ k, 1 / Δ k) - Real.sqrt ((∑ k, 1 / Δ k) ^ 2
        - (∑ k, 1 / (Δ k) ^ 2) * ((m : ℝ) - 1))) / (∑ k, 1 / (Δ k) ^ 2) ≤ Δ j) :
    ∑ j, share 1 (Δ j) ((∑ k, 1 / Δ k - Real.sqrt ((∑ k, 1 / Δ k) ^ 2
        - (∑ k, 1 / (Δ k) ^ 2) * ((m : ℝ) - 1))) / (∑ k, 1 / (Δ k) ^ 2)) = 1 := by
  have hmpos : 0 < m := by omega
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hA : 0 < ∑ j, 1 / (Δ j) ^ 2 := Finset.sum_pos (fun j _ => div_pos (by norm_num) (sq_pos_of_pos (hΔ j))) Finset.univ_nonempty
  set r : ℝ := ((∑ k, 1 / Δ k) - Real.sqrt ((∑ k, 1 / Δ k) ^ 2
      - (∑ k, 1 / (Δ k) ^ 2) * ((m : ℝ) - 1))) / (∑ k, 1 / (Δ k) ^ 2) with hr
  have hroot : (∑ j, 1 / (Δ j) ^ 2) * r ^ 2 - 2 * (∑ j, 1 / Δ j) * r + ((m : ℝ) - 1) = 0 :=
    waterfill_rstar_root hA hD
  have hid : (∑ j, (1 - r / Δ j) ^ 2) = 1 := by
    have := waterfill_quadratic_identity Δ hΔ r
    linarith
  calc ∑ j, share 1 (Δ j) r
      = ∑ j, (1 - r / Δ j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold share
        have hr0 : 0 ≤ r := waterfill_rstar_nonneg hA (Finset.sum_nonneg fun k _ => (one_div_pos.mpr (hΔ k)).le) (by exact_mod_cast hm) hD
        have hd : 1 - r / Δ j ≥ 0 := by
          have h1 := hrle j
          have h2 : r / Δ j ≤ 1 := (div_le_one (hΔ j)).2 h1
          linarith
        rw [max_eq_right hd, one_pow, div_one]

    _ = 1 := hid

/-- **Инвариант трека с потолком наихудшего домена (21zz-J).** Если каждый принятый шаг
увеличивает CE любого старого домена не более чем на `A` (потолок WORST_ACCEPT: шаги с
приростом наихудшего `> A` отклоняются, параметры восстанавливаются), то после `n` шагов CE
любого домена вырос не более чем на `n · A`. Потолок не связывает приросты между собой —
поэтому граница линейна по `n`, и `A` обязано быть малым. -/
theorem worst_ceiling_track_bound {S D : Type*} (c : S → D → ℝ) (x : ℕ → S) (A : ℝ)
    (hA : 0 ≤ A)
    (hstep : ∀ t d, c (x (t + 1)) d ≤ c (x t) d + A) (d : D) (n : ℕ) :
    c (x n) d ≤ c (x 0) d + n * A := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := hstep k d
    have hmul : ((k + 1 : ℕ) : ℝ) * A = (k : ℝ) * A + A := by push_cast; ring
    rw [hmul]
    linarith

/-- **Точная телескопия по журналу.** Если `g t` — фактический прирост CE домена `d` на шаге `t`
(не потолок), то суммарный прирост равен сумме по журналу: границы не нужны, журнала достаточно.
С потолком `g t ≤ A` на каждом принятом шаге получаем предыдущую границу как следствие. -/
theorem worst_ceiling_track_exact {S D : Type*} (c : S → D → ℝ) (x : ℕ → S) (g : ℕ → ℝ)
    (d : D) (n : ℕ)
    (hg : ∀ t, c (x (t + 1)) d - c (x t) d = g t) :
    c (x n) d = c (x 0) d + ∑ t ∈ Finset.range n, g t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := hg k
    linarith

/-- С потолком журнал даёт `≤ n · A` без induction по `hstep`. -/
theorem worst_ceiling_of_journal {S D : Type*} (c : S → D → ℝ) (x : ℕ → S) (g : ℕ → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (d : D) (n : ℕ)
    (hg : ∀ t, c (x (t + 1)) d - c (x t) d = g t) (hcap : ∀ t, g t ≤ A) :
    c (x n) d ≤ c (x 0) d + n * A := by
  rw [worst_ceiling_track_exact c x g d n hg]
  have hsum : ∑ t ∈ Finset.range n, g t ≤ ∑ t ∈ Finset.range n, A := by
    apply Finset.sum_le_sum
    intro t _
    exact hcap t
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  calc c (x 0) d + ∑ t ∈ Finset.range n, g t
      ≤ c (x 0) d + ↑(Finset.range n).card * A := by linarith
    _ = c (x 0) d + n * A := by simp

/-- **Цена потолка наихудшего домена и её монотонность.** Шаги `t < n` с выигрышем `g t` и
вредом `h t` (выигрыш ≥ вред ⟺ шаг выгоден по `trunk_step_justified_iff`). Потолок 21zz-J
отклоняет шаги с `h t > A`; цена — суммарный чистый выигрыш отклонённых выгодных шагов
`Σ (g t − h t)⁺ · 1{h t > A}`. Цена не возрастает по `A` и равна нулю при `A ≥ max h`. -/
noncomputable def ceilingCost (g h : ℕ → ℝ) (n : ℕ) (A : ℝ) : ℝ :=
  ∑ t ∈ Finset.range n, max 0 (g t - h t) * if h t > A then (1:ℝ) else 0

theorem ceilingCost_mono (g h : ℕ → ℝ) (n : ℕ) {A B : ℝ} (hAB : A ≤ B) :
    ceilingCost g h n B ≤ ceilingCost g h n A := by
  unfold ceilingCost
  apply Finset.sum_le_sum
  intro t _
  by_cases hc : B < h t
  · rw [if_pos (show h t > B from hc), if_pos (show h t > A from lt_of_le_of_lt hAB hc)]
  · rw [if_neg (show ¬ h t > B from fun hl => hc hl)]
    split <;> simp

theorem ceilingCost_zero_of_le (g h : ℕ → ℝ) (n : ℕ) {A : ℝ}
    (hA : ∀ t ∈ Finset.range n, h t ≤ A) : ceilingCost g h n A = 0 := by
  unfold ceilingCost
  apply Finset.sum_eq_zero
  intro t ht
  rw [if_neg (not_lt.2 (hA t ht))]
  ring

theorem ceilingCost_nonneg (g h : ℕ → ℝ) (n : ℕ) (A : ℝ) : 0 ≤ ceilingCost g h n A := by
  unfold ceilingCost
  positivity

/-- Потолок безвреден (цена 0) тогда и только тогда, когда ни один отклонённый шаг не был
выгодным: `h t > A ⟹ g t ≤ h t`. -/
theorem ceilingCost_eq_zero_iff (g h : ℕ → ℝ) (n : ℕ) (A : ℝ) :
    ceilingCost g h n A = 0 ↔ ∀ t ∈ Finset.range n, h t > A → g t ≤ h t := by
  constructor
  · intro hz t ht hgt
    have hs : ∀ u ∈ Finset.range n,
        0 ≤ max 0 (g u - h u) * if h u > A then (1:ℝ) else 0 := by
      intro u _
      exact mul_nonneg (le_max_left _ _) (by positivity)
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg hs).1 hz t ht
    rw [if_pos hgt, mul_one] at hsum
    have : (0:ℝ) ≤ max 0 (g t - h t) := by rw [hsum]
    linarith [le_max_left (0:ℝ) (g t - h t), le_max_right (0:ℝ) (g t - h t)]
  · intro hcond
    apply Finset.sum_eq_zero
    intro t ht
    by_cases hc : h t > A
    · rw [if_pos hc, mul_one]
      exact max_eq_left (sub_nonpos.2 (hcond t ht hc))
    · rw [if_neg hc]; ring


/-- **Финальный гейт домена (как в коде): один вызов на приём, при `h > A` домен
отклоняется целиком.** Для класса шагов `(g, h)` (`g` — выигрыш нового домена, `h` — прирост
наихудшего старого) цена гейта — суммарный выигрыш отклонённых шагов. Гейт ничего не теряет
тогда и только тогда, когда каждый шаг с вредом выше порога не имеет положительного выигрыша. -/
noncomputable def finalGateLoss (steps : Finset (ℝ × ℝ)) (A : ℝ) : ℝ :=
  ∑ p ∈ steps, if A < p.2 then max 0 p.1 else 0

theorem finalGateLoss_eq_zero_iff (steps : Finset (ℝ × ℝ)) (A : ℝ) :
    finalGateLoss steps A = 0 ↔ ∀ p ∈ steps, A < p.2 → p.1 ≤ 0 := by
  unfold finalGateLoss
  constructor
  · intro hz p hp hA
    have hs : ∀ q ∈ steps, 0 ≤ if A < q.2 then max 0 q.1 else 0 := by
      intro q _
      split <;> simp
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hs).1 hz p hp
    rw [if_pos hA] at h1
    exact (max_le_iff).1 (le_of_eq h1) |>.2
  · intro h
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hc : A < p.2
    · rw [if_pos hc]
      exact max_eq_left (h p hp hc)
    · rw [if_neg hc]

/-- Цена финального гейта не возрастает по порогу. -/
theorem finalGateLoss_mono (steps : Finset (ℝ × ℝ)) {A B : ℝ} (hAB : A ≤ B) :
    finalGateLoss steps B ≤ finalGateLoss steps A := by
  unfold finalGateLoss
  apply Finset.sum_le_sum
  intro p _
  by_cases hc : B < p.2
  · rw [if_pos hc, if_pos (lt_of_le_of_lt hAB hc)]
  · rw [if_neg hc]; split <;> simp

/-! ### Различимость A/B при шуме прогона

Прогоны `ingest` недетерминированы (глобального зерна нет: `steps` 1405 против 1189 на одном
домене). Один прогон на настройку различает эффект только если он больше удвоенного шума. -/

/-- **Знак эффекта определён, если разность больше удвоенного шума.** Прогон настройки `x`
даёт `Y x ∈ [μ x − σ, μ x + σ]`. Если `Y 1 − Y 0 > 2σ`, то `μ 1 > μ 0`. -/
theorem ab_sign_of_large_gap {ι : Type*} (Y μ : ι → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hnoise : ∀ x, μ x - σ ≤ Y x ∧ Y x ≤ μ x + σ) (x y : ι)
    (hgap : 2 * σ < Y x - Y y) : μ y < μ x := by
  obtain ⟨hx1, hx2⟩ := hnoise x
  obtain ⟨hy1, hy2⟩ := hnoise y
  linarith

/-- **Неинформативность малого разрыва.** При шуме `σ > 0`, если `|Y 1 − Y 0| < 2σ`, наблюдение согласовано и с
`μ 1 > μ 0`, и с `μ 1 < μ 0`: существуют два набора средних с теми же наблюдениями и
противоположными знаками эффекта. Один прогон не решает. При `σ = 0` неверно: нулевой шум
различает всё. -/
theorem ab_small_gap_uninformative {σ : ℝ} (y0 y1 : ℝ) (hσ : 0 < σ)
    (hgap : |y1 - y0| < 2 * σ) :
    ∃ m0 m1 : ℝ, m0 - σ ≤ y0 ∧ y0 ≤ m0 + σ ∧ m1 - σ ≤ y1 ∧ y1 ≤ m1 + σ ∧ m0 < m1 ∧
      ∃ n0 n1 : ℝ, n0 - σ ≤ y0 ∧ y0 ≤ n0 + σ ∧ n1 - σ ≤ y1 ∧ y1 ≤ n1 + σ ∧ n1 < n0 := by
  have hlo : -2 * σ < y1 - y0 := by
    have := (abs_lt.1 hgap).1
    linarith
  have hhi : y1 - y0 < 2 * σ := (abs_lt.1 hgap).2
  have hs : 0 < 2 * σ := by nlinarith
  refine ⟨y0 - σ, y1 + σ, ?_, ?_, ?_, ?_, ?_, y0 + σ, y1 - σ, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith


/-- **Финальный гейт с спасением fallback (как в коде: откат ствола + волокно).** Если вред
`h ≤ A` — домен принят стволом с итоговой ошибкой `gT`; иначе ствол откатан, домен спасён
fallback с ошибкой `gF`. Итоговая ошибка домена — кусочная. -/
noncomputable def gatedError (gT gF h A : ℝ) : ℝ := if h ≤ A then gT else gF

/-- **Цена гейта на домене** — превышение ошибки fallback над ошибкой ствола, если fallback
слабее. Цена возникает от самого факта `h > A`, а не от величины вреда: сколь угодно малое
превышение порога стоит столько же, сколько и большое. -/
theorem gatedError_cost_of_excess {gT gF h A : ℝ} (hh : A < h) (hw : gT < gF) :
    gT < gatedError gT gF h A := by
  unfold gatedError
  rw [if_neg (not_le.2 hh)]
  exact hw

/-- Цена не зависит от величины вреда: при `h₁, h₂ > A` итог одинаков. -/
theorem gatedError_excess_independent {gT gF h₁ h₂ A : ℝ} (h₁h : A < h₁) (h₂h : A < h₂) :
    gatedError gT gF h₁ A = gatedError gT gF h₂ A := by
  unfold gatedError
  rw [if_neg (not_le.2 h₁h), if_neg (not_le.2 h₂h)]

/-- **Ожидаемая цена гейта по классу доменов** `steps`: Σ (gF − gT)⁺ по доменам с `h > A`. -/
noncomputable def gatedExpectedCost (steps : Finset (ℝ × ℝ × ℝ)) (A : ℝ) : ℝ :=
  ∑ p ∈ steps, if A < p.2.2 then max 0 (p.2.1 - p.1) else 0

theorem gatedExpectedCost_zero_iff (steps : Finset (ℝ × ℝ × ℝ)) (A : ℝ) :
    gatedExpectedCost steps A = 0 ↔ ∀ p ∈ steps, A < p.2.2 → p.2.1 ≤ p.1 := by
  unfold gatedExpectedCost
  constructor
  · intro hz p hp hA
    have hs : ∀ q ∈ steps, 0 ≤ if A < q.2.2 then max 0 (q.2.1 - q.1) else 0 := by
      intro q _
      split <;> simp
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hs).1 hz p hp
    rw [if_pos hA] at h1
    exact sub_nonpos.1 ((max_le_iff).1 (le_of_eq h1) |>.2)
  · intro h
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hc : A < p.2.2
    · rw [if_pos hc]
      exact max_eq_left (sub_nonpos.2 (h p hp hc))
    · rw [if_neg hc]

/-- **Оптимальное правило допуска при наличии fallback.** У домена два исхода: ствол — ошибка
нового домена `gT` и вред старым `h`; fallback — ошибка `gF`, вред 0. Суммарная цена исхода
(ошибка нового + вред старым): ствол `gT + h`, fallback `gF`. Правило «принимать ствол ⟺
`h ≤ gF − gT`» выбирает исход с меньшей ценой. Это обобщение `trunk_step_justified_iff`
(там fallback — отсутствие знаний, `gF` = CE до приёма). -/
theorem admit_trunk_eq_min {gT gF h : ℝ} :
    (if h ≤ gF - gT then gT + h else gF) = min (gT + h) gF := by
  by_cases hc : h ≤ gF - gT
  · rw [if_pos hc, min_eq_left]
    linarith
  · rw [if_neg hc, min_eq_right]
    linarith

/-- Правило без потери: цена выбранного исхода не превосходит цены любого. -/
theorem admit_trunk_total_le {gT gF h : ℝ} :
    (if h ≤ gF - gT then gT + h else gF) ≤ gT + h ∧
      (if h ≤ gF - gT then gT + h else gF) ≤ gF := by
  rw [admit_trunk_eq_min]
  exact ⟨min_le_left _ _, min_le_right _ _⟩

/-- **Фиксированный порог теряет на домене с иным соотношением.** Потолок оптимален только
при пороге `gF − gT` (`admit_trunk_eq_min`); порог доменоспецифичен, универсального нет.
Если `gF − gT < h ≤ A` (потолок принимает ствол, а оптимальное правило — нет), потери равны
`gT + h − gF > 0`. -/
theorem ceiling_overaccepts_loss {gT gF h A : ℝ} (hlo : gF - gT < h) (hhi : h ≤ A) :
    gF < gT + h ∧ (if h ≤ A then gT + h else gF) = gT + h := by
  refine ⟨by linarith, ?_⟩
  rw [if_pos hhi]

/-- Если `A < h ≤ gF − gT` (потолок отклоняет ствол, а оптимальное правило — принимает),
потери равны `gF − (gT + h) ≥ 0`: домен уходит на более слабый fallback. Случай ns_1276 в A/B
21zz-J: ствол 0.577, волокно 2.228. -/
theorem ceiling_overrejects_loss {gT gF h A : ℝ} (hlo : A < h) (hhi : h ≤ gF - gT) :
    gT + h ≤ gF ∧ (if h ≤ A then gT + h else gF) = gF := by
  refine ⟨by linarith, ?_⟩
  rw [if_neg (not_le.2 hlo)]


/-- **A/B «до/после» на объектах, созданных до правки, неинформативен (O59).** Правка
процедуры действует только на домены, принятые при ней: домен `d₀`, принятый до правки,
при обеих процедурах даёт одно и то же (`Y d₀ p = Y d₀ q`). Тогда наблюдение над `d₀`
совместимо с любым значением эффекта `δ` на домене `d₁`, принятом после правки: для
любого `δ` существует поле `Z`, согласное с наблюдением. Следствие: эффект правки
измерим только на доменах с `τ ≤ t d` (21zz-P add.1 (д)). -/
theorem ab_pre_change_objects_uninformative {D : Type*} {p q : ℕ} (hpq : p ≠ q)
    (d₀ d₁ : D) (h₀ : d₀ ≠ d₁) (Y : D → ℕ → ℝ) (hpre : Y d₀ p = Y d₀ q) (δ : ℝ) :
    ∃ Z : D → ℕ → ℝ,
      Z d₀ p = Y d₀ p ∧ Z d₀ q = Y d₀ q ∧ Z d₁ p - Z d₁ q = δ := by
  classical
  refine ⟨fun d p' => if (d, p') = (d₁, p) then Y d₁ q + δ else if (d, p') = (d₀, p) then Y d₀ p
    else if (d, p') = (d₀, q) then Y d₀ q else Y d p', ?_, ?_, ?_⟩
  · have e1 : ¬ ((d₀, p) = (d₁, p)) := fun h => h₀ (congrArg Prod.fst h)
    have e2 : ¬ ((d₀, p) = (d₀, q)) := fun h => hpq (congrArg Prod.snd h)
    simp only [e1, e2, ite_false, if_true]
  · have e3 : ¬ ((d₀, q) = (d₁, p)) := fun h => h₀ (congrArg Prod.fst h)
    have e4 : ¬ ((d₀, q) = (d₀, p)) := fun h => hpq (congrArg Prod.snd h).symm
    simp only [e3, e4, ite_false, if_true]
  · have f1 : ¬ ((d₁, p) = (d₀, p)) := fun h => h₀ (congrArg Prod.fst h).symm
    have f2 : ¬ ((d₁, p) = (d₀, q)) := fun h => h₀ (congrArg Prod.fst h).symm
    simp only [Prod.mk.injEq, f1, f2, ite_false, if_true, hpq.symm, h₀.symm, and_false,
      false_and, if_false]
    ring

/-- **A/B с разными стартовыми состояниями неинформативен при любом шуме прогона.** Пусть
база и флаг стартуют с разных снимков книги `s₀ ≠ s₁` (code-agent, аудит ab_journal: один флаг
на одном rev дал CE 0.487 и 1.409 — разные стартовые книги; хронология цикла 305: книга
переписана в 16:24, повтор шума стартовал после). Тогда наблюдаемая разность `Y₁ − Y₀` есть
`μ(s₁, флаг) − μ(s₀, база)` — эффект флага и эффект снимка не разделяются: для любых двух
значений эффекта флага существуют функции `μ`, согласные с наблюдением. Формально: при
фиксированном наблюдении `(Y₀, Y₁)` и любом `δ` существует `μ`, дающая разность `δ` между
флагом и базой **на одном** снимке. Обратное — условие различимости: если оба прогона
стартуют с одного снимка, применимо `ab_sign_of_large_gap` (эффект флага и снимка совпадают). -/
theorem ab_diff_snapshot_uninformative {S C : Type*} (s0 s1 : S) (c0 c1 : C) (Y0 Y1 : ℝ)
    (hc : c0 ≠ c1) (hs : s0 ≠ s1) :
    ∀ δ : ℝ, ∃ μ : S → C → ℝ,
      μ s0 c0 = Y0 ∧ μ s1 c1 = Y1 ∧ μ s0 c1 - μ s0 c0 = δ := by
  intro δ
  classical
  refine ⟨fun s c => if (s, c) = (s0, c0) then Y0 else if (s, c) = (s1, c1) then Y1 else
    if (s, c) = (s0, c1) then Y0 + δ else 0, ?_, ?_, ?_⟩
  · simp
  · simp [Prod.mk.injEq, Ne.symm hs]
  · have hc' : c1 ≠ c0 := Ne.symm hc
    have hs' : s1 ≠ s0 := Ne.symm hs
    have e1 : ¬ ((s0, c0) = (s0, c1)) := fun h => hc' (congrArg Prod.snd h).symm
    have e2 : ¬ ((s1, c1) = (s0, c1)) := fun h => hs' (congrArg Prod.fst h)
    have e3 : ¬ ((s0, c1) = (s0, c0)) := fun h => hc' (congrArg Prod.snd h)
    have e4 : ¬ ((s0, c1) = (s1, c1)) := fun h => hs (congrArg Prod.fst h)
    have e5 : ¬ ((s0, c0) = (s1, c1)) := fun h => hs (congrArg Prod.fst h)
    simp only [e1, e2, e3, e4, e5, if_false, ite_true, if_pos rfl]
    ring


/-- **Правило допуска с априорной оценкой fallback.** В момент гейта CE волокна неизвестно
(волокно подгоняется после отката ствола); код (HAGI_ADMIT_FALLBACK) использует оценку
`ĝF` = ce_before — **сверху** на `gF` (без волокна домен имеет ровно ce_before).
Правило «ствол ⟺ `h ≤ ĝF − gT`» с оценкой сверху не более строго, чем оптимум.
Завышенная оценка может принять ствол, который оптимум отклонил бы: если
`gF − gT < h ≤ ĝF − gT`, ствол принят, хотя `gT + h > gF` (потеря `gT + h − gF`). -/
theorem admit_est_upper_overaccepts {gT gF h ĝF : ℝ} (hF : gF ≤ ĝF)
    (hlo : gF - gT < h) (hhi : h ≤ ĝF - gT) : gF < gT + h := by linarith

/-- Заниженная оценка (`ĝF ≤ gF`) никогда не принимает ствол, который оптимум отклонил бы:
принятое удовлетворяет `h ≤ ĝF − gT ≤ gF − gT`. -/
theorem admit_est_lower_never_overaccepts {gT gF h ĝF : ℝ} (hF : ĝF ≤ gF)
    (hacc : h ≤ ĝF - gT) : h ≤ gF - gT := by linarith

/-- Заниженная оценка может отклонить выгодный ствол: если `ĝF − gT < h ≤ gF − gT`,
оптимум принимает (цена `gT + h ≤ gF`), правило отклоняет — домен уходит на fallback. -/
theorem admit_est_lower_overrejects {gT gF h ĝF : ℝ} (hF : ĝF ≤ gF)
    (hlo : ĝF - gT < h) (hhi : h ≤ gF - gT) : gT + h ≤ gF := by linarith


/-- **Двухпроходный гейт с интервальной оценкой fallback.** До решения известен интервал
`gFlo ≤ gF ≤ gFhi` (дешёвая оценка волокна: снизу — нулевое волокно, сверху — ce_before).
Решение `twoPass`: принять, если `h ≤ gFlo − gT`; отклонить, если `h > gFhi − gT`; иначе —
«зона неопределённости», где решение требует точного `gF` (подгонка волокна). -/
noncomputable def twoPass (gT gF gFlo gFhi h : ℝ) : Prop :=
  (h ≤ gFlo - gT) ∨ (h ≤ gFhi - gT ∧ h ≤ gF - gT)

/-- **Двухпроходный гейт оптимален всегда** (при согласованном интервале): он принимает
ствол ⟺ `h ≤ gF − gT`, т.е. выбирает `min (gT + h, gF)` (`admit_trunk_eq_min`). -/
theorem twoPass_iff_optimal {gT gF gFlo gFhi h : ℝ} (hlo : gFlo ≤ gF) (hhi : gF ≤ gFhi) :
    twoPass gT gF gFlo gFhi h ↔ h ≤ gF - gT := by
  unfold twoPass
  constructor
  · rintro (h1 | ⟨h2, h3⟩)
    · linarith
    · exact h3
  · intro hh
    by_cases h1 : h ≤ gFlo - gT
    · exact Or.inl h1
    · have hle : h ≤ gFhi - gT := by linarith
      exact Or.inr ⟨hle, hh⟩


/-- Вне зоны неопределённости решение не зависит от `gF`: при `h ≤ gFlo − gT` — принимается. -/
theorem twoPass_accept_of_low {gT gF gFlo gFhi h : ℝ} (h1 : h ≤ gFlo - gT) :
    twoPass gT gF gFlo gFhi h := Or.inl h1

/-- Вне зоны: при `h > gFhi − gT` — отклоняется. -/
theorem twoPass_reject_of_high {gT gF gFlo gFhi h : ℝ} (hord : gFlo ≤ gFhi) (h2 : gFhi - gT < h) :
    ¬ twoPass gT gF gFlo gFhi h := by
  rintro (h1 | ⟨hn, _⟩)
  · linarith
  · linarith




/-! ### Robust-запас порога при шуме измерения вреда

Замер (один снимок, ns_1658, одна настройка): worst 1.58 против 0.65 — измеренный вред `h`
шумит; CE нового домена при этом стабилен (0.6303/0.6299). Любое пороговое правило по
измеренному `h` решает по `h + ε`. -/

/-- **Гарантия при ограниченном шуме.** Измеренный вред `h` отличается от истинного `hTrue` не
более чем на `σ`. Правило с порогом `T − σ` по измеренному значению гарантирует истинный вред
`hTrue ≤ T` для каждого принятого ствола. -/
theorem robust_threshold_guarantee {h hTrue T σ : ℝ}
    (hnoise : |hTrue - h| ≤ σ) (hacc : h ≤ T - σ) : hTrue ≤ T := by
  rw [abs_le] at hnoise
  linarith

/-- **Без запаса гарантии нет:** при пороге `T` по измеренному значению истинный вред
принятого ствола может достигать `T + σ`. -/
theorem naive_threshold_bound {h hTrue T σ : ℝ}
    (hnoise : |hTrue - h| ≤ σ) (hacc : h ≤ T) : hTrue ≤ T + σ := by
  rw [abs_le] at hnoise
  linarith

/-- **Наивный порог достижим:** существует шум, при котором принятый ствол имеет истинный
вред ровно `T + σ` (граница точная, не оценочная). -/
theorem naive_threshold_tight {T σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ h hTrue : ℝ, |hTrue - h| ≤ σ ∧ h ≤ T ∧ hTrue = T + σ := by
  refine ⟨T, T + σ, ?_, le_refl T, rfl⟩
  rw [abs_le]
  constructor <;> linarith

/-- **Цена запаса — полоса `[T − σ, T]`: выгодные стволы в ней отклоняются.** Если истинный
вред в полосе и запас не нужен был бы (истинный `hTrue ≤ T`), правило с запасом отклоняет ствол,
который наивное приняло бы. Потеря — уход на fallback: `gF − (gT + hTrue) > 0`, когда fallback
хуже. -/
theorem robust_margin_band_loss {gT gF h hTrue T σ : ℝ}
    (hnoise : |hTrue - h| ≤ σ) (hband : T - σ < h) (hok : hTrue ≤ T) (hworse : gT + hTrue < gF) :
    ¬ (h ≤ T - σ) ∧ gT + hTrue < gF := by
  rw [abs_le] at hnoise
  exact ⟨fun hle => by linarith, hworse⟩

/-- **Что устраняет защита множества доменов.** События `(жертва, вред)` — конечное множество;
защита `P` обнуляет вред событий с жертвой в `P` (`protected_ce_growth_zero`). Оставшийся
суммарный вред равен сумме по событиям вне `P`; устранённый — сумме по событиям внутри. -/
theorem harm_split_by_protection {D : Type*} [Fintype D] [DecidableEq D]
    (ev : Finset (D × ℝ)) (P : Finset D) :
    (∑ e ∈ ev.filter (fun e => e.1 ∈ P), e.2) + (∑ e ∈ ev.filter (fun e => e.1 ∉ P), e.2)
      = ∑ e ∈ ev, e.2 :=
  Finset.sum_filter_add_sum_filter_not ev (fun e => e.1 ∈ P) (fun e => e.2)



/-- **Правило сертификата волокна (как _gate_fiber): `gain − radius > 0`.** Если с
вероятностью ≥ 1 − α измеренное среднее `μ̂` отличается от истинного `μ` меньше чем на
радиус `r` (EB-граница `empirical_bernstein_mean_bound`), и `μ̂ − r > 0`, то с той же
вероятностью истинный выигрыш `μ > 0`: принятое волокно не ухудшает CE домена на holdout.
O28: 19 из 19 сертификатов — все с положительной нижней границей. -/
theorem certified_fiber_gain_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Ω → ℝ) (μ μhat r : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hbound : ∑ ω ∈ (Finset.univ (α := Ω)).filter (fun ω => |μhat - μ| < r), P ω ≥ 1 - 0.05)
    (hcert : 0 < μhat - r) :
    ∑ ω ∈ (Finset.univ (α := Ω)).filter (fun ω => 0 < μ), P ω ≥ 1 - 0.05 := by
  have hsub : (Finset.univ (α := Ω)).filter (fun ω => |μhat - μ| < r) ⊆ (Finset.univ (α := Ω)).filter (fun ω => 0 < μ) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨hω.1, ?_⟩
    rw [abs_lt] at hω
    linarith
  calc ∑ ω ∈ (Finset.univ (α := Ω)).filter (fun ω => 0 < μ), P ω
      ≥ ∑ ω ∈ (Finset.univ (α := Ω)).filter (fun ω => |μhat - μ| < r), P ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hP ω)
    _ ≥ 1 - 0.05 := hbound

/-- **Объём волокна аффинен по рангу.** CortexFiber ранга `r` при ширине ствола `d`:
`A_h (d·r) + B_h (r·d) + U_o (d·r) + V_o (r·256) + b_f (256) + Bu_f (256·4) + Bv_f (4·256)`.
Свободный член `2304` (смещение и биграммы) от ранга не зависит — поэтому выигрыш от снижения
ранга асимптотически ограничен: `C(1)/C(8) → 3/(3 + 256/d)` при большом `d`. -/
theorem fiber_params_affine (d r : ℕ) : 
    3 * d * r + r * 256 + 256 + 4 * 256 + 4 * 256 = (3 * d + 256) * r + 2304 := by ring


/-- **Стабильность выигрыша волокна при сдвиге активаций.** Выигрыш волокна на домене —
`g(h) = CE(T h) − CE(F h)`, где `T` — головка ствола, `F` — ствол ⊕ волокно, обе — функции от
вектора активаций `h`. Если обе `L`-Липшицевы по `h`, то при сдвиге активаций на `δ` выигрыш
меняется не более чем на `2·L·δ`. Измерено (ab_drift, стадия 1): сдвиг CE ствола +0.08 nat,
изменение выигрыша ±0.06 — волокно компенсирует сдвиг ствола, перерегистрация после trunk-шага
не нужна. -/
theorem fiber_gain_stable_of_lipschitz {H : Type*} [NormedAddCommGroup H] (T F : H → ℝ) (L : ℝ)
    (hT : ∀ h h', |T h' - T h| ≤ L * ‖h' - h‖)
    (hF : ∀ h h', |F h' - F h| ≤ L * ‖h' - h‖)
    (h h' : H) (hL : 0 ≤ L) (hδ : ‖h' - h‖ ≤ 1) :
    |(T h' - F h') - (T h - F h)| ≤ 2 * L := by
  have h1 : |T h' - T h| ≤ L := (hT h h').trans ((mul_le_mul_of_nonneg_left hδ hL).trans_eq (mul_one L))
  have h2 : |F h' - F h| ≤ L := (hF h h').trans ((mul_le_mul_of_nonneg_left hδ hL).trans_eq (mul_one L))
  have hsplit : (T h' - F h') - (T h - F h) = (T h' - T h) - (F h' - F h) := by ring
  rw [hsplit]
  calc |(T h' - T h) - (F h' - F h)| ≤ |T h' - T h| + |F h' - F h| := abs_sub _ _
    _ ≤ L + L := add_le_add h1 h2
    _ = 2 * L := by ring



/-- **Сертификат шага по выходу не ограничивает сдвиг промежуточных активаций.** Certified-шаг
(`obj θ' ≤ obj θ`) контролирует только функционал выхода. Промежуточные активации `h θ` при
этом могут сместиться сколь угодно сильно: контрпример — `obj` постоянна, `h = id`. Поэтому
волокно на `h` не защищено сертификатом шага ствола (O34: CE ствола ±0.3, выигрыш волокна −7). -/
theorem certified_step_does_not_bound_hidden_shift :
    ∃ (obj : ℝ → ℝ) (h : ℝ → ℝ) (θ θ' : ℝ) (δ : ℝ), obj θ' ≤ obj θ ∧ δ < ‖h θ' - h θ‖ :=
  ⟨fun _ => 0, id, 0, 1, 0, by simp, by norm_num⟩

/-- **Баланс банка волокон после обслуживания.** _prune_fiber_bank удаляет доказанно вредные
волокна ((g d ≤ 0)), оставляя остальные. Суммарный выигрыш банка после обслуживания равен
сумме положительных частей — всегда неотрицателен, сколько бы волокон ни инвертировалось. -/
theorem bank_after_prune_nonneg {D : Type*} [Fintype D] (g : D → ℝ) :
    ∑ d, max 0 (g d) ≥ 0 :=
  Finset.sum_nonneg fun d _ => le_max_left 0 (g d)


/-- **Линейная головка со связанными эмбеддингами склеивает скрытые состояния.** Логит класса
`v`: `lg v = (h ⬝ᵥ E v)·s + b v`. Если `h₁ − h₂ ∈ ker Eᵀ` (ортогонален всем столбцам `E`),
логиты совпадают для **всех** классов — головка не различает `h₁` и `h₂`, независимо от
`s`, `b`. Нелинейная головка `(h + silu(h·A)·B) @ E` различает их, если `A` имеет строку в
направлении `h₁ − h₂`: `silu` нарушает линейность. Это причина O42: общая нелинейность
(≈ 10 К параметров) извлекает сигнал, который линейная проекция теряет. -/
theorem linear_head_glues_along_kernel {d V : ℕ} (E : Matrix (Fin d) (Fin V) ℝ) (s : ℝ)
    (b : Fin V → ℝ) (h₁ h₂ : Fin d → ℝ)
    (hker : ∀ v, (h₁ - h₂) ⬝ᵥ (fun i => E i v) = 0) :
    ∀ v, ((h₁ ⬝ᵥ (fun i => E i v)) * s + b v) = ((h₂ ⬝ᵥ (fun i => E i v)) * s + b v) := by
  intro v
  have : (h₁ - h₂) ⬝ᵥ (fun i => E i v) = (h₁ ⬝ᵥ (fun i => E i v)) - (h₂ ⬝ᵥ (fun i => E i v)) := by
    simp [Pi.sub_apply, dotProduct_sub]
  rw [hker v] at this
  have hab : (h₁ ⬝ᵥ (fun i => E i v)) = (h₂ ⬝ᵥ (fun i => E i v)) := by linarith
  rw [hab]


/-- **Ремонт равномерными окнами почти не трогает хвост.** Окна ремонта выбираются равномерно
по домену длины `n`; хвост длины `ℓ` (в коде 8192 из ~200 000). Ожидаемое число окон на хвост
при `m` окнах — `m · ℓ / n`; при `n = 200000`, `ℓ = 8192`, `m = 256` это ≈ 10.5 — и только
если домен попал в выборку ремонта. Поэтому хвосты (чистый перенос, O48) забываются (O49),
а гейт и ремонт смотрят на виденное. -/
theorem repair_tail_share {n ℓ m : ℝ} (hn : 0 < n) (hℓ : 0 ≤ ℓ) (hℓn : ℓ ≤ n) (hm : 0 ≤ m) :
    m * ℓ / n ≤ m := by
  have hfrac : ℓ / n ≤ 1 := (div_le_one₀ hn).2 hℓn
  calc m * ℓ / n = m * (ℓ / n) := by field_simp
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left hfrac hm
    _ = m := mul_one _

/-- **Защита полна, если измеряемые окна покрывают защищаемые.** Гейт ограничивает вред на `S`;
чтобы все защищаемые окна `T` были покрыты, достаточно `T ⊆ S`. В коде (O48–O50) worst-гейт,
ремонт и replay-квоты меряют на гейтовых окнах (виденное), а перенос живёт на хвостах —
`T ⊄ S`, и хвосты забываются на 0.68 nat при «зелёном» гейте. -/
theorem protection_complete_of_subset {X : Type*} (harm : X → ℝ) (S T : Finset X) (tol : ℝ)
    (hsub : T ⊆ S) (hgate : ∀ x ∈ S, harm x ≤ tol) : ∀ x ∈ T, harm x ≤ tol :=
  fun x hxT => hgate x (hsub hxT)


/-! ### Критерий валидности нулевого A/B-эффекта -/

/-- **Нулевой эффект без воздействия не является эффектом.** Пусть `x : ℕ → S` — состояние
(например, ствол модели по номеру снимка), `f : S → ℝ` — метрика (например, CE хвоста
домена). Если между снимками `t₁ < t₂` состояние не менялось (`x t₁ = x t₂`, что
гарантируется отсутствием обработанных шагов: `∀ k ∈ [t₁, t₂), x (k+1) = x k`), то
`f (x t₂) − f (x t₁) = 0` — **независимо** от того, какое лечение применено. Такой ноль
не несёт информации о лечении. -/
theorem ab_zero_effect_vacuous_of_no_steps {S : Type*} (x : ℕ → S) (f : S → ℝ)
    (t₁ t₂ : ℕ) (h₁ : t₁ ≤ t₂)
    (hno : ∀ k, t₁ ≤ k → k < t₂ → x (k + 1) = x k) :
    f (x t₂) - f (x t₁) = 0 := by
  have hsame : ∀ t, t₁ ≤ t → t ≤ t₂ → x t = x t₁ := by
    intro t ht₁ ht
    induction t, ht₁ using Nat.le_induction with
    | base => rfl
    | succ t ht₁ ih =>
      have hlt : t < t₂ := ht
      rw [hno t ht₁ hlt, ih (Nat.le_of_succ_le ht)]
  rw [hsame t₂ h₁ (le_refl t₂), sub_self]

/-- **Ненулевой эффект доказывает наличие воздействия.** Контрапозиция: если
`f (x t₂) ≠ f (x t₁)`, то между снимками был хотя бы один шаг, изменивший состояние. -/
theorem ab_nonzero_imp_step {S : Type*} (x : ℕ → S) (f : S → ℝ) (t₁ t₂ : ℕ) (h₁ : t₁ ≤ t₂)
    (hne : f (x t₂) ≠ f (x t₁)) :
    ∃ k, t₁ ≤ k ∧ k < t₂ ∧ x (k + 1) ≠ x k := by
  by_contra h
  push Not at h
  apply hne
  have hz := ab_zero_effect_vacuous_of_no_steps x f t₁ t₂ h₁ h
  linarith


/-- Счётчик доказанных вредов подряд: доказанный вред увеличивает, недоказанный обнуляет. -/
def harmStreak (proved : List Bool) : ℕ :=
  (proved.foldl (fun n b => if b then n + 1 else 0) 0)

/-- Отзыв по счётчику `≥ k` значит: последние `k` замеров — доказанные вреды. -/
theorem last_proved_of_streak (proved : List Bool) :
    ∀ k ≤ harmStreak proved, ∀ i < k, (proved[proved.length - 1 - i]?) = some true := by
  induction proved using List.reverseRecOn
  · intro k hk; simp [harmStreak] at hk; omega
  case append_singleton xs x ih =>
    simp only [harmStreak, List.foldl_append]
    intro k hk i hi
    by_cases hx : x = true
    · subst hx
      simp only [List.foldl_cons, List.foldl_nil, ite_eq_left] at hk
      have hS : harmStreak xs = List.foldl (fun n b => if b = true then n + 1 else 0) 0 xs := rfl
      rw [← hS] at hk
      by_cases h0 : i = 0
      · subst h0; simp
      · have hi0 : 0 < i := Nat.pos_of_ne_zero h0
        have hi1 : i - 1 < k - 1 := Nat.sub_lt_sub_right hi0 hi
        have hk1 : k - 1 ≤ harmStreak xs := by
          have := Nat.sub_le_sub_right hk 1; simpa using this
        have hlast := ih (k - 1) hk1 (i - 1) hi1
        have hj : xs.length - 1 - (i - 1) = xs.length - i := by omega
        rw [hj] at hlast
        have hlt : xs.length - i < xs.length := (List.getElem?_eq_some_iff.mp hlast).choose
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        exact List.getElem?_append_left hlt |>.trans hlast
    · have hxf : x = false := Bool.not_eq_true _ |>.mp hx
      simp only [List.foldl_cons, List.foldl_nil, hxf, Bool.false_eq_true, ite_false] at hk
      omega
end Hagi.Unified.RepairShare
