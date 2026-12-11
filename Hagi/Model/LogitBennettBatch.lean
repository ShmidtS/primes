/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.LogitBennett

/-!
# LogitBennettBatch — точный батчевый Беннетт (синтез V13, B.2)

Скалярный `bennett_majorant` (`LogitBennett`) суммируется по батчу: при общем
сдвиге логита `h` средняя logit-потеря мажорируется **средней кривизной**
`c̄ = mean σ(tᵢ)(1−σ(tᵢ))` и средним градиентом `ḡ = mean σ(tᵢ)`:

* `batchLoss` — `L̄(h) = (1/n)·Σ logitLoss(tᵢ + h)`;
* `batch_majorant` — `L̄(h) − L̄(0) − ḡ·h ≤ c̄·(e^{|h|} − 1 − |h|)`

* `bennettB` — мажоранта как функция шага: `B(h) = −g·h + c·(e^h − 1 − h)`;
* `bennettB_argmin_unique`/`bennettB_argmin` — при `g > 0`, `c > 0` точка
  `h* = ln(1 + g/c)` — единственный глобальный минимум `B` (MVT по знаку `B'`);
* `bennettB_min_value` — `B(h*) = g − (g + c)·ln(1 + g/c)`;
* `bennettB_min_neg` — `B(h*) < 0`: минимум мажоранты строго отрицателен
  (через строгую оценку `log_one_add_lower_bound`: `x/(1+x) < ln(1+x)`).

Это глобальный минимум верхней оценки, а не корень уравнения
«выигрыш = 0» (аудит §C о Беннетте). Для батча: `g = ḡ`, `c = c̄`.

## Bennett-mix: когда `min(F, H)` выпукла

В коде (`certified_step`) мажоранта — `Σ_b min(f_b, h_b) + 2η²ρD²`, где
`f_b` — ветвь Беннетта, `h_b` — квадратичная (якобиан); корень её производной
ищется бисекцией. Без общих членов: `F = c·(e^{ηM} − 1 − ηM)`, `H = d·η²`.

* `exp_lower_half_sq` — `1 + x + x²/2 ≤ e^x` при `x ≥ 0`;
* `mixDiff_nonneg_of_curv` — **если `2d ≤ c·M²`** (в единицах кода
  `Var_b ≥ R²/(4B)`), то `F ≥ H` на `[0, ∞)`: `min = H`, ветвь выпукла,
  бисекка по производной корректна.

Если `2d > c·M²` — ветви склеиваются, и в точке склейки производная `min`
падает (бумажный анализ, не доказано): `min(F, H)` невыпукла, и корень
производной без проверки монотонности глобальным минимумом не гарантирован.

-/

open Hagi.Model.LogitSelfConcord Hagi.Model.LogitBennett
open Set
namespace Hagi.Model
/-- Средняя logit-потеря батча при общем сдвиге логита `h`. -/
noncomputable def batchLoss {n : ℕ} (t : Fin n → ℝ) (h : ℝ) : ℝ :=
  (∑ i, logitLoss (t i + h)) / (n : ℝ)

/-- **Батчевый Беннетт (точный).** Средняя потеря батча при общем сдвиге `h`
мажорируется средней кривизной `c̄ = mean σ(1−σ)`: 
`L̄(h) − L̄(0) − h·ḡ ≤ c̄·(e^{|h|} − 1 − |h|)`, где `ḡ = mean σ(t)`. -/
theorem batch_majorant {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (h : ℝ) :
    batchLoss t h - batchLoss t 0 - ((∑ i, Real.sigmoid (t i)) / (n : ℝ)) * h
      ≤ ((∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) / (n : ℝ))
          * (Real.exp |h| - 1 - |h|) := by
  unfold batchLoss
  have key : (∑ i, (logitLoss (t i + h) - logitLoss (t i) - Real.sigmoid (t i) * h))
      ≤ ∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i)) * (Real.exp |h| - 1 - |h|) :=
    Finset.sum_le_sum fun i _ => bennett_majorant (t i) h
  have hsplit : (∑ i, (logitLoss (t i + h) - logitLoss (t i) - Real.sigmoid (t i) * h))
      = (∑ i, logitLoss (t i + h)) - (∑ i, logitLoss (t i)) - (∑ i, Real.sigmoid (t i)) * h := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsplit2 : (∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i)) * (Real.exp |h| - 1 - |h|))
      = (∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) * (Real.exp |h| - 1 - |h|) := by
    rw [← Finset.sum_mul]
  rw [hsplit, hsplit2] at key
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [add_zero]
  have hle := div_le_div_of_nonneg_right key hn0.le
  have e1 : (∑ i, logitLoss (t i + h)) - (∑ i, logitLoss (t i)) - (∑ i, Real.sigmoid (t i)) * h
      = (∑ i, logitLoss (t i + h)) - (∑ i, logitLoss (t i))
        - ((∑ i, Real.sigmoid (t i)) / (n : ℝ)) * h * (n : ℝ) := by
    field_simp
  have e2 : (∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) * (Real.exp |h| - 1 - |h|)
      = ((∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) / (n : ℝ))
          * (Real.exp |h| - 1 - |h|) * (n : ℝ) := by
    field_simp
  rw [e1, e2, sub_div, sub_div] at hle
  convert hle using 1 <;> field_simp
/-- Мажоранта Беннетта (по `h ≥ 0`): `B(h) = −g·h + c·(e^h − 1 − h)`. -/
noncomputable def bennettB (g c h : ℝ) : ℝ := -g * h + c * (Real.exp h - 1 - h)

theorem hasDerivAt_bennettB (g c h : ℝ) :
    HasDerivAt (bennettB g c) (-g + c * (Real.exp h - 1)) h := by
  unfold bennettB
  have e0 : (fun x => Real.exp x - 1 - x) = ((Real.exp : ℝ → ℝ) - fun _ : ℝ => (1:ℝ)) - (id : ℝ → ℝ) := by
    funext x; simp
  have e1 : (fun x => c * (Real.exp x - 1 - x)) = (fun x => c) * (((Real.exp : ℝ → ℝ) - fun _ : ℝ => (1:ℝ)) - (id : ℝ → ℝ)) := by
    funext x; simp
  have e2 : (fun x => -g * x) = (fun x => -g) * id := by funext x; simp
  have e3 : (fun x => -g * x + c * (Real.exp x - 1 - x))
      = (fun x => -g) * id + (fun x => c) * (((Real.exp : ℝ → ℝ) - fun _ : ℝ => (1:ℝ)) - (id : ℝ → ℝ)) := by
    funext x; simp
  rw [e3]
  have h1 := ((Real.hasDerivAt_exp h).sub (hasDerivAt_const h (1:ℝ))).sub (hasDerivAt_id h)
  have h2 := (hasDerivAt_const h c).mul h1
  have h3 := (hasDerivAt_const h (-g)).mul (hasDerivAt_id h)
  have h4 := h3.add h2
  simpa only [zero_add, mul_zero, sub_zero, mul_one, id_eq, zero_mul] using h4

theorem continuous_bennettB (g c : ℝ) : Continuous (bennettB g c) := by
  unfold bennettB
  exact ((continuous_const.mul continuous_id).add
    (continuous_const.mul ((Real.continuous_exp.sub continuous_const).sub continuous_id)))

/-- Знак производной `B'` относительно `h*`. -/
theorem bennettB_deriv_lt (g c x : ℝ) (hg : 0 < g) (hc : 0 < c)
    (hx : Real.exp x < 1 + g / c) : -g + c * (Real.exp x - 1) < 0 := by
  have h1 : c * Real.exp x < c * (1 + g / c) := mul_lt_mul_of_pos_left hx hc
  have h2 : c * (1 + g / c) = c + g := by field_simp
  rw [h2] at h1
  linarith

theorem bennettB_deriv_gt (g c x : ℝ) (hg : 0 < g) (hc : 0 < c)
    (hx : 1 + g / c < Real.exp x) : 0 < -g + c * (Real.exp x - 1) := by
  have h1 : c * (1 + g / c) < c * Real.exp x := mul_lt_mul_of_pos_left hx hc
  have h2 : c * (1 + g / c) = c + g := by field_simp
  rw [h2] at h1
  linarith

/-- **Единственный минимум мажоранты.** При `g > 0`, `c > 0` точка
`h* = ln(1 + g/c)` — глобальный минимум `B`, и при `h ≠ h*` неравенство
строгое (MVT: `B' < 0` левее `h*`, `B' > 0` правее). -/
theorem bennettB_argmin_unique (g c : ℝ) (hg : 0 < g) (hc : 0 < c) (h : ℝ)
    (hne : h ≠ Real.log (1 + g / c)) : bennettB g c (Real.log (1 + g / c)) < bennettB g c h := by
  have hstar : Real.exp (Real.log (1 + g / c)) = 1 + g / c := Real.exp_log (by linarith [div_pos hg hc])
  have hcont : Continuous (bennettB g c) := continuous_bennettB g c
  have hd : ∀ x, HasDerivAt (bennettB g c) (-g + c * (Real.exp x - 1)) x := hasDerivAt_bennettB g c
  rcases lt_trichotomy h (Real.log (1 + g / c)) with hlt | heq | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (bennettB g c)
        (fun x => -g + c * (Real.exp x - 1)) hlt hcont.continuousOn (fun x _ => hd x)
    have hξ' : -g + c * (Real.exp ξ - 1) < 0 :=
      bennettB_deriv_lt g c ξ hg hc (by rw [← hstar]; exact Real.exp_lt_exp.mpr hξ.2)
    have hs : (-g + c * (Real.exp ξ - 1)) * (Real.log (1 + g / c) - h) < 0 :=
      mul_neg_of_neg_of_pos hξ' (sub_pos.mpr hlt)
    rw [hslope] at hs
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hs
    linarith
  · exact absurd heq hne
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (bennettB g c)
        (fun x => -g + c * (Real.exp x - 1)) hgt hcont.continuousOn (fun x _ => hd x)
    have hξ' : 0 < -g + c * (Real.exp ξ - 1) :=
      bennettB_deriv_gt g c ξ hg hc (by rw [← hstar]; exact Real.exp_lt_exp.mpr hξ.1)
    have hs : 0 < (-g + c * (Real.exp ξ - 1)) * (h - Real.log (1 + g / c)) :=
      mul_pos hξ' (sub_pos.mpr hgt)
    rw [hslope] at hs
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hs
    linarith

/-- **Оптимальный шаг мажоранты — её глобальный минимум** (нестрого). -/
theorem bennettB_argmin (g c : ℝ) (hg : 0 < g) (hc : 0 < c) (h : ℝ) :
    bennettB g c (Real.log (1 + g / c)) ≤ bennettB g c h := by
  rcases eq_or_ne h (Real.log (1 + g / c)) with heq | hne
  · rw [heq]
  · exact (bennettB_argmin_unique g c hg hc h hne).le

/-- **Значение минимума:** `B(h*) = g − (g + c)·ln(1 + g/c) < 0` —
гарантированное убывание мажоранты строго положительно при `g > 0`. -/
theorem bennettB_min_value (g c : ℝ) (hg : 0 < g) (hc : 0 < c) :
    bennettB g c (Real.log (1 + g / c)) = g - (g + c) * Real.log (1 + g / c) := by
  unfold bennettB
  rw [Real.exp_log (by linarith [div_pos hg hc])]
  have e : c * (1 + g / c - 1 - Real.log (1 + g / c))
      = c * (1 + g / c) - c - c * Real.log (1 + g / c) := by ring
  have h2 : c * (1 + g / c) = c + g := by field_simp
  rw [e, h2]
  ring

/-- Классическая строгая нижняя оценка: `x/(1+x) < ln(1+x)` при `x > 0`. -/
theorem log_one_add_lower_bound (x : ℝ) (hx : 0 < x) : x / (1 + x) < Real.log (1 + x) := by
  have hy : (0:ℝ) < 1 / (1 + x) := by positivity
  have hy1 : 1 / (1 + x) ≠ 1 := by
    intro h
    have : (1:ℝ) = 1 + x := by
      have := congrArg (fun t => t * (1 + x)) h
      field_simp at this
      exact this
    linarith
  have h := Real.log_lt_sub_one_of_pos hy hy1
  have hinv : Real.log (1 / (1 + x)) = -Real.log (1 + x) := by
    rw [Real.log_div (by positivity) (by positivity)]
    simp
  rw [hinv] at h
  have h2 : 1 / (1 + x) - 1 = -x / (1 + x) := by field_simp; ring
  rw [h2] at h
  have h' := h
  rw [neg_div] at h'
  exact lt_of_neg_lt_neg h'

theorem bennettB_min_neg (g c : ℝ) (hg : 0 < g) (hc : 0 < c) :
    bennettB g c (Real.log (1 + g / c)) < 0 := by
  rw [bennettB_min_value g c hg hc]
  have hlow : (g / c) / (1 + g / c) < Real.log (1 + g / c) := log_one_add_lower_bound _ (div_pos hg hc)
  have hratio : (g / c) / (1 + g / c) = g / (c + g) := by field_simp
  rw [hratio] at hlow
  have h1 : (g + c) * (g / (c + g)) < (g + c) * Real.log (1 + g / c) :=
    mul_lt_mul_of_pos_left hlow (add_pos hg hc)
  have h2 : (g + c) * (g / (c + g)) = g := by field_simp; ring
  rw [h2] at h1
  linarith


/-- Нижняя оценка экспоненты: `1 + x + x²/2 ≤ e^x` при `x ≥ 0`
(через монотонность `e^x − 1 − x − x²/2`: производная `e^x − 1 − x ≥ 0`). -/
theorem exp_lower_half_sq (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0; norm_num
  · let f : ℝ → ℝ := fun y => Real.exp y - 1 - y - y ^ 2 / 2
    have hf : ∀ y, HasDerivAt f (Real.exp y - 1 - y) y := by
      intro y
      have heq : f = (fun _ : ℝ => (1:ℝ)) * (Real.exp : ℝ → ℝ) - (fun _ : ℝ => (1:ℝ)) * (fun _ : ℝ => (1:ℝ))
          - (fun _ : ℝ => (1:ℝ)) * (id : ℝ → ℝ) - (fun _ : ℝ => (1 / 2 : ℝ)) * (fun z : ℝ => z ^ 2) := by
        funext z; dsimp [f]; simp only [one_div, mul_comm, mul_one]; ring
      rw [heq]
      have e1 := (hasDerivAt_const y (1:ℝ)).mul (Real.hasDerivAt_exp y)
      have e2 := (hasDerivAt_const y (1:ℝ)).mul (hasDerivAt_const y (1:ℝ))
      have e3 := (hasDerivAt_const y (1:ℝ)).mul (hasDerivAt_id y)
      have e4 := (hasDerivAt_const y (1 / 2 : ℝ)).mul ((hasDerivAt_id y).pow 2)
      exact (((e1.sub e2).sub e3).sub e4).congr_deriv (by norm_num [pow_succ]; ring)
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) :=
      fun y hy => (hf y).differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn f (Set.Icc 0 x) :=
      (((Real.continuous_exp.sub continuous_const).sub continuous_id).sub
        ((continuous_id.pow 2).mul continuous_const)).continuousOn
    have hmono : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff ?_
      intro y hy
      rw [(hf y).deriv]
      have := Real.add_one_le_exp y
      linarith
    have h0v : f 0 = 0 := by { simp [f] }
    have hle := hmono (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos.le
    rw [h0v] at hle
    dsimp [f] at hle
    linarith

/-- Разность ветвей Bennett-mix (без общего члена `−ηA_b`):
`ψ(η) = c·(e^{ηM} − 1 − ηM) − d·η²`, то есть `F − H`. -/
noncomputable def mixDiff (c d M η : ℝ) : ℝ := c * (Real.exp (η * M) - 1 - η * M) - d * η ^ 2

/-- **Случай A — Беннеттова ветвь не выше якобиановой.** Если `c ≥ 0`, `M ≥ 0` и
`2d ≤ c·M²` (в единицах кода `Var_b ≥ R²/(4B)`), то `ψ ≥ 0` на `[0, ∞)`:
`min(F, H) = H` — `min` совпадает с квадратичной ветвью и потому выпукла,
и бисекция по производной мажоранты корректна. -/
theorem mixDiff_nonneg_of_curv (c d M η : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hcurv : 2 * d ≤ c * M ^ 2) (hη : 0 ≤ η) : 0 ≤ mixDiff c d M η := by
  unfold mixDiff
  have hx : 0 ≤ η * M := mul_nonneg hη hM
  have hexp := exp_lower_half_sq (η * M) hx
  have hsq : (η * M) ^ 2 = η ^ 2 * M ^ 2 := by ring
  have h1 : c * ((η * M) ^ 2 / 2) ≤ c * (Real.exp (η * M) - 1 - η * M) := by
    have : (η * M) ^ 2 / 2 ≤ Real.exp (η * M) - 1 - η * M := by linarith
    exact mul_le_mul_of_nonneg_left this hc
  have h2 : c * ((η * M) ^ 2 / 2) - d * η ^ 2 = η ^ 2 * (c * M ^ 2 / 2 - d) := by
    rw [hsq]; ring
  have h3 : 0 ≤ η ^ 2 * (c * M ^ 2 / 2 - d) := mul_nonneg (sq_nonneg η) (by linarith)
  linarith

end Hagi.Model
