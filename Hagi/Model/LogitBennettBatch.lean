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

Если `2d > c·M²` — случай B (`mixDiff_neg_near_zero`): на `(0, δ)`,
`δ = ln(2d/(c·M²))/M`, разность `ψ = F − H` строго отрицательна, то есть
`min = F` у нуля; `mixDiff_pos_far` — при `η·M ≥ 8`, `256·d < η²·c·M⁴`
ветвь Беннетта выше; `mixDiff_glue_exists` — точка склейки существует (IVT).
Структура `ψ′` в случае B (`mixDelta` = `ln(2d/(c·M²))/M`): `ψ′` строго убывает
левее `δ`, строго возрастает правее, `ψ′ < 0` на `(0, δ)`, и нуль `ψ′` на
`(0, ∞)` не более одного (`mixDiff_deriv_zero_unique`).
Существование `η₂` (`mixDiff_deriv_zero_exists`), характеризация
(`mixDiff_deriv_min_char`: `ψ < 0` на `(0, η₂)`, `ψ′ > 0` после),
строгая монотонность `ψ` на `[η₂, ∞)` (`mixDiff_root_unique'`) и итог:
точка склейки на `(0, ∞)` единственна (`mixDiff_glue_unique`), в ней `ψ′ > 0`
(`mixDiff_root_unique`). Следствие: `min(F, H)` невыпукла в точке склейки,
и корень производной без проверки монотонности глобальным минимумом не
гарантирован. Аргмин задаётся явно (`bennettMix_argmin`): минимум
`min(F, H)` на `[0, ∞)` достигается в `xH = max η₃ (g/(2d))` либо в точке
`xF ∈ [0, η₃]`, минимизирующей `F` на `[0, η₃]` (родовая лемма
`min_split_argmin`, знак `ψ` — `mixDiff_sign_split`, явный аргмин `H` —
`bennettMix_H_min`). Полная картина (`bennettMix_argmin_any`): минимум
`min(F, H)` на `[0, ∞)` существует всегда; при `g ≤ 0` он в нуле
(`bennettMix_argmin_neg_g`), в случае A — в `g/(2d)`, аргмине квадратичной
ветви (`bennettMix_argmin_caseA`: там `ψ = F − H ≥ 0` и `min = H`), в случае B
— среди двух кандидатов. Гарантия убывания (`bennettMix_descent_bound`,
`_strict`): при `g > 0` аргмин `x₀ > 0` и `G x₀ ≤ −g²/(4d) < 0` (в точке
`a = g/(2d)` квадратичная ветвь равна `−g²/(4d)`, а `G ≤ H`). Мост к потерям
(`bennettMix_loss_descent`): если `ΔL ≤ G` на `[0, ∞)`, то `ΔL x₀ ≤ −g²/(4d)`.
Ветвь Беннетта — доказанная мажоранта реальных потерь
(`batchLoss_majorant_F`); квадратичная ветвь мажорантой потерь в этом модуле
не доказана (посылка). Точка склейки в случае B существует без
дополнительных посылок (`mixDiff_root_exists`). Мажоранта кода с членом
нелинейного остатка `2η²ρD²` — это `Gκ = min(F + κη², (d+κ)η² − gη)`
(`bennettMixF'`, `bennettMixH'`): разность ветвей та же `ψ`, поэтому случай
A/B и точка склейки от `κ` не зависят, и при `κ ≥ 0`, `d + κ > 0`, `g ≥ 0`
аргмин существует и `Gκ x₀ ≤ −g²/(4(d+κ))` (`bennettMix_argmin_reg`).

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

theorem mixDiff_deriv2 (c d M η : ℝ) :
    HasDerivAt (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (c * M * (Real.exp (η * M) * M) - 2 * d) η := by
  have heq : (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      = (fun _ : ℝ => c * M) * ((Real.exp : ℝ → ℝ) ∘ (fun x : ℝ => x * M) - fun _ : ℝ => (1:ℝ))
        - (fun _ : ℝ => 2 * d) * (id : ℝ → ℝ) := by
    funext z; simp
  rw [heq]
  have hexp : HasDerivAt ((Real.exp : ℝ → ℝ) ∘ (fun x : ℝ => id x * M))
      (Real.exp (η * M) * M) η :=
    (Real.hasDerivAt_exp (η * M)).comp η (((hasDerivAt_id η).mul_const M).congr_deriv (by ring))
  have hinner : HasDerivAt ((Real.exp : ℝ → ℝ) ∘ (fun x : ℝ => x * M) - fun _ : ℝ => (1:ℝ))
      (Real.exp (η * M) * M - 0) η := (hexp.sub (hasDerivAt_const η (1:ℝ))).congr_deriv (by simp)
  have h2 := (hasDerivAt_const η (c * M)).mul hinner
  have h3 := (hasDerivAt_const η (2 * d)).mul (hasDerivAt_id η)
  exact (h2.sub h3).congr_deriv (by simp)

theorem hasDerivAt_scale (M η : ℝ) : HasDerivAt (fun x : ℝ => x * M) M η := by
  have h : HasDerivAt (fun x : ℝ => x * M) (1 * M) η := (hasDerivAt_id η).mul_const M
  exact h.congr_deriv (by ring)

theorem hasDerivAt_comp_exp_scale (M η : ℝ) :
    HasDerivAt ((Real.exp : ℝ → ℝ) ∘ (fun x : ℝ => x * M)) (Real.exp (η * M) * M) η :=
  (Real.hasDerivAt_exp (η * M)).comp η (hasDerivAt_scale M η)

theorem mixDiff_deriv (c d M η : ℝ) :
    HasDerivAt (mixDiff c d M) (c * M * (Real.exp (η * M) - 1) - 2 * d * η) η := by
  unfold mixDiff
  have heq : (fun x => c * (Real.exp (x * M) - 1 - x * M) - d * x ^ 2)
      = (fun _ : ℝ => c) * (((Real.exp : ℝ → ℝ) ∘ (fun x : ℝ => x * M))
          - (fun _ : ℝ => (1:ℝ)) - (fun x : ℝ => x * M))
        - (fun _ : ℝ => d) * (fun z : ℝ => z ^ 2) := by
    funext z; simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  rw [heq]
  have hexp := hasDerivAt_comp_exp_scale M η
  have hinner := (hexp.sub (hasDerivAt_const η (1:ℝ))).sub (hasDerivAt_scale M η)
  have h2 := (hasDerivAt_const η c).mul hinner
  have h3 := (hasDerivAt_const η d).mul ((hasDerivAt_id η).pow 2)
  have h := h2.sub h3
  exact h.congr_deriv (by simp [pow_succ]; ring)

theorem continuous_mixDiff_deriv (c d M : ℝ) :
    Continuous (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) :=
  ((continuous_const.mul ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
    continuous_const)).sub (continuous_const.mul continuous_id))

/-- Дробь с положительным знаменателем отрицательна ⇒ числитель отрицателен. -/
theorem neg_of_div_neg_of_pos {a b : ℝ} (hb : 0 < b) (h : a / b < 0) : a < 0 := by
  rcases lt_or_ge a 0 with ha | ha
  · exact ha
  · have : 0 ≤ a / b := div_nonneg ha hb.le
    linarith

/-- **Случай B — вблизи нуля Беннеттова ветвь ниже.** Если `c·M² < 2d`, то на
`(0, δ)`, `δ = ln(2d/(c·M²))/M > 0`, разность `ψ = F − H` строго отрицательна:
`ψ″ < 0` на `(0, δ)` ⇒ `ψ′ < 0` ⇒ `ψ < 0`. Значит `min(F, H) = F` у нуля. -/
theorem mixDiff_neg_near_zero (c d M : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) : ∀ η, 0 < η → η < Real.log (2 * d / (c * M ^ 2)) / M →
    mixDiff c d M η < 0 := by
  intro η hη hηδ
  have hratio : 1 < 2 * d / (c * M ^ 2) := (one_lt_div (by positivity)).2 hcurv
  have hlog : 0 < Real.log (2 * d / (c * M ^ 2)) := Real.log_pos hratio
  -- ψ″ < 0 на (0, δ)
  have hsecond : ∀ ξ, 0 < ξ → ξ < Real.log (2 * d / (c * M ^ 2)) / M →
      c * M * (Real.exp (ξ * M) * M) - 2 * d < 0 := by
    intro ξ hξ hξδ
    have hξM : ξ * M < Real.log (2 * d / (c * M ^ 2)) := (lt_div_iff₀ hM).1 hξδ
    have hexp0 : Real.exp (ξ * M) < Real.exp (Real.log (2 * d / (c * M ^ 2))) := (Real.exp_lt_exp).2 hξM
    have hexp : Real.exp (ξ * M) < 2 * d / (c * M ^ 2) := by
      rw [Real.exp_log (by positivity)] at hexp0; exact hexp0
    have hmul : c * M ^ 2 * Real.exp (ξ * M) < c * M ^ 2 * (2 * d / (c * M ^ 2)) :=
      mul_lt_mul_of_pos_left hexp (mul_pos hc (sq_pos_of_pos hM))
    have hcancel : c * M ^ 2 * (2 * d / (c * M ^ 2)) = 2 * d := by field_simp
    rw [hcancel] at hmul
    nlinarith [hmul]
  have hd2 : ∀ x, HasDerivAt (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (c * M * (Real.exp (x * M) * M) - 2 * d) x := mixDiff_deriv2 c d M
  have hcont0 : Continuous (mixDiff c d M) := by
    unfold mixDiff; continuity
  -- ψ′(η) < 0
  have hd1 : ∀ x, HasDerivAt (mixDiff c d M) (c * M * (Real.exp (x * M) - 1) - 2 * d * x) x :=
    mixDiff_deriv c d M
  have hcont1 : Continuous (mixDiff c d M) := hcont0
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (fun x => c * M * (Real.exp (x * M) * M) - 2 * d) hη (continuous_mixDiff_deriv c d M).continuousOn (fun z _ => hd2 z)
  have hξ0 : 0 < ξ := hξ.1
  have hξδ : ξ < Real.log (2 * d / (c * M ^ 2)) / M := lt_trans hξ.2 hηδ
  have hneg2 : c * M * (Real.exp (ξ * M) * M) - 2 * d < 0 := hsecond ξ hξ0 hξδ
  have hderiv0 : (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) 0 = 0 := by simp
  have hslope' : c * M * (Real.exp (η * M) - 1) - 2 * d * η < 0 := by
    have hdiv : (c * M * (Real.exp (η * M) - 1) - 2 * d * η
        - (c * M * (Real.exp (0 * M) - 1) - 2 * d * 0)) / (η - 0) < 0 := by
      rw [← hslope]; exact hneg2
    have hpos : 0 < η - 0 := by positivity
    have hnum := neg_of_div_neg_of_pos hpos hdiv
    simpa using hnum
  -- ψ(η) < 0
  obtain ⟨ζ, hζ, hslope1⟩ := exists_hasDerivAt_eq_slope (mixDiff c d M)
      (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) hη hcont1.continuousOn (fun z _ => hd1 z)
  have hζ0 : 0 < ζ := hζ.1
  have hζδ : ζ < Real.log (2 * d / (c * M ^ 2)) / M := lt_trans hζ.2 hηδ
  have hneg1 : c * M * (Real.exp (ζ * M) - 1) - 2 * d * ζ < 0 := by
    obtain ⟨ξ', hξ', hslope'⟩ := exists_hasDerivAt_eq_slope
        (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
        (fun x => c * M * (Real.exp (x * M) * M) - 2 * d) hζ0 (continuous_mixDiff_deriv c d M).continuousOn (fun z _ => hd2 z)
    have hξδ' : ξ' < Real.log (2 * d / (c * M ^ 2)) / M := lt_trans hξ'.2 hζδ
    have hn : c * M * (Real.exp (ξ' * M) * M) - 2 * d < 0 := hsecond ξ' hξ'.1 hξδ'
    have hdiv : (c * M * (Real.exp (ζ * M) - 1) - 2 * d * ζ
        - (c * M * (Real.exp (0 * M) - 1) - 2 * d * 0)) / (ζ - 0) < 0 := by
      rw [← hslope']; exact hn
    have hpos : 0 < ζ - 0 := by positivity
    have hnum := neg_of_div_neg_of_pos hpos hdiv
    simpa using hnum
  have hzero : mixDiff c d M 0 = 0 := by unfold mixDiff; simp
  have hneg1' := hneg1
  rw [hslope1] at hneg1'
  have hfinal : (mixDiff c d M η - mixDiff c d M 0) / (η - 0) < 0 := hneg1'
  have hposη : 0 < η - 0 := by positivity
  have hnum := neg_of_div_neg_of_pos hposη hfinal
  rw [hzero] at hnum
  linarith [hnum]


/-- Четвёртая степень через половинный аргумент: `x⁴/64 ≤ e^x` при `x ≥ 0`. -/
theorem exp_ge_quarter_pow (x : ℝ) (hx : 0 ≤ x) : x ^ 4 / 64 ≤ Real.exp x := by
  have h := exp_lower_half_sq (x / 2) (by linarith)
  have hnn : 0 ≤ 1 + x / 2 + (x / 2) ^ 2 / 2 := by positivity
  have he : 0 ≤ Real.exp (x / 2) := Real.exp_nonneg _
  have ha : (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) := by linarith
  have hsq : (1 + x / 2 + (x / 2) ^ 2 / 2) * ((x / 2) ^ 2 / 2)
      ≤ Real.exp (x / 2) * Real.exp (x / 2) := mul_le_mul h ha (by positivity) he
  have hself : ((x / 2) ^ 2 / 2) * ((x / 2) ^ 2 / 2)
      ≤ (1 + x / 2 + (x / 2) ^ 2 / 2) * ((x / 2) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpow : (x / 2) ^ 2 / 2 * ((x / 2) ^ 2 / 2) = x ^ 4 / 64 := by ring
  rw [hpow] at hself
  have hsplit : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  exact hself.trans hsq

/-- При `x ≥ 8` четвёртая степень с коэффициентом `1/128` перекрывает `1 + x`. -/
theorem quartic_far (x : ℝ) (hx : 8 ≤ x) : 1 + x ≤ x ^ 4 / 128 := by
  have hpos : 0 ≤ x := by linarith
  have h3 : 512 ≤ x ^ 3 := by nlinarith [sq_nonneg (x - 8), mul_nonneg hpos hpos]
  have hx128 : 0 ≤ x / 128 := by positivity
  have hm : 512 * (x / 128) ≤ x ^ 3 * (x / 128) := mul_le_mul_of_nonneg_right h3 hx128
  have hpow : x ^ 3 * (x / 128) = x ^ 4 / 128 := by ring
  rw [hpow] at hm
  have h512 : 512 * (x / 128) = 4 * x := by ring
  rw [h512] at hm
  have h4 : 1 + x ≤ 4 * x := by nlinarith
  linarith

/-- **Случай B — далеко от нуля Беннеттова ветвь выше.** Если `η·M ≥ 8` и
`256·d < η²·c·M⁴`, то `ψ(η) > 0`: экспоненциальный член перекрывает `d·η²`.
Вместе с `mixDiff_neg_near_zero` по IVT между ними есть точка склейки `ψ = 0`. -/
theorem mixDiff_pos_far (c d M η : ℝ) (hc : 0 < c) (hM : 0 < M)
    (h1 : 8 ≤ η * M) (h2 : 256 * d < η ^ 2 * c * M ^ 4) : 0 < mixDiff c d M η := by
  have hx : 0 ≤ η * M := by positivity
  have hexp := exp_ge_quarter_pow (η * M) hx
  have hq := quartic_far (η * M) h1
  have hcore : (η * M) ^ 4 / 128 ≤ Real.exp (η * M) - 1 - η * M := by linarith
  have hmul : c * ((η * M) ^ 4 / 128) ≤ c * (Real.exp (η * M) - 1 - η * M) :=
    mul_le_mul_of_nonneg_left hcore hc.le
  have hpow : c * ((η * M) ^ 4 / 128) = η ^ 2 * (c * M ^ 4 * η ^ 2 / 128) := by ring
  rw [hpow] at hmul
  have hpos : 0 < η ^ 2 := by
    have : 0 < η * M := lt_of_lt_of_le (by positivity) h1
    have : 0 < η := (mul_pos_iff_of_pos_right hM).1 this
    exact sq_pos_of_pos this
  have hhalf : 128 * d < c * M ^ 4 * η ^ 2 := by nlinarith
  have hstep : d * η ^ 2 < η ^ 2 * (c * M ^ 4 * η ^ 2 / 128) := by
    have hm : 128 * d * η ^ 2 < c * M ^ 4 * η ^ 2 * η ^ 2 := by
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hpos hhalf
    have heq1 : 128 * d * η ^ 2 = (d * η ^ 2) * 128 := by ring
    have heq2 : c * M ^ 4 * η ^ 2 * η ^ 2 = (η ^ 2 * (c * M ^ 4 * η ^ 2 / 128)) * 128 := by ring
    rw [heq1, heq2] at hm
    have hm' := (mul_lt_mul_iff_of_pos_right (by norm_num : (0:ℝ) < 128)).1 hm
    exact hm'
  show 0 < c * (Real.exp (η * M) - 1 - η * M) - d * η ^ 2
  linarith
theorem continuous_mixDiff (c d M : ℝ) : Continuous (mixDiff c d M) := by
  unfold mixDiff; continuity

/-- **Существует точка склейки.** Если `ψ < 0` в `a` и `ψ > 0` в `b > a ≥ 0`,
то между ними есть `η` с `ψ(η) = 0` (IVT). Вместе с `mixDiff_neg_near_zero` и
`mixDiff_pos_far` это даёт точку склейки ветвей Bennett-mix в случае B. -/
theorem mixDiff_glue_exists (c d M a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (ha' : mixDiff c d M a < 0) (hb' : 0 < mixDiff c d M b) :
    ∃ η, a < η ∧ η < b ∧ mixDiff c d M η = 0 := by
  have hcont : ContinuousOn (mixDiff c d M) (Set.Icc a b) := (continuous_mixDiff c d M).continuousOn
  have hmem : 0 ∈ Set.Icc (mixDiff c d M a) (mixDiff c d M b) := ⟨by linarith, by linarith⟩
  have h := intermediate_value_Icc (a := a) (b := b) hab.le (f := mixDiff c d M) hcont hmem
  obtain ⟨η, hη, hηeq⟩ := h
  have hηa : a ≤ η := (Set.mem_Icc.mp hη).1
  have hηb : η ≤ b := (Set.mem_Icc.mp hη).2
  refine ⟨η, ?_, ?_, hηeq⟩
  · by_contra hcon
    have : η = a := by linarith
    subst this
    linarith
  · by_contra hcon
    have : η = b := by linarith
    subst this
    linarith

/-- Случай B: параметр `δ = ln(2d/(c·M²))/M` — точка перегиба `ψ`. -/
noncomputable def mixDelta (c d M : ℝ) : ℝ := Real.log (2 * d / (c * M ^ 2)) / M

theorem mixDelta_pos (c d M : ℝ) (hc : 0 < c) (hM : 0 < M) (hcurv : c * M ^ 2 < 2 * d) :
    0 < mixDelta c d M := by
  unfold mixDelta
  have hratio : 1 < 2 * d / (c * M ^ 2) := (one_lt_div (by positivity)).2 hcurv
  exact div_pos (Real.log_pos hratio) hM

/-- Знак второй производной: `ψ″ > 0` правее `δ`. -/
theorem mixDiff_second_pos (c d M ξ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hξ : mixDelta c d M < ξ) :
    0 < c * M * (Real.exp (ξ * M) * M) - 2 * d := by
  have hd : 0 < d := by nlinarith [hcurv]
  have hratio : 0 < 2 * d / (c * M ^ 2) := by positivity
  unfold mixDelta at hξ
  have hlog : Real.log (2 * d / (c * M ^ 2)) < ξ * M := (div_lt_iff₀ hM).1 hξ
  have hexp0 : Real.exp (Real.log (2 * d / (c * M ^ 2))) < Real.exp (ξ * M) :=
    (Real.exp_lt_exp).2 hlog
  rw [Real.exp_log hratio] at hexp0
  have hmul : c * M ^ 2 * (2 * d / (c * M ^ 2)) < c * M ^ 2 * Real.exp (ξ * M) :=
    mul_lt_mul_of_pos_left hexp0 (mul_pos hc (sq_pos_of_pos hM))
  have hcancel : c * M ^ 2 * (2 * d / (c * M ^ 2)) = 2 * d := by field_simp
  rw [hcancel] at hmul
  nlinarith

/-- Знак второй производной: `ψ″ < 0` левее `δ`. -/
theorem mixDiff_second_neg (c d M ξ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hξ : ξ < mixDelta c d M) :
    c * M * (Real.exp (ξ * M) * M) - 2 * d < 0 := by
  have hd : 0 < d := by nlinarith [hcurv]
  have hratio : 0 < 2 * d / (c * M ^ 2) := by positivity
  unfold mixDelta at hξ
  have hlog : ξ * M < Real.log (2 * d / (c * M ^ 2)) := (lt_div_iff₀ hM).1 hξ
  have hexp0 : Real.exp (ξ * M) < Real.exp (Real.log (2 * d / (c * M ^ 2))) :=
    (Real.exp_lt_exp).2 hlog
  rw [Real.exp_log hratio] at hexp0
  have hmul : c * M ^ 2 * Real.exp (ξ * M) < c * M ^ 2 * (2 * d / (c * M ^ 2)) :=
    mul_lt_mul_of_pos_left hexp0 (mul_pos hc (sq_pos_of_pos hM))
  have hcancel : c * M ^ 2 * (2 * d / (c * M ^ 2)) = 2 * d := by field_simp
  rw [hcancel] at hmul
  nlinarith

/-- **`ψ′` строго возрастает правее `δ`.** -/
theorem mixDiff_deriv_strictMono_right (c d M : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) :
    StrictMonoOn (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (Set.Ici (mixDelta c d M)) := by
  intro x hx y hy hxy
  have hcont : Continuous (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) :=
    continuous_mixDiff_deriv c d M
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (fun x => c * M * (Real.exp (x * M) * M) - 2 * d) hxy hcont.continuousOn
      (fun z _ => mixDiff_deriv2 c d M z)
  have hxδ : mixDelta c d M < ξ := lt_of_le_of_lt ((Set.mem_Ici).1 hx) hξ.1
  have hpos : 0 < c * M * (Real.exp (ξ * M) * M) - 2 * d := mixDiff_second_pos c d M ξ hc hM hcurv hxδ
  have key : (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) y
      - (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) x
      = (c * M * (Real.exp (ξ * M) * M) - 2 * d) * (y - x) := by
    rw [hslope]; field_simp
  have hk : 0 < (c * M * (Real.exp (ξ * M) * M) - 2 * d) * (y - x) := mul_pos hpos (sub_pos.mpr hxy)
  rw [← key] at hk
  exact sub_pos.mp hk

/-- **`ψ′` строго убывает левее `δ`.** -/
theorem mixDiff_deriv_strictAnti_left (c d M : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) :
    StrictAntiOn (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (Set.Iic (mixDelta c d M)) := by
  intro x hx y hy hxy
  have hcont : Continuous (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) :=
    continuous_mixDiff_deriv c d M
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (fun x => c * M * (Real.exp (x * M) * M) - 2 * d) hxy hcont.continuousOn
      (fun z _ => mixDiff_deriv2 c d M z)
  have hyδ : ξ < mixDelta c d M := lt_of_lt_of_le hξ.2 ((Set.mem_Iic).1 hy)
  have hneg : c * M * (Real.exp (ξ * M) * M) - 2 * d < 0 := mixDiff_second_neg c d M ξ hc hM hcurv hyδ
  have key : (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) y
      - (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) x
      = (c * M * (Real.exp (ξ * M) * M) - 2 * d) * (y - x) := by
    rw [hslope]; field_simp
  have hk : (c * M * (Real.exp (ξ * M) * M) - 2 * d) * (y - x) < 0 := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hxy)
  rw [← key] at hk
  exact sub_neg.mp hk

theorem mixDiff_deriv_zero (c d M : ℝ) :
    c * M * (Real.exp (0 * M) - 1) - 2 * d * 0 = 0 := by simp

/-- **`ψ′ < 0` на `(0, δ)`:** `ψ′(0) = 0`, `ψ′` строго убывает влево от `δ`. -/
theorem mixDiff_deriv_neg_left (c d M η : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hη0 : 0 < η) (hηδ : η < mixDelta c d M) :
    c * M * (Real.exp (η * M) - 1) - 2 * d * η < 0 := by
  have hmono := mixDiff_deriv_strictAnti_left c d M hc hM hcurv
  have h0 : 0 ∈ Set.Iic (mixDelta c d M) := (Set.mem_Iic).2 (mixDelta_pos c d M hc hM hcurv).le
  have hη : η ∈ Set.Iic (mixDelta c d M) := (Set.mem_Iic).2 hηδ.le
  have h := hmono h0 hη hη0
  dsimp at h
  rw [mixDiff_deriv_zero c d M] at h
  exact h

/-- **Производная разности имеет на `(0, ∞)` не более одного нуля** (случай B):
любой нуль лежит правее `δ`, где `ψ′` строго возрастает. -/
theorem mixDiff_deriv_zero_unique (c d M x y : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hx0 : 0 < x) (hxy : x < y)
    (hx : c * M * (Real.exp (x * M) - 1) - 2 * d * x = 0)
    (hy : c * M * (Real.exp (y * M) - 1) - 2 * d * y = 0) : False := by
  have hxδ : mixDelta c d M ≤ x := by
    by_contra hcon
    have hneg := mixDiff_deriv_neg_left c d M x hc hM hcurv hx0 (lt_of_not_ge hcon)
    linarith
  have hmono := mixDiff_deriv_strictMono_right c d M hc hM hcurv
  have hx' : x ∈ Set.Ici (mixDelta c d M) := (Set.mem_Ici).2 hxδ
  have hy' : y ∈ Set.Ici (mixDelta c d M) := (Set.mem_Ici).2 (le_trans hxδ hxy.le)
  have h := hmono hx' hy' hxy
  dsimp at h
  rw [hx, hy] at h
  exact lt_irrefl _ h


/-- Вспомогательно: `ψ(η) − ψ(0) = ψ′(ξ)·η` для `ξ ∈ (0, η)`. -/
theorem mixDiff_mvt (c d M η : ℝ) (hη : 0 < η) :
    ∃ ξ, 0 < ξ ∧ ξ < η ∧ mixDiff c d M η - mixDiff c d M 0
      = (c * M * (Real.exp (ξ * M) - 1) - 2 * d * ξ) * η := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (mixDiff c d M)
      (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) hη
      (continuous_mixDiff c d M).continuousOn (fun z _ => mixDiff_deriv c d M z)
  refine ⟨ξ, hξ.1, hξ.2, ?_⟩
  rw [hslope, sub_zero]
  field_simp

/-- **(T1) Экстремум разности ветвей.** Если `ψ′(η₂) = 0`, `η₂ > 0`, то
`ψ′ < 0` на `(0, η₂)`, `ψ < 0` на `(0, η₂)` и `ψ′ > 0` на `(η₂, ∞)`. -/
theorem mixDiff_deriv_min_char (c d M η₂ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hη₂ : 0 < η₂)
    (hzero : c * M * (Real.exp (η₂ * M) - 1) - 2 * d * η₂ = 0) :
    (∀ η, 0 < η → η < η₂ → c * M * (Real.exp (η * M) - 1) - 2 * d * η < 0)
    ∧ (∀ η, 0 < η → η < η₂ → mixDiff c d M η < 0)
    ∧ (∀ η, η₂ < η → 0 < c * M * (Real.exp (η * M) - 1) - 2 * d * η) := by
  have hη₂δ : mixDelta c d M ≤ η₂ := by
    by_contra hcon
    have hneg := mixDiff_deriv_neg_left c d M η₂ hc hM hcurv hη₂ (lt_of_not_ge hcon)
    linarith
  have hmono := mixDiff_deriv_strictMono_right c d M hc hM hcurv
  have hneg : ∀ η, 0 < η → η < η₂ → c * M * (Real.exp (η * M) - 1) - 2 * d * η < 0 := by
    intro η hη hη₂
    rcases lt_or_ge η (mixDelta c d M) with hlt | hge
    · exact mixDiff_deriv_neg_left c d M η hc hM hcurv hη hlt
    · have h := hmono ((Set.mem_Ici).2 hge) ((Set.mem_Ici).2 hη₂δ) hη₂
      dsimp at h
      rw [hzero] at h
      exact h
  have hψ : ∀ η, 0 < η → η < η₂ → mixDiff c d M η < 0 := by
    intro η hη hη₂
    obtain ⟨ξ, hξ0, hξ1, heq⟩ := mixDiff_mvt c d M η hη
    have hn := hneg ξ hξ0 (lt_trans hξ1 hη₂)
    have hm : (c * M * (Real.exp (ξ * M) - 1) - 2 * d * ξ) * η < 0 := mul_neg_of_neg_of_pos hn hη
    rw [← heq] at hm
    have h0 : mixDiff c d M 0 = 0 := by unfold mixDiff; simp
    rw [h0, sub_zero] at hm
    exact hm
  refine ⟨hneg, hψ, ?_⟩
  intro η hη
  have h := hmono ((Set.mem_Ici).2 hη₂δ) ((Set.mem_Ici).2 (le_trans hη₂δ hη.le)) hη
  dsimp at h
  rw [hzero] at h
  exact h

/-- **(T2) Единственность точки склейки и знак производной в ней.** В случае B
любой корень `ψ` на `(0, ∞)` лежит правее `η₂`, в нём `ψ′ > 0`, и он единственный. -/
theorem mixDiff_root_unique (c d M η₂ η₃ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hη₂ : 0 < η₂)
    (hzero : c * M * (Real.exp (η₂ * M) - 1) - 2 * d * η₂ = 0)
    (hη₃ : 0 < η₃) (hroot : mixDiff c d M η₃ = 0) :
    η₂ < η₃ ∧ 0 < c * M * (Real.exp (η₃ * M) - 1) - 2 * d * η₃ := by
  obtain ⟨hneg, hψ, hpos⟩ := mixDiff_deriv_min_char c d M η₂ hc hM hcurv hη₂ hzero
  have hψ₂ : mixDiff c d M η₂ < 0 := by
    obtain ⟨ξ, hξ0, hξ1, heq⟩ := mixDiff_mvt c d M η₂ hη₂
    have hn := hneg ξ hξ0 hξ1
    have hm : (c * M * (Real.exp (ξ * M) - 1) - 2 * d * ξ) * η₂ < 0 := mul_neg_of_neg_of_pos hn hη₂
    rw [← heq] at hm
    have h0 : mixDiff c d M 0 = 0 := by unfold mixDiff; simp
    rw [h0, sub_zero] at hm
    exact hm
  have hgt : η₂ < η₃ := by
    by_contra hcon
    have hle : η₃ ≤ η₂ := le_of_not_gt hcon
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hψ η₃ hη₃ hlt; linarith
    · rw [heq] at hroot; linarith
  exact ⟨hgt, hpos η₃ hgt⟩
/-- Явная точка, где `ψ′ > 0`: при `η·M ≥ 4d/(c·M²) + 1` член `c·M·(ηM)²/2`
перекрывает `c·M·(ηM) + 2d·η`. -/
theorem mixDiff_deriv_pos_at (c d M η : ℝ) (hc : 0 < c) (hM : 0 < M) (hd : 0 < d)
    (hη : 4 * d / (c * M ^ 2) + 1 ≤ η * M) :
    0 < c * M * (Real.exp (η * M) - 1) - 2 * d * η := by
  have hX : 0 < η * M := lt_of_lt_of_le (by positivity) hη
  have h := exp_lower_half_sq (η * M) hX.le
  set A : ℝ := c * M with hA
  set B : ℝ := c * M ^ 2 with hB
  set X : ℝ := η * M with hXdef
  set E : ℝ := Real.exp X - 1 - X with hE
  have hApos : 0 < A := by rw [hA]; exact mul_pos hc hM
  have hBpos : 0 < B := by rw [hB]; exact mul_pos hc (sq_pos_of_pos hM)
  have hMA : M * A = B := by rw [hA, hB]; ring
  have hmul : (4 * d / B + 1) * B ≤ X * B := mul_le_mul_of_nonneg_right hη hBpos.le
  have hcancel : (4 * d / B + 1) * B = 4 * d + B := by field_simp
  rw [hcancel] at hmul
  have hcm : A * (X ^ 2 / 2) ≤ A * E := by
    have hcore : X ^ 2 / 2 ≤ E := by rw [hE]; linarith
    exact mul_le_mul_of_nonneg_left hcore hApos.le
  have hcm2 : B * (X ^ 2 / 2) ≤ B * E := by
    have h := mul_le_mul_of_nonneg_left hcm hM.le
    calc B * (X ^ 2 / 2) = M * (A * (X ^ 2 / 2)) := by rw [← hMA]; ring
      _ ≤ M * (A * E) := h
      _ = B * E := by rw [← hMA]; ring
  have hprod : 2 * d * X ≤ B * (X ^ 2 / 2) - B * X / 2 := by
    have h1 : 2 * d ≤ (X * B - B) / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hX.le
    calc 2 * d * X ≤ ((X * B - B) / 2) * X := h2
      _ = B * (X ^ 2 / 2) - B * X / 2 := by ring
  set Z : ℝ := B * (X ^ 2 / 2) with hZ
  have hg0 : M * (A * (Real.exp X - 1) - 2 * d * η) = B * E + B * X - 2 * d * X := by
    rw [hXdef, hE]; ring
  have hg : 0 < M * (A * (Real.exp X - 1) - 2 * d * η) := by
    rw [hg0]
    nlinarith [mul_pos hBpos hX]
  by_contra hcon
  have hle : M * (A * (Real.exp X - 1) - 2 * d * η) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hM.le (le_of_not_gt hcon)
  linarith

/-- **Существование `η₂`.** В случае B у `ψ′` есть нуль на `(δ, ∞)`;
вместе с `mixDiff_deriv_zero_unique` он единственный на `(0, ∞)`. -/
theorem mixDiff_deriv_zero_exists (c d M : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) :
    ∃ η₂, 0 < η₂ ∧ c * M * (Real.exp (η₂ * M) - 1) - 2 * d * η₂ = 0 := by
  have hd : 0 < d := by nlinarith
  have hδ : 0 < mixDelta c d M := mixDelta_pos c d M hc hM hcurv
  have hη₁M : (4 * d / (c * M ^ 2) + 1) / M * M = 4 * d / (c * M ^ 2) + 1 :=
    div_mul_cancel₀ _ hM.ne'
  have hratio : 0 < 2 * d / (c * M ^ 2) := by positivity
  have hratio4 : 0 < 4 * d / (c * M ^ 2) := by positivity
  have hrt : 2 * d / (c * M ^ 2) = (4 * d / (c * M ^ 2)) / 2 := by ring
  have hδlt : mixDelta c d M < (4 * d / (c * M ^ 2) + 1) / M := by
    unfold mixDelta
    have h1 : Real.log (2 * d / (c * M ^ 2)) ≤ 2 * d / (c * M ^ 2) - 1 :=
      Real.log_le_sub_one_of_pos hratio
    have h2 : Real.log (2 * d / (c * M ^ 2)) < 4 * d / (c * M ^ 2) + 1 := by linarith
    exact div_lt_div_of_pos_right h2 hM
  have hfδ : c * M * (Real.exp (mixDelta c d M * M) - 1) - 2 * d * mixDelta c d M < 0 := by
    have hanti := mixDiff_deriv_strictAnti_left c d M hc hM hcurv
    have h0 : 0 ∈ Set.Iic (mixDelta c d M) := (Set.mem_Iic).2 hδ.le
    have hmem : mixDelta c d M ∈ Set.Iic (mixDelta c d M) := (Set.mem_Iic).2 le_rfl
    have h := hanti h0 hmem hδ
    dsimp at h
    rw [mixDiff_deriv_zero c d M] at h
    exact h
  have hfη₁ : 0 < c * M * (Real.exp ((4 * d / (c * M ^ 2) + 1) / M * M) - 1)
      - 2 * d * ((4 * d / (c * M ^ 2) + 1) / M) :=
    mixDiff_deriv_pos_at c d M _ hc hM hd (le_of_eq hη₁M.symm)
  have hcont : ContinuousOn (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x)
      (Set.Icc (mixDelta c d M) ((4 * d / (c * M ^ 2) + 1) / M)) :=
    (continuous_mixDiff_deriv c d M).continuousOn
  have hmem : 0 ∈ Set.Icc
      (c * M * (Real.exp (mixDelta c d M * M) - 1) - 2 * d * mixDelta c d M)
      (c * M * (Real.exp ((4 * d / (c * M ^ 2) + 1) / M * M) - 1)
        - 2 * d * ((4 * d / (c * M ^ 2) + 1) / M)) := ⟨hfδ.le, hfη₁.le⟩
  obtain ⟨η₂, hη₂mem, hη₂eq⟩ := intermediate_value_Icc (a := mixDelta c d M)
    (b := (4 * d / (c * M ^ 2) + 1) / M) hδlt.le
    (f := fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) hcont hmem
  have hη₂δ : mixDelta c d M < η₂ := by
    rcases lt_or_eq_of_le ((Set.mem_Icc).1 hη₂mem).1 with h | h
    · exact h
    · subst h; linarith
  exact ⟨η₂, lt_trans hδ hη₂δ, hη₂eq⟩
/-- **Точка склейки единственна, и производная в ней падает.** В случае B
разность ветвей `ψ` строго возрастает правее `η₂`; любой корень `ψ` на
`(0, ∞)` лежит правее `η₂`, и таких корней не более одного. Вместе с
`mixDiff_glue_exists` корень на `(0, ∞)` существует и единственен. -/
theorem mixDiff_root_unique' (c d M η₂ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hη₂ : 0 < η₂)
    (hzero : c * M * (Real.exp (η₂ * M) - 1) - 2 * d * η₂ = 0) :
    StrictMonoOn (mixDiff c d M) (Set.Ici η₂) := by
  intro x hx y hy hxy
  obtain ⟨hneg, hψ, hpos⟩ := mixDiff_deriv_min_char c d M η₂ hc hM hcurv hη₂ hzero
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (mixDiff c d M)
      (fun x => c * M * (Real.exp (x * M) - 1) - 2 * d * x) hxy
      (continuous_mixDiff c d M).continuousOn (fun z _ => mixDiff_deriv c d M z)
  have hxξ : η₂ < ξ := lt_of_le_of_lt ((Set.mem_Ici).1 hx) hξ.1
  have hp := hpos ξ hxξ
  have key : mixDiff c d M y - mixDiff c d M x
      = (c * M * (Real.exp (ξ * M) - 1) - 2 * d * ξ) * (y - x) := by
    rw [hslope]; field_simp
  have hk : 0 < (c * M * (Real.exp (ξ * M) - 1) - 2 * d * ξ) * (y - x) :=
    mul_pos hp (sub_pos.mpr hxy)
  rw [← key] at hk
  exact sub_pos.mp hk

/-- **Итог случая B.** Корень `ψ` на `(0, ∞)` единственен, лежит правее `η₂`
и в нём `ψ′ > 0`: производная `min(F, H)` в точке склейки падает. -/
theorem mixDiff_glue_unique (c d M x y : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : mixDiff c d M x = 0) (hy : mixDiff c d M y = 0) : x = y := by
  obtain ⟨η₂, hη₂, hzero⟩ := mixDiff_deriv_zero_exists c d M hc hM hcurv
  have hmono := mixDiff_root_unique' c d M η₂ hc hM hcurv hη₂ hzero
  have hxgt : η₂ < x := (mixDiff_root_unique c d M η₂ x hc hM hcurv hη₂ hzero hx0 hx).1
  have hygt : η₂ < y := (mixDiff_root_unique c d M η₂ y hc hM hcurv hη₂ hzero hy0 hy).1
  by_contra hcon
  rcases lt_or_gt_of_ne (fun h => hcon h) with h | h
  · have := hmono ((Set.mem_Ici).2 hxgt.le) ((Set.mem_Ici).2 hygt.le) h
    rw [hx, hy] at this
    exact lt_irrefl _ this
  · have := hmono ((Set.mem_Ici).2 hygt.le) ((Set.mem_Ici).2 hxgt.le) h
    rw [hy, hx] at this
    exact lt_irrefl _ this


/-- **Родовая лемма о склейке.** Если `F ≤ H` на `[0, η₃]`, `H ≤ F` на `[η₃, ∞)`,
`xF` минимизирует `F` на `[0, η₃]`, `xH` минимизирует `H` на `[η₃, ∞)`, то
минимум `min(F, H)` на `[0, ∞)` достигается в `xF` или в `xH`. -/
theorem min_split_argmin (F H : ℝ → ℝ) (η₃ : ℝ) (hη₃ : 0 ≤ η₃)
    (hF : ∀ x ∈ Set.Icc 0 η₃, F x ≤ H x) (hH : ∀ x ∈ Set.Ici η₃, H x ≤ F x)
    (xF : ℝ) (hxF : xF ∈ Set.Icc 0 η₃) (hxFmin : ∀ x ∈ Set.Icc 0 η₃, F xF ≤ F x)
    (xH : ℝ) (hxH : xH ∈ Set.Ici η₃) (hxHmin : ∀ x ∈ Set.Ici η₃, H xH ≤ H x) :
    ∃ x₀, 0 ≤ x₀ ∧ (x₀ = xF ∨ x₀ = xH) ∧
      ∀ η, 0 ≤ η → min (F x₀) (H x₀) ≤ min (F η) (H η) := by
  have hleft : ∀ η, 0 ≤ η → η ≤ η₃ → min (F η) (H η) = F η :=
    fun η hη hle => min_eq_left (hF η (Set.mem_Icc.2 ⟨hη, hle⟩))
  have hright : ∀ η, η₃ ≤ η → min (F η) (H η) = H η :=
    fun η hge => min_eq_right (hH η (Set.mem_Ici.2 hge))
  have hvalF : min (F xF) (H xF) = F xF := hleft xF hxF.1 hxF.2
  have hvalH : min (F xH) (H xH) = H xH := hright xH (Set.mem_Ici.1 hxH)
  rcases le_or_gt (F xF) (H xH) with h | h
  · refine ⟨xF, hxF.1, Or.inl rfl, fun η hη => ?_⟩
    rcases le_total η η₃ with hle | hge
    · rw [hvalF, hleft η hη hle]
      exact hxFmin η (Set.mem_Icc.2 ⟨hη, hle⟩)
    · rw [hvalF, hright η hge]
      exact le_trans h (hxHmin η (Set.mem_Ici.2 hge))
  · refine ⟨xH, le_trans hη₃ (Set.mem_Ici.1 hxH), Or.inr rfl, fun η hη => ?_⟩
    rcases le_total η η₃ with hle | hge
    · rw [hvalH, hleft η hη hle]
      exact le_trans (le_of_lt h) (hxFmin η (Set.mem_Icc.2 ⟨hη, hle⟩))
    · rw [hvalH, hright η hge]
      exact hxHmin η (Set.mem_Ici.2 hge)

/-- **Знак разности ветвей относительно точки склейки** (случай B):
`ψ ≤ 0` на `[0, η₃]` и `ψ ≥ 0` на `[η₃, ∞)`. -/
theorem mixDiff_sign_split (c d M η₃ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hη₃ : 0 < η₃) (hroot : mixDiff c d M η₃ = 0) :
    (∀ η, 0 ≤ η → η ≤ η₃ → mixDiff c d M η ≤ 0)
    ∧ (∀ η, η₃ ≤ η → 0 ≤ mixDiff c d M η) := by
  obtain ⟨η₂, hη₂, hzero⟩ := mixDiff_deriv_zero_exists c d M hc hM hcurv
  obtain ⟨hneg, hψ, hpos⟩ := mixDiff_deriv_min_char c d M η₂ hc hM hcurv hη₂ hzero
  have hmono := mixDiff_root_unique' c d M η₂ hc hM hcurv hη₂ hzero
  have hs : ∀ a b, η₂ ≤ a → a < b → mixDiff c d M a < mixDiff c d M b :=
    fun a b ha hab => hmono (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (le_trans ha hab.le)) hab
  have h0 : mixDiff c d M 0 = 0 := by unfold mixDiff; simp
  constructor
  · intro η hη hle
    rcases lt_or_ge η η₂ with hlt | hge
    · rcases hη.eq_or_lt with heq | hposη
      · subst heq; exact h0.le
      · exact le_of_lt (hψ η hposη hlt)
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hlt2 := hs η η₃ hge hlt
        rw [hroot] at hlt2
        exact le_of_lt hlt2
      · subst heq; exact hroot.le
  · intro η hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hη₂₃ : η₂ < η₃ := (mixDiff_root_unique c d M η₂ η₃ hc hM hcurv hη₂ hzero hη₃ hroot).1
      have hlt2 := hs η₃ η hη₂₃.le hlt
      rw [hroot] at hlt2
      exact le_of_lt hlt2
    · subst heq; exact hroot.ge

/-- **Явный аргмин якобиановой ветви** `H η = d·η² − g·η` на `[η₃, ∞)`:
`xH = max η₃ (g/(2d))`. -/
theorem bennettMix_H_min (g d η₃ x : ℝ) (hd : 0 < d) (hx : x ∈ Set.Ici η₃) :
    d * (max η₃ (g / (2 * d))) ^ 2 - g * max η₃ (g / (2 * d))
      ≤ d * x ^ 2 - g * x := by
  set s : ℝ := g / (2 * d) with hs
  have hid : ∀ η, d * η ^ 2 - g * η = d * (η - s) ^ 2 - g ^ 2 / (4 * d) := by
    intro η
    rw [hs]
    field_simp
    ring
  rw [hid, hid]
  have hxη : η₃ ≤ x := Set.mem_Ici.1 hx
  have habs : max η₃ s - s ≤ |x - s| := by
    have h1 : max η₃ s - s = max (η₃ - s) 0 := by
      rcases le_total s η₃ with h | h
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
    rw [h1]
    by_cases hn : η₃ - s ≤ 0
    · rw [max_eq_right hn]
      exact abs_nonneg _
    · rw [max_eq_left (not_le.mp hn).le]
      exact le_trans (by linarith [hxη]) (le_abs_self _)
  have hsub : (max η₃ s - s) ^ 2 ≤ (x - s) ^ 2 := by
    have := pow_le_pow_left₀ (sub_nonneg.mpr (le_max_right _ _)) habs 2
    rwa [sq_abs] at this
  have hmul := mul_le_mul_of_nonneg_left hsub hd.le
  linarith

/-- **Итог: аргмин `min`-мажоранты — среди двух кандидатов.** В случае B с точкой
склейки `η₃`: минимум `G η = min (F η) (H η)` на `[0, ∞)`, где
`F η = bennettB (g/M) c (η·M)` и `H η = d·η² − g·η`, достигается либо в точке
`xH = max η₃ (g/(2d))`, либо в точке `xF ∈ [0, η₃]`, минимизирующей `F` на `[0, η₃]`
(существует по компактности). Одной бисекцией по производной его не найти. -/
theorem bennettMix_argmin (g c d M η₃ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hcurv : c * M ^ 2 < 2 * d) (hη₃ : 0 < η₃) (hroot : mixDiff c d M η₃ = 0) :
    ∃ x₀, 0 ≤ x₀ ∧
      (x₀ = max η₃ (g / (2 * d))
        ∨ ∀ x ∈ Set.Icc 0 η₃,
          bennettB (g / M) c (x₀ * M) ≤ bennettB (g / M) c (x * M)) ∧
      ∀ η, 0 ≤ η →
        min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀)
          ≤ min (bennettB (g / M) c (η * M)) (d * η ^ 2 - g * η) := by
  have hd : 0 < d := by nlinarith
  set F : ℝ → ℝ := fun η => bennettB (g / M) c (η * M) with hFdef
  set H : ℝ → ℝ := fun η => d * η ^ 2 - g * η with hHdef
  have key : ∀ η, F η - H η = mixDiff c d M η := by
    intro η
    unfold mixDiff
    simp only [hFdef, hHdef, bennettB]
    field_simp
    ring
  obtain ⟨hleft, hright⟩ := mixDiff_sign_split c d M η₃ hc hM hcurv hη₃ hroot
  have hF : ∀ x ∈ Set.Icc 0 η₃, F x ≤ H x := by
    intro x hx
    have h := key x
    linarith [hleft x hx.1 hx.2]
  have hH : ∀ x ∈ Set.Ici η₃, H x ≤ F x := by
    intro x hx
    have h := key x
    linarith [hright x (Set.mem_Ici.1 hx)]
  have hcont : Continuous F := by
    have hmul : Continuous (fun η : ℝ => η * M) := continuous_id.mul continuous_const
    have h1 : Continuous (fun η : ℝ => -(g / M) * (η * M)) := by
      rw [show (fun η : ℝ => -(g / M) * (η * M)) = (fun η : ℝ => -((g / M) * (η * M))) from
        funext fun η => neg_mul _ _]
      exact (continuous_const.mul hmul).neg
    have h2 : Continuous (fun η : ℝ => c * (Real.exp (η * M) - 1 - η * M)) :=
      continuous_const.mul (((Real.continuous_exp.comp hmul).sub continuous_const).sub hmul)
    rw [hFdef]
    exact h1.add h2
  obtain ⟨xF, hxFmem, hxFleast⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hη₃.le) hcont.continuousOn
  obtain ⟨x₀, hx₀0, hx₀which, hx₀min⟩ :=
    min_split_argmin F H η₃ hη₃.le hF hH xF hxFmem (fun x hx => hxFleast hx)
      (max η₃ (g / (2 * d))) (Set.mem_Ici.2 (le_max_left _ _))
      (fun x hx => bennettMix_H_min g d η₃ x hd hx)
  refine ⟨x₀, hx₀0, ?_, fun η hη => hx₀min η hη⟩
  rcases hx₀which with h | h
  · right
    intro x hx
    have hmin := hxFleast hx
    rw [h]
    exact hmin
  · left
    exact h

/-- **Неположительный градиент: минимум в нуле.** При `g ≤ 0`, `c, d ≥ 0`, `M > 0`
обе ветви неотрицательны на `[0, ∞)` и обращаются в ноль в нуле, поэтому
`min(F, H)` имеет глобальный минимум в `x₀ = 0` (без условия кривизны). -/
theorem bennettMix_argmin_neg_g (g c d M : ℝ) (hg : g ≤ 0) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hM : 0 < M) :
    ∀ η, 0 ≤ η →
      min (bennettB (g / M) c (0 * M)) (d * 0 ^ 2 - g * 0)
        ≤ min (bennettB (g / M) c (η * M)) (d * η ^ 2 - g * η) := by
  intro η hη
  have hexp := Real.add_one_le_exp (η * M)
  have hF : 0 ≤ bennettB (g / M) c (η * M) := by
    have hgM : g / M ≤ 0 := (div_le_iff₀ hM).2 (by nlinarith)
    have h1 := mul_nonneg (neg_nonneg.mpr hgM) (mul_nonneg hη hM.le)
    have h2 : 0 ≤ c * (Real.exp (η * M) - 1 - η * M) := by
      have h2' : 0 ≤ Real.exp (η * M) - (1 + η * M) := by linarith
      nlinarith
    unfold bennettB
    nlinarith
  have hH : 0 ≤ d * η ^ 2 - g * η := by
    have h1 := mul_nonneg hd (sq_nonneg η)
    have h2 := mul_nonneg (neg_nonneg.mpr hg) hη
    nlinarith
  have h0 : min (bennettB (g / M) c (0 * M)) (d * 0 ^ 2 - g * 0) = 0 := by
    unfold bennettB
    simp
  rw [h0]
  exact le_min hF hH

/-- **Случай A** (`2d ≤ c·M²`): на `[0, ∞)` разность ветвей `ψ = F − H ≥ 0`,
поэтому `min(F, H) = H`; при `g > 0` минимум в `x₀ = g/(2d)` — аргмин
квадратичной ветви. -/
theorem bennettMix_argmin_caseA (g c d M : ℝ) (hg : 0 < g) (hc : 0 < c) (hd : 0 < d)
    (hM : 0 < M) (hcurv : 2 * d ≤ c * M ^ 2) :
    ∀ η, 0 ≤ η →
      min (bennettB (g / M) c ((g / (2 * d)) * M)) (d * (g / (2 * d)) ^ 2 - g * (g / (2 * d)))
        ≤ min (bennettB (g / M) c (η * M)) (d * η ^ 2 - g * η) := by
  have key : ∀ η, bennettB (g / M) c (η * M) - (d * η ^ 2 - g * η) = mixDiff c d M η := by
    intro η
    unfold mixDiff
    simp only [bennettB]
    field_simp
    ring
  have hG : ∀ t, 0 ≤ t → min (bennettB (g / M) c (t * M)) (d * t ^ 2 - g * t)
      = d * t ^ 2 - g * t := by
    intro t ht
    apply min_eq_right
    have h := key t
    have hψ := mixDiff_nonneg_of_curv c d M t hc.le hM.le hcurv ht
    linarith
  have hx₀ : 0 < g / (2 * d) := div_pos hg (mul_pos (by norm_num) hd)
  intro η hη
  rw [hG _ hx₀.le, hG η hη]
  have hmin := bennettMix_H_min g d 0 η hd ((Set.mem_Ici.2 hη))
  rw [max_eq_right hx₀.le] at hmin
  exact hmin

/-- **Существование аргмина во всех случаях.** При `c > 0`, `M > 0`, `d > 0`
минимум `min(F, H)` на `[0, ∞)` достигается: либо в нуле (`g ≤ 0`), либо в
аргмине Беннетта (случай A), либо среди двух кандидатов (случай B). -/
theorem bennettMix_argmin_any (g c d M : ℝ) (hc : 0 < c) (hM : 0 < M) (hd : 0 < d) :
    ∃ x₀, 0 ≤ x₀ ∧ ∀ η, 0 ≤ η →
      min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀)
        ≤ min (bennettB (g / M) c (η * M)) (d * η ^ 2 - g * η) := by
  rcases lt_or_ge g 0 with hlt | hge
  · exact ⟨0, le_rfl, bennettMix_argmin_neg_g g c d M hlt.le hc.le hd.le hM⟩
  rcases lt_or_eq_of_le hge with hpos | hzero
  · rcases le_or_gt (2 * d) (c * M ^ 2) with hA | hB
    · exact ⟨g / (2 * d), by positivity,
        bennettMix_argmin_caseA g c d M hpos hc hd hM hA⟩
    · -- точка, где ψ > 0
      have hcM : 0 < c * M ^ 2 := mul_pos hc (sq_pos_of_pos hM)
      set t : ℝ := 256 * d / (c * M ^ 2) with ht
      have htpos : 0 ≤ t := by rw [ht]; positivity
      set b : ℝ := (8 + t + 1) / M with hbdef
      have hbM : b * M = 8 + t + 1 := by rw [hbdef]; field_simp
      have hb : 0 < b := by rw [hbdef]; positivity
      have hfar1 : 8 ≤ b * M := by rw [hbM]; linarith
      have hfar2 : 256 * d < b ^ 2 * (c * M ^ 4) := by
        have ht' : t * (c * M ^ 2) = 256 * d := by rw [ht]; field_simp
        have hsplit : b ^ 2 * (c * M ^ 4) = (b * M) ^ 2 * (c * M ^ 2) := by ring
        rw [hsplit, hbM]
        have hsquare : t < (8 + t + 1) ^ 2 := by nlinarith [sq_nonneg (t - 9)]
        have hmul := mul_lt_mul_of_pos_left hsquare hcM
        nlinarith
      have hψb : 0 < mixDiff c d M b :=
        mixDiff_pos_far c d M b hc hM hfar1 (by simpa only [mul_assoc] using hfar2)
      have hδ : 0 < mixDelta c d M := mixDelta_pos c d M hc hM hB
      set a : ℝ := mixDelta c d M / 2 with hadef
      have ha : 0 < a := by rw [hadef]; exact div_pos hδ (by norm_num)
      have haψ : mixDiff c d M a < 0 := by
        rw [hadef]
        exact mixDiff_neg_near_zero c d M hc hM hB _ (div_pos hδ (by norm_num))
          (div_lt_self hδ (by norm_num))
      have hδlog : mixDelta c d M < b := by
        unfold mixDelta
        rw [hbdef]
        apply (div_lt_div_iff_of_pos_right hM).2
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * d / (c * M ^ 2) by positivity)
        have h2 : 2 * d / (c * M ^ 2) = t / 128 := by rw [ht]; ring
        rw [h2] at h1 ⊢
        have h3 : t / 128 ≤ t := div_le_self htpos (by norm_num)
        linarith
      have hab : a < b := by
        rw [hadef]
        exact lt_trans (div_lt_self hδ (by norm_num)) hδlog
      obtain ⟨η₃, hη₃mem, hroot⟩ := mixDiff_glue_exists c d M a b ha.le hab haψ hψb
      obtain ⟨x₀, hx₀0, -, hx₀min⟩ := bennettMix_argmin g c d M η₃ hc hM hB
        (lt_trans ha hη₃mem) hroot.2
      exact ⟨x₀, hx₀0, hx₀min⟩
  · subst hzero
    exact ⟨0, le_rfl, bennettMix_argmin_neg_g 0 c d M le_rfl hc.le hd.le hM⟩

/-- **Мажоранта обращается в ноль в нуле.** -/
theorem bennettMix_G_zero (g c d M : ℝ) :
    min (bennettB (g / M) c (0 * M)) (d * 0 ^ 2 - g * 0) = 0 := by
  unfold bennettB
  simp

/-- **Минимум квадратичной ветви:** в точке `a = g/(2d)` значение `H a = −g²/(4d)`. -/
theorem bennettMix_quad_min_value (g d : ℝ) (hd : d ≠ 0) :
    d * (g / (2 * d)) ^ 2 - g * (g / (2 * d)) = -(g ^ 2 / (4 * d)) := by
  field_simp
  ring

/-- **Гарантированное убывание мажоранты.** При `g ≥ 0` аргмин `G = min(F, H)`
на `[0, ∞)` имеет значение не выше `−g²/(4d)`: минимум мажоранты не хуже, чем
у квадратичной ветви в её аргмине `a = g/(2d) ≥ 0`. (При `g < 0` точка `a`
вне области, и argmin равен нулю — убывания нет.) -/
theorem bennettMix_descent_bound (g c d M : ℝ) (hg : 0 ≤ g) (hc : 0 < c) (hM : 0 < M) (hd : 0 < d) :
    ∃ x₀, 0 ≤ x₀ ∧ (∀ η, 0 ≤ η →
      min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀)
        ≤ min (bennettB (g / M) c (η * M)) (d * η ^ 2 - g * η))
      ∧ min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀) ≤ -(g ^ 2 / (4 * d)) := by
  obtain ⟨x₀, hx₀, hmin⟩ := bennettMix_argmin_any g c d M hc hM hd
  refine ⟨x₀, hx₀, hmin, ?_⟩
  calc min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀)
      ≤ min (bennettB (g / M) c ((g / (2 * d)) * M)) (d * (g / (2 * d)) ^ 2 - g * (g / (2 * d))) :=
        hmin _ (div_nonneg hg (by positivity))
    _ ≤ d * (g / (2 * d)) ^ 2 - g * (g / (2 * d)) := min_le_right _ _
    _ = -(g ^ 2 / (4 * d)) := bennettMix_quad_min_value g d hd.ne'
/-- **Строгое убывание мажоранты.** При `g > 0` аргмин `x₀` положителен и
`G x₀ ≤ −g²/(4d) < 0`. -/
theorem bennettMix_descent_strict (g c d M : ℝ) (hg : 0 < g) (hc : 0 < c) (hM : 0 < M)
    (hd : 0 < d) :
    ∃ x₀, 0 < x₀ ∧ (∀ η, 0 ≤ η →
      min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀)
        ≤ min (bennettB (g / M) c (η * M)) (d * η ^ 2 - g * η))
      ∧ min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀) ≤ -(g ^ 2 / (4 * d)) := by
  obtain ⟨x₀, hx₀, hmin, hbound⟩ := bennettMix_descent_bound g c d M hg.le hc hM hd
  have hneg : -(g ^ 2 / (4 * d)) < 0 := neg_neg_iff_pos.2 (div_pos (sq_pos_of_pos hg) (by positivity))
  have hG : min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀) < 0 := lt_of_le_of_lt hbound hneg
  have hxpos : 0 < x₀ := by
    by_contra hcon
    have hx0 : x₀ = 0 := le_antisymm (le_of_not_gt hcon) hx₀
    rw [hx0] at hG
    rw [bennettMix_G_zero g c d M] at hG
    exact lt_irrefl _ hG
  exact ⟨x₀, hxpos, hmin, hbound⟩

/-- **Мост к потерям: сертифицированный шаг даёт строгое убывание.** Если
`ΔL η` — изменение пакетной потери при шаге `η` вдоль направления и `ΔL η ≤ G η`
на `[0, ∞)` (мажоранта Беннетта `batch_majorant` либо квадратичная ветвь), то
при `g > 0` существует шаг `x₀ > 0` с `ΔL x₀ ≤ −g²/(4d) < 0`. В единицах кода
`4d = R2_sum/B`, то есть гарантированное убывание `≥ B·g²/R2_sum`. -/
theorem bennettMix_loss_descent (g c d M : ℝ) (ΔL : ℝ → ℝ) (hg : 0 < g) (hc : 0 < c)
    (hM : 0 < M) (hd : 0 < d)
    (hmaj : ∀ η, 0 ≤ η → ΔL η ≤ min (bennettB (g / M) c (η * M)) (d * η ^ 2 - g * η)) :
    ∃ x₀, 0 < x₀ ∧ ΔL x₀ ≤ -(g ^ 2 / (4 * d)) ∧ ΔL x₀ < 0 := by
  obtain ⟨x₀, hxpos, hmin, hbound⟩ := bennettMix_descent_strict g c d M hg hc hM hd
  have hle : ΔL x₀ ≤ min (bennettB (g / M) c (x₀ * M)) (d * x₀ ^ 2 - g * x₀) := hmaj x₀ hxpos.le
  exact ⟨x₀, hxpos, hle.trans hbound, lt_of_le_of_lt hle (lt_of_le_of_lt hbound
    (neg_neg_iff_pos.2 (div_pos (sq_pos_of_pos hg) (by positivity))))⟩

/-- **Ветвь Беннетта мажорирует реальные потери.** Для шага `h ≥ 0` вдоль общего
сдвига логитов: `L̄(h) − L̄(0) ≤ bennettB (−ḡ) c̄ h`, где `ḡ = mean σ(tᵢ)`,
`c̄ = mean σ(1−σ)`. Это посылка `hmaj` для `bennettMix_loss_descent` в части
ветви `F` (квадратичная ветвь `H` мажорантой потерь в этом модуле не доказана). -/
theorem batchLoss_majorant_F {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (h : ℝ) (hh : 0 ≤ h) :
    batchLoss t h - batchLoss t 0
      ≤ bennettB (-(∑ i, Real.sigmoid (t i)) / (n : ℝ)) ((∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) / (n : ℝ)) h := by
  have hmajor := batch_majorant hn t h
  rw [abs_of_nonneg hh] at hmajor
  unfold bennettB
  simp only [neg_div, neg_mul]
  linarith

/-- **Регуляризованная `min`-мажоранта** (мажоранта кода с членом нелинейного
остатка `2η²ρD²`): `F κ η = F η + κη²`, `H κ η = (d+κ)η² − gη`; разность ветвей
та же (`ψ`), значит случай A/B и точка склейки не зависят от `κ`. -/
noncomputable def bennettMixF' (g c _d M κ : ℝ) : ℝ → ℝ :=
  fun η => bennettB (g / M) c (η * M) + κ * η ^ 2

noncomputable def bennettMixH' (g d κ : ℝ) : ℝ → ℝ :=
  fun η => (d + κ) * η ^ 2 - g * η

theorem bennettMixF'_sub_H' (g c d M κ : ℝ) (hM : M ≠ 0) :
    ∀ η, bennettMixF' g c d M κ η - bennettMixH' g d κ η = mixDiff c d M η := by
  intro η
  unfold bennettMixF' bennettMixH' mixDiff
  simp only [bennettB]
  have e : g / M * (η * M) = g * η := by field_simp
  have e' : -(g / M) * (η * M) = -(g * η) := by rw [neg_mul, e]
  rw [e']
  ring

set_option maxHeartbeats 1000000 in
theorem continuous_bennettMixF' (g c d M κ : ℝ) : Continuous (bennettMixF' g c d M κ) := by
  have hmul : Continuous (fun η : ℝ => η * M) := continuous_id.mul continuous_const
  have h1 : Continuous (fun η : ℝ => bennettB (g / M) c (η * M)) :=
    (continuous_bennettB (g / M) c).comp hmul
  have h2 : Continuous (fun η : ℝ => κ * η ^ 2) := continuous_const.mul (continuous_pow 2)
  exact h1.add h2

theorem bennettMixH'_min_value (g d κ : ℝ) (hd : d + κ ≠ 0) :
    bennettMixH' g d κ (g / (2 * (d + κ))) = -(g ^ 2 / (4 * (d + κ))) := by
  unfold bennettMixH'
  field_simp
  ring

/-- **Точка склейки существует без дополнительных посылок** (случай B):
при `cM² < 2d` найдётся `η₃ > 0` с `ψ η₃ = 0`; по `mixDiff_glue_unique` она
единственна на `(0, ∞)`. -/
theorem mixDiff_root_exists (c d M : ℝ) (hc : 0 < c) (hM : 0 < M) (hcurv : c * M ^ 2 < 2 * d) :
    ∃ η₃, 0 < η₃ ∧ mixDiff c d M η₃ = 0 := by
  have hcM : 0 < c * M ^ 2 := mul_pos hc (sq_pos_of_pos hM)
  set t : ℝ := 256 * d / (c * M ^ 2) with ht
  have htpos : 0 ≤ t := by
    have hd : 0 < d := by nlinarith
    rw [ht]; positivity
  set b : ℝ := (8 + t + 1) / M with hbdef
  have hbM : b * M = 8 + t + 1 := by rw [hbdef]; field_simp
  have hb : 0 < b := by rw [hbdef]; positivity
  have hfar1 : 8 ≤ b * M := by rw [hbM]; linarith
  have hfar2 : 256 * d < b ^ 2 * (c * M ^ 4) := by
    have ht' : t * (c * M ^ 2) = 256 * d := by rw [ht]; field_simp
    have hsplit : b ^ 2 * (c * M ^ 4) = (b * M) ^ 2 * (c * M ^ 2) := by ring
    rw [hsplit, hbM]
    have hsquare : t < (8 + t + 1) ^ 2 := by nlinarith [sq_nonneg (t - 9)]
    have hmul := mul_lt_mul_of_pos_left hsquare hcM
    nlinarith
  have hψb : 0 < mixDiff c d M b :=
    mixDiff_pos_far c d M b hc hM hfar1 (by simpa only [mul_assoc] using hfar2)
  have hδ : 0 < mixDelta c d M := mixDelta_pos c d M hc hM hcurv
  have hδlog : mixDelta c d M < b := by
    unfold mixDelta
    rw [hbdef]
    apply (div_lt_div_iff_of_pos_right hM).2
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * d / (c * M ^ 2) by
    have hd : 0 < d := by nlinarith
    positivity)
    have h2 : 2 * d / (c * M ^ 2) = t / 128 := by rw [ht]; ring
    rw [h2] at h1 ⊢
    have h3 : t / 128 ≤ t := div_le_self htpos (by norm_num)
    linarith
  obtain ⟨η₃, haη, hηb, hroot⟩ := mixDiff_glue_exists c d M (mixDelta c d M / 2) b
    (div_pos hδ (by norm_num)).le (lt_trans (div_lt_self hδ (by norm_num)) hδlog)
    (mixDiff_neg_near_zero c d M hc hM hcurv _ (div_pos hδ (by norm_num))
      (div_lt_self hδ (by norm_num))) hψb
  exact ⟨η₃, lt_trans (div_pos hδ (by norm_num)) haη, hroot⟩

/-- **Регуляризованная мажоранта: аргмин и гарантия убывания.** При `c > 0`,
`M > 0`, `d + κ > 0`, `g ≥ 0` минимум `Gκ = min(F κ, H κ)` на `[0, ∞)`
существует и не превышает `−g²/(4(d+κ))`. Случай A/B определяется только
`ψ` (то есть `Var_b` против `R2_sum/(4B)`), не `κ`. -/
theorem bennettMix_argmin_reg (g c d M κ : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hκ : 0 ≤ κ) (hd : 0 < d + κ) (hg : 0 ≤ g) :
    ∃ x₀, 0 ≤ x₀ ∧ (∀ η, 0 ≤ η →
      min (bennettMixF' g c d M κ x₀) (bennettMixH' g d κ x₀)
        ≤ min (bennettMixF' g c d M κ η) (bennettMixH' g d κ η))
      ∧ min (bennettMixF' g c d M κ x₀) (bennettMixH' g d κ x₀)
        ≤ -(g ^ 2 / (4 * (d + κ))) := by
  have hk : d + κ ≠ 0 := hd.ne'
  set F' : ℝ → ℝ := bennettMixF' g c d M κ with hF'
  set H' : ℝ → ℝ := bennettMixH' g d κ with hH'
  have key : ∀ η, F' η - H' η = mixDiff c d M η := bennettMixF'_sub_H' g c d M κ hM.ne'
  -- общая оценка: argmin ≤ значения в точке a = g/(2(d+κ))
  have ha : 0 ≤ g / (2 * (d + κ)) := by
    have : 0 < 2 * (d + κ) := by linarith
    exact div_nonneg hg this.le
  have hGnull : ∀ x₀, 0 ≤ x₀ → (∀ η, 0 ≤ η → min (F' x₀) (H' x₀) ≤ min (F' η) (H' η)) →
      min (F' x₀) (H' x₀) ≤ -(g ^ 2 / (4 * (d + κ))) := by
    intro x₀ _ hmin
    calc min (F' x₀) (H' x₀) ≤ min (F' (g / (2 * (d + κ)))) (H' (g / (2 * (d + κ)))) :=
        hmin _ ha
      _ ≤ H' (g / (2 * (d + κ))) := min_le_right _ _
      _ = -(g ^ 2 / (4 * (d + κ))) := bennettMixH'_min_value g d κ hk
  rcases eq_or_lt_of_le hg with hg0 | hgt
  · -- g = 0: обе ветви неотрицательны, x₀ = 0
    subst hg0
    have hF : ∀ η, 0 ≤ η → 0 ≤ F' η := by
      intro η hη
      have h1 : 0 ≤ bennettB (0 / M) c (η * M) := by
        unfold bennettB
        have hexp := Real.add_one_le_exp (η * M)
        have h2 : 0 ≤ c * (Real.exp (η * M) - 1 - η * M) := by nlinarith
        simp only [zero_div, zero_mul, neg_zero, zero_add]
        exact h2
      have hκ2 : 0 ≤ κ * η ^ 2 := mul_nonneg hκ (sq_nonneg η)
      show 0 ≤ bennettB (0 / M) c (η * M) + κ * η ^ 2
      linarith
    have hH : ∀ η, 0 ≤ η → 0 ≤ H' η := by
      intro η hη
      simp only [hH', bennettMixH']
      nlinarith [mul_nonneg hd.le (sq_nonneg η)]
    have hz0 : min (F' 0) (H' 0) = 0 := by
      simp [hF', hH', bennettMixF', bennettMixH', bennettB]
    refine ⟨0, le_rfl, ?_, ?_⟩
    · intro η hη
      rw [hz0]
      exact le_min (hF η hη) (hH η hη)
    · rw [hz0]
      simp
  · -- g > 0: разбор A / B
    rcases le_or_gt (2 * d) (c * M ^ 2) with hA | hB
    · -- случай A: ψ ≥ 0 ⇒ Gκ = H'
      have hG : ∀ t, 0 ≤ t → min (F' t) (H' t) = H' t := by
        intro t ht
        apply min_eq_right
        have h := key t
        have hψ := mixDiff_nonneg_of_curv c d M t hc.le hM.le hA ht
        linarith
      refine ⟨g / (2 * (d + κ)), ha, ?_, ?_⟩
      · intro η hη
        rw [hG _ ha, hG η hη]
        have hmin := bennettMix_H_min g (d + κ) 0 η hd ((Set.mem_Ici.2 hη))
        simp only [hH', bennettMixH'] at hmin ⊢
        rw [max_eq_right ha] at hmin
        exact hmin
      · rw [hG _ ha]
        exact (bennettMixH'_min_value g d κ hk).le
    · -- случай B: родовая лемма о склейке
      obtain ⟨η₃, hη₃, hroot⟩ := mixDiff_root_exists c d M hc hM hB
      obtain ⟨hleft, hright⟩ := mixDiff_sign_split c d M η₃ hc hM hB hη₃ hroot
      have hF : ∀ x ∈ Set.Icc 0 η₃, F' x ≤ H' x := by
        intro x hx
        have h := key x
        linarith [hleft x hx.1 hx.2]
      have hH : ∀ x ∈ Set.Ici η₃, H' x ≤ F' x := by
        intro x hx
        have h := key x
        linarith [hright x (Set.mem_Ici.1 hx)]
      have hcont : Continuous F' := continuous_bennettMixF' g c d M κ
      obtain ⟨xF, hxFmem, hxFleast⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hη₃.le) hcont.continuousOn
      obtain ⟨x₀, hx₀0, -, hx₀min⟩ :=
        min_split_argmin F' H' η₃ hη₃.le hF hH xF hxFmem (fun x hx => hxFleast hx)
          (max η₃ (g / (2 * (d + κ)))) (Set.mem_Ici.2 (le_max_left _ _))
          (fun x hx => bennettMix_H_min g (d + κ) η₃ x hd hx)
      exact ⟨x₀, hx₀0, fun η hη => hx₀min η hη, hGnull x₀ hx₀0 hx₀min⟩


namespace LogitBennettBatch

/-- **Верхняя оценка остатка экспоненты второго порядка** (`Real.exp_bound`, `n = 3`). -/
theorem exp_minus_one_sub_le (x : ℝ) (hx1 : |x| ≤ 1) :
    Real.exp x - 1 - x ≤ x ^ 2 / 2 + (2 / 9) * |x| ^ 3 := by
  have hb := Real.exp_bound hx1 (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ] at hb
  rw [abs_le] at hb
  have h1 := le_abs_self (Real.exp x - (1 + x + x ^ 2 / 2))
  have hx' := abs_nonneg x
  calc Real.exp x - 1 - x = (Real.exp x - (1 + x + x ^ 2 / 2)) + x ^ 2 / 2 := by ring
    _ ≤ |x| ^ 3 * (2 / 9) + x ^ 2 / 2 := by linarith [hb.2]
    _ = x ^ 2 / 2 + (2 / 9) * |x| ^ 3 := by ring
/-- **Случай B — разность ветвей отрицательна у нуля.** Если `c, M > 0` и
`c·M² < 2d` (то есть `Var_b·M²/2 > Q_b` в единицах кода), то существует `η₀ > 0`
с `mixDiff c d M η < 0` для всех `η ∈ (0, η₀]`: у нуля меньше ветвь Беннетта `F`,
правее склейки — квадратичная `H`. Это случай, в котором единственность корня
min-мажоранты не гарантирована (см. `Hagi/Model/MixMajorantTwoMinima`). -/
theorem mixDiff_neg_case_B (c d M : ℝ) (hc : 0 < c) (hM : 0 < M) (hB : c * M ^ 2 < 2 * d) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ → mixDiff c d M η < 0 := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hK : 0 < d / M ^ 2 - c / 2 := by
    rw [sub_pos, lt_div_iff₀ hM2]
    nlinarith [mul_pos hc hM2]
  set A : ℝ := (3 / 2) * (d / M ^ 2 - c / 2) / c with hA
  have hApos : 0 < A := by positivity
  refine ⟨min (A / 2) 1 / M, by positivity, ?_⟩
  intro η hη hη₀
  have hη₀' : η * M ≤ min (A / 2) 1 := (le_div_iff₀ hM).1 hη₀
  have hmin : η * M ≤ min (A / 2) 1 := hη₀'
  have hx0 : 0 < η * M := mul_pos hη hM
  have hx1 : |η * M| ≤ 1 := by
    rw [abs_of_nonneg hx0.le]
    exact hmin.trans (min_le_right _ _)
  have hxA : η * M ≤ A / 2 := hmin.trans (min_le_left _ _)
  have hb := exp_minus_one_sub_le (η * M) hx1
  rw [abs_of_nonneg hx0.le] at hb
  have hAval : A = (3 / 2) * (d / M ^ 2 - c / 2) / c := rfl
  unfold mixDiff
  have hsq : η ^ 2 = (η * M) ^ 2 / M ^ 2 := by
    rw [mul_pow]
    field_simp
  rw [hsq]
  have hK2 : c * ((η * M) ^ 2 / 2) - d * ((η * M) ^ 2 / M ^ 2)
      = -(η * M) ^ 2 * (d / M ^ 2 - c / 2) := by ring
  have hcube : c * ((2 / 9) * (η * M) ^ 3) ≤ (η * M) ^ 2 * ((d / M ^ 2 - c / 2) / 6) := by
    have h3 : (2 / 9 : ℝ) * (η * M) ^ 3 = (η * M) ^ 2 * ((2 / 9) * (η * M)) := by ring
    rw [h3]
    have hmul : (η * M) ^ 2 * (c * ((2 / 9) * (η * M)))
        ≤ (η * M) ^ 2 * (c * ((2 / 9) * (A / 2))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg (η * M))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxA (by positivity : (0 : ℝ) ≤ 2 / 9)) hc.le
    calc c * ((η * M) ^ 2 * ((2 / 9) * (η * M))) = (η * M) ^ 2 * (c * ((2 / 9) * (η * M))) := by ring
      _ ≤ (η * M) ^ 2 * (c * ((2 / 9) * (A / 2))) := hmul
      _ = (η * M) ^ 2 * ((d / M ^ 2 - c / 2) / 6) := by
          rw [hAval]; field_simp; ring
  nlinarith [sq_pos_of_pos hx0]

end LogitBennettBatch


end Hagi.Model
