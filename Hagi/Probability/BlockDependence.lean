/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
open scoped BigOperators
namespace Hagi.Probability.BlockDependence
/-!
# Блочная поправка на автокорреляцию (AR(1))
Дисперсия среднего по `N` точкам стационарной AR(1) (`ρ_k = ρ^k`) равна `(σ²/N)·f_N(ρ)`,
`f_N = 1 + 2Σ_{k=1}^{N−1}(1−k/N)ρ^k`; `f_N ≤ (1+ρ)/(1−ρ)` при `0 ≤ ρ < 1` — эффективный
размер выборки `N_eff ≥ N(1−ρ)/(1+ρ)`.
-/

/-- **Точная фактор-граница AR(1).** Для `0 ≤ ρ < 1`:
`1 + 2·Σ_{k=1}^{N−1}(1−k/N)ρ^k ≤ (1+ρ)/(1−ρ)`. -/
theorem ar1_variance_factor_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) (hN : 0 < N) :
    1 + 2 * (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ ^ k) ≤ (1 + ρ) / (1 - ρ) := by
  have h1 : (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ ^ k)
      ≤ (∑ k ∈ Finset.Ico 1 N, ρ ^ k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    calc (1 - (k : ℝ) / N) * ρ ^ k ≤ 1 * ρ ^ k :=
          mul_le_mul_of_nonneg_right
            (show 1 - (k : ℝ) / (N : ℝ) ≤ 1 by
              have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
              have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast hN.le
              linarith [div_nonneg hk0 hN0]) (pow_nonneg hρ0 k)
      _ = ρ ^ k := one_mul _
  have hIco : (∑ k ∈ Finset.Ico 1 N, ρ ^ k) = ρ * (∑ j ∈ Finset.range (N - 1), ρ ^ j) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show (1 + j : ℕ) = j + 1 by omega, pow_succ]; ring
  have hρ1' : (0 : ℝ) < 1 - ρ := by linarith
  have hgeo : (∑ k ∈ Finset.Ico 1 N, ρ ^ k) ≤ ρ / (1 - ρ) := by
    rw [hIco, geom_sum_eq (show ρ ≠ 1 by linarith)]
    have e : ρ * ((ρ ^ (N - 1) - 1) / (ρ - 1)) = ρ * (1 - ρ ^ (N - 1)) / (1 - ρ) := by
      have : ρ - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    have hpow : (0 : ℝ) ≤ 1 - ρ ^ (N - 1) := sub_nonneg.mpr (by
      calc ρ ^ (N - 1) ≤ (1 : ℝ) ^ (N - 1) := by gcongr
        _ = 1 := one_pow _)
    have hle : ρ * (1 - ρ ^ (N - 1)) ≤ ρ * 1 := by
      have h1le : (1 : ℝ) - ρ ^ (N - 1) ≤ 1 := by
        simpa using sub_le_sub_left (pow_nonneg hρ0 (N - 1)) 1
      exact mul_le_mul_of_nonneg_left h1le hρ0
    calc ρ * (1 - ρ ^ (N - 1)) / (1 - ρ) ≤ ρ * 1 / (1 - ρ) :=
          (div_le_div_iff₀ hρ1' hρ1').2 (mul_le_mul_of_nonneg_right hle hρ1'.le)
      _ = ρ / (1 - ρ) := by ring
  have hfinal : 1 + 2 * (ρ / (1 - ρ)) = (1 + ρ) / (1 - ρ) := by
    have : (1 - ρ : ℝ) ≠ 0 := ne_of_gt hρ1'
    field_simp
    ring
  calc 1 + 2 * (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ ^ k)
      ≤ 1 + 2 * (∑ k ∈ Finset.Ico 1 N, ρ ^ k) := by linarith [h1]
    _ ≤ 1 + 2 * (ρ / (1 - ρ)) := by linarith [hgeo]
    _ = (1 + ρ) / (1 - ρ) := hfinal

/-- **Критическая зависимость для сертификата «вред доказан».** Сертификат
доказан, когда `harm − r > 0` (r — радиус при независимых окнах). Поправка на
зависимость AR(1) раздувает радиус в `√((1+ρ)/(1−ρ))` раз (`ar1_variance_factor_bound`).
Сертификат выживает ⟺ `ρ < (h² − r²)/(h² + r²)`, где `h = harm`: при `0 < r < h`
порог строго между 0 и 1; при `r ≥ h` сертификат не выживает ни при каком `ρ > 0`.
Прогон: 7 отзывов волокна, критическое ρ = 0.051 … 0.197. -/
theorem critical_rho_of_cert (h r ρ : ℝ) (hh : 0 < h) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    h - Real.sqrt ((1 + ρ) / (1 - ρ)) * r > 0 ↔ ρ < (h ^ 2 - r ^ 2) / (h ^ 2 + r ^ 2) := by
  have h1p : (0:ℝ) < 1 - ρ := by linarith
  have hpos : 0 < (1 + ρ) / (1 - ρ) := div_pos (by linarith) h1p
  have hf : 0 < Real.sqrt ((1 + ρ) / (1 - ρ)) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt ((1 + ρ) / (1 - ρ)) ^ 2 = (1 + ρ) / (1 - ρ) := Real.sq_sqrt hpos.le
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hd : 0 ≤ h / r := (div_pos hh hr).le
  -- h - f*r > 0 ↔ f < h/r
  have e1 : h - Real.sqrt ((1 + ρ) / (1 - ρ)) * r > 0 ↔ Real.sqrt ((1 + ρ) / (1 - ρ)) < h / r := by
    rw [lt_div_iff₀ hr]; constructor <;> intro hq <;> nlinarith [mul_pos hf hr]
  -- f < h/r ↔ f² < (h/r)²
  have e2 : Real.sqrt ((1 + ρ) / (1 - ρ)) < h / r ↔
      Real.sqrt ((1 + ρ) / (1 - ρ)) ^ 2 < (h / r) ^ 2 := (sq_lt_sq₀ hf.le hd).symm
  -- f² < (h/r)² ↔ (1+ρ) r² < (1-ρ) h²
  have e3 : Real.sqrt ((1 + ρ) / (1 - ρ)) ^ 2 < (h / r) ^ 2 ↔ (1 + ρ) * r ^ 2 < (1 - ρ) * h ^ 2 := by
    rw [hsq, div_pow, div_lt_div_iff₀ h1p hr2]
    constructor <;> intro hq <;> nlinarith [hq]
  -- (1+ρ) r² < (1-ρ) h² ↔ ρ < (h²-r²)/(h²+r²)
  have e4 : (1 + ρ) * r ^ 2 < (1 - ρ) * h ^ 2 ↔ ρ < (h ^ 2 - r ^ 2) / (h ^ 2 + r ^ 2) := by
    have hden : (0:ℝ) < h ^ 2 + r ^ 2 := by positivity
    constructor
    · intro hq; apply (lt_div_iff₀ hden).mpr; nlinarith [hq]
    · intro hq; have := (lt_div_iff₀ hden).mp hq; nlinarith [this]
  rw [e1, e2, e3, e4]

/-- **Полосатая зависимость: фактор дисперсии `1 + 2·m·r`.** Если автокорреляция
`ρ_k` ограничена `|ρ_k| ≤ r` до лага `m` и равна нулю после (`m ≤ N`), то фактор
длинной дисперсии `1 + 2·Σ_{k=1}^{N−1}(1−k/N)·ρ_k ≤ 1 + 2·m·r`. Фактор **радиуса**
(радиус ∝ √дисперсии) — корень: `√(1 + 2·m·r)`.
Замер (A/B P2-53, шаг 1, `n = 58 998`, `k = 64`): ACF лагов 1..256 медиана
`|ρ| ≤ 0.012`; бутстрап-инфляция радиуса 2.62, блочная `L = 4096` — 8.78.
Обе согласны с формулой при `r = 0.012`: `m = 256` → `√7.14 = 2.67` (бутстрап),
`m = 4096` → `√99 = 9.95` (блок). Различие оценок — в **полосе** `m`, не в `r`. -/
theorem banded_variance_factor_le (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (hm1 : 1 ≤ m)
    (r : ℝ) (hr : 0 ≤ r) (ρ : ℕ → ℝ)
    (hρ : ∀ k ∈ Finset.Ico 1 m, |ρ k| ≤ r)
    (hzero : ∀ k ∈ Finset.Ico m N, ρ k = 0) :
    1 + 2 * (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ k) ≤ 1 + 2 * (m : ℝ) * r := by
  have hsplit : (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ k)
      = (∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / N) * ρ k)
        + (∑ k ∈ Finset.Ico m N, (1 - (k : ℝ) / N) * ρ k) :=
    (Finset.sum_Ico_consecutive (fun k => (1 - (k : ℝ) / N) * ρ k) hm1 hm).symm
  have htail : (∑ k ∈ Finset.Ico m N, (1 - (k : ℝ) / N) * ρ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hzero k hk, mul_zero]
  have hhead : (∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / N) * ρ k) ≤ (m : ℝ) * r := by
    calc (∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / N) * ρ k)
        ≤ (∑ _k ∈ Finset.Ico 1 m, r) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
          have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_trans (Finset.mem_Ico.mp hk).2.le hm)
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hd0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg hk0 (Nat.cast_nonneg N)
          have hd1 : (k : ℝ) / N ≤ 1 := (div_le_one (by exact_mod_cast hN)).2 hkN
          have hnn : (0 : ℝ) ≤ 1 - (k : ℝ) / N := by linarith
          have hn1 : 1 - (k : ℝ) / N ≤ 1 := by linarith
          calc (1 - (k : ℝ) / N) * ρ k ≤ (1 - (k : ℝ) / N) * |ρ k| := by
                exact mul_le_mul_of_nonneg_left (le_abs_self _) hnn
            _ ≤ 1 * r := by
                exact mul_le_mul hn1 (hρ k hk) (abs_nonneg _) (by norm_num)
            _ = r := one_mul r
      _ = ((m - 1 : ℕ) : ℝ) * r := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (m : ℝ) * r := by
          have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          exact mul_le_mul_of_nonneg_right this hr
  rw [hsplit, htail, add_zero]
  linarith

/-- **Когда поправка AR(1) занижает.** Если второй лаг превышает `ρ²/(1−ρ)` — то есть
превосходит весь хвост геометрической модели, — то уже двухлаговый фактор дисперсии
`1 + 2ρ + 2ρ₂` строго больше предельного фактора AR(1) `(1+ρ)/(1−ρ)`. Иными словами,
при такой автокорреляции поправка `√((1+ρ)/(1−ρ))` заведомо мала, и применять её вместо
блочной оценки нельзя. Замер P2-72: `ρ₁ = 0.252`, `ρ₂ = 0.277` при пороге `ρ₁²/(1−ρ₁)
= 0.085` — условие выполнено на 29 волокнах из 36. -/
theorem ar1_understates_of_slow_decay (ρ ρ₂ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h₂ : ρ ^ 2 / (1 - ρ) < ρ₂) :
    (1 + ρ) / (1 - ρ) < 1 + 2 * ρ + 2 * ρ₂ := by
  have h1p : (0 : ℝ) < 1 - ρ := by linarith
  have hne : (1 : ℝ) - ρ ≠ 0 := ne_of_gt h1p
  have key : (1 + ρ) / (1 - ρ) = 1 + 2 * ρ + 2 * (ρ ^ 2 / (1 - ρ)) := by
    field_simp [hne]; ring
  linarith

/-- **Цена удвоения точности при дальней зависимости.** Если фактор дисперсии растёт как
`F(n) = K·n^β` при `β < 1`, то `Var(mean_n) = σ²·K·n^(β−1)` и радиус масштабируется как
`n^((β−1)/2)`. Увеличение числа окон в `2^(2/(1−β))` раз уменьшает радиус ровно вдвое.
Замер P2-76: `β ≈ 0.60` (детрендинг), то есть 32× окон на двукратное улучшение вместо
4× при iid. -/
theorem halving_cost {β : ℝ} (hβ : β < 1) {n : ℝ} (hn : 0 < n) :
    (n * (2 : ℝ) ^ (2 / (1 - β))) ^ ((β - 1) / 2) = n ^ ((β - 1) / 2) / 2 := by
  have h1 : (1 : ℝ) - β ≠ 0 := by linarith
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 / (1 - β)) := by positivity
  rw [Real.mul_rpow hn.le h2.le]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have key : (2 : ℝ) ^ (2 / (1 - β) * ((β - 1) / 2)) = (2 : ℝ) ^ (-1 : ℝ) := by
    congr 1
    field_simp [h1]
    ring
  rw [key, Real.rpow_neg_one]
  ring

/-- **Проверка на iid.** При `β = 0` множитель равен 4 — классический результат. -/
theorem halving_cost_iid : (2 : ℝ) ^ (2 / (1 - (0 : ℝ))) = 4 := by norm_num

/-- **Проверка на измеренном `β`.** При `β = 0.6` (P2-76) множитель равен 32. -/
theorem halving_cost_measured : (2 : ℝ) ^ (2 / (1 - (0.6 : ℝ))) = 32 := by norm_num



/-- **Фактор AR(1) строго растёт по `ρ`**: для `0 ≤ a ≤ b < 1`
    `(1+a)/(1−a) ≤ (1+b)/(1−b)`. Значит, оценка `ρ₁` сверху (медиана/квантиль) даёт оценку
    поправки сверху. -/
theorem ar1_factor_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    (1 + a) / (1 - a) ≤ (1 + b) / (1 - b) := by
  have ha1 : (0 : ℝ) < 1 - a := by linarith
  have hb1 : (0 : ℝ) < 1 - b := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith

/-- **Фактор радиуса `√((1+ρ)/(1−ρ))` тоже растёт по `ρ`** (радиус ∝ √дисперсии). -/
theorem ar1_radius_factor_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    Real.sqrt ((1 + a) / (1 - a)) ≤ Real.sqrt ((1 + b) / (1 - b)) :=
  Real.sqrt_le_sqrt (ar1_factor_mono hab hb)

/-- **Поправка не меняет вердикт, когда `ρ ≤ ρ*`.** Нестрогая форма порога:
    `√((1+ρ)/(1−ρ))·r ≤ tol ⟺ ρ ≤ (tol² − r²)/(tol² + r²)` при `0 < r ≤ tol`. -/
theorem ar1_correction_safe_iff (r tol ρ : ℝ) (hr : 0 < r) (htol : 0 < tol)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.sqrt ((1 + ρ) / (1 - ρ)) * r ≤ tol ↔ ρ ≤ (tol ^ 2 - r ^ 2) / (tol ^ 2 + r ^ 2) := by
  have h1p : (0 : ℝ) < 1 - ρ := by linarith
  have hpos : 0 < (1 + ρ) / (1 - ρ) := div_pos (by linarith) h1p
  have hf : 0 < Real.sqrt ((1 + ρ) / (1 - ρ)) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt ((1 + ρ) / (1 - ρ)) ^ 2 = (1 + ρ) / (1 - ρ) := Real.sq_sqrt hpos.le
  have htr : (0 : ℝ) < tol / r := div_pos htol hr
  have e1 : Real.sqrt ((1 + ρ) / (1 - ρ)) * r ≤ tol ↔
      Real.sqrt ((1 + ρ) / (1 - ρ)) ≤ tol / r := by
    rw [le_div_iff₀ hr]
  have e2 : Real.sqrt ((1 + ρ) / (1 - ρ)) ≤ tol / r ↔
      Real.sqrt ((1 + ρ) / (1 - ρ)) ^ 2 ≤ (tol / r) ^ 2 := (sq_le_sq₀ hf.le htr.le).symm
  have e3 : Real.sqrt ((1 + ρ) / (1 - ρ)) ^ 2 ≤ (tol / r) ^ 2 ↔
      (1 + ρ) * r ^ 2 ≤ (1 - ρ) * tol ^ 2 := by
    rw [hsq, div_pow, div_le_div_iff₀ h1p (sq_pos_of_pos hr)]
    constructor <;> intro h <;> nlinarith
  have e4 : (1 + ρ) * r ^ 2 ≤ (1 - ρ) * tol ^ 2 ↔
      ρ ≤ (tol ^ 2 - r ^ 2) / (tol ^ 2 + r ^ 2) := by
    have hden : (0 : ℝ) < tol ^ 2 + r ^ 2 := by positivity
    constructor
    · intro h; apply (le_div_iff₀ hden).mpr; nlinarith
    · intro h; have := (le_div_iff₀ hden).mp h; nlinarith
  rw [e1, e2, e3, e4]

/-- Инстанс замера (prune_fiber_bank, `ρ₁ = 0.2134`): поправка радиуса `1.242…1.243`
    (то есть **+24.2 %**; отчёт: «занижен примерно на 24 %»). -/
theorem measured_prune_factor :
    (1242 / 1000 : ℝ) ≤ Real.sqrt (12134 / 7866) ∧ Real.sqrt (12134 / 7866) ≤ 1243 / 1000 := by
  have hpos : (0 : ℝ) ≤ 12134 / 7866 := by norm_num
  constructor
  · have : (1242 / 1000 : ℝ) ^ 2 ≤ 12134 / 7866 := by norm_num
    have h := Real.sqrt_le_sqrt this
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1242 / 1000)] at h
    exact h
  · have : (12134 / 7866 : ℝ) ≤ (1243 / 1000) ^ 2 := by norm_num
    calc Real.sqrt (12134 / 7866) ≤ Real.sqrt ((1243 / 1000) ^ 2) := Real.sqrt_le_sqrt this
      _ = 1243 / 1000 := Real.sqrt_sq (by norm_num)

/-- Инстанс замера (_tail_panel, `ρ₁ = 0.0573`): поправка `1.058…1.060` (**+5.9 %**). -/
theorem measured_tail_factor :
    (1058 / 1000 : ℝ) ≤ Real.sqrt (10573 / 9427) ∧ Real.sqrt (10573 / 9427) ≤ 1060 / 1000 := by
  have hpos : (0 : ℝ) ≤ 10573 / 9427 := by norm_num
  constructor
  · have : (1058 / 1000 : ℝ) ^ 2 ≤ 10573 / 9427 := by norm_num
    have h := Real.sqrt_le_sqrt this
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1058 / 1000)] at h
    exact h
  · have : (10573 / 9427 : ℝ) ≤ (1060 / 1000) ^ 2 := by norm_num
    calc Real.sqrt (10573 / 9427) ≤ Real.sqrt ((1060 / 1000) ^ 2) := Real.sqrt_le_sqrt this
      _ = 1060 / 1000 := Real.sqrt_sq (by norm_num)

end Hagi.Probability.BlockDependence
