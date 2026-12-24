import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# H-Net: иерархическая byte-level токенизация (источник №37)

Источник №37: Cartesia, "From Tokens to Bytes I/II"
(cartesia.ai/blog, 2026-10-29); Merrill et al.,
"H-Net: Hierarchical Network" (arXiv 2509.06784). Ключевой
тезис: внешний BPE-токенизатор заморожен при обучении и слеп
к модели; H-Net переносит токенизацию ВНУТРЬ модели
(иерархический пул r байтов в латентные сегменты). На
данных Cartesia BPE-токен покрывает ≈4.57 байта — но
заморожен; иерархия обучает покрытие.

Формализованное ядро (строгое):
- `hier_seq_shorten`: пул r байтов в 1 латент сжимает
  последовательность ровно в r раз (T → T/r);
- `hier_attn_saving`: КВАДРАТИЧНАЯ экономия — attention на
  латентах m = T/r стоит ровно 1/r² от byte-level attention
  (c·m² = c·T²/r²): иерархия конвертирует линейное
  сокращение длины в квадратичную экономию вычислений;
- `hier_attn_saving_lt`: при r > 1, T > 0 экономия строгая.
-/

namespace Hagi.Model.HNet

/-- Пул r байтов в 1 латент сжимает длину строго
(при T > 0 < r < T). -/
theorem hier_seq_shorten (T r : ℝ) (hr : 1 < r)
    (hT : 0 < T) :
    0 < T / r ∧ T / r < T := by
  constructor
  · exact div_pos hT (by linarith)
  · rw [div_lt_iff₀ (by linarith : (0:ℝ) < r)]
    nlinarith

/-- КВАДРАТИЧНАЯ экономия: attention на латентах стоит ровно
1/r² от byte-level. -/
theorem hier_attn_saving (T r c : ℝ) (hr : 0 < r)
    (_hc : 0 ≤ c) :
    c * (T / r) ^ 2 = c * T ^ 2 / r ^ 2 := by
  field_simp

/-- При r > 1 и T > 0 экономия строгая. -/
theorem hier_attn_saving_lt (T r c : ℝ) (hr1 : 1 < r)
    (hT : 0 < T) (hc : 0 < c) :
    c * (T / r) ^ 2 < c * T ^ 2 := by
  rw [hier_attn_saving T r c (by linarith : (0:ℝ) < r) hc.le]
  have hr2 : 1 < r ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < r ^ 2)]
  have hbase : 0 < c * T ^ 2 := by positivity
  nlinarith [hbase, hr1]

/-- AM-GM для трёх неотриц чисел (выведен из взвешенного
geom_mean_le_arith_mean_weighted). -/
theorem amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x * y * z) ^ ((3:ℝ)⁻¹) ≤ (x + y + z) / 3 := by
  have hw := Real.geom_mean_le_arith_mean_weighted
    (Finset.univ : Finset (Fin 3))
    (fun _ => (1 / 3 : ℝ))
    (fun i => if i = 0 then x else if i = 1 then y else z)
    (fun i _ => by norm_num)
    (by simp)
    (fun i _ => by fin_cases i <;> simp [hx, hy, hz])
  rw [Fin.prod_univ_three, Fin.sum_univ_three] at hw
  simp at hw
  rw [show (x * y * z : ℝ) = x * (y * z) from by ring,
    Real.mul_rpow hx (mul_nonneg hy hz), Real.mul_rpow hy hz]
  field_simp
  ring_nf at hw ⊢
  linarith

/-- УРОВЕНЬ 2 No37: ОПТИМАЛЬНЫЙ РАНГ ПУЛА. Полная стоимость
иерархии cost(r) = a*T*r (локальные пулы) + b*T^2/r^2
(латентный attention) ограничена снизу
3*(a^2*b*T^4/4)^(1/3) — НЕ зависит от r (AM-GM-3 с
x = y = aTr/2, z = bT^2/r^2: r сокращается в произведении).
Оптимум r* = (2bT/a)^(1/3) пропорционален T^(1/3). -/
theorem hnet_cost_floor (a b T r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hT : 0 < T) (hr : 0 < r) :
    3 * ((a * T * r / 2) * (a * T * r / 2) * (b * T ^ 2 / r ^ 2))
        ^ ((3:ℝ)⁻¹) ≤ a * T * r + b * T ^ 2 / r ^ 2 := by
  have ham := amgm3 (a * T * r / 2) (a * T * r / 2) (b * T ^ 2 / r ^ 2)
    (by positivity) (by positivity) (by positivity)
  have hsplit : a * T * r / 2 + a * T * r / 2 + b * T ^ 2 / r ^ 2
      = a * T * r + b * T ^ 2 / r ^ 2 := by ring
  rw [hsplit] at ham
  have hstep : 3 * ((a * T * r / 2 * (a * T * r / 2) * (b * T ^ 2 / r ^ 2)) ^ ((3:ℝ)⁻¹))
      ≤ 3 * ((a * T * r + b * T ^ 2 / r ^ 2) / 3) :=
    mul_le_mul_of_nonneg_left ham (by norm_num)
  have hcancel : 3 * ((a * T * r + b * T ^ 2 / r ^ 2) / 3)
      = a * T * r + b * T ^ 2 / r ^ 2 := by
    field_simp
  rw [hcancel] at hstep
  linarith [hstep]

noncomputable def hnetOptRatio (a b T : ℝ) : ℝ :=
  (2*b*T/a) ^ ((3:ℝ)⁻¹)

-- Точная ссылка на API функции rpow: Mathlib/Analysis/SpecialFunctions/Pow/Real.lean.
private theorem hnetOptRatio_pos (a b T : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    0 < hnetOptRatio a b T := by
  unfold hnetOptRatio
  apply Real.rpow_pos_of_pos
  positivity

private theorem hnetOptRatio_cube (a b T : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    a*T*(hnetOptRatio a b T)^3 = 2*b*T^2 := by
  have hbase : 0 ≤ 2*b*T/a := by positivity
  have hcube : (hnetOptRatio a b T)^3 = 2*b*T/a := by
    unfold hnetOptRatio
    simpa only [Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow hbase (by norm_num : (3 : ℕ) ≠ 0))
  rw [hcube]
  field_simp [ha.ne']

theorem hnet_cost_gap (a b T r s : ℝ)
    (hT : 0 < T) (hr : 0 < r) (hs : 0 < s)
    (hcube : a * T * s ^ 3 = 2 * b * T ^ 2) :
    a*T*r + b*T^2/r^2 - (a*T*s + b*T^2/s^2) =
      b*T^2*(r-s)^2*(2*r+s)/(r^2*s^3) := by
  have hcube' : a*s^3 = 2*b*T := by
    apply mul_left_cancel₀ hT.ne'
    calc
      T*(a*s^3) = a*T*s^3 := by ring
      _ = 2*b*T^2 := hcube
      _ = T*(2*b*T) := by ring
  field_simp [hr.ne', hs.ne']
  linear_combination (r - s) * r^2 * hcube'

theorem hnet_opt_ratio (a b T r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hr : 0 < r) :
    a*T*(hnetOptRatio a b T) + b*T^2/(hnetOptRatio a b T)^2 ≤
      a*T*r + b*T^2/r^2 := by
  have hs : 0 < hnetOptRatio a b T := hnetOptRatio_pos a b T ha hb hT
  have hcube : a*T*(hnetOptRatio a b T)^3 = 2*b*T^2 :=
    hnetOptRatio_cube a b T ha hb hT
  have hgap := hnet_cost_gap a b T r (hnetOptRatio a b T)
    hT hr hs hcube
  have hnonneg :
      0 ≤ b*T^2*(r-hnetOptRatio a b T)^2*(2*r+hnetOptRatio a b T)/
        (r^2*(hnetOptRatio a b T)^3) := by positivity
  linarith

theorem hnet_opt_ratio_unique (a b T r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hr : 0 < r) :
    a*T*r + b*T^2/r^2 =
      a*T*(hnetOptRatio a b T) + b*T^2/(hnetOptRatio a b T)^2 →
    r = hnetOptRatio a b T := by
  intro hcost
  have hs : 0 < hnetOptRatio a b T := hnetOptRatio_pos a b T ha hb hT
  have hcube : a*T*(hnetOptRatio a b T)^3 = 2*b*T^2 :=
    hnetOptRatio_cube a b T ha hb hT
  have hgap := hnet_cost_gap a b T r (hnetOptRatio a b T)
    hT hr hs hcube
  have hzero :
      b*T^2*(r-hnetOptRatio a b T)^2*(2*r+hnetOptRatio a b T)/
        (r^2*(hnetOptRatio a b T)^3) = 0 := by
    linarith
  have hden : r^2*(hnetOptRatio a b T)^3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 3 hs.ne')
  have hnum :
      b*T^2*(r-hnetOptRatio a b T)^2*(2*r+hnetOptRatio a b T) = 0 :=
    ((div_eq_zero_iff).mp hzero).resolve_right hden
  have hsquare : (r-hnetOptRatio a b T)^2 = 0 := by
    rcases mul_eq_zero.mp hnum with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact (hb.ne' h).elim
        · exact ((pow_ne_zero 2 hT.ne') h).elim
      · exact h
    · exact ((by positivity : 2*r+hnetOptRatio a b T ≠ 0) h).elim
  have hrs : r-hnetOptRatio a b T = 0 := (sq_eq_zero_iff).mp hsquare
  linarith

/-- Целочисленный ratio: любой кандидат n с |n − s| ≤ 1 (например ⌈s⌉ или round s) переплачивает
не больше `b·T²·(2n + s)/(n²·s³)` — ошибка округления входит квадратично, как и вся цена
отклонения от оптимума. -/
theorem hnet_ratio_round_gap (a b T s n : ℝ) (_ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hs : 0 < s) (hn : 0 < n) (hnear : |n - s| ≤ 1)
    (hcube : a * T * s ^ 3 = 2 * b * T ^ 2) :
    a*T*n + b*T^2/n^2 - (a*T*s + b*T^2/s^2) ≤ b*T^2*(2*n + s)/(n^2*s^3) := by
  have hgap := hnet_cost_gap a b T n s hT hn hs hcube
  have h2n : 0 ≤ 2*n + s := by positivity
  have hsq : (n - s)^2 ≤ 1 := by
    calc (n - s)^2 = |n - s|^2 := by rw [sq_abs]
      _ ≤ 1^2 := (sq_le_sq₀ (abs_nonneg _) (le_of_lt (by norm_num : (1:ℝ) > 0))).2 hnear
      _ = 1 := by norm_num
  have hden : 0 < n^2 * s^3 := by positivity
  have hle : b*T^2*(n-s)^2*(2*n+s)/(n^2*s^3) ≤ b*T^2*1*(2*n+s)/(n^2*s^3) := by
    apply div_le_div_of_nonneg_right _ hden.le
    gcongr
  rw [mul_one] at hle
  linarith
/-- **Субквадратичный латентный миксер (суперпозиционная свёртка `H(x)·V(x) mod x^u`):
стоимость `C(u) = a·T²/u + b·u·L` при `u = T/r` чанках и `L = log₂ u` имеет нижнюю
границу AM-GM `2·√(ab)·T·√L` — почти линейная по `T` (вместо `Θ(T^{4/3})` в
`hnet_cost_floor` для квадратичного attention). Оптимум `u* = T/√(b·L/a)`, т.е.
`r* = Θ(√((b/a)·log T))` — почти постоянное разрешение латентов при росте `T`. -/
theorem amgm2 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 2 * Real.sqrt (x * y) ≤ x + y := by
  have h1 := Real.sq_sqrt (mul_nonneg hx hy)
  have h2 := Real.sq_sqrt hx
  have h3 := Real.sq_sqrt hy
  have hm : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul hx y
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
theorem hnet_sup_cost_floor (a b T u L : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hu : 0 < u) (hL : 0 < L) :
    2 * Real.sqrt (a * b) * T * Real.sqrt L ≤ a * T ^ 2 / u + b * u * L := by
  have h := amgm2 (a * T ^ 2 / u) (b * u * L) (by positivity) (by positivity)
  have hprod : a * T ^ 2 / u * (b * u * L) = (Real.sqrt (a * b) * T) ^ 2 * L := by
    have : (Real.sqrt (a * b) * T) ^ 2 = a * b * T ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le hb.le)]
    rw [this]; field_simp
  rw [hprod, Real.sqrt_mul (by positivity), ← mul_assoc] at h
  have hs : Real.sqrt ((Real.sqrt (a * b) * T) ^ 2) = Real.sqrt (a * b) * T := by
    rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hT.le)]
  rw [hs] at h
  nlinarith [h]

end Hagi.Model.HNet
