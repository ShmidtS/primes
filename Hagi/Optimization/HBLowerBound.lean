import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/-!
# HBLowerBound — нижняя граница heavy-ball (Chebyshev-√κ)

Недостающая часть линии `MomentumHB` (`hb_rate_from_kappa` фиксирует темп
`ρ = (√κ−1)/(√κ+1)` как достигаемый, но «нижняя √κ-граница — отдельная теорема,
не претендуем»). Здесь доказывается эта нижняя граница: если ВСЕ корни
характеристических многочленов мод `a ∈ [μ, L]` (полином `z² − (1+β−ηa)z + β`)
лежат в круге `|z| ≤ ρ` (по `normSq ≤ ρ²`), то `ρ ≥ (√L−√μ)/(√L+√μ)`.

Кирпичи:
* `quad_bound_real` / `quad_bound_complex` — ограничение корней `|z| ≤ ρ` даёт
  `ρ² ± Bρ + β ≥ 0` и `β ≤ ρ²` (случаи `Δ ≥ 0` — действительные корни `(B±√Δ)/2`;
  `Δ < 0` — комплексные корни `B/2 ± i√(4β−B²)/2` с `normSq = β`);
* `rate_lower_algebra` — `(L−μ)/μ ≤ 4ρ/(1−ρ)²` ⇒ `ρ ≥ (√L−√μ)/(√L+√μ)`;
* `hb_lower_bound` — сборка: `B(μ) ≤ ρ+β/ρ`, `B(L) ≥ −(ρ+β/ρ)` ⇒
  `η(L−μ) ≤ 2(ρ+β/ρ)`, `ημ ≥ 1+β−ρ−β/ρ = (1−ρ)(1−β/ρ)`, алгебра
  `4ρ·D − 2(ρ+β/ρ)(1−ρ)² = 2(1−ρ²)(ρ²−β)/ρ ≥ 0` ⇒ `(κ−1) ≤ 4ρ/(1−ρ)²`.
-/

open Complex
namespace Hagi.Optimization.HBLower

/-- Случай `Δ ≥ 0`: действительные корни `(B ± √Δ)/2`; ограничение `|z| ≤ ρ`
даёт `ρ² ± Bρ + β ≥ 0` и `β ≤ ρ²`. -/
theorem quad_bound_real (B beta rho : ℝ) (hrho : 0 ≤ rho) (hΔ : 0 ≤ B ^ 2 - 4 * beta)
    (hroots : ∀ z : ℂ, z ^ 2 - (B : ℂ) * z + (beta : ℂ) = 0 → z.normSq ≤ rho ^ 2) :
    rho ^ 2 - B * rho + beta ≥ 0 ∧ rho ^ 2 + B * rho + beta ≥ 0 ∧ beta ≤ rho ^ 2 := by
  set s := Real.sqrt (B ^ 2 - 4 * beta) with hs
  have hs2 : s ^ 2 = B ^ 2 - 4 * beta := Real.sq_sqrt hΔ
  set z1 : ℝ := (B + s) / 2 with hz1
  set z2 : ℝ := (B - s) / 2 with hz2
  have hreal1 : z1 ^ 2 - B * z1 + beta = 0 := by rw [hz1]; nlinarith [hs2]
  have hreal2 : z2 ^ 2 - B * z2 + beta = 0 := by rw [hz2]; nlinarith [hs2]
  have hz1c : (z1 : ℂ) ^ 2 - (B : ℂ) * (z1 : ℂ) + (beta : ℂ) = 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    rw [show ((z1 : ℝ) ^ 2 - B * z1 + beta) = 0 from hreal1, Complex.ofReal_zero]
  have hz2c : (z2 : ℂ) ^ 2 - (B : ℂ) * (z2 : ℂ) + (beta : ℂ) = 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    rw [show ((z2 : ℝ) ^ 2 - B * z2 + beta) = 0 from hreal2, Complex.ofReal_zero]
  have hns : ∀ x : ℝ, (x : ℂ).normSq = x ^ 2 := fun x => by
    simp [Complex.normSq_apply, sq]
  have hb1 : z1 ^ 2 ≤ rho ^ 2 := by rw [← hns]; exact hroots _ hz1c
  have hb2 : z2 ^ 2 ≤ rho ^ 2 := by rw [← hns]; exact hroots _ hz2c
  have habs1 : |z1| ≤ rho := by
    have h := sq_le_sq.mp hb1
    rwa [abs_of_nonneg hrho] at h
  have habs2 : |z2| ≤ rho := by
    have h := sq_le_sq.mp hb2
    rwa [abs_of_nonneg hrho] at h
  have hsum : z1 + z2 = B := by rw [hz1, hz2]; ring
  have hprod : z1 * z2 = beta := by rw [hz1, hz2]; nlinarith [hs2]
  have h1lo : -rho ≤ z1 := (abs_le.mp habs1).1
  have h1hi : z1 ≤ rho := (abs_le.mp habs1).2
  have h2lo : -rho ≤ z2 := (abs_le.mp habs2).1
  have h2hi : z2 ≤ rho := (abs_le.mp habs2).2
  constructor
  · have : rho ^ 2 - B * rho + beta = (rho - z1) * (rho - z2) := by
      rw [← hsum, ← hprod]; ring
    rw [this]
    nlinarith [h1hi, h2hi]
  constructor
  · have : rho ^ 2 + B * rho + beta = (-rho - z1) * (-rho - z2) := by
      rw [← hsum, ← hprod]; ring
    rw [this]
    nlinarith [h1lo, h2lo]
  · rw [← hprod]
    have : |z1 * z2| ≤ rho ^ 2 := by
      rw [abs_mul]
      have h := mul_le_mul (a := |z1|) (b := rho) (c := |z2|) (d := rho) habs1 habs2
        (abs_nonneg z2) hrho
      simpa [sq] using h
    exact le_trans (le_abs_self (z1 * z2)) this

/-- Случай `Δ < 0`: комплексные корни `B/2 ± i·√(4β−B²)/2` с `normSq = β`;
ограничение даёт `β ≤ ρ²` и `ρ² ± Bρ + β ≥ 0`. -/
theorem quad_bound_complex (B beta rho : ℝ) (hΔ : B ^ 2 - 4 * beta < 0)
    (hroots : ∀ z : ℂ, z ^ 2 - (B : ℂ) * z + (beta : ℂ) = 0 → z.normSq ≤ rho ^ 2) :
    rho ^ 2 - B * rho + beta ≥ 0 ∧ rho ^ 2 + B * rho + beta ≥ 0 ∧ beta ≤ rho ^ 2 := by
  set s := Real.sqrt (4 * beta - B ^ 2) with hs
  have hs2 : s ^ 2 = 4 * beta - B ^ 2 := Real.sq_sqrt (by linarith)
  let z : ℂ := ((B / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  have hz : z ^ 2 - (B : ℂ) * z + (beta : ℂ) = 0 := by
    apply Complex.ext
    · simp [z, sq, Complex.mul_re, Complex.mul_im]; nlinarith [hs2]
    · simp [z, sq, Complex.mul_re, Complex.mul_im]; nlinarith [hs2]
  have hns : z.normSq = beta := by
    simp [z, Complex.normSq_apply]; nlinarith [hs2]
  have hb : beta ≤ rho ^ 2 := by
    rw [← hns]; exact hroots z hz
  refine ⟨?_, ?_, hb⟩
  · nlinarith [sq_nonneg (rho - B / 2), hΔ]
  · nlinarith [sq_nonneg (rho + B / 2), hΔ]

/-- Алгебра: если `(L−μ)/μ ≤ 4ρ/(1−ρ)²`, то `ρ ≥ (√L−√μ)/(√L+√μ)`. -/
theorem rate_lower_algebra (L mu rho : ℝ) (hmu : 0 < mu) (hL : mu ≤ L)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (h : (L - mu) / mu ≤ 4 * rho / (1 - rho) ^ 2) :
    (Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu) ≤ rho := by
  have hLpos : 0 < L := lt_of_lt_of_le hmu hL
  have ha2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have hb2 : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hmu.le
  have hpos1 : 0 < (1 - rho) ^ 2 := by positivity
  have h1 : (L - mu) * (1 - rho) ^ 2 ≤ 4 * rho * mu := by
    have := (div_le_iff₀ hmu).mp h
    have h2 := mul_le_mul_of_nonneg_left this hpos1.le
    field_simp at h2
    linarith [h2]
  have hsq : (Real.sqrt L * (1 - rho)) ^ 2 ≤ (Real.sqrt mu * (1 + rho)) ^ 2 := by
    nlinarith [h1, ha2, hb2]
  have hnn1 : 0 ≤ Real.sqrt L * (1 - rho) := by
    have := Real.sqrt_nonneg L
    nlinarith
  have hnn2 : 0 ≤ Real.sqrt mu * (1 + rho) := by positivity
  have hle : Real.sqrt L * (1 - rho) ≤ Real.sqrt mu * (1 + rho) := by
    have := (sq_le_sq₀ hnn1 hnn2).mp hsq
    exact this
  have hsum : 0 < Real.sqrt L + Real.sqrt mu := by
    have := Real.sqrt_nonneg L
    have := Real.sqrt_pos.mpr hmu
    linarith
  rw [div_le_iff₀ hsum]
  nlinarith [hle]

/-- **Нижняя граница heavy-ball** (недостающая Chebyshev-√κ оценка): если все корни
характеристических многочленов мод `a ∈ [μ, L]` лежат в круге `|z| ≤ ρ` (`ρ < 1`),
то `(√L − √μ)/(√L + √μ) ≤ ρ`. -/
theorem hb_lower_bound (L mu eta beta rho : ℝ)
    (hmu : 0 < mu) (hL : mu ≤ L) (hη : 0 < eta) (hbeta0 : 0 ≤ beta)
    (hrho : 0 < rho) (hrho1 : rho < 1)
    (hroots : ∀ a ∈ Set.Icc mu L, ∀ z : ℂ,
      z ^ 2 - ((1 + beta - eta * a : ℝ) : ℂ) * z + (beta : ℂ) = 0 → z.normSq ≤ rho ^ 2) :
    (Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu) ≤ rho := by
  have key : ∀ a ∈ Set.Icc mu L,
      rho ^ 2 - (1 + beta - eta * a) * rho + beta ≥ 0
        ∧ rho ^ 2 + (1 + beta - eta * a) * rho + beta ≥ 0 ∧ beta ≤ rho ^ 2 := by
    intro a ha
    by_cases hΔ : (0:ℝ) ≤ (1 + beta - eta * a) ^ 2 - 4 * beta
    · exact quad_bound_real _ _ rho hrho.le hΔ (hroots a ha)
    · exact quad_bound_complex _ _ rho (lt_of_not_ge hΔ) (hroots a ha)
  have hmu_mem : mu ∈ Set.Icc mu L := ⟨le_rfl, hL⟩
  have hL_mem : L ∈ Set.Icc mu L := ⟨hL, le_rfl⟩
  obtain ⟨hP_mu, hQ_mu, hb_mu⟩ := key mu hmu_mem
  obtain ⟨hP_L, hQ_L, hb_L⟩ := key L hL_mem
  have hBmu : 1 + beta - eta * mu ≤ rho + beta / rho := by
    have h1 : (1 + beta - eta * mu) * rho ≤ rho ^ 2 + beta := by linarith
    have h2 : rho + beta / rho = (rho ^ 2 + beta) / rho := by field_simp
    rw [h2]
    exact (le_div_iff₀ hrho).mpr h1
  have hBL : -(rho + beta / rho) ≤ 1 + beta - eta * L := by
    have h1 : -(rho ^ 2 + beta) ≤ (1 + beta - eta * L) * rho := by linarith
    have h2 : -(rho + beta / rho) = -(rho ^ 2 + beta) / rho := by field_simp
    rw [h2]
    exact (div_le_iff₀ hrho).mpr h1
  have hgap : eta * (L - mu) ≤ 2 * (rho + beta / rho) := by
    have he : eta * (L - mu) = (1 + beta - eta * mu) - (1 + beta - eta * L) := by ring
    linarith
  have hD : 1 + beta - rho - beta / rho ≤ eta * mu := by
    have he : eta * mu = 1 + beta - (1 + beta - eta * mu) := by ring
    linarith
  have hDpos : 0 < 1 + beta - rho - beta / rho := by
    have hbρ : beta < rho := by nlinarith [hb_mu]
    have hid : 1 + beta - rho - beta / rho = (1 - rho) * (1 - beta / rho) := by
      field_simp; ring
    rw [hid]
    have h1 : 0 < 1 - rho := by linarith
    have h2 : 0 < 1 - beta / rho := by
      rw [sub_pos, div_lt_one hrho]; exact hbρ
    positivity
  have hmueq : (L - mu) / mu = eta * (L - mu) / (eta * mu) := by
    field_simp
  have hkappa : (L - mu) / mu ≤ 4 * rho / (1 - rho) ^ 2 := by
    rw [hmueq]
    have hpos : 0 < eta * mu := mul_pos hη hmu
    have h1 : eta * (L - mu) / (eta * mu) ≤ 2 * (rho + beta / rho) / (eta * mu) :=
      div_le_div_of_nonneg_right hgap hpos.le
    have hnum : 0 ≤ 2 * (rho + beta / rho) := by
      have hb : 0 ≤ beta / rho := div_nonneg hbeta0 hrho.le
      positivity
    have h2 : 2 * (rho + beta / rho) / (eta * mu)
        ≤ 2 * (rho + beta / rho) / (1 + beta - rho - beta / rho) :=
      div_le_div_of_nonneg_left hnum hDpos hD
    have h3 : 2 * (rho + beta / rho) / (1 + beta - rho - beta / rho)
        ≤ 4 * rho / (1 - rho) ^ 2 := by
      rw [div_le_div_iff₀ hDpos (by positivity)]
      have hb : beta ≤ rho ^ 2 := hb_mu
      have key2 : 4 * rho * (1 + beta - rho - beta / rho)
            - 2 * (rho + beta / rho) * (1 - rho) ^ 2
          = 2 * (1 - rho ^ 2) * (rho ^ 2 - beta) / rho := by
        field_simp; ring
      have hnn : 0 ≤ 2 * (1 - rho ^ 2) * (rho ^ 2 - beta) / rho := by
        have h1 : 0 ≤ 1 - rho ^ 2 := by nlinarith
        have h2 : 0 ≤ rho ^ 2 - beta := by linarith
        positivity
      linarith [key2, hnn]
    linarith
  exact rate_lower_algebra L mu rho hmu hL hrho.le hrho1 hkappa

/-- Нижняя граница GD (`β = 0`): если `|1 − ηa| ≤ ρ` для всех мод `a ∈ [μ, L]`,
то `ρ ≥ (L − μ)/(L + μ)` (классическая оценка; достигается `η* = 2/(L+μ)`). -/
theorem gd_lower_bound (L mu eta rho : ℝ) (hmu : 0 < mu) (hL : mu ≤ L) (hη : 0 < eta)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hbound : ∀ a ∈ Set.Icc mu L, |1 - eta * a| ≤ rho) :
    (L - mu) / (L + mu) ≤ rho := by
  have hμ := hbound mu ⟨le_rfl, hL⟩
  have hL' := hbound L ⟨hL, le_rfl⟩
  have h1 : 1 - rho ≤ eta * mu := by
    have := (abs_le.mp hμ).2
    linarith
  have h2 : eta * L ≤ 1 + rho := by
    have := (abs_le.mp hL').1
    linarith
  have hpos : 0 < 1 - rho := by linarith
  have hplus : 0 ≤ 1 + rho := by linarith
  have hprod : eta * L * (1 - rho) ≤ (1 + rho) * (eta * mu) := by
    have a1 : eta * L * (1 - rho) ≤ (1 + rho) * (1 - rho) := by nlinarith
    have a2 : (1 + rho) * (1 - rho) ≤ (1 + rho) * (eta * mu) := by nlinarith
    linarith
  have hLmu : L * (1 - rho) ≤ mu * (1 + rho) := by
    have h3 : eta * (L * (1 - rho)) ≤ eta * (mu * (1 + rho)) := by linarith
    exact le_of_mul_le_mul_left h3 hη
  rw [div_le_iff₀ (by linarith : 0 < L + mu)]
  nlinarith

end Hagi.Optimization.HBLower
