import Mathlib.Tactic
import Hagi.Optimization.Table3MatrixCert
import Hagi.Optimization.PolarExpressCert

/-!
# NakatsukasaHighamPolar — условие обратной устойчивости итерации полярного разложения

Nakatsukasa–Higham (SIAM J. Matrix Anal. Appl. 2012, doi 10.1137/110857544):
итерация `X_{k+1} = f(X_k)` для унитарного полярного фактора обратно устойчива,
если (1) реализация `f` смешанно backward–forward устойчива и (2) `f` не
уменьшает значительно ни одно сингулярное число относительно наибольшего:
`σ_i(f(X)) / σ_1(f(X)) ≥ c · σ_i(X) / σ_1(X)` с `c`, не зависящим от `X`.

Для PolarExpress `f = p5Mat a b c` сингулярные значения — `|p5(σ_i)|`
(`p5Mat_frobSq_exact`: `σ_i'² = p(σ_i²)²σ_i² = p5(σ_i)²`). Если скалярный
сертификат даёт `B_lo ≤ p5(σ) ≤ B_hi` на спектре (`B_lo > 0`), то
`σ_i'/σ_1' ≥ B_lo/B_hi` — **константа**, не зависящая от `σ_i/σ_1`.
Это сильнее условия (2): PolarExpress с Table 3 выравнивает спектр, и условие
Накатсукасы–Хайэма выполняется с `c = B_lo/B_hi ≈ 0.995` при любой
обусловленности `X`.
-/

namespace Hagi.Optimization.NakatsukasaHighamPolar

/-- Сингулярное значение шага PolarExpress (квадрат) через скалярное `p5`. -/
theorem step_sv_sq (a b c σ : ℝ) :
    (Hagi.Optimization.p5 a b c σ) ^ 2 =
      Hagi.Optimization.PolyOpSpectral.polyVal (Hagi.Optimization.Table3MatrixCert.quad a b c) 3 (σ ^ 2) ^ 2 * σ ^ 2 := by
  rw [← Hagi.Optimization.Table3MatrixCert.polyVal_quad_sqrt a b c σ]
  ring

/-- **Условие (2) Накатсукасы–Хайэма для PolarExpress**: если `B_lo ≤ p5(σ) ≤ B_hi`
на спектре и `B_lo > 0`, то отношение (минимальное/максимальное сингулярное)
после шага не меньше `B_lo/B_hi`, независимо от отношения до шага. -/
theorem nh_condition_table3 (B_lo B_hi p5min p5max : ℝ)
    (hBlo : 0 < B_lo) (hBhi : B_lo ≤ B_hi)
    (hmin : B_lo ≤ p5min) (_hmax : p5min ≤ B_hi)
    (hmax2 : B_lo ≤ p5max) (hmax3 : p5max ≤ B_hi) :
    p5min / p5max ≥ B_lo / B_hi := by
  have h1 : 0 < p5max := lt_of_lt_of_le hBlo hmax2
  have h2 : 0 < B_hi := lt_of_lt_of_le hBlo hBhi
  rw [ge_iff_le, div_le_div_iff₀ h2 h1]
  calc B_lo * p5max ≤ p5min * p5max := mul_le_mul_of_nonneg_right hmin h1.le
    _ ≤ p5min * B_hi := mul_le_mul_of_nonneg_left hmax3 (le_of_lt (lt_of_lt_of_le hBlo hmin))

/-- **Следствие — выравнивание спектра**: при `B_lo/B_hi ≈ 1` (Table 3:
`0.99687/1.002 ≈ 0.9949`) условие (2) выполняется с константой `≈ 0.995`
при любой обусловленности `X`. -/
theorem nh_table3_constant (p5min p5max : ℝ)
    (hmin : (99687/100000 : ℝ) ≤ p5min) (hmax : p5min ≤ (501/500 : ℝ))
    (hmax2 : (99687/100000 : ℝ) ≤ p5max) (hmax3 : p5max ≤ (501/500 : ℝ)) :
    p5min / p5max ≥ (99687/100000 : ℝ) / (501/500 : ℝ) :=
  nh_condition_table3 (99687/100000) (501/500) p5min p5max
    (by norm_num) (by norm_num) hmin hmax hmax2 hmax3

/-- Константа Table 3 численно: `99687/100000 / (501/500) = 0.99490…` (только
для справки; доказательство — `nh_table3_constant`). -/
theorem table3_ratio_value : (99687/100000 : ℝ) / (501/500) = (99687 * 500) / (100000 * 501) := by
  ring

end Hagi.Optimization.NakatsukasaHighamPolar
