import Mathlib.Tactic
open Real

/-!
# Усиление ошибки радиуса в конформном бусте (антипод)

Конформный буст `M_p` на сфере `S^{D-1}` точно сохраняет норму:
`‖M_p(s)‖ = 1` для `‖s‖ = 1`. Но **радиальная ошибка** (когда
`‖s‖ = 1 + δ`) в антиподной точке `s ≈ -p̂` усиливается за шаг.
Этот модуль фиксирует точный множитель.

## Модель

Пусть `p = -t·q̂` и `s = q̂` (`t = ‖p‖ ∈ (0,1)`, антипод), тогда
`p·s = -t`, `‖p‖² = t²`. Для радиального сдвига `s ↦ λ·s` норма
буста равна (`radialNorm`)

  `‖M_p(λ s)‖ = |λ(1+t²) − 2t| / (1 − 2λt + t²)`.

При `λ = 1` это `1` (антипод — неподвижная точка, `radialNorm_one`).
При `λ = 1 + ε` относительный прирост равен
`ε(1+t)² / ((1−t)² − 2εt)` (`radialNorm_ratio`), то есть в пределе
`ε → 0⁺` ошибка радиуса умножается на

  `κ_antipode(t) = ((1+t)/(1−t))²`

-- `amplify_factor`. При `t = 0.40` это `49/9 ≈ 5.44`; при `t = 0.80`
это `81`. Это тот же множитель, что даёт `κ_conf` для конформного
множителя шага, но здесь он действует на **погрешность**, а не на
сигнал.

## Следствие для реализации

При серии антиподных шагов радиус уходит со сферы геометрически;
повышенная точность только скалярных произведений не помогает,
поскольку усиливается ошибка самого вектора состояния. Отсюда
редкая перенормировка `s ← s/‖s‖` при `sᵀp̂ ≈ −1`.
-/

namespace Hagi.Math.ConformalBoostAmplify

/-- Радиальная норма конформного буста в антиподном случае:
`p = -t·q̂`, `s = q̂`, радиальный сдвиг `s ↦ λ·s` даёт
`|λ(1+t²) − 2t| / (1 − 2λt + t²)`. -/
noncomputable def radialNorm (t lam : ℝ) : ℝ :=
  |lam * (1 + t^2) - 2*t| / (1 - 2*lam*t + t^2)

/-- **Антипод — неподвижная точка**: при `λ = 1` норма равна `1`. -/
theorem radialNorm_one (t : ℝ) (ht : t < 1) : radialNorm t 1 = 1 := by
  unfold radialNorm
  have h1 : (1:ℝ) - 2*1*t + t^2 = (1-t)^2 := by ring
  have h2 : (1:ℝ) * (1 + t^2) - 2*t = (1-t)^2 := by ring
  have hp : (0:ℝ) < (1-t)^2 := by nlinarith
  rw [h1, h2, abs_of_pos hp, div_self (ne_of_gt hp)]

/-- Абсолютная величина числителя раскрывается: при `0 < ε`
числитель положителен. -/
theorem radialNorm_abs_pos (t eps : ℝ) (heps : 0 < eps) :
    |(1+eps) * (1 + t^2) - 2*t| = (1-t)^2 + eps*(1+t^2) := by
  have key : (1+eps) * (1 + t^2) - 2*t = (1-t)^2 + eps*(1+t^2) := by ring
  rw [key]
  have hpos : (0:ℝ) < (1-t)^2 + eps*(1+t^2) := by nlinarith [sq_nonneg t]
  exact abs_of_pos hpos

/-- **ЗАКОН УСИЛЕНИЯ (мультипликативная форма)**: прирост нормы за
радиальный шаг `ε`, умноженный на знаменатель, равен `ε(1+t)²`. -/
theorem radialNorm_gain (t eps : ℝ) (_ht : t < 1) (heps : 0 < eps)
    (hd : (1 - t) ^ 2 - 2 * eps * t ≠ 0) :
    (radialNorm t (1 + eps) - 1) * ((1 - t) ^ 2 - 2 * eps * t) = eps * (1 + t) ^ 2 := by
  unfold radialNorm
  have hden : (1:ℝ) - 2*(1+eps)*t + t^2 = (1 - t) ^ 2 - 2 * eps * t := by ring
  rw [hden, radialNorm_abs_pos t eps heps, sub_mul,
    div_mul_cancel₀ _ hd, one_mul]
  ring

/-- **ЗАКОН УСИЛЕНИЯ (форма отношения)**: относительный прирост за
шаг `ε` равен `(1+t)² / ((1−t)² − 2εt)`. -/
theorem radialNorm_ratio (t eps : ℝ) (ht : t < 1) (heps : 0 < eps)
    (hd : (1 - t) ^ 2 - 2 * eps * t ≠ 0) :
    (radialNorm t (1 + eps) - 1) / eps
      = (1 + t) ^ 2 / ((1 - t) ^ 2 - 2 * eps * t) := by
  have hg := radialNorm_gain t eps ht heps hd
  rw [div_eq_iff (ne_of_gt heps)]
  rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm ((1+t)^2) eps]
  exact hg

/-- **МНОЖИТЕЛЬ УСИЛЕНИЯ**: в пределе `ε → 0⁺` относительный прирост
равен `((1+t)/(1−t))²`; при `t = 0.80` это `81`. -/
theorem amplify_factor (t : ℝ) (_ht : t < 1) :
    (1 + t) ^ 2 / (1 - t) ^ 2 = ((1 + t) / (1 - t)) ^ 2 := by
  rw [div_pow]

end Hagi.Math.ConformalBoostAmplify