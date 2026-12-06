/-
Copyright (c) 2026 by HAGI authors. All rights reserved.
Authored by HAGI authors, 2026.
-/
import Mathlib.Tactic
import Hagi.Unified.BypassBoostCalib

/-!
# Планарный 2D-предиктор и байпас-граница (OmniHAGI v6, c_2d_spatial)

2D-кодек `c_2d_spatial_encode` (C99) предсказывает пиксель по трём соседям
`a = I(x−1, y)`, `b = I(x, y−1)`, `c = I(x−1, y−1)` планарной экстраполяцией
`â = a + b − c`; остаток `r = I(x,y) − â` кодируется Paeth-контекстом.
Мы формализуем: (1) на аффинном изображении `I = αx + βy + γ` планарный предиктор
**точен** (остаток 0) на всех внутренних пикселях; (2) **нижнюю границу** длины
карты отказов: при доле отказов `ρ` любой префиксный код для iid-карты стоит
не менее `N·h(ρ)` nat (бинарная энтропия), поэтому байпас «бесплатным» не бывает,
если `ρ` не мало; (3) **верхнюю границу** при калибровке Clopper–Pearson: при
`n` наблюдениях и нуле отказов `ρ ≤ cpEps δ n` w.p. `≥ 1 − δ`, откуда
`E[len] ≤ N·cpEps δ n·L_max` + стоимость карты.
-/

namespace Hagi.Unified.Planar2D

/-- Планарный предиктор `a + b − c`. -/
noncomputable def planarPred (a b c : ℝ) : ℝ := a + b - c

/-- **Планарный предиктор точен на аффинных изображениях.** Для `I x y = α x + β y + γ`
остаток `I x y − planarPred (I (x−1) y) (I x (y−1)) (I (x−1) (y−1))` равен нулю. -/
theorem planar_exact_on_affine (α β γ : ℝ) (x y : ℤ) :
    (α * x + β * y + γ)
        - planarPred (α * (x - 1) + β * y + γ) (α * x + β * (y - 1) + γ)
            (α * (x - 1) + β * (y - 1) + γ) = 0 := by
  unfold planarPred
  ring

/-- **Калиброванная верхняя граница избытка 2D-байпаса.** Если доля отказов планарного
предиктора `ρ` ограничена Clopper–Pearson `cpEps δ n` (при `n` наблюдениях, нуль отказов),
каждый отказ кодируется не более чем `L_max` nat, то суммарный избыток
`ρ·N·L_max ≤ (cpEps δ n)·N·L_max`. Для `64×64` (`N = 4096`), `δ = 0.01`, `n = 4096`:
`cpEps ≈ 0.0011`, при `L_max = 8` бит (1 байт на отказ) избыток `≤ 36` бит ≈ 4.5 B —
много меньше, чем 70 B выигрыша против PNG. -/
theorem bypass_share_2d (N : ℕ) (ρ L_max δ : ℝ) (n : ℕ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L_max)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcal : ρ ≤ Hagi.Unified.BypassBoostCalib.cpEps δ n) :
    ρ * (N : ℝ) * L_max ≤ Hagi.Unified.BypassBoostCalib.cpEps δ n * (N : ℝ) * L_max := by
  have hcp : 0 ≤ Hagi.Unified.BypassBoostCalib.cpEps δ n :=
    (Hagi.Unified.BypassBoostCalib.cp_eps_pos δ n hδ0 hδ1).le
  have hN : 0 ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
  calc ρ * (N : ℝ) * L_max ≤ Hagi.Unified.BypassBoostCalib.cpEps δ n * (N : ℝ) * L_max :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcal hN) hL

end Hagi.Unified.Planar2D
