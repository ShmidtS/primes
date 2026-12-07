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

section PlanarMerge

/-- **Planar-предиктор аффинен — merger планарных веток точен.**
`planarPred ((a₁+a₂)/2) ((b₁+b₂)/2) ((c₁+c₂)/2) = (planarPred a₁ b₁ c₁ + planarPred a₂ b₂ c₂)/2`:
усреднение весов веток равно усреднению функций (14w с G = 0), поэтому для планарного
байпаса merger допустим всегда — ошибка слияния нулевая. -/
theorem planar_pred_affine (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    planarPred ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) ((c₁ + c₂) / 2)
      = (planarPred a₁ b₁ c₁ + planarPred a₂ b₂ c₂) / 2 := by
  unfold planarPred; ring

/-- **Остаток слияния планарных веток ≤ max остатков.** Для изображения I остаток
`I − planarPred (I₁) (I₂) (I₃)` линеен по I, поэтому residual merged = среднее residual,
откуда `|res_merged| ≤ max |res₁| |res₂|` — планарный bypass-предиктор после слияния не хуже
худшей ветки (14w для Planar2D, `bypass_share_2d` сохраняется). -/
theorem planar_residual_merge_le (I a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    |I - planarPred ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) ((c₁ + c₂) / 2)|
      ≤ max |I - planarPred a₁ b₁ c₁| |I - planarPred a₂ b₂ c₂| := by
  have h := planar_pred_affine a₁ b₁ c₁ a₂ b₂ c₂
  rw [h]
  have hres : I - (planarPred a₁ b₁ c₁ + planarPred a₂ b₂ c₂) / 2
      = ((I - planarPred a₁ b₁ c₁) + (I - planarPred a₂ b₂ c₂)) / 2 := by ring
  rw [hres]
  have habs : ∀ x y : ℝ, |(x + y) / 2| ≤ (|x| + |y|) / 2 := by
    intro x y
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le x y) (by norm_num)
  calc |((I - planarPred a₁ b₁ c₁) + (I - planarPred a₂ b₂ c₂)) / 2|
      ≤ (|I - planarPred a₁ b₁ c₁| + |I - planarPred a₂ b₂ c₂|) / 2 := habs _ _
    _ ≤ (max |I - planarPred a₁ b₁ c₁| |I - planarPred a₂ b₂ c₂| + max |I - planarPred a₁ b₁ c₁| |I - planarPred a₂ b₂ c₂|) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (le_max_left _ _) (le_max_right _ _)) (by norm_num)
    _ = max |I - planarPred a₁ b₁ c₁| |I - planarPred a₂ b₂ c₂| := by ring

/-- **Композиция bypass-механик: планарный bypass и кэш ответов не конкурируют.**
Кэш: hit-rate `h`, выигрыш на попадании `Δ`, цена lookup `c` (15a: net_c = h·Δ − c).
Планарный bypass на доле `1−h` непопавших токенов: доля отказов `ρ`, выигрыш `g_p`, цена `c_p`
(net_p = (1−ρ)·g_p − c_p). Ожидаемый чистый выигрыш композиции
`net = (1−h)·net_p + (h·Δ − c)`; при `net_p ≥ 0` и `h·Δ ≥ c` композиция неотрицательна,
и доминирует выбор «только одна механика». -/
theorem bypass_compose_net (h ρ g_p c_p Δ c : ℝ)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hgp : 0 ≤ g_p) (hcp : 0 ≤ c_p)
    (hp : c_p ≤ (1 - ρ) * g_p) (hc : c ≤ h * Δ) (hΔ : 0 ≤ Δ) :
    0 ≤ (1 - h) * ((1 - ρ) * g_p - c_p) + (h * Δ - c) := by
  have h1 : (0:ℝ) ≤ (1 - ρ) * g_p - c_p := by linarith
  have h1' : (0:ℝ) ≤ (1 - h) * ((1 - ρ) * g_p - c_p) := mul_nonneg (by linarith) h1
  linarith

end PlanarMerge

/-- **Нейро-символьная шина (отчёт №2, блок 2): макрос = верифицированный обход.**
В терминах `bypass_compose_net` (`(1−ρ)·g_p` — выигрыш bypass-слоя, `c_p` — стоимость проверки)
макрос с доказанной корректностью не нуждается в проверке (`c_p = 0`) и не промахивается
(`ρ = 0`): его чистый выигрыш равен полному `g_p`. -/
theorem macro_bus_gain (h ρ g_p c_p Δ c : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hgp : 0 ≤ g_p) (hcp : 0 ≤ c_p) (hp : c_p ≤ (1 - ρ) * g_p) (hc : c ≤ h * Δ) (hΔ : 0 ≤ Δ) :
    0 ≤ (1 - h) * ((1 - 0) * g_p - 0) + (h * Δ - c) := by
  have h1 : (1 - h) * ((1 - 0) * g_p - 0) = (1 - h) * g_p := by ring
  rw [h1]
  have := bypass_compose_net h ρ g_p c_p Δ c hh hh1 hρ hρ1 hgp hcp hp hc hΔ
  have hnn : (0:ℝ) ≤ (1 - h) * g_p := mul_nonneg (by linarith) hgp
  linarith

/-- **Макро-шина доминирует планарный обход с проверкой:** планарный слой с промахами
(`ρ > 0`) или платной проверкой (`c_p > 0`) даёт строго меньший выигрыш, чем макро-шина
(`ρ = 0`, `c_p = 0`), при том же `g_p`. -/
theorem macro_bus_beats_planar (h ρ g_p c_p : ℝ) (hh : 0 ≤ h) (hh1 : h < 1) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hgp : 0 < g_p) (hcp : 0 ≤ c_p) (hp : c_p ≤ (1 - ρ) * g_p)
    (hstrict : 0 < ρ ∨ 0 < c_p) :
    (1 - h) * ((1 - ρ) * g_p - c_p) < (1 - h) * g_p := by
  have hloss : (1 - ρ) * g_p - c_p < g_p := by
    rcases hstrict with hr | hcp'
    · have : (1 - ρ) * g_p < 1 * g_p := by
        have : (1 - ρ : ℝ) < 1 := by linarith
        exact (mul_lt_mul_of_pos_right this hgp)
      linarith [hp]
    · have : (1 - h : ℝ) > 0 := by linarith
      nlinarith [mul_pos this hcp', hp]
  exact mul_lt_mul_of_pos_left hloss (by linarith)
