/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.CEGlobalConvergence
import Hagi.Optimization.PLRate
import Hagi.Model.CEMarginPL
import Hagi.Dynamics.EndpointContraction

/-!
# Скорость онлайн-слежения PL для замороженного экстрактора (потоковый head)

Потоковый аналог статической теории сходимости PL: данные
приходят последовательно, экстрактор ЗАМОРОЖЕН, и только голова
обучается онлайн градиентным спуском (`plStep`, шаг `1/L`).
Целевой функционал раунда меняется (`L_t`), поэтому здесь живут два режима:

* СТАТИЧЕСКИЙ (фиксированное распределение): PL + гладкость для каждого t дают
  геометрическую скорость loss `(1 - μ/L)^T` из `margin_pl_convergence` —
  аппарат применяется дословно для каждого t; ничего нового не нужно.
* ДИНАМИЧЕСКИЙ (дрейфующий оптимум): итерат СЛЕДИТ за движущимся оптимумом
  `θ*_t` с аффинной рекурсией `d(t+1) ≤ q·d t + Δ`,
  `q = 1 - μ/L`, откуда стационарный радиус `Δ·L/μ`.

Ключевые пункты честности:

* Сжатие РАССТОЯНИЯ требует СИЛЬНОЙ ВЫПУКЛОСТИ, а не голого PL: PL лишь
  оценивает зазор loss (`pl_descent_step_at`); мост `sc_implies_pl`
  доказывает SC ⊂ PL, так что рамка PL согласована.
* Следствие о слежении за loss использует гладкость в оптимуме и лишь
  стационарность (форма `L/2·dist²`) — сильная выпуклость аргумента о
  расстоянии не протаскивается тайком.
* Дрейф `Δ` — посылка (связка дрейфа): НИКАКОЙ модели сдвига
  распределения не даётся; константы PL/SC для каждого t равномерны
  (одно μ, одно L); `grad θ*_t = 0` (стационарность текущего оптимума) —
  посылка; удержание в шаре НЕ нужно (глобальные формы посылок).
  premise forms).
* `coco_half` имеет неточный постоянный множитель `1/(2M)`; ИТОГОВАЯ
  константа сжатия всё равно ровно `1 - μ/L`.
* PL здесь не разряжается ни для одного конкретного экземпляра CE —
  предполагаемый разряжатель для каждой головы — маршрут отрыва
  `margin_pl_ball`.

Указатель стриминговой композиции: каждая `HeadPhase` чередующегося
цикла совместного обучения есть фаза головы с замороженным экстрактором;
её пофазный сертификат получает форму скорости
`‖θ_t − θ*_t‖ ≤ (1 - μ/L)^t·d₀ + Δ·L/μ` и оценку loss из
`online_loss_tracking` — локальный по фазе оптимум есть эталон слежения,
а дрейф между фазами входит как связыватель `Δ`.

no reference: в снимке Mathlib нет API ко-коэрцитивности или слежения PL;
адаптирован классический маршрут доказательства «сдвиг плюс спуск».
-/

open scoped InnerProductSpace

namespace Hagi.Theory.OnlinePL

open Hagi.Model.CEGlobalConvergence
open Hagi.Optimization.PLRate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Тождество для скалярного произведения: `‖y‖² = ‖x‖² + 2⟪x, y−x⟫ + ‖y−x‖²`
(лемма сдвига квадратичного аргумента; служит для переноса посылок
сильной выпуклости и гладкости на сдвинутое отображение
`f − μ/2‖·‖²`). -/
theorem norm_split (x y : E) :
    ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
  have h := norm_add_sq_real x (y - x)
  have hy : x + (y - x) = y := by abel
  rw [hy] at h
  exact h

/-- Разложение `‖u − c • v‖²` (тождество расстояния за один шаг для
шага градиента `u = θ − θ*`, `c = 1/L`, `v = grad θ`). -/
theorem norm_sub_smul_sq (u v : E) (c : ℝ) :
    ‖u - c • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * c * ⟪u, v⟫_ℝ + c ^ 2 * ‖v‖ ^ 2 := by
  have h := norm_add_sq_real u (-(c • v))
  have e : u - c • v = u + (-(c • v)) := by abel_nf
  have h1 : ⟪u, -(c • v)⟫_ℝ = -(c * ⟪u, v⟫_ℝ) := by
    rw [show -(c • v) = (-c) • v from (neg_smul c v).symm,
      real_inner_smul_right]
    ring
  have h2 : ‖-(c • v)‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [show -(c • v) = (-c) • v from (neg_smul c v).symm,
      norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  rw [e, h, h1, h2]
  ring_nf

/-- Половинная ко-коэрцитивность из форм посылок: пара `(k, gk)` с
формой выпуклости первого порядка `k x + ⟪gk x, y−x⟫ ≤ k y` и леммой
спуска с константой `M` удовлетворяет
`‖gk x − gk y‖²/(2M) ≤ ⟪gk x − gk y, x−y⟫`. Неточная константа
`1/(2M)` (φ-трюк: лемма спуска в `x` в направлении
`x − (1/M)(gk x − gk y)`, зажатая двумя направлениями выпуклости);
достаточно для точной итоговой константы из
`gd_dist_contraction`. -/
theorem coco_half (k : E → ℝ) (gk : E → E) (M : ℝ) (hM : 0 < M)
    (h_conv : ∀ x y : E, k x + ⟪gk x, y - x⟫_ℝ ≤ k y)
    (h_smooth : ∀ x y : E, k y ≤ k x + ⟪gk x, y - x⟫_ℝ + M / 2 * ‖y - x‖ ^ 2)
    (x y : E) :
    ‖gk x - gk y‖ ^ 2 / (2 * M) ≤ ⟪gk x - gk y, x - y⟫_ℝ := by
  set δ := gk x - gk y with hδ
  set u := x - (1 / M) • δ with hu
  have hsm := h_smooth x u
  have hin : ⟪gk x, u - x⟫_ℝ = -(1 / M) * ⟪gk x, δ⟫_ℝ := by
    rw [show u - x = (-(1 / M)) • δ from by rw [hu]; simp, real_inner_smul_right]
  have hns : ‖u - x‖ ^ 2 = (1 / M) ^ 2 * ‖δ‖ ^ 2 := by
    rw [show u - x = (-(1 / M)) • δ from by rw [hu]; simp, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), mul_pow]
  rw [hin, hns] at hsm
  have hcoef : M / 2 * ((1 / M) ^ 2 * ‖δ‖ ^ 2) = ‖δ‖ ^ 2 / (2 * M) := by
    field_simp
  rw [hcoef] at hsm
  have hconv := h_conv y u
  rw [show u - y = (x - y) - (1 / M) • δ from by rw [hu, hδ]; abel,
    inner_sub_right, real_inner_smul_right] at hconv
  have hδin : ⟪gk x, δ⟫_ℝ - ⟪gk y, δ⟫_ℝ = ‖δ‖ ^ 2 := by
    rw [← inner_sub_left, hδ, real_inner_self_eq_norm_sq]
  have hD : (1 / M) * ‖δ‖ ^ 2 = 2 * (‖δ‖ ^ 2 / (2 * M)) := by
    field_simp
  have h2 : (1 / M) * ⟪gk x, δ⟫_ℝ - (1 / M) * ⟪gk y, δ⟫_ℝ
      = 2 * (‖δ‖ ^ 2 / (2 * M)) := by
    linear_combination (1 / M) * hδin + hD
  have key : k y + ⟪gk y, x - y⟫_ℝ + ‖δ‖ ^ 2 / (2 * M) ≤ k x := by
    linarith [hconv, hsm, h2]
  have hconx := h_conv x y
  have hxy : ⟪gk x, y - x⟫_ℝ = -⟪gk x, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right]
  have hxy2 : ⟪gk x, x - y⟫_ℝ - ⟪gk y, x - y⟫_ℝ
      = ⟪gk x - gk y, x - y⟫_ℝ := by
    rw [inner_sub_left]
  rw [hxy] at hconx
  nlinarith [key, hconx, hxy2, sq_nonneg (‖δ‖ : ℝ)]

/-- ШАГ СЛЕЖЕНИЯ: один шаг градиентного спуска (`plStep`, размер
шага `1/L`) сжимает РАССТОЯНИЕ до стационарной точки `θstar` на точный
множитель `1 − μ/L` при сильной выпуклости (`h_sconv`) и гладкости
(`h_smooth`, форма леммы спуска) — обе в глобальной форме посылок.
Маршрут: ко-коэрцитивность сдвинутого отображения `grad − μ·id`
(`coco_half` при `M = L − μ`) даёт
`‖grad θ‖² ≤ 2L(m − μ d²) + μ²d²`, а разложение за один шаг даёт
`(1 − μ/L)²d²`. Требуется `0 < μ < L` (константа гладкости сдвига
`L − μ` должна быть положительной). Это честная замена ложному
«PL ⟹ сжатие расстояния»: PL даёт лишь сжатие loss. -/
theorem gd_dist_contraction (f : E → ℝ) (grad : E → E) (L μ : ℝ) (hL : 0 < L)
    (hμ : 0 < μ) (hμL : μ < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_sconv : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (θstar : E) (h_star : grad θstar = 0) (θ : E) :
    ‖plStep grad L θ - θstar‖ ≤ (1 - μ / L) * ‖θ - θstar‖ := by
  set M := L - μ with hMdef
  have hM : 0 < M := by rw [hMdef]; linarith
  set k : E → ℝ := fun u => f u - μ / 2 * ‖u‖ ^ 2 with hk
  set gk : E → E := fun u => grad u - μ • u with hgk
  have hgkin : ∀ x y : E, ⟪gk x, y - x⟫_ℝ
      = ⟪grad x, y - x⟫_ℝ - μ * ⟪x, y - x⟫_ℝ := by
    intro x y
    rw [hgk]
    simp only
    rw [inner_sub_left, real_inner_smul_left]
  have h_conv : ∀ x y : E, k x + ⟪gk x, y - x⟫_ℝ ≤ k y := by
    intro x y
    have hs := h_sconv x y
    have hns := norm_split x y
    have hnsμ : μ / 2 * ‖y‖ ^ 2
        = μ / 2 * ‖x‖ ^ 2 + μ * ⟪x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 := by
      rw [hns]; ring
    rw [hgkin x y]
    simp only [hk]
    linarith
  have h_smooth' : ∀ x y : E,
      k y ≤ k x + ⟪gk x, y - x⟫_ℝ + M / 2 * ‖y - x‖ ^ 2 := by
    intro x y
    have hs := h_smooth x y
    have hns := norm_split x y
    have hnsμ : μ / 2 * ‖y‖ ^ 2
        = μ / 2 * ‖x‖ ^ 2 + μ * ⟪x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 := by
      rw [hns]; ring
    rw [hgkin x y]
    simp only [hk, hMdef]
    linarith
  have hco := coco_half k gk M hM h_conv h_smooth' θ θstar
  set δh : E := grad θ - μ • (θ - θstar) with hδh
  have hgkδh : gk θ - gk θstar = δh := by
    rw [hδh, hgk]
    simp only [h_star]
    module
  rw [hgkδh] at hco
  set d2 : ℝ := ‖θ - θstar‖ ^ 2 with hd2
  set m : ℝ := ⟪grad θ, θ - θstar⟫_ℝ with hm
  have hchin : ⟪δh, θ - θstar⟫_ℝ = m - μ * d2 := by
    rw [hδh, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hchin] at hco
  have hdl2 : ‖δh‖ ^ 2 ≤ 2 * M * (m - μ * d2) := by
    have h2M : 0 < 2 * M := by positivity
    have hc2 := (div_le_iff₀ h2M).mp hco
    linarith
  have hinner : ⟪δh, μ • (θ - θstar)⟫_ℝ = μ * (m - μ * d2) := by
    rw [real_inner_smul_right, hchin]
  have hnorms : ‖μ • (θ - θstar)‖ ^ 2 = μ ^ 2 * d2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hd2]
  have hG2 : ‖grad θ‖ ^ 2 ≤ 2 * L * (m - μ * d2) + μ ^ 2 * d2 := by
    have hexp := norm_add_sq_real δh (μ • (θ - θstar))
    have heq : δh + μ • (θ - θstar) = grad θ := by
      rw [hδh]; abel
    rw [heq, hinner, hnorms] at hexp
    have h2Mμ : 2 * M * (m - μ * d2) + 2 * (μ * (m - μ * d2))
        = 2 * L * (m - μ * d2) := by
      rw [hMdef]; ring
    linarith
  have hstep := norm_sub_smul_sq (θ - θstar) (grad θ) (1 / L)
  have hmodeq : (θ - θstar) - (1 / L) • grad θ = plStep grad L θ - θstar := by
    rw [plStep]; abel
  rw [hmodeq, real_inner_comm, ← hm, ← hd2] at hstep
  set c : ℝ := 1 - μ / L with hc
  have hcpos : 0 ≤ c := by
    rw [hc, sub_nonneg, div_le_one hL]
    linarith
  have hfinal : ‖plStep grad L θ - θstar‖ ^ 2 ≤ c ^ 2 * d2 := by
    have hmul : (1 / L) ^ 2 * ‖grad θ‖ ^ 2
        ≤ (1 / L) ^ 2 * (2 * L * (m - μ * d2) + μ ^ 2 * d2) :=
      mul_le_mul_of_nonneg_left hG2 (by positivity)
    have hE : d2 - 2 * (1 / L) * m
          + (1 / L) ^ 2 * (2 * L * (m - μ * d2) + μ ^ 2 * d2)
        = c ^ 2 * d2 := by
      have hmch : m = (m - μ * d2) + μ * d2 := by ring
      rw [hmch, hc]
      field_simp
      ring
    linarith
  have hcd : c ^ 2 * d2 = (c * ‖θ - θstar‖) ^ 2 := by
    rw [mul_pow, hd2]
  rw [hcd] at hfinal
  exact (abs_le_of_sq_le_sq' hfinal
    (mul_nonneg hcpos (norm_nonneg _))).2

/-- Мост SC ⊂ PL: сильная выпуклость первого порядка плюс
стационарность `θ*` (`grad θstar = 0`), `fstar = f θstar` и пол
влекут неравенство PL `2μ(f θ − fstar) ≤ ‖grad θ‖²` в каждой
точке — поэтому статический аппарат (`pl_descent_step_at`,
`margin_pl_convergence`) применяется для каждого t при SC. -/
theorem sc_implies_pl (f : E → ℝ) (grad : E → E) (μ fstar : ℝ) (hμ : 0 < μ)
    (h_sconv : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (θstar : E) (_h_star : grad θstar = 0) (hval : f θstar = fstar)
    (h_floor : ∀ x : E, fstar ≤ f x) (θ : E) :
    2 * μ * (f θ - fstar) ≤ ‖grad θ‖ ^ 2 := by
  have hs := h_sconv θ θstar
  have hnegg : ⟪grad θ, θstar - θ⟫_ℝ = -⟪grad θ, θ - θstar⟫_ℝ := by
    rw [show θstar - θ = -(θ - θstar) from by abel, inner_neg_right]
  rw [hnegg] at hs
  rw [hval] at hs
  have hcs : ⟪grad θ, θ - θstar⟫_ℝ ≤ ‖grad θ‖ * ‖θ - θstar‖ :=
    real_inner_le_norm _ _
  have hkey : f θ - fstar + μ / 2 * ‖θ - θstar‖ ^ 2
      ≤ ‖grad θ‖ * ‖θ - θstar‖ := by
    have hf : (0:ℝ) ≤ f θ - fstar := by
      have := h_floor θ
      linarith
    rw [show ‖θstar - θ‖ ^ 2 = ‖θ - θstar‖ ^ 2 from by
      rw [show θstar - θ = -(θ - θstar) from by abel, norm_neg]]
    at hs
    linarith
  nlinarith [hkey, sq_nonneg (‖grad θ‖ - μ * ‖θ - θstar‖)]

/-- Оценка loss через расстояние: гладкость в оптимуме плюс
стационарность дают `f θ − f θstar ≤ (L/2)‖θ − θstar‖²` — форма зазора
loss с `L`-липшицевостью по θ (квадратичная оценка сверху; сильная
выпуклость аргумента о расстоянии не используется). -/
theorem loss_dist_bound (f : E → ℝ) (grad : E → E) (L : ℝ)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (θstar : E) (h_star : grad θstar = 0) (θ : E) :
    f θ - f θstar ≤ L / 2 * ‖θ - θstar‖ ^ 2 := by
  have hs := h_smooth θstar θ
  rw [h_star, inner_zero_left] at hs
  linarith

/-- ГЛАВНАЯ ТЕОРЕМА СЛЕЖЕНИЯ: онлайн градиентный спуск на голове
(`θ(t+1) = plStep (grad t) L (θ t)`) при замороженном экстракторе следит
за дрейфующим оптимумом `θs t` внутри огибающей
`(1 − μ/L)^n·d₀ + Δ·L/μ` (геометрия плюс стационарный режим), где `Δ` —
связка дрейфа (`‖θs(t+1) − θs t‖ ≤ Δ`, посылка сдвига распределения),
а каждое `θs t` стационарно для своего целевого функционала раунда
(`grad t (θs t) = 0`). Статический случай `Δ = 0`: чистое геометрическое
сжатие к фиксированному оптимуму; скорость loss на раунд = `pl_descent_step_at`. -/
theorem online_tracking (f : ℕ → E → ℝ) (grad : ℕ → E → E) (L μ Δ : ℝ)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ < L) (hΔ : 0 ≤ Δ)
    (h_smooth : ∀ t : ℕ, ∀ x y : E,
      f t y ≤ f t x + ⟪grad t x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_sconv : ∀ t : ℕ, ∀ x y : E,
      f t x + ⟪grad t x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f t y)
    (θs : ℕ → E) (h_star : ∀ t : ℕ, grad t (θs t) = 0)
    (h_drift : ∀ t : ℕ, ‖θs (t + 1) - θs t‖ ≤ Δ)
    (θ : ℕ → E)
    (h_step : ∀ t : ℕ, θ (t + 1) = plStep (grad t) L (θ t))
    (n : ℕ) :
    ‖θ n - θs n‖ ≤ (1 - μ / L) ^ n * ‖θ 0 - θs 0‖ + Δ * L / μ := by
  set q : ℝ := 1 - μ / L with hqdef
  have hq : 0 ≤ q := by
    rw [hqdef, sub_nonneg, div_le_one hL]
    linarith
  have hq1 : q < 1 := by
    rw [hqdef]
    linarith [div_pos hμ hL]
  have hrec : ∀ t : ℕ,
      ‖θ (t + 1) - θs (t + 1)‖ ≤ q * ‖θ t - θs t‖ + Δ := by
    intro t
    rw [h_step t]
    have hcontr := gd_dist_contraction (f t) (grad t) L μ hL hμ hμL
      (h_smooth t) (h_sconv t) (θs t) (h_star t) (θ t)
    have htri : ‖θ (t + 1) - θs (t + 1)‖
        ≤ ‖θ (t + 1) - θs t‖ + ‖θs t - θs (t + 1)‖ := by
      have h := dist_triangle (θ (t + 1)) (θs t) (θs (t + 1))
      rwa [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    have hdr' : ‖θs t - θs (t + 1)‖ ≤ Δ := by
      rw [norm_sub_rev]
      exact h_drift t
    rw [h_step t] at htri
    rw [← hqdef] at hcontr
    linarith
  -- оценка рекурсии аффинного слежения — это
  -- Hagi.Dynamics.contraction_limit (повтор с параметром α удалён).
  have hmain := Hagi.Dynamics.contraction_limit
    (fun t => ‖θ t - θs t‖) q Δ hq hq1 hΔ hrec n
  have hconv : Δ / (1 - q) = Δ * L / μ := by
    rw [hqdef]
    have h1 : (1:ℝ) - (1 - μ / L) = μ / L := by ring
    rw [h1]
    field_simp
  rw [hconv] at hmain
  exact hmain

/-- СЛЕДСТВИЕ О СЛЕЖЕНИИ ЗА LOSS: избыточный loss онлайн-итерата
за раунд оценивается через `(L/2)`, умноженное на квадрат
огибающей слежения — комбинация `loss_dist_bound` с
`online_tracking`. -/
theorem online_loss_tracking (f : ℕ → E → ℝ) (grad : ℕ → E → E) (L μ Δ : ℝ)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ < L) (hΔ : 0 ≤ Δ)
    (h_smooth : ∀ t : ℕ, ∀ x y : E,
      f t y ≤ f t x + ⟪grad t x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_sconv : ∀ t : ℕ, ∀ x y : E,
      f t x + ⟪grad t x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f t y)
    (θs : ℕ → E) (h_star : ∀ t : ℕ, grad t (θs t) = 0)
    (h_drift : ∀ t : ℕ, ‖θs (t + 1) - θs t‖ ≤ Δ)
    (θ : ℕ → E) (h_step : ∀ t : ℕ, θ (t + 1) = plStep (grad t) L (θ t))
    (n : ℕ) :
    f n (θ n) - f n (θs n)
      ≤ L / 2 * ((1 - μ / L) ^ n * ‖θ 0 - θs 0‖ + Δ * L / μ) ^ 2 := by
  have hloss := loss_dist_bound (f n) (grad n) L (h_smooth n) (θs n)
    (h_star n) (θ n)
  have htrack := online_tracking f grad L μ Δ hL hμ hμL hΔ h_smooth h_sconv θs
    h_star h_drift θ h_step n
  have hnn : (0:ℝ) ≤ (1 - μ / L) ^ n * ‖θ 0 - θs 0‖ + Δ * L / μ := by
    have h1 : (0:ℝ) ≤ (1 - μ / L) ^ n * ‖θ 0 - θs 0‖ :=
      mul_nonneg (pow_nonneg (by
        rw [sub_nonneg, div_le_one hL]
        linarith) n) (norm_nonneg _)
    have h2 : (0:ℝ) ≤ Δ * L / μ := by positivity
    linarith
  have hsq : L / 2 * ‖θ n - θs n‖ ^ 2
      ≤ L / 2 * ((1 - μ / L) ^ n * ‖θ 0 - θs 0‖ + Δ * L / μ) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [htrack, hnn, norm_nonneg (θ n - θs n)]
  exact le_trans hloss hsq

end Hagi.Theory.OnlinePL
