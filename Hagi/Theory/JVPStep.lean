/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

/-!
# JVPStep — перенос шага Беннетта со логитов на ствол через одно направление

Отчёт hagi_opt (`bennett_jvp`): шаг `η*` считается на логитах (`BennettOneSided`: сигнал
`A`, дисперсия `V`, эксцесс `M₊` вдоль `d`), а применяется к весам `θ` в направлении
`u` (Muon/Adam). Мост: логиты вдоль `θ + ε•u` имеют производную `f' u` в нуле
(`direction_deriv`, chain rule), и разностное отношение `(f(θ+εu) − f θ)/ε` сходится
к `d = f' u` при `ε → 0⁺` (`direction_tendsto`, `tendsto_slope_zero_right`) — один
дополнительный прямой проход даёт `d`; тогда `θ ← θ + η u` с `η = clip(γ·η*(A,V,M₊))`
— это шаг по логитам `≈ η d`, и гарантия Беннетта переносится с точностью до `o(ε)`.
`direction_fd_error`: при L-липшицевой `f'` вдоль луча ошибка конечной разности
`‖f(θ+εu) − fθ − ε•f'u‖ ≤ L·ε²·‖u‖²` — `o(ε)` квантифицировано.
-/

open Filter Topology Set
namespace Hagi.Theory.JVPStep
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Логиты `f : E → F` вдоль направления `u` от `θ`: производная по `ε` в нуле равна `f' u`
(направление на логитах `d = J u` для шага Беннетта по стволу). -/
theorem direction_deriv (f : E → F) (f' : E →L[ℝ] F) (θ u : E) (h : HasFDerivAt f f' θ) :
    HasDerivAt (fun ε => f (θ + ε • u)) (f' u) (0 : ℝ) := by
  have hc : HasDerivAt (fun ε : ℝ => θ + ε • u) u 0 :=
    by simpa [id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add θ
  have h' : HasFDerivAt f f' (θ + (0:ℝ) • u) := by simpa using h
  have hcomp := HasFDerivAt.comp (x := (0:ℝ)) h' hc
  rw [hasDerivAt_iff_hasFDerivAt]
  have := hcomp
  apply HasFDerivAt.congr_fderiv this
  apply ContinuousLinearMap.ext
  intro ε
  simp

/-- Разностное отношение (hagi_opt: `d ≈ (f(θ+εu) − f(θ))/ε`) сходится к `d = f' u` при `ε → 0⁺`:
   один прямой проход по возмущённым весам даёт направление на логитах. -/
theorem direction_tendsto (f : E → F) (f' : E →L[ℝ] F) (θ u : E) (h : HasFDerivAt f f' θ) :
    Tendsto (fun ε : ℝ => ε⁻¹ • (f (θ + ε • u) - f θ)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f' u)) :=
  by simpa only [zero_add, zero_smul, add_zero] using (direction_deriv f f' θ u h).tendsto_slope_zero_right

/-- Ошибка конечной разности: если `f'` L-липшицев вдоль луча `θ + s•u`, `s ∈ [0,1]`, то
`‖f(θ+εu) − fθ − ε•f'u‖ ≤ L·ε²·‖u‖²` (hagi_opt: `ε = 1e-3` — ошибка ≤ 1e-6·L·‖u‖²). -/
theorem direction_fd_error (f : E → F) (df : E → (E →L[ℝ] F)) (θ u : E) (L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt f (df (θ + s • u)) (θ + s • u))
    (hlip : ∀ s ∈ Icc (0:ℝ) 1, ‖df (θ + s • u) - df θ‖ ≤ L * s * ‖u‖) :
    ∀ ε ∈ Icc (0:ℝ) 1, ‖f (θ + ε • u) - f θ - ε • df θ u‖ ≤ L * ε ^ 2 * ‖u‖ ^ 2 := by
  intro ε hε
  rcases eq_or_lt_of_le hε.1 with hε0 | hε0
  · subst hε0; simp
  let r : ℝ → F := fun s => f (θ + s • u) - f θ - s • df θ u
  have hr : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt r ((df (θ + s • u) - df θ) u) s := by
    intro s hs
    have hc : HasDerivAt (fun ε : ℝ => θ + ε • u) u s :=
      by simpa [id_eq] using ((hasDerivAt_id s).smul_const u).const_add θ
    have h1 : HasDerivAt (fun s : ℝ => f (θ + s • u)) (df (θ + s • u) u) s := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have := HasFDerivAt.comp (x := s) (hd s hs) hc
      apply HasFDerivAt.congr_fderiv this
      apply ContinuousLinearMap.ext; intro ε; simp
    have h2 : HasDerivAt (fun s : ℝ => s • df θ u) (df θ u) s := by
      simpa [id_eq, one_smul] using (hasDerivAt_id s).smul_const (df θ u)
    have hsub := (h1.sub (hasDerivAt_const s (f θ))).sub h2
    have heq : df (θ + s • u) u - df θ u = (df (θ + s • u) - df θ) u := by
      exact rfl
    convert hsub using 1 <;> simp only [sub_zero, heq]
  have hdiff : DifferentiableOn ℝ r (Icc (0:ℝ) 1) := fun s hs => (hr s hs).differentiableAt.differentiableWithinAt
  have hsub : Icc (0:ℝ) ε ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hε.2
  have hbound : ∀ s ∈ Ico (0:ℝ) ε, ‖derivWithin r (Icc (0:ℝ) ε) s‖ ≤ L * ε * ‖u‖ ^ 2 := by
    intro s hs
    have hs1 : s ∈ Icc (0:ℝ) 1 := hsub (Ico_subset_Icc_self hs)
    rw [(hr s hs1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hε0 s (Ico_subset_Icc_self hs))]
    have hle : ‖(df (θ + s • u) - df θ) u‖ ≤ L * s * ‖u‖ ^ 2 := by
      calc ‖(df (θ + s • u) - df θ) u‖ ≤ ‖df (θ + s • u) - df θ‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
        _ ≤ L * s * ‖u‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (hlip s hs1) (norm_nonneg u)
        _ = L * s * ‖u‖ ^ 2 := by ring
    have hs0 : 0 ≤ s := hs.1
    have hse : s < ε := hs.2
    have hu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    calc ‖(df (θ + s • u) - df θ) u‖ ≤ L * s * ‖u‖ ^ 2 := hle
      _ ≤ L * ε * ‖u‖ ^ 2 := by
        rw [mul_right_comm L s, mul_right_comm L ε]
        exact mul_le_mul_of_nonneg_left hse.le (mul_nonneg hL hu)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment (a := (0:ℝ)) (b := ε)
    (fun s hs => (hr s (hsub hs)).differentiableAt.differentiableWithinAt) hbound ε (right_mem_Icc.2 hε.1)
  have h0 : r (0:ℝ) = 0 := by simp [r]
  rw [h0] at hmvt
  simp only [sub_zero] at hmvt
  have hrε : f (θ + ε • u) - f θ - ε • df θ u = r ε := rfl
  rw [hrε]
  calc ‖r ε‖ ≤ L * ε * ‖u‖ ^ 2 * ε := hmvt
    _ = L * ε ^ 2 * ‖u‖ ^ 2 := by ring

/-- Для линейного слоя конечная разность точна при любом `ε ≠ 0` — JVP без ошибки
(`direction_fd_error` с `L = 0`). -/
theorem direction_fd_exact_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (θ u : E) (ε : ℝ) (hε : ε ≠ 0) :
    ε⁻¹ • (L (θ + ε • u) - L θ) = L u := by
  have h : L (θ + ε • u) - L θ = ε • L u := by
    rw [← map_sub, add_sub_cancel_left, map_smul]
  rw [h, smul_smul, inv_mul_cancel₀ hε, one_smul]
end Hagi.Theory.JVPStep
