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
end Hagi.Theory.JVPStep
