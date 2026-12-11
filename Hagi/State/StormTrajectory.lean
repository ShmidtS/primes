import Hagi.State.StormStep
import Hagi.State.TrainTrajectory

/-!
# STORM-траектория: телескоп по истинному потенциалу

**Ослабленная форма (дефект формулировки, обнаружен в `LogitCEAccept`).** Норма момента
здесь записана как `diffSq m' m' = 0` вместо `‖m'‖²`; теоремы верны, но посылка `hM` — линейная
мажоранта. Исправленная версия шага — `Hagi.State.StormStep.storm_step_gen_norm`. Сохранено по Freeze.

`TrainTrajectory.trajectory_descent` телескопирует `fullObjective` — цель, которая
с моментом не убывает (`LyapunovBuffer.fullObjective_not_descent_target`). Здесь
тот же телескоп применён к потенциалу `stormPhi`: T шагов с сертификатом
`StormStepCert` дают `Φ_T + ∑_{j<T} drop_j ≤ Φ_0`, где `drop_j = γ_j·σ_j ≥ 0`.
Следствие: если каждый шаг гасит разрыв (`δ·D_j ≤ drop_j`), сумма разрывов по
траектории ограничена начальным потенциалом — «конечный бюджет разрыва».
-/

open Hagi.State.StormPhi
open Hagi.State.StormStep

namespace Hagi.State.StormTraj

/-- Сертификат одного STORM-шага: гипотезы `StormStep.storm_step` и
заявленный спуск `drop = γ·σ ≥ 0`. -/
structure StormStepCert {n a e q r c k : ℕ}
    (s s' : CanonicalTrainState n a e q r c k) (g g' : Fin n → ℝ) (lam : ℝ) where
  /-- Коэффициент момента. -/
  β : ℝ
  /-- Относительный сдвиг градиента. -/
  κ : ℝ
  /-- Длина шага. -/
  γ : ℝ
  /-- Константа гладкости. -/
  L : ℝ
  hβ0 : 0 ≤ β
  hβ1 : β ≤ 1
  hL : 0 ≤ L
  hγ : 0 ≤ γ
  hκ0 : 0 ≤ κ
  hlam : 0 ≤ lam
  hm' : s'.core.opt.m = (1 - β) • s.core.opt.m + β • g'
  hshift : diffSq g g' ≤ (L * γ) ^ 2 * diffSq s'.core.opt.m s'.core.opt.m
  hκ : diffSq g g' ≤ κ ^ 2 * diffSq s.core.opt.m g
  hρ1 : (1 - β) * (1 + κ) ≤ 1
  hM : energy s'.core ≤ energy s.core - γ * dotP g s'.core.opt.m
    + (L / 2) * γ ^ 2 * diffSq s'.core.opt.m s'.core.opt.m
  /-- Спуск за шаг неотрицателен (условие допуска шага). -/
  hdrop : 0 ≤ γ * (dotP g g
      - √(dotP g g) * ((1 - β) * √(diffSq s.core.opt.m g)
          + β * L * γ * √(diffSq s'.core.opt.m s'.core.opt.m))
      - (L / 2) * γ * diffSq s'.core.opt.m s'.core.opt.m)

/-- Спуск, заявленный сертификатом. -/
noncomputable def StormStepCert.drop {n a e q r c k : ℕ}
    {s s' : CanonicalTrainState n a e q r c k} {g g' : Fin n → ℝ} {lam : ℝ}
    (c : StormStepCert s s' g g' lam) : ℝ :=
  c.γ * (dotP g g
    - √(dotP g g) * ((1 - c.β) * √(diffSq s.core.opt.m g)
        + c.β * c.L * c.γ * √(diffSq s'.core.opt.m s'.core.opt.m))
    - (c.L / 2) * c.γ * diffSq s'.core.opt.m s'.core.opt.m)

theorem StormStepCert.drop_nonneg {n a e q r c k : ℕ}
    {s s' : CanonicalTrainState n a e q r c k} {g g' : Fin n → ℝ} {lam : ℝ}
    (c : StormStepCert s s' g g' lam) : 0 ≤ c.drop := c.hdrop

/-- Шаг с сертификатом уменьшает потенциал не меньше чем на `drop`. -/
theorem StormStepCert.phi_step {n a e q r c k : ℕ}
    {s s' : CanonicalTrainState n a e q r c k} {g g' : Fin n → ℝ} {lam : ℝ}
    (c : StormStepCert s s' g g' lam) :
    stormPhi g' lam s' + c.drop ≤ stormPhi g lam s :=
  storm_step s s' g g' c.β c.κ c.γ c.L lam c.hβ0 c.hβ1 c.hL c.hγ c.hκ0 c.hlam
    c.hm' c.hshift c.hκ c.hρ1 c.hM

/-- T STORM-шагов на каноническом состоянии. -/
structure StormTrajectory (T : ℕ) (n a e q r c k : ℕ) (lam : ℝ) where
  /-- Состояния: `states j` — после j шагов. -/
  states : ℕ → CanonicalTrainState n a e q r c k
  /-- Градиенты в состояниях траектории. -/
  grads : ℕ → Fin n → ℝ
  /-- Сертификат каждого шага. -/
  certs : ∀ j < T, StormStepCert (states j) (states (j + 1)) (grads j) (grads (j + 1)) lam

/-- Спуск шага j как полная функция (0 вне траектории). -/
noncomputable def StormTrajectory.stepDrop (T : ℕ) (lam : ℝ)
    (tr : StormTrajectory T n a e q r c k lam) (j : ℕ) : ℝ :=
  if h : j < T then (tr.certs j h).drop else 0

theorem StormTrajectory.stepDrop_eq (T : ℕ) (lam : ℝ)
    (tr : StormTrajectory T n a e q r c k lam) {j : ℕ} (hj : j < T) :
    tr.stepDrop T lam j = (tr.certs j hj).drop := by simp [stepDrop, hj]

theorem StormTrajectory.stepDrop_nonneg (T : ℕ) (lam : ℝ)
    (tr : StormTrajectory T n a e q r c k lam) (j : ℕ) : 0 ≤ tr.stepDrop T lam j := by
  unfold stepDrop
  split
  · exact (tr.certs j _).drop_nonneg
  · exact le_refl 0

/-- **Телескоп по STORM-потенциалу.** После T сертифицированных шагов
`Φ_T + ∑_{j<T} drop_j ≤ Φ_0`; все `drop_j ≥ 0`, поэтому `Φ_T ≤ Φ_0`. -/
theorem storm_trajectory (T : ℕ) (lam : ℝ) (tr : StormTrajectory T n a e q r c k lam) :
    stormPhi (tr.grads T) lam (tr.states T) + ∑ j ∈ Finset.range T, tr.stepDrop T lam j
      ≤ stormPhi (tr.grads 0) lam (tr.states 0) := by
  have key : ∀ j < T, stormPhi (tr.grads (j + 1)) lam (tr.states (j + 1))
      ≤ stormPhi (tr.grads j) lam (tr.states j) - tr.stepDrop T lam j := by
    intro j hj
    rw [tr.stepDrop_eq T lam hj]
    have := (tr.certs j hj).phi_step; linarith
  have h := obj_telescope_err T (fun j => stormPhi (tr.grads j) lam (tr.states j))
    (tr.stepDrop T lam) (fun _ => (0:ℝ)) (by simpa using key)
  have hs : ∑ j ∈ Finset.range T, (fun _ => (0:ℝ)) j = 0 := by simp
  rw [hs] at h; simp only [add_zero] at h; linarith

/-- **Конечный бюджет разрыва.** Если каждый шаг гасит разрыв момента
(`δ·D_j ≤ drop_j`, `δ ≥ 0`) и энергия ограничена снизу (`E ≥ E_min`), то сумма
разрывов по траектории не превосходит `Φ_0 − E_min`. -/
theorem storm_gap_budget (T : ℕ) (lam δ : ℝ) (tr : StormTrajectory T n a e q r c k lam)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (Emin : ℝ)
    (hE : ∀ j ≤ T, Emin ≤ energy (tr.states j).core)
    (hgap : ∀ j < T, δ * diffSq (tr.states j).core.opt.m (tr.grads j) ≤ tr.stepDrop T lam j) :
    δ * ∑ j ∈ Finset.range T, diffSq (tr.states j).core.opt.m (tr.grads j)
      ≤ stormPhi (tr.grads 0) lam (tr.states 0) - Emin := by
  have htel := storm_trajectory T lam tr
  have hsum : δ * ∑ j ∈ Finset.range T, diffSq (tr.states j).core.opt.m (tr.grads j)
      ≤ ∑ j ∈ Finset.range T, tr.stepDrop T lam j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => hgap j (Finset.mem_range.1 hj))
  have hE0 := hE T (Nat.le_refl T)
  have hg0 := diffSq_nonneg (tr.states T).core.opt.m (tr.grads T)
  unfold stormPhi at htel ⊢
  have := mul_nonneg hlam hg0
  linarith

end Hagi.State.StormTraj
