import Hagi.Model.LogitCEStep
import Hagi.State.StormStep

/-!
# Допуск шага по настоящей ошибке: `ceRef + λ·gap` убывает

Собраны доказанные части в одну теорему о шаге обучения логистической головы:

* `sum_norm_sq_le_card` — `‖∑_b v_b‖² ≤ |Ι|·∑_b ‖v_b‖²`;
* `ceRef_grad_sub` и `ceRef_grad_lipschitz` — градиент `ceRef` липшицев:
  `‖∇ceRef (w + d) − ∇ceRef w‖² ≤ (|Β|²·X²/16)·‖d‖²` при `‖x_b‖² ≤ X` (из 1/4-липшицевости
  `logitGrad` и Коши–Буняковского);
* `ce_storm_accept` — **допуск шага**: если `w' = w − γ·m'`, `m' = (1−β)·m + β·g'`,
  относительный сдвиг градиента `‖g − g'‖² ≤ κ²·‖m − g‖²` и `σ ≥ 0`, то
  `ceRef w' + λ·‖m' − g'‖² + γ·σ ≤ ceRef w + λ·‖m − g‖²` — `storm_step_gen_norm` с посылкой
  десцента, разряженной `ceRef_descent_majorant`, и посылкой `hshift`, разряженной
  `ceRef_grad_lipschitz`.
-/

open Hagi.Model

namespace Hagi.Model.LogitCEAccept

open Hagi.State.StormPhi
open Hagi.State.StormStep
open Hagi.Model.LogitCEStep

variable {n : ℕ} {β : Type} [Fintype β]

theorem dotP_sum_right {ι : Type} [Fintype ι] (u : Fin n → ℝ) (a : ι → Fin n → ℝ) :
    dotP u (∑ b, a b) = ∑ b, dotP u (a b) := by
  rw [dotP_comm, dotP_sum_left]
  exact Finset.sum_congr rfl (fun b _ => dotP_comm _ _)

theorem dotP_smul_right (u v : Fin n → ℝ) (c : ℝ) : dotP u (c • v) = c * dotP u v := by
  rw [dotP_comm, dotP_smul_left, dotP_comm]

/-- `‖∑_b v_b‖² ≤ |Ι|·∑_b ‖v_b‖²` (Коши–Буняковский по координатам). -/
theorem sum_norm_sq_le_card (ι : Type) [Fintype ι] (v : ι → Fin n → ℝ) :
    dotP (∑ b, v b) (∑ b, v b) ≤ (Fintype.card ι) * ∑ b, dotP (v b) (v b) := by
  have hcs : ∀ i, (∑ b, v b i) ^ 2 ≤ (Fintype.card ι) * ∑ b, (v b i) ^ 2 := by
    intro i
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => (1:ℝ)) (fun b => v b i)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have key : (∑ i, (∑ b, v b i) ^ 2) ≤ (Fintype.card ι) * ∑ b, dotP (v b) (v b) := by
    calc (∑ i, (∑ b, v b i) ^ 2)
        ≤ ∑ i, ((Fintype.card ι : ℝ) * ∑ b, (v b i) ^ 2) := Finset.sum_le_sum (fun i _ => hcs i)
      _ = (Fintype.card ι) * ∑ i, ∑ b, (v b i) ^ 2 := by rw [Finset.mul_sum]
      _ = (Fintype.card ι) * ∑ b, ∑ i, (v b i) ^ 2 := by rw [Finset.sum_comm]
      _ = (Fintype.card ι) * ∑ b, dotP (v b) (v b) := by
          congr 1
          exact Finset.sum_congr rfl (fun b _ => by
            show (∑ i, v b i ^ 2) = dotP (v b) (v b)
            rw [show dotP (v b) (v b) = ∑ i, v b i * v b i from rfl, Finset.sum_congr rfl (fun i _ => sq (v b i))])
  have e : ∀ i, (∑ b, v b) i * (∑ b, v b) i = (∑ b, v b i) ^ 2 := by
    intro i; rw [Finset.sum_apply]; ring
  unfold dotP
  exact le_trans (Finset.sum_le_sum (fun i _ => le_of_eq (e i))) key

theorem ceRef_grad_sub (B : RefBatch n β) (w d : Fin n → ℝ) :
    ceRefGrad B (w + d) - ceRefGrad B w
      = ∑ b, ((logitGrad (B.y b * dotP (w + d) (B.x b)) - logitGrad (B.y b * dotP w (B.x b)))
          * B.y b) • B.x b := by
  funext i
  simp only [ceRefGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sub_mul]
  rw [← Finset.sum_sub_distrib]

set_option maxHeartbeats 6000000 in
/-- **Градиент `ceRef` липшицев.** При `‖x_b‖² ≤ X` и метках `±1`:
`‖∇ceRef (w + d) − ∇ceRef w‖² ≤ (|Β|²·X²/16)·‖d‖²`. -/
theorem ceRef_grad_lipschitz (B : RefBatch n β) (w d : Fin n → ℝ) (X : ℝ)
    (hy : ∀ b, (B.y b) ^ 2 = 1)
    (hX : ∀ b, dotP (B.x b) (B.x b) ≤ X) (hX0 : 0 ≤ X) :
    dotP (ceRefGrad B (w + d) - ceRefGrad B w) (ceRefGrad B (w + d) - ceRefGrad B w)
      ≤ ((Fintype.card β) ^ 2 * X ^ 2 / 16) * dotP d d := by
  have hrep := ceRef_grad_sub B w d
  rw [hrep]
  have hcard : (0:ℝ) ≤ Fintype.card β := Nat.cast_nonneg _
  have hn : ∀ b, dotP (((logitGrad (B.y b * dotP (w + d) (B.x b))
        - logitGrad (B.y b * dotP w (B.x b))) * B.y b) • B.x b)
      (((logitGrad (B.y b * dotP (w + d) (B.x b))
        - logitGrad (B.y b * dotP w (B.x b))) * B.y b) • B.x b)
      = (logitGrad (B.y b * dotP (w + d) (B.x b)) - logitGrad (B.y b * dotP w (B.x b))) ^ 2
        * (B.y b) ^ 2 * dotP (B.x b) (B.x b) := by
    intro b
    rw [dotP_smul_left, dotP_smul_right]
    ring
  have h1 := sum_norm_sq_le_card β (fun b => ((logitGrad (B.y b * dotP (w + d) (B.x b))
      - logitGrad (B.y b * dotP w (B.x b))) * B.y b) • B.x b)
  rw [Finset.sum_congr rfl (fun b _ => hn b)] at h1
  clear hn
  have h1' : dotP (∑ b, ((logitGrad (B.y b * dotP (w + d) (B.x b))
      - logitGrad (B.y b * dotP w (B.x b))) * B.y b) • B.x b)
      (∑ b, ((logitGrad (B.y b * dotP (w + d) (B.x b))
      - logitGrad (B.y b * dotP w (B.x b))) * B.y b) • B.x b)
      ≤ Fintype.card β * ∑ b, (logitGrad (B.y b * dotP (w + d) (B.x b))
        - logitGrad (B.y b * dotP w (B.x b))) ^ 2 * (B.y b) ^ 2 * dotP (B.x b) (B.x b) := by
    exact h1
  have hlg : ∀ b, (logitGrad (B.y b * dotP (w + d) (B.x b)) - logitGrad (B.y b * dotP w (B.x b))) ^ 2
      ≤ (1 / 16) * (B.y b * dotP d (B.x b)) ^ 2 := by
    intro b
    have hlip := grad_lipschitz (B.y b * dotP w (B.x b)) (B.y b * dotP (w + d) (B.x b))
    have hts : B.y b * dotP (w + d) (B.x b) - B.y b * dotP w (B.x b) = B.y b * dotP d (B.x b) := by
      rw [dotP_comm, dotP_add, dotP_comm d (B.x b), dotP_comm w (B.x b)]
      ring
    rw [hts] at hlip
    have h16 : ((1:ℝ)/4) ^ 2 = (1:ℝ)/16 := by norm_num
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hlip
    rw [mul_pow, h16] at hsq
    rw [sq_abs, sq_abs] at hsq
    exact hsq
  have h2 : ∑ b, (logitGrad (B.y b * dotP (w + d) (B.x b)) - logitGrad (B.y b * dotP w (B.x b))) ^ 2
        * (B.y b) ^ 2 * dotP (B.x b) (B.x b)
      ≤ (1 / 16) * dotP d d * ((Fintype.card β) * (X * X)) := by
    have hx : ∀ b, 0 ≤ dotP (B.x b) (B.x b) := fun b => dotP_nonneg _
    have hcb : ∀ b, (logitGrad (B.y b * dotP (w + d) (B.x b))
        - logitGrad (B.y b * dotP w (B.x b))) ^ 2 * (B.y b) ^ 2 * dotP (B.x b) (B.x b)
        ≤ (1 / 16) * dotP d d * (dotP (B.x b) (B.x b) * dotP (B.x b) (B.x b)) := by
      intro b
      have hcs := margin_shift_sq_le d (B.x b) (hy b)
      have hlg' := hlg b
      have hx' := hx b
      calc (logitGrad (B.y b * dotP (w + d) (B.x b))
          - logitGrad (B.y b * dotP w (B.x b))) ^ 2 * (B.y b) ^ 2 * dotP (B.x b) (B.x b)
          = ((logitGrad (B.y b * dotP (w + d) (B.x b))
            - logitGrad (B.y b * dotP w (B.x b))) ^ 2) * ((B.y b) ^ 2 * dotP (B.x b) (B.x b)) := by ring
        _ ≤ ((1 / 16) * (B.y b * dotP d (B.x b)) ^ 2) * ((B.y b) ^ 2 * dotP (B.x b) (B.x b)) :=
            mul_le_mul_of_nonneg_right hlg' (mul_nonneg (sq_nonneg _) hx')
        _ = (1 / 16) * ((B.y b * dotP d (B.x b)) ^ 2 * dotP (B.x b) (B.x b)) := by rw [hy b]; ring
        _ ≤ (1 / 16) * (dotP d d * dotP (B.x b) (B.x b) * dotP (B.x b) (B.x b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs hx') (by norm_num : (0:ℝ) ≤ 1/16)
        _ = (1 / 16) * dotP d d * (dotP (B.x b) (B.x b) * dotP (B.x b) (B.x b)) := by ring
    have hnn : (0:ℝ) ≤ (1 / 16) * dotP d d := mul_nonneg (by norm_num) (dotP_nonneg d)
    have hsum : (∑ b, (dotP (B.x b) (B.x b) * X)) ≤ (Fintype.card β) * (X * X) := by
      calc (∑ b, (dotP (B.x b) (B.x b) * X))
          ≤ ∑ b, (X * X) := Finset.sum_le_sum (fun b _ =>
            mul_le_mul_of_nonneg_right (hX b) hX0)
        _ = (Fintype.card β) * (X * X) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    calc (∑ b, (logitGrad (B.y b * dotP (w + d) (B.x b))
          - logitGrad (B.y b * dotP w (B.x b))) ^ 2 * (B.y b) ^ 2 * dotP (B.x b) (B.x b))
        ≤ ∑ b, ((1 / 16) * dotP d d * (dotP (B.x b) (B.x b) * X)) := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          have hb := hcb b
          have hx' : dotP (B.x b) (B.x b) * dotP (B.x b) (B.x b) ≤ dotP (B.x b) (B.x b) * X :=
            mul_le_mul_of_nonneg_left (hX b) (hx b)
          have := mul_le_mul_of_nonneg_left hx' hnn
          exact le_trans hb this
    _ = (1 / 16) * dotP d d * (∑ b, (dotP (B.x b) (B.x b) * X)) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 16) * dotP d d * ((Fintype.card β) * (X * X)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
  have h4 : Fintype.card β * ((1 / 16) * dotP d d * ((Fintype.card β) * (X * X)))
      = ((Fintype.card β) ^ 2 * X ^ 2 / 16) * dotP d d := by
    push_cast
    ring
  exact le_trans h1' (le_trans (mul_le_mul_of_nonneg_left h2 hcard) (le_of_eq h4))

theorem hswap (u v : Fin n → ℝ) : dotP (u - v) (u - v) = dotP (v - u) (v - u) := by
  rw [dotP_diff, diffSq_symm, ← dotP_diff]

theorem hsqm0 (m : Fin n → ℝ) (γ : ℝ) :
    dotP (-γ • m) (-γ • m) = γ ^ 2 * dotP m m := by
  rw [dotP_smul_left, dotP_smul_right]; ring

open Hagi.State in
/-- Целевая функция состояния: CE логистической головы на опорном батче. -/
noncomputable def ceRefE (B : RefBatch n β) {a r c k : ℕ} (S : TrainState n a r c k) : ℝ :=
  ceRef B S.model.weights

open Hagi.State in
/-- Предложение шага логистической головы: общие посылки `ce_storm_accept`. -/
structure CeStep {a r c k : ℕ} (B : RefBatch n β) (βm κ γ lam X : ℝ)
    (s s' : Hagi.State.CanonicalTrainState n a a r c c k) : Prop where
  hβ0 : 0 ≤ βm
  hβ1 : βm ≤ 1
  hγ : 0 ≤ γ
  hκ0 : 0 ≤ κ
  hlam : 0 ≤ lam
  hy : ∀ b, (B.y b) ^ 2 = 1
  hX : ∀ b, dotP (B.x b) (B.x b) ≤ X
  hX0 : 0 ≤ X
  hm' : s'.core.opt.m = (1 - βm) • s.core.opt.m + βm • ceRefGrad B s'.core.model.weights
  hw : s'.core.model.weights = s.core.model.weights - γ • s'.core.opt.m
  hκ : diffSq (ceRefGrad B s.core.model.weights) (ceRefGrad B s'.core.model.weights)
      ≤ κ ^ 2 * diffSq s.core.opt.m (ceRefGrad B s.core.model.weights)
  hρ1 : (1 - βm) * (1 + κ) ≤ 1

open Hagi.State in
theorem ceRefE_unfold (B : RefBatch n β) {a r c k : ℕ} (S : TrainState n a r c k) :
    ceRefE B S = ceRef B S.model.weights := rfl

open Hagi.State in
set_option maxHeartbeats 800000 in
/-- **Посылка мажоранты десцента для шага логистической головы** (из `ceRef_descent_majorant`). -/
theorem ce_step_majorant {a r c k : ℕ} (B : RefBatch n β) (βm κ γ lam X : ℝ)
    (s s' : Hagi.State.CanonicalTrainState n a a r c c k) (h : CeStep B βm κ γ lam X s s') :
    ceRefE B s'.core ≤ ceRefE B s.core
      - γ * dotP (ceRefGrad B s.core.model.weights) s'.core.opt.m
      + ((Fintype.card β * X / 2) / 2) * γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m := by
  have hmaj := ceRef_descent_majorant B s.core.model.weights s'.core.opt.m γ X h.hy h.hX
  have hhalf : (Fintype.card β * X) / 4 = ((Fintype.card β * X / 2) / 2) := by ring
  rw [hhalf, ← h.hw] at hmaj
  unfold ceRefE
  exact hmaj

open Hagi.State in
set_option maxHeartbeats 800000 in
/-- **Посылка сдвига градиента для шага логистической головы** (из `ceRef_grad_lipschitz`
с той же константой `L = |Β|·X/2`). -/
theorem ce_step_shift {a r c k : ℕ} (B : RefBatch n β) (βm κ γ lam X : ℝ)
    (s s' : Hagi.State.CanonicalTrainState n a a r c c k) (h : CeStep B βm κ γ lam X s s') :
    diffSq (ceRefGrad B s.core.model.weights) (ceRefGrad B s'.core.model.weights)
      ≤ ((Fintype.card β * X / 2) * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m := by
  have hlip0 := ceRef_grad_lipschitz B s.core.model.weights
    (s'.core.model.weights - s.core.model.weights) X h.hy h.hX h.hX0
  have hde2 : s'.core.model.weights = s.core.model.weights + -γ • s'.core.opt.m := by
    rw [h.hw, sub_eq_add_neg, ← neg_smul]
  have hde : s'.core.model.weights - s.core.model.weights = -γ • s'.core.opt.m := by
    rw [hde2]; abel
  rw [hde, hswap, hsqm0, ← hde2] at hlip0
  rw [← dotP_diff]
  have h1 : (Fintype.card β * X / 2) ^ 2 = Fintype.card β ^ 2 * X ^ 2 / 4 := by ring
  have hle : Fintype.card β ^ 2 * X ^ 2 / 16 ≤ (Fintype.card β ^ 2 * X ^ 2) / 4 := by
    have hpos : 0 ≤ Fintype.card β ^ 2 * X ^ 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hmain : Fintype.card β ^ 2 * X ^ 2 / 16 * (γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m)
      ≤ (Fintype.card β * X / 2) ^ 2 * (γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m) := by
    rw [h1]; exact mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg γ) (dotP_nonneg _))
  have hsq : (Fintype.card β * X / 2 * γ) ^ 2 * dotP s'.core.opt.m s'.core.opt.m
      = (Fintype.card β * X / 2) ^ 2 * (γ ^ 2 * dotP s'.core.opt.m s'.core.opt.m) := by ring
  rw [hsq]
  exact le_trans hlip0 hmain

open Hagi.State in
/-- **Допуск шага обучения логистической головы по настоящей ошибке.**
Шаг `w' = w − γ·m'`, `m' = (1−β)·m + β·g'`, `g = ∇ceRef w`, `g' = ∇ceRef w'`;
относительный сдвиг градиента `‖g − g'‖² ≤ κ²·‖m − g‖²`. Тогда
`ceRef w' + λ·‖m' − g'‖² + γ·σ ≤ ceRef w + λ·‖m − g‖²`: `storm_step_gen_norm` с обеими
посылками, выведенными с одной константой `L = |Β|·X/2`. -/
theorem ce_storm_accept {a r c k : ℕ} (B : RefBatch n β) (βm κ γ lam X : ℝ)
    (s s' : Hagi.State.CanonicalTrainState n a a r c c k) (h : CeStep B βm κ γ lam X s s') :
    ceRefE B s'.core
        + lam * diffSq s'.core.opt.m (ceRefGrad B s'.core.model.weights)
        + γ * (dotP (ceRefGrad B s.core.model.weights) (ceRefGrad B s.core.model.weights)
            - √(dotP (ceRefGrad B s.core.model.weights) (ceRefGrad B s.core.model.weights))
                * ((1 - βm) * √(diffSq s.core.opt.m (ceRefGrad B s.core.model.weights))
                  + βm * (Fintype.card β * X / 2) * γ * √(dotP s'.core.opt.m s'.core.opt.m))
            - ((Fintype.card β * X / 2) / 2) * γ * dotP s'.core.opt.m s'.core.opt.m)
      ≤ ceRefE B s.core
        + lam * diffSq s.core.opt.m (ceRefGrad B s.core.model.weights) := by
  have hL0 : (0:ℝ) ≤ Fintype.card β * X / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) h.hX0) (by norm_num)
  refine storm_step_gen_norm (ceRefE B) s s' (ceRefGrad B s.core.model.weights)
    (ceRefGrad B s'.core.model.weights) βm κ γ (Fintype.card β * X / 2) lam
    h.hβ0 h.hβ1 hL0 h.hγ h.hκ0 h.hlam h.hm' ?_ h.hκ h.hρ1 ?_
  · exact ce_step_shift B βm κ γ lam X s s' h
  · exact ce_step_majorant B βm κ γ lam X s s' h

end Hagi.Model.LogitCEAccept
