/-
Copyright (c) 2026 HAGI_v2 authors.
-/
import Hagi.State.TrueStorm
import Hagi.Step.GPMProjection
import Hagi.Step.GPMFreeRatio
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped BigOperators
open Hagi.State.StormStep Hagi.State.TrueStorm Hagi.Step.GPM
namespace Hagi.Unified.StormCompose
/-!
# Композит: STORM-направление + GPM-проекция в `ℓ₂`
-/

/-- ℓ₂-норма вектора. -/
noncomputable def l2 {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

theorem dot_sum_left (x : Fin n → ℝ) (f : Fin k → ℝ) (u : Fin k → (Fin n → ℝ)) :
    dot (∑ i, f i • u i) x = ∑ i, f i * dot (u i) x := by
  rw [dot_comm, dot_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [dot_comm]

/-- **Мост:** `l2` — это норма `EuclideanSpace`. -/
theorem l2_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    l2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [l2, EuclideanSpace.norm_eq]
  congr 1
  simp

/-- **`ℓ₂` — норма: неравенство треугольника** (из `EuclideanSpace`). -/
theorem l2_add_le (x y : Fin n → ℝ) : l2 (x + y) ≤ l2 x + l2 y := by
  rw [l2_eq_norm, l2_eq_norm, l2_eq_norm]
  simpa using norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))

theorem l2_sq (x : Fin n → ℝ) : l2 x ^ 2 = dot x x := by
  rw [l2, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i)), dot]
  exact Finset.sum_congr rfl fun i _ => sq (x i)

/-- **Пифагор для `projOut`:** `‖P x‖² = ‖x‖² − Σ_i ⟨u_i,x⟩²`. -/
theorem l2_projOut_sq (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (x : Fin n → ℝ) :
    l2 (projOut U x) ^ 2 = l2 x ^ 2 - ∑ i, dot (U i) x ^ 2 := by
  rw [l2_sq, l2_sq, Hagi.Step.GPM.projOut_eq_sub]
  have hPx : dot (∑ i, dot (U i) x • U i) (x - ∑ j, dot (U j) x • U j) = 0 := by
    rw [dot_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    have horth := projOut_orth U hU i x
    rw [Hagi.Step.GPM.projOut_eq_sub] at horth
    rw [mul_eq_zero]
    exact Or.inr (by rw [dot_comm]; exact horth)
  calc dot (x - ∑ i, dot (U i) x • U i) (x - ∑ j, dot (U j) x • U j)
      = dot x (x - ∑ j, dot (U j) x • U j)
          - dot (∑ i, dot (U i) x • U i) (x - ∑ j, dot (U j) x • U j) := dot_sub_left _ _ _
    _ = dot x (x - ∑ j, dot (U j) x • U j) := by rw [hPx, sub_zero]
    _ = dot x x - ∑ i, dot (U i) x ^ 2 := by
        rw [dot_comm, dot_sub_left, dot_comm x, dot_sum_left]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [dot_comm, sq]

/-- **Неэкспансивность `projOut` в `ℓ₂`.** Ортогональная проекция не увеличивает евклидову
норму. В sup-норме это ложь: там проекция может усилить вектор, поэтому STORM-граница
в sup-норме напрямую через GPM не переносится. -/
theorem projOut_l2_le (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (x : Fin n → ℝ) :
    l2 (projOut U x) ≤ l2 x := by
  have h := l2_projOut_sq U hU x
  have hsq : 0 ≤ ∑ i, dot (U i) x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpx : 0 ≤ l2 (projOut U x) := Real.sqrt_nonneg _
  have hx : 0 ≤ l2 x := Real.sqrt_nonneg _
  nlinarith [mul_self_nonneg (l2 (projOut U x)), mul_self_nonneg (l2 x)]

/-- **Композит: GPM не ухудшает STORM-границу (в `ℓ₂`).** Проектированный шаг `P d T`
отстоит от `P (F T)` не дальше, чем `d T` от `F T`. -/
theorem storm_gpm_compose (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (d F : ℕ → Fin n → ℝ) (T : ℕ) (B : ℝ) (hB : l2 (d T - F T) ≤ B) :
    l2 (projOut U (d T) - projOut U (F T)) ≤ B := by
  rw [← Hagi.Step.GPM.projOut_sub]
  exact le_trans (projOut_l2_le U hU (d T - F T)) hB

theorem l2_smul (c : ℝ) (x : Fin n → ℝ) : l2 (c • x) = |c| * l2 x := by
  rw [l2_eq_norm, l2_eq_norm]
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- **Рекурсия в `ℓ₂`.** -/
theorem l2_rec_bound (e z : ℕ → Fin n → ℝ) (β σ : ℝ)
    (hrec : ∀ t, e (t + 1) = (1 - β) • e t + z t) (hz : ∀ t, l2 (z t) ≤ σ) (hβ : β ≤ 1) :
    ∀ T, l2 (e T) ≤ (1 - β) ^ T * l2 (e 0) + σ * ∑ j ∈ Finset.range T, (1 - β) ^ j := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
      have h0 : 0 ≤ 1 - β := by linarith
      rw [hrec T]
      calc l2 ((1 - β) • e T + z T) ≤ l2 ((1 - β) • e T) + l2 (z T) := l2_add_le _ _
        _ = (1 - β) * l2 (e T) + l2 (z T) := by rw [l2_smul, abs_of_nonneg h0]
        _ ≤ (1 - β) * l2 (e T) + σ := add_le_add le_rfl (hz T)
        _ ≤ (1 - β) * ((1 - β) ^ T * l2 (e 0) + σ * ∑ j ∈ Finset.range T, (1 - β) ^ j) + σ :=
          add_le_add (mul_le_mul_of_nonneg_left ih h0) le_rfl
        _ = (1 - β) ^ (T + 1) * l2 (e 0) + σ * ∑ j ∈ Finset.range (T + 1), (1 - β) ^ j :=
          Hagi.State.TrueStorm.geom_shift_affine (1 - β) σ (l2 (e 0)) T

/-- **STORM в `ℓ₂`.** Ошибка момента `trueStorm … T − F T` ограничена в евклидовой норме:
`(1−β)^T‖d₀ − F 0‖₂ + σ·Σ(1−β)^k`, если шум батча ограничен в `ℓ₂`. -/
theorem trueStorm_rate_bound_l2 (gNew gOld F : ℕ → Fin n → ℝ) (β σ : ℝ) (d₀ : Fin n → ℝ)
    (hβ : β ≤ 1) (hOld : ∀ t, gOld t = F (t - 1))
    (hnoise : ∀ t, l2 ((gNew (t + 1) - gOld (t + 1)) - (F (t + 1) - F t)) ≤ σ) :
    ∀ T, l2 (trueStorm gNew gOld β d₀ T - F T)
      ≤ (1 - β) ^ T * l2 (d₀ - F 0) + σ * ∑ j ∈ Finset.range T, (1 - β) ^ j :=
  l2_rec_bound (fun t => trueStorm gNew gOld β d₀ t - F t)
    (fun t => (gNew (t + 1) - gOld (t + 1)) - (F (t + 1) - F t)) β σ
    (fun t => by rw [trueStorm_err_rec gNew gOld F β d₀ hOld t]; module) hnoise hβ

/-- **Полный композит STORM → GPM (в `ℓ₂`).** GPM-проекция STORM-направления отстоит от
проектированного истинного градиента не более чем на STORM-границу: константа не ухудшается. -/
theorem storm_gpm_rate_bound_l2 (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (gNew gOld F : ℕ → Fin n → ℝ) (β σ : ℝ) (d₀ : Fin n → ℝ)
    (hβ : β ≤ 1) (hOld : ∀ t, gOld t = F (t - 1))
    (hnoise : ∀ t, l2 ((gNew (t + 1) - gOld (t + 1)) - (F (t + 1) - F t)) ≤ σ) :
    ∀ T, l2 (projOut U (trueStorm gNew gOld β d₀ T) - projOut U (F T))
      ≤ (1 - β) ^ T * l2 (d₀ - F 0) + σ * ∑ j ∈ Finset.range T, (1 - β) ^ j :=
  fun T => storm_gpm_compose U hU (trueStorm gNew gOld β d₀) F T _
    (trueStorm_rate_bound_l2 gNew gOld F β σ d₀ hβ hOld hnoise T)
theorem dot_smul_left' (c : ℝ) (x y : Fin n → ℝ) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

/-- Шаг decoupled AdamW с GPM-проекцией: `w' = (1−λη)w − η·P d`. -/
noncomputable def adamwGpmStep (U : Fin k → (Fin n → ℝ)) (lam eta : ℝ)
    (w d : Fin n → ℝ) : Fin n → ℝ := (1 - lam * eta) • w - eta • projOut U d

/-- **Утечка weight decay.** В защищённом подпространстве градиент отсутствует
(`⟨P d, u_j⟩ = 0`), но decoupled weight decay всё равно действует: за шаг защищённая
компонента сжимается на `(1−λη)`. Без WD (`lam = 0`) она инвариантна. -/
theorem wd_leak_in_protected (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (j : Fin k)
    (lam eta : ℝ) (w d : Fin n → ℝ) :
    dot (adamwGpmStep U lam eta w d) (U j) = (1 - lam * eta) * dot w (U j) := by
  unfold adamwGpmStep
  rw [dot_sub_left, dot_smul_left', dot_smul_left', projOut_orth U hU j, mul_zero, sub_zero]

/-- Итерация шага AdamW+GPM с фиксированным направлением `d`: `w_{t+1} = step w_t d`. -/
noncomputable def adamwGpmIter (U : Fin k → (Fin n → ℝ)) (lam eta : ℝ) (d : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, w => w
  | t + 1, w => adamwGpmStep U lam eta (adamwGpmIter U lam eta d t w) d

/-- **Накопленная утечка.** После `T` шагов защищённая компонента равна `(1−λη)^T⟨w₀,u_j⟩`:
экспоненциальное затухание защищённого выхода. Это и есть утечка weight decay через GPM. -/
theorem wd_leak_accumulated (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (j : Fin k)
    (lam eta : ℝ) (d w₀ : Fin n → ℝ) (T : ℕ) :
    dot (adamwGpmIter U lam eta d T w₀) (U j)
      = (1 - lam * eta) ^ T * dot w₀ (U j) := by
  induction T with
  | zero => simp [adamwGpmIter]
  | succ T ih =>
      rw [adamwGpmIter, wd_leak_in_protected U hU j lam eta _ d, ih, pow_succ]
      ring
/-- Шаг с проецируемым weight decay (как в `optimal_lm.py`: `delta = upd + λw`,
затем одна проекция): `w' = w − η•P(upd + λ•w)`. -/
noncomputable def stepProjDecay (U : Fin k → (Fin n → ℝ)) (eta lam : ℝ)
    (w upd : Fin n → ℝ) : Fin n → ℝ := w - eta • projOut U (upd + lam • w)

/-- **Утечка закрыта.** Проекция линейной комбинации «шаг + затухание» аннулирует
утечку: защищённая компонента инвариантна ТОЧНО, при любом `upd` и любом `λ`.
Векторная форма `wd_proj_preserves` в базисе `U`. -/
theorem wd_leak_closed_by_proj_decay (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (j : Fin k)
    (eta lam : ℝ) (w upd : Fin n → ℝ) :
    dot (stepProjDecay U eta lam w upd) (U j) = dot w (U j) := by
  unfold stepProjDecay
  rw [dot_sub_left, dot_smul_left', projOut_orth U hU j, mul_zero, sub_zero]
/-! ### Оценка шума по половинам батча (детерминированная) -/

variable {ι : Type*} {d : ℕ}
theorem core_sub_eq (m : ℕ) (hm : 0 < m) (g1 g2 : Fin d → ℝ)
    (a : Fin d → ℝ)
    (ha : a = (m : ℝ) • (g1 - (1/2 : ℝ) • (g1 + g2))) :
    g1 - g2 = (2 / (m : ℝ)) • a := by
  rw [ha, smul_smul]
  congr 1
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div]
  field_simp
  ring

-- Коши для суммы векторов: ||sum_{i in A} v i||^2 <= |A| * sum ||v i||^2
theorem l2_sum_sq_le_card (A : Finset ι) (v : ι → Fin d → ℝ) :
    l2 (∑ i ∈ A, v i) ^ 2 ≤ (A.card : ℝ) * ∑ i ∈ A, l2 (v i) ^ 2 := by
  have hdot : dot (∑ i ∈ A, v i) (∑ i ∈ A, v i) = ∑ j, (∑ i ∈ A, v i j) ^ 2 := by
    rw [dot]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_apply, sq]
  have hrhs : (A.card : ℝ) * ∑ i ∈ A, l2 (v i) ^ 2 = ∑ j, ((A.card : ℝ) * ∑ i ∈ A, v i j ^ 2) := by
    have e : ∀ i ∈ A, l2 (v i) ^ 2 = ∑ j, v i j ^ 2 :=
      fun i _ => by rw [l2_sq]; simp only [dot, sq]
    rw [Finset.mul_sum]
    calc ∑ i ∈ A, (A.card : ℝ) * l2 (v i) ^ 2
        = ∑ i ∈ A, ∑ j, (A.card : ℝ) * v i j ^ 2 := by
          apply Finset.sum_congr rfl; intro i hi
          rw [e i hi, Finset.mul_sum]
    _ = ∑ j, (A.card : ℝ) * ∑ i ∈ A, v i j ^ 2 := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum]
  rw [l2_sq, hdot, hrhs]
  calc (∑ j, (∑ i ∈ A, v i j) ^ 2)
      = ∑ j, (∑ i ∈ A, v i j * (1:ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl; intro j _; simp
    _ ≤ ∑ j, ((∑ i ∈ A, v i j ^ 2) * (∑ i ∈ A, (1:ℝ) ^ 2)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq A (v · j) (fun _ => 1)
    _ = ∑ j, ((A.card : ℝ) * ∑ i ∈ A, v i j ^ 2) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem sum_centered (A : Finset ι) (h : ι → Fin d → ℝ) (gbar : Fin d → ℝ) :
    ∑ i ∈ A, (h i - gbar) = (∑ i ∈ A, h i) - (A.card : ℝ) • gbar := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ext j
  simp [sub_eq_add_neg, add_comm]

-- pure algebra: l2 (c • x) ^ 2 = c^2 * l2 x ^ 2
theorem l2_smul_sq (c : ℝ) (x : Fin d → ℝ) : l2 (c • x) ^ 2 = c ^ 2 * l2 x ^ 2 := by
  rw [l2_sq, l2_sq]
  simp only [dot, sq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

/-- Сумма центрированных по `C` — минус сумма по `A`. -/
theorem sum_centered_neg (A C : Finset ι) (h : ι → Fin d → ℝ)
    (gbar g1 g2 : Fin d → ℝ) (m : ℕ) (hm : 0 < m)
    (hA : A.card = m) (hC : C.card = m) (hdj : Disjoint A C)
    (h1 : g1 = (1 / (m : ℝ)) • ∑ i ∈ A, h i) (h2 : g2 = (1 / (m : ℝ)) • ∑ i ∈ C, h i)
    (hb : gbar = (1 / 2 : ℝ) • (g1 + g2)) :
    ∑ i ∈ C, (h i - gbar) = -(∑ i ∈ A, (h i - gbar)) := by
  have hsumC : (m : ℝ) • g2 = ∑ i ∈ C, h i := by rw [h2, smul_smul]; congr 1; field_simp; simp
  have hsumA : (m : ℝ) • g1 = ∑ i ∈ A, h i := by rw [h1, smul_smul]; congr 1; field_simp; simp
  rw [sum_centered, sum_centered, hC, hA, ← hsumC, ← hsumA, hb]
  ext j
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  field_simp
  ring

/-- `l2` чётна. -/
theorem l2_neg (x : Fin d → ℝ) : l2 (-x) = l2 x := by
  rw [← neg_one_smul ℝ x, l2_smul]; simp

/-- **MAIN: оценка шума по половинам ограничена выборочной дисперсией.**
`s = (m/2)·‖g₁ − g₂‖² ≤ Σ_{A∪C} ‖h_i − ḡ‖²`. -/
theorem half_split_noise_le_var [DecidableEq ι] (A C : Finset ι) (h : ι → Fin d → ℝ)
    (gbar g1 g2 : Fin d → ℝ) (m : ℕ) (hm : 0 < m)
    (hA : A.card = m) (hC : C.card = m) (hdj : Disjoint A C)
    (h1 : g1 = (1 / (m : ℝ)) • ∑ i ∈ A, h i) (h2 : g2 = (1 / (m : ℝ)) • ∑ i ∈ C, h i)
    (hb : gbar = (1 / 2 : ℝ) • (g1 + g2)) :
    (m : ℝ) / 2 * l2 (g1 - g2) ^ 2 ≤ ∑ i ∈ A ∪ C, l2 (h i - gbar) ^ 2 := by
  -- a := Σ_A (h - gbar); diff = (2/m) • a
  have hsumA : (m : ℝ) • g1 = ∑ i ∈ A, h i := by rw [h1, smul_smul]; congr 1; field_simp; simp
  have hlink : (m : ℝ) • (g1 - gbar) = ∑ i ∈ A, (h i - gbar) := by
    rw [sum_centered, hA, ← hsumA, smul_sub]
  have hdiff : g1 - g2 = (2 / (m : ℝ)) • ∑ i ∈ A, (h i - gbar) := by
    have ha : ∑ i ∈ A, (h i - gbar) = (m : ℝ) • (g1 - (1 / 2 : ℝ) • (g1 + g2)) := by
      rw [← hlink, hb]
    rw [core_sub_eq m hm g1 g2 _ ha]
  -- ||a||² ≤ m · S_A  and  ||a||² ≤ m · S_C  (a_C = -a, same norm)
  have hcaA : l2 (∑ i ∈ A, (h i - gbar)) ^ 2
      ≤ (m : ℝ) * ∑ i ∈ A, l2 (h i - gbar) ^ 2 := by
    have := l2_sum_sq_le_card (d := d) A (fun i => h i - gbar)
    rwa [hA] at this
  have hcaC : l2 (∑ i ∈ A, (h i - gbar)) ^ 2
      ≤ (m : ℝ) * ∑ i ∈ C, l2 (h i - gbar) ^ 2 := by
    have hneg := sum_centered_neg A C h gbar g1 g2 m hm hA hC hdj h1 h2 hb
    have := l2_sum_sq_le_card (d := d) C (fun i => h i - gbar)
    rw [hneg, l2_neg, hC] at this
    exact this
  -- combine
  rw [hdiff, l2_smul_sq]
  have hsplit : ∑ i ∈ A ∪ C, l2 (h i - gbar) ^ 2
      = ∑ i ∈ A, l2 (h i - gbar) ^ 2 + ∑ i ∈ C, l2 (h i - gbar) ^ 2 :=
    Finset.sum_union hdj
  rw [hsplit]
  have hm2 : (0:ℝ) < m ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  field_simp
  nlinarith [hcaA, hcaC, hm2]
/-! ### Точное расширение при RMSNorm -/
/-- Нормировка «как если бы вектор имел ширину `m`»: `x j / sqrt(Σx²/m + eps) · g j`. -/
noncomputable def rmsAt (m : ℕ) (x g : Fin d1 → ℝ) (eps : ℝ) : Fin d1 → ℝ :=
  fun j => x j / Real.sqrt ((∑ i, x i ^ 2) / m + eps) * g j

/-- **Точный widen при RMSNorm.** Переход `(d0, g, eps) → (d1, g·√r, eps·r)`, `r = d0/d1`,
сохраняет выход RMSNorm ТОЧНО при любом `eps` (не только «при малых активациях»). -/
theorem rmsNorm_widen_exact (d0 d1 : ℕ) (hd0 : 0 < d0) (hd1 : d0 ≤ d1)
    (x g : Fin d1 → ℝ) (eps : ℝ) :
    rmsAt d1 x (fun j => Real.sqrt ((d0 : ℝ) / d1) * g j) (eps * ((d0 : ℝ) / d1))
      = rmsAt d0 x g eps := by
  have hd1' : 0 < d1 := by omega
  have hr : 0 < (d0 : ℝ) / d1 := div_pos (Nat.cast_pos.mpr hd0) (Nat.cast_pos.mpr hd1')
  have hsq : Real.sqrt ((d0 : ℝ) / d1) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hr)
  have hkey : (∑ i, x i ^ 2) / d1 + eps * ((d0 : ℝ) / d1)
      = ((d0 : ℝ) / d1) * ((∑ i, x i ^ 2) / d0 + eps) := by
    field_simp
  funext j
  simp only [rmsAt]
  rw [hkey, Real.sqrt_mul (le_of_lt hr)]
  field_simp
end Hagi.Unified.StormCompose
