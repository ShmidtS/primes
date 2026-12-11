/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Probability.FiniteMultiEM
import Hagi.Contracts.ObjectiveTrajectory

/-! # Контракты траекторий EM

Каноническое семейство траекторий EM на стороне Contracts в одном файле: EM с конечным замкнутым
семейством, EM с меняющимся семейством, категориальные смеси, факторизованная выборка по
complete-CE.
-/


/-! Канонические траектории обобщённого EM по конечным банкам моделей, меняющимся во времени, с
точными апостериорными распределениями, пересчитанными на фактической текущей модели. Удержание всей
фактической текущей пары и замкнутость носителя апостериорного распределения влекут монотонность
аддитивного NLL наблюдений и реальные информационные бюджеты complete-CE и апостериорного KL.
Никаких утверждений о стабилизации на фиксированном банке, оптимальности модели, сходимости
параметров или вычислениях не делается.

-/


set_option relaxedAutoImplicit false

open Hagi.Prelude
open Hagi.Probability
open Hagi.Probability.FiniteBayes
open Hagi.Probability.FiniteLogScore
open Hagi.Probability.FiniteEM
open Hagi.Probability.FiniteMultiEM
open Filter Topology
open scoped BigOperators ENNReal

namespace Hagi.Contracts.ChangingEMTrajectory

private noncomputable def currentPosterior {A I X Y : Type} [Fintype I]
    [Fintype X] (y : I → Y) (c : ℕ → A → I → PMF X × (X → PMF Y))
    (hE : ∀ t a i, 0 < observationEvidence (c t a i).1 (c t a i).2 (y i))
    (a : ℕ → A) (t : ℕ) : I → PMF X :=
  fun i => posterior (c t (a t) i).1 (c t (a t) i).2 (y i) (hE t (a t) i)

private theorem currentPosterior_def {A I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (c : ℕ → A → I → PMF X × (X → PMF Y))
    (hE : ∀ t a i, 0 < observationEvidence (c t a i).1 (c t a i).2 (y i))
    (a : ℕ → A) (t : ℕ) :
    currentPosterior y c hE a t =
      fun i => posterior (c t (a t) i).1 (c t (a t) i).2 (y i) (hE t (a t) i) := rfl

section
variable {A I X Y : Type} [Fintype A] [Nonempty A] [Fintype I] [Fintype X]
variable (y : I → Y) (c : ℕ → A → I → PMF X × (X → PMF Y))
variable (hE : ∀ t a i, 0 < observationEvidence (c t a i).1 (c t a i).2 (y i))
variable (a₀ : A)

/-- Каноническая траектория с меняющимся банком: выбор в банк `t + 1` по точным апостериорным
распределениям, заново вычисленным на фактической паре, выбранной в момент времени `t`. -/
noncomputable def changingEMPath (y : I → Y) (c : ℕ → A → I → PMF X × (X → PMF Y))
    (hE : ∀ t a i, 0 < observationEvidence (c t a i).1 (c t a i).2 (y i))
    (a₀ : A) : ℕ → A
  | 0 => a₀
  | t + 1 => batchMStep (fun i => posterior
      (c t (changingEMPath y c hE a₀ t) i).1
      (c t (changingEMPath y c hE a₀ t) i).2 (y i)
      (hE t (changingEMPath y c hE a₀ t) i)) y (c (t + 1))

/-- Фактическое аддитивное отрицательное логарифмическое свидетельство наблюдений на пути. -/
noncomputable def changingEMPathNLL (t : ℕ) : ℝ :=
  ∑ i, -Real.log (observationEvidence
    (c t (changingEMPath y c hE a₀ t) i).1
    (c t (changingEMPath y c hE a₀ t) i).2 (y i)).toReal

/-- Фактическое падение информации между последовательными NLL пути. -/
noncomputable def changingEMPathDrop (t : ℕ) : ℝ :=
  changingEMPathNLL y c hE a₀ t - changingEMPathNLL y c hE a₀ (t + 1)

/-- Улучшение complete-CE на точном старом апостериорном распределении с использованием фактической
старой пары и фактической следующей выбранной пары; удержанный базлайн не спрятан внутри этого
численного определения. -/
noncomputable def changingEMPathMGain (t : ℕ) : ℝ :=
  (∑ i, ceDef
    (fromPMF (currentPosterior y c hE (changingEMPath y c hE a₀) t i))
    (jointMass (c t (changingEMPath y c hE a₀ t) i).1
      (c t (changingEMPath y c hE a₀ t) i).2 (y i))) -
  ∑ i, ceDef
    (fromPMF (currentPosterior y c hE (changingEMPath y c hE a₀) t i))
    (jointMass (c (t + 1) (changingEMPath y c hE a₀ (t + 1)) i).1
      (c (t + 1) (changingEMPath y c hE a₀ (t + 1)) i).2 (y i))

/-- Сумма остаточных KL старого и нового апостериорных распределений на фактическом пути. -/
noncomputable def changingEMPathKLResidual (t : ℕ) : ℝ :=
  ∑ i, klDef
    (fromPMF (currentPosterior y c hE (changingEMPath y c hE a₀) t i))
    (fromPMF (posterior
      (c (t + 1) (changingEMPath y c hE a₀ (t + 1)) i).1
      (c (t + 1) (changingEMPath y c hE a₀ (t + 1)) i).2 (y i)
      (hE (t + 1) (changingEMPath y c hE a₀ (t + 1)) i)))

/-- Фактический аддитивный NLL пути неотрицателен без всякой посылки удержания. -/
theorem changingEMPath_nll_nonneg (t : ℕ) :
    0 ≤ changingEMPathNLL y c hE a₀ t := by
  exact total_negativeLogEvidence_nonneg
    (c t (changingEMPath y c hE a₀ t)) y

section Retained
variable (base : ℕ → A)
variable (hKeep : ∀ t, c (t + 1) (base t) = c t (changingEMPath y c hE a₀ t))
variable (hClose : ∀ t d i,
  (currentPosterior y c hE (changingEMPath y c hE a₀) t i).support ⊆
    (posterior (c (t + 1) d i).1 (c (t + 1) d i).2 (y i)
      (hE (t + 1) d i)).support)

include hKeep hClose

/-- Удержание всей пары и замкнутость носителя влекут невозрастание NLL за один шаг. -/
theorem changingEMPath_nll_succ_le (t : ℕ) :
    changingEMPathNLL y c hE a₀ (t + 1) ≤ changingEMPathNLL y c hE a₀ t := by
  have hq : ∀ i, currentPosterior y c hE (changingEMPath y c hE a₀) t i =
      posterior (c (t + 1) (base t) i).1 (c (t + 1) (base t) i).2
        (y i) (hE (t + 1) (base t) i) := by
    intro i
    have hi : c (t + 1) (base t) i = c t (changingEMPath y c hE a₀ t) i :=
      congrFun (hKeep t) i
    exact posterior_congr_of_model_eq _ _ _ _ _ hi.symm
  have h := current_totalNegativeLogEvidence_le_batchMStep
    (currentPosterior y c hE (changingEMPath y c hE a₀) t) y (c (t + 1))
    (hE (t + 1)) (fun d i => hClose t d i) (base t) hq
  rw [hKeep t] at h
  simpa only [changingEMPath, changingEMPathNLL, currentPosterior_def] using h

/-- Фактический NLL пути с меняющимся банком антитонен при явном удержании. -/
theorem changingEMPath_nll_antitone :
    Antitone (changingEMPathNLL y c hE a₀) := by
  apply antitone_nat_of_succ_le
  exact changingEMPath_nll_succ_le y c hE a₀ base hKeep hClose

/-- Суммарный прирост complete-CE неотрицателен: минимизатор следующего банка не хуже удержанной
старой пары, а удержание всей пары отождествляет базлайн Q. -/
theorem changingEMPath_m_nonneg (t : ℕ) :
    0 ≤ changingEMPathMGain y c hE a₀ t := by
  have hmin := (batchMStep_spec
    (currentPosterior y c hE (changingEMPath y c hE a₀) t) y (c (t + 1))
    (hE (t + 1)) (fun d i => hClose t d i)).2 (base t)
  rw [hKeep t] at hmin
  apply sub_nonneg.mpr
  simpa only [changingEMPath, currentPosterior_def] using hmin

omit hKeep in
/-- Каждая сумма остаточных KL старого и нового апостериорных распределений неотрицательна. -/
theorem changingEMPath_kl_nonneg (t : ℕ) :
    0 ≤ changingEMPathKLResidual y c hE a₀ t := by
  apply Finset.sum_nonneg
  intro i _
  exact fromPMF_kl_nonneg _ _
    (hClose t (changingEMPath y c hE a₀ (t + 1)) i)

omit hKeep in
/-- Аннулирование энтропии даёт точную декомпозицию падения/M/KL на фактической паре. -/
theorem changingEMPath_drop_eq_m_add_kl (t : ℕ) :
    changingEMPathDrop y c hE a₀ t =
      changingEMPathMGain y c hE a₀ t + changingEMPathKLResidual y c hE a₀ t := by
  have h := total_negativeLogEvidence_drop_eq
    (c t (changingEMPath y c hE a₀ t))
    (c (t + 1) (changingEMPath y c hE a₀ (t + 1))) y
    (hE t (changingEMPath y c hE a₀ t))
    (hE (t + 1) (changingEMPath y c hE a₀ (t + 1)))
    (hClose t (changingEMPath y c hE a₀ (t + 1)))
  rw [Finset.sum_sub_distrib] at h
  simpa only [changingEMPathDrop, changingEMPathNLL, changingEMPathMGain,
    changingEMPathKLResidual, currentPosterior_def] using h

omit hKeep in
private theorem changingEMPath_m_le_drop (t : ℕ) :
    changingEMPathMGain y c hE a₀ t ≤ changingEMPathDrop y c hE a₀ t := by
  have hidentity := changingEMPath_drop_eq_m_add_kl y c hE a₀ hClose t
  have hkl := changingEMPath_kl_nonneg y c hE a₀ hClose t
  linarith

private theorem changingEMPath_kl_le_drop (t : ℕ) :
    changingEMPathKLResidual y c hE a₀ t ≤ changingEMPathDrop y c hE a₀ t := by
  have hidentity := changingEMPath_drop_eq_m_add_kl y c hE a₀ hClose t
  have hm := changingEMPath_m_nonneg y c hE a₀ base hKeep hClose t
  linarith

omit hKeep hClose in
private theorem changingEMPath_drop_prefix_le (T : ℕ) :
    ∑ t ∈ Finset.range T, changingEMPathDrop y c hE a₀ t ≤
      changingEMPathNLL y c hE a₀ 0 := by
  calc
    ∑ t ∈ Finset.range T, changingEMPathDrop y c hE a₀ t ≤
        changingEMPathNLL y c hE a₀ 0 - changingEMPathNLL y c hE a₀ T :=
      Hagi.Contracts.ObjectiveTrajectory.sum_drop_le_initial_sub
        (changingEMPathNLL y c hE a₀) (changingEMPathDrop y c hE a₀) T
        (fun _ => le_of_eq rfl)
    _ ≤ changingEMPathNLL y c hE a₀ 0 :=
      sub_le_self _ (changingEMPath_nll_nonneg y c hE a₀ T)

omit hKeep hClose in
private theorem bounded_nonnegative_budget (F : ℕ → ℝ) (R : ℝ)
    (hF : ∀ t, 0 ≤ F t) (hbound : ∀ T, ∑ t ∈ Finset.range T, F t ≤ R) :
    (∀ T, ∑ t ∈ Finset.range T, F t ≤ R) ∧
      (Summable F ∧ Tendsto F atTop (nhds 0) ∧ ∑' t, F t ≤ R) := by
  exact Hagi.Contracts.ObjectiveTrajectory.budget4_of_sum_le F R hF hbound

/-- Конечные префиксы, суммируемость, исчезающие члены и общий информационный бюджет фактического
падения NLL, причём бесконечные выводы лежат вне каждого `T`. -/
theorem changingEMPathDrop_budget :
    (∀ T, ∑ t ∈ Finset.range T, changingEMPathDrop y c hE a₀ t ≤
      changingEMPathNLL y c hE a₀ 0) ∧
    (Summable (changingEMPathDrop y c hE a₀) ∧
      Tendsto (changingEMPathDrop y c hE a₀) atTop (nhds 0) ∧
      ∑' t, changingEMPathDrop y c hE a₀ t ≤ changingEMPathNLL y c hE a₀ 0) := by
  exact bounded_nonnegative_budget _ _
    (fun t => sub_nonneg.mpr (changingEMPath_nll_succ_le
      y c hE a₀ base hKeep hClose t))
    (changingEMPath_drop_prefix_le y c hE a₀)

/-- Точные суммарные приросты информации complete-CE имеют тот же конечный и бесконечный бюджет по
начальному NLL, что и доминирующие их фактические падения. -/
theorem changingEMPathMGain_budget :
    (∀ T, ∑ t ∈ Finset.range T, changingEMPathMGain y c hE a₀ t ≤
      changingEMPathNLL y c hE a₀ 0) ∧
    (Summable (changingEMPathMGain y c hE a₀) ∧
      Tendsto (changingEMPathMGain y c hE a₀) atTop (nhds 0) ∧
      ∑' t, changingEMPathMGain y c hE a₀ t ≤ changingEMPathNLL y c hE a₀ 0) := by
  apply bounded_nonnegative_budget
  · exact changingEMPath_m_nonneg y c hE a₀ base hKeep hClose
  · intro T
    calc
      ∑ t ∈ Finset.range T, changingEMPathMGain y c hE a₀ t ≤
          ∑ t ∈ Finset.range T, changingEMPathDrop y c hE a₀ t :=
        Finset.sum_le_sum (fun t _ => changingEMPath_m_le_drop
          y c hE a₀ hClose t)
      _ ≤ changingEMPathNLL y c hE a₀ 0 :=
        changingEMPath_drop_prefix_le y c hE a₀ T

/-- Остаточные KL старого и нового апостериорных распределений имеют конечный и бесконечный
фактический информационный бюджет, ограниченный начальным NLL. -/
theorem changingEMPathKLResidual_budget :
    (∀ T, ∑ t ∈ Finset.range T, changingEMPathKLResidual y c hE a₀ t ≤
      changingEMPathNLL y c hE a₀ 0) ∧
    (Summable (changingEMPathKLResidual y c hE a₀) ∧
      Tendsto (changingEMPathKLResidual y c hE a₀) atTop (nhds 0) ∧
      ∑' t, changingEMPathKLResidual y c hE a₀ t ≤
        changingEMPathNLL y c hE a₀ 0) := by
  apply bounded_nonnegative_budget
  · exact changingEMPath_kl_nonneg y c hE a₀ hClose
  · intro T
    calc
      ∑ t ∈ Finset.range T, changingEMPathKLResidual y c hE a₀ t ≤
          ∑ t ∈ Finset.range T, changingEMPathDrop y c hE a₀ t :=
        Finset.sum_le_sum (fun t _ => changingEMPath_kl_le_drop
          y c hE a₀ base hKeep hClose t)
      _ ≤ changingEMPathNLL y c hE a₀ 0 :=
        changingEMPath_drop_prefix_le y c hE a₀ T

/-- Неотрицательный антитонный NLL пути стремится к своему историческому инфимуму, не обязательно к
нулю, без утверждения о достижении или устойчивости модели. -/
theorem changingEMPath_nll_tendsto_ciInf :
    Tendsto (changingEMPathNLL y c hE a₀) atTop
      (nhds (⨅ t, changingEMPathNLL y c hE a₀ t)) :=
  Hagi.Contracts.ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg
    (changingEMPathNLL y c hE a₀)
    (changingEMPath_nll_antitone y c hE a₀ base hKeep hClose)
    (changingEMPath_nll_nonneg y c hE a₀)

omit hKeep hClose in
/-- Неотрицательный исторический инфимум фактического NLL пути неотрицателен. -/
theorem changingEMPath_nll_ciInf_nonneg :
    0 ≤ ⨅ t, changingEMPathNLL y c hE a₀ t :=
  Hagi.Contracts.ObjectiveTrajectory.ciInf_nonneg
    (changingEMPathNLL y c hE a₀) (changingEMPath_nll_nonneg y c hE a₀)

/-- Отдельная суммируемость M и KL даёт право на полную точную декомпозицию падения. -/
theorem changingEMPath_drop_tsum_eq_m_add_kl :
    (∑' t, changingEMPathDrop y c hE a₀ t) =
      (∑' t, changingEMPathMGain y c hE a₀ t) +
        ∑' t, changingEMPathKLResidual y c hE a₀ t := by
  have hm : Summable (changingEMPathMGain y c hE a₀) :=
    (changingEMPathMGain_budget y c hE a₀ base hKeep hClose).2.1
  have hk : Summable (changingEMPathKLResidual y c hE a₀) :=
    (changingEMPathKLResidual_budget y c hE a₀ base hKeep hClose).2.1
  calc
    (∑' t, changingEMPathDrop y c hE a₀ t) =
        ∑' t, (changingEMPathMGain y c hE a₀ t +
          changingEMPathKLResidual y c hE a₀ t) :=
      tsum_congr (changingEMPath_drop_eq_m_add_kl y c hE a₀ hClose)
    _ = _ := hm.tsum_add hk

end Retained
end

end Hagi.Contracts.ChangingEMTrajectory

/-! # Удержанные категориальные смеси с EM при смене семейства

Строится смесь двух категориальных моделей априорного распределения/канала на одном фиксированном
носителе латента и произвольном типе наблюдений. Положительное старое свидетельство и строго
внутренний вес дают положительное свидетельство и включение носителя апостериорного распределения.
Нулевой вес сохраняет полную старую модель, включая запасные строки. Конечная внутренняя сетка и
состояние, несущее допустимость, точно воспроизводятся в удержанной траектории EM с меняющимся
семейством, давая невозрастающий суммарный NLL наблюдений.

Метки — это не латентные измерения и не счётчики вычислений. Не утверждается ни сходимость выбранной
модели, ни рост латентной мощности, ни оптимум параметров, ни улучшение на юнит, ни оценка
физических ресурсов, ни эффективный оптимизатор.
-/


set_option relaxedAutoImplicit false

open Hagi.Prelude
open Hagi.Probability
open Hagi.Probability.FiniteBayes
open Hagi.Probability.FiniteLogScore
open Hagi.Probability.FiniteEM
open Hagi.Probability.FiniteMultiEM
open Hagi.Contracts.ChangingEMTrajectory
open scoped BigOperators ENNReal

namespace Hagi.Contracts.MixtureEMTrajectory

-- BEGIN ISOLATED CORE

private noncomputable def mixturePriorMass {X : Type} (ε : NNReal)
    (p r : PMF X) (x : X) : ENNReal :=
  ((1 - ε : NNReal) : ENNReal) * p x + (ε : ENNReal) * r x

private noncomputable def mixtureJointMass {X Y : Type} (ε : NNReal)
    (p r : PMF X) (K L : X → PMF Y) (x : X) (y : Y) : ENNReal :=
  ((1 - ε : NNReal) : ENNReal) * p x * K x y + (ε : ENNReal) * r x * L x y

private theorem mixturePriorMass_sum {X : Type} [Fintype X] (ε : NNReal)
    (hε : ε ≤ 1) (p r : PMF X) :
    ∑ x, mixturePriorMass ε p r x = 1 := by
  have hp : ∑ x, p x = 1 := by
    simpa only [tsum_fintype] using PMF.tsum_coe p
  have hr : ∑ x, r x = 1 := by
    simpa only [tsum_fintype] using PMF.tsum_coe r
  simp only [mixturePriorMass, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hr,
    mul_one]
  exact_mod_cast tsub_add_cancel_of_le hε

private theorem mixturePriorMass_ne_top {X : Type} (ε : NNReal)
    (p r : PMF X) (x : X) : mixturePriorMass ε p r x ≠ ⊤ := by
  apply ENNReal.add_ne_top.mpr
  constructor
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x)
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (r.apply_ne_top x)

private theorem mixtureJointMass_hasSum {X Y : Type} (ε : NNReal)
    (p r : PMF X) (K L : X → PMF Y) (x : X) :
    HasSum (mixtureJointMass ε p r K L x) (mixturePriorMass ε p r x) := by
  have hsum : (∑' y, mixtureJointMass ε p r K L x y) = mixturePriorMass ε p r x := by
    simp only [mixtureJointMass, mixturePriorMass]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      PMF.tsum_coe, PMF.tsum_coe, mul_one, mul_one]
  exact hsum ▸ ENNReal.summable.hasSum

private noncomputable def mixtureChannel {X Y : Type} (ε : NNReal)
    (p r : PMF X) (K L : X → PMF Y) (x : X) : PMF Y :=
  dite (mixturePriorMass ε p r x = 0) (fun _ => K x) (fun hx =>
    ⟨fun y => mixtureJointMass ε p r K L x y / mixturePriorMass ε p r x, by
      have hsum : (∑' y, mixtureJointMass ε p r K L x y /
          mixturePriorMass ε p r x) = 1 := by
        simp only [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, (mixtureJointMass_hasSum ε p r K L x).tsum_eq,
          ← div_eq_mul_inv, ENNReal.div_self hx (mixturePriorMass_ne_top ε p r x)]
      exact hsum ▸ ENNReal.summable.hasSum⟩)

private theorem mixtureChannel_of_zero {X Y : Type} (ε : NNReal)
    (p r : PMF X) (K L : X → PMF Y) (x : X)
    (hx : mixturePriorMass ε p r x = 0) : mixtureChannel ε p r K L x = K x := by
  classical
  simp [mixtureChannel, hx]

private theorem mixtureChannel_apply_of_nonzero {X Y : Type} (ε : NNReal)
    (p r : PMF X) (K L : X → PMF Y) (x : X)
    (hx : mixturePriorMass ε p r x ≠ 0) (obs : Y) :
    mixtureChannel ε p r K L x obs =
      mixtureJointMass ε p r K L x obs / mixturePriorMass ε p r x := by
  classical
  simp [mixtureChannel, hx]
  rfl

/-- Нормализованная интерполяция на том же носителе, с исходным каналом в качестве запасного
варианта при нулевом априорном распределении и только ядре. Конечность наблюдений не требуется. -/
noncomputable def mixtureModel {X Y : Type} [Fintype X] (ε : NNReal)
    (hε : ε ≤ 1) (p : PMF X) (K : X → PMF Y) (r : PMF X) (L : X → PMF Y) :
    PMF X × (X → PMF Y) :=
  (PMF.ofFintype (mixturePriorMass ε p r) (mixturePriorMass_sum ε hε p r),
    mixtureChannel ε p r K L)

private theorem mixtureModel_mul_channel {X Y : Type} [Fintype X]
    (ε : NNReal) (hε : ε ≤ 1) (p : PMF X) (K : X → PMF Y)
    (r : PMF X) (L : X → PMF Y) (x : X) (obs : Y) :
    (mixtureModel ε hε p K r L).1 x * (mixtureModel ε hε p K r L).2 x obs =
      mixtureJointMass ε p r K L x obs := by
  classical
  change mixturePriorMass ε p r x * mixtureChannel ε p r K L x obs = _
  by_cases hx : mixturePriorMass ε p r x = 0
  · rw [mixtureChannel_of_zero ε p r K L x hx, hx, zero_mul]
    have hzero := hx
    rw [mixturePriorMass] at hzero
    have hold := (add_eq_zero.mp hzero).1
    have haux := (add_eq_zero.mp hzero).2
    have hfirst : ((1 - ε : NNReal) : ENNReal) * p x * K x obs = 0 := by
      rw [hold, zero_mul]
    have hsecond : (ε : ENNReal) * r x * L x obs = 0 := by
      rw [haux, zero_mul]
    rw [mixtureJointMass, hfirst, hsecond, add_zero]
  · rw [mixtureChannel_apply_of_nonzero ε p r K L x hx]
    exact ENNReal.mul_div_cancel hx (mixturePriorMass_ne_top ε p r x)

/-- Свидетельство наблюдения — в точности аффинная интерполяция двух старых свидетельств наблюдений.
-/
theorem mixtureModel_evidence {X Y : Type} [Fintype X] (ε : NNReal)
    (hε : ε ≤ 1) (p : PMF X) (K : X → PMF Y)
    (r : PMF X) (L : X → PMF Y) (obs : Y) :
    observationEvidence (mixtureModel ε hε p K r L).1
        (mixtureModel ε hε p K r L).2 obs =
      ((1 - ε : NNReal) : ENNReal) * observationEvidence p K obs +
        (ε : ENNReal) * observationEvidence r L obs := by
  rw [observationEvidence_eq_sum, observationEvidence_eq_sum,
    observationEvidence_eq_sum]
  calc
    _ = ∑ x, (((1 - ε : NNReal) : ENNReal) * (p x * K x obs) +
        (ε : ENNReal) * (r x * L x obs)) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rw [mixtureModel_mul_channel]
      simp only [mixtureJointMass, mul_assoc]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Удержанное положительное свидетельство остаётся положительным при каждом строго внутреннем весе,
даже когда вспомогательное свидетельство наблюдения обращается в нуль. -/
theorem mixtureModel_evidence_pos {X Y : Type} [Fintype X] (ε : NNReal)
    (hε : ε < 1) (p : PMF X) (K : X → PMF Y)
    (r : PMF X) (L : X → PMF Y) (obs : Y)
    (hold : 0 < observationEvidence p K obs) :
    0 < observationEvidence (mixtureModel ε hε.le p K r L).1
      (mixtureModel ε hε.le p K r L).2 obs := by
  rw [mixtureModel_evidence]
  have hc : 0 < (((1 - ε : NNReal) : ENNReal)) := by
    exact_mod_cast (tsub_pos_of_lt hε)
  exact add_pos_of_pos_of_nonneg (ENNReal.mul_pos hc.ne' hold.ne') zero_le

/-- Каждая фактическая точка носителя старого апостериорного распределения сохраняется в
нормализованном апостериорном распределении смеси при строго положительной удержанной массе. -/
theorem mixtureModel_posterior_support {X Y : Type} [Fintype X] (ε : NNReal)
    (hε : ε < 1) (p : PMF X) (K : X → PMF Y)
    (r : PMF X) (L : X → PMF Y) (obs : Y)
    (hold : 0 < observationEvidence p K obs) :
    (posterior p K obs hold).support ⊆
      (posterior (mixtureModel ε hε.le p K r L).1
        (mixtureModel ε hε.le p K r L).2 obs
        (mixtureModel_evidence_pos ε hε p K r L obs hold)).support := by
  intro x hx
  rw [PMF.mem_support_iff, posterior_apply] at hx ⊢
  rw [mixtureModel_mul_channel]
  have hnum : p x * K x obs ≠ 0 := by
    intro hz
    exact hx (by rw [hz, ENNReal.zero_div])
  have hp : p x ≠ 0 := fun hp => hnum (by simp [hp])
  have hK : K x obs ≠ 0 := fun hK => hnum (by simp [hK])
  have hc : 0 < (((1 - ε : NNReal) : ENNReal)) := by
    exact_mod_cast (tsub_pos_of_lt hε)
  have hfirst : 0 < ((1 - ε : NNReal) : ENNReal) * p x * K x obs :=
    ENNReal.mul_pos (ENNReal.mul_pos hc.ne' hp).ne' hK
  have hjoint : mixtureJointMass ε p r K L x obs ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hfirst zero_le)
  exact (ENNReal.div_pos hjoint
    (((mixtureModel ε hε.le p K r L).1.bind
      (mixtureModel ε hε.le p K r L).2).apply_ne_top obs)).ne'

/-- Нулевой вес смеси сохраняет всю пару априорное распределение/канал, включая строки с нулевым
старым априорным распределением и ненаблюдаемые строки канала. -/
theorem mixtureModel_zero {X Y : Type} [Fintype X]
    (p : PMF X) (K : X → PMF Y) (r : PMF X) (L : X → PMF Y) :
    mixtureModel 0 (by simp) p K r L = (p, K) := by
  apply Prod.ext
  · apply PMF.ext
    intro x
    simp [mixtureModel, mixturePriorMass]
  · funext x
    change mixtureChannel 0 p r K L x = K x
    by_cases hD : mixturePriorMass 0 p r x = 0
    · exact mixtureChannel_of_zero 0 p r K L x hD
    · apply PMF.ext
      intro obs
      rw [mixtureChannel_apply_of_nonzero 0 p r K L x hD]
      have hp : p x ≠ 0 := by
        intro hp
        apply hD
        simp [mixturePriorMass, hp]
      change (((1 - 0 : NNReal) : ENNReal) * p x * K x obs +
          (0 : ENNReal) * r x * L x obs) / mixturePriorMass 0 p r x = K x obs
      simpa [mixturePriorMass, mul_comm] using
        (ENNReal.mul_div_cancel_right (a := K x obs) (b := p x) hp (p.apply_ne_top x))

/-- Вес конечного удержанного семейства: базлайн — нуль и типичные строго внутренние точки; метки
`some` нет при `n = 0`. -/
noncomputable def mixtureGridWeight {n : ℕ} : Option (Fin n) → NNReal
  | none => 0
  | some k => ((k.1 + 1 : ℕ) : NNReal) / ((n + 2 : ℕ) : NNReal)

theorem mixtureGridWeight_le_one {n : ℕ} (a : Option (Fin n)) :
    mixtureGridWeight a ≤ 1 := by
  cases a with
  | none => simp [mixtureGridWeight]
  | some k =>
      simp only [mixtureGridWeight]
      apply (div_le_one (by positivity)).2
      norm_cast
      omega

theorem mixtureGridWeight_lt_one {n : ℕ} (a : Option (Fin n)) :
    mixtureGridWeight a < 1 := by
  cases a with
  | none => simp [mixtureGridWeight]
  | some k =>
      simp only [mixtureGridWeight]
      apply (div_lt_one (by positivity)).2
      norm_cast
      have hk := k.isLt
      omega

theorem mixtureGridWeight_some_pos {n : ℕ} (k : Fin n) :
    0 < mixtureGridWeight (some k) := by
  simp only [mixtureGridWeight]
  positivity

theorem mixtureGrid_card (n : ℕ) : Fintype.card (Option (Fin n)) = n + 1 := by
  simp

private structure MixtureState {n : ℕ} {I X Y : Type} [Fintype X]
    (y : I → Y) where
  label : Option (Fin n)
  model : I → PMF X × (X → PMF Y)
  positive : ∀ i, 0 < observationEvidence (model i).1 (model i).2 (y i)

private noncomputable def mixtureFamily {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (m : I → PMF X × (X → PMF Y))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y)) :
    Option (Fin n) → I → PMF X × (X → PMF Y) := fun a i =>
  mixtureModel (mixtureGridWeight a) (mixtureGridWeight_le_one a)
    (m i).1 (m i).2 (aux a i).1 (aux a i).2

private theorem mixtureFamily_positive {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (m : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (m i).1 (m i).2 (y i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y)) (a : Option (Fin n))
    (i : I) :
    0 < observationEvidence (mixtureFamily m aux a i).1
      (mixtureFamily m aux a i).2 (y i) := by
  exact mixtureModel_evidence_pos (mixtureGridWeight a)
    (mixtureGridWeight_lt_one a) (m i).1 (m i).2 (aux a i).1 (aux a i).2
    (y i) (hold i)

private theorem mixtureFamily_support {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (m : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (m i).1 (m i).2 (y i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y)) (a : Option (Fin n))
    (i : I) :
    (posterior (m i).1 (m i).2 (y i) (hold i)).support ⊆
      (posterior (mixtureFamily m aux a i).1 (mixtureFamily m aux a i).2 (y i)
        (mixtureFamily_positive y m hold aux a i)).support := by
  exact mixtureModel_posterior_support (mixtureGridWeight a)
    (mixtureGridWeight_lt_one a) (m i).1 (m i).2 (aux a i).1 (aux a i).2
    (y i) (hold i)

private noncomputable def mixtureStateStep {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (s : MixtureState (n := n) (X := X) y)
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y)) : MixtureState (n := n) (X := X) y :=
  let q : I → PMF X := fun i => posterior (s.model i).1 (s.model i).2 (y i) (s.positive i)
  let F := mixtureFamily s.model aux
  let hE : ∀ a i, 0 < observationEvidence (F a i).1 (F a i).2 (y i) :=
    mixtureFamily_positive y s.model s.positive aux
  let hS : ∀ a i, (q i).support ⊆
      (posterior (F a i).1 (F a i).2 (y i) (hE a i)).support :=
    mixtureFamily_support y s.model s.positive aux
  let a := batchMStep q y F
  { label := a
    model := F a
    positive := (batchMStep_spec q y F hE hS).1.1 }

private noncomputable def mixtureState {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) :
    ℕ → MixtureState (n := n) (X := X) y
  | 0 => ⟨none, initial, initialPositive⟩
  | t + 1 => mixtureStateStep y (mixtureState y initial initialPositive seed t) (seed t)

/-- Фактическая модель, несомая состоянием с положительным свидетельством. -/
noncomputable def mixtureTrajectoryModel {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) (t : ℕ) :
    I → PMF X × (X → PMF Y) :=
  (mixtureState y initial initialPositive seed t).model

/-- Банк нуль — это неизменённая начальная модель; банк `t+1` строится из фактической модели
текущего состояния и затравки `t`. -/
noncomputable def mixtureTrajectoryBank {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) :
    ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)
  | 0 => fun _ => initial
  | t + 1 => mixtureFamily (mixtureTrajectoryModel y initial initialPositive seed t) (seed t)

/-- Положительное свидетельство наблюдения фактической модели зависимого состояния. -/
theorem mixtureTrajectory_evidence {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y))
    (t : ℕ) (i : I) :
    0 < observationEvidence (mixtureTrajectoryModel y initial initialPositive seed t i).1
      (mixtureTrajectoryModel y initial initialPositive seed t i).2 (y i) := by
  exact (mixtureState y initial initialPositive seed t).positive i

private theorem mixtureTrajectoryBank_evidence {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) :
    ∀ t a i, 0 < observationEvidence
      (mixtureTrajectoryBank y initial initialPositive seed t a i).1
      (mixtureTrajectoryBank y initial initialPositive seed t a i).2 (y i) := by
  intro t
  cases t with
  | zero => exact fun _ i => initialPositive i
  | succ t =>
      exact mixtureFamily_positive y (mixtureTrajectoryModel y initial initialPositive seed t)
        (mixtureTrajectory_evidence y initial initialPositive seed t) (seed t)

/-- Поточечное уравнение перехода для фактического банка траектории. -/
theorem mixtureTrajectoryBank_succ {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y))
    (t : ℕ) (a : Option (Fin n)) (i : I) :
    mixtureTrajectoryBank y initial initialPositive seed (t + 1) a i =
      mixtureModel (mixtureGridWeight a) (mixtureGridWeight_le_one a)
        (mixtureTrajectoryModel y initial initialPositive seed t i).1
        (mixtureTrajectoryModel y initial initialPositive seed t i).2
        (seed t a i).1 (seed t a i).2 := by
  rfl

private noncomputable def mixtureCanonicalPath {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) : ℕ → Option (Fin n) :=
  changingEMPath y (mixtureTrajectoryBank y initial initialPositive seed)
    (mixtureTrajectoryBank_evidence y initial initialPositive seed) none

private theorem mixtureTrajectory_replay {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) (t : ℕ) :
    (mixtureCanonicalPath y initial initialPositive seed t,
      mixtureTrajectoryBank y initial initialPositive seed t
        (mixtureCanonicalPath y initial initialPositive seed t)) =
      ((mixtureState y initial initialPositive seed t).label,
        (mixtureState y initial initialPositive seed t).model) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      let s := mixtureState y initial initialPositive seed t
      let F := mixtureFamily s.model (seed t)
      let q : I → PMF X := fun i => posterior (s.model i).1 (s.model i).2 (y i) (s.positive i)
      have hmodel : mixtureTrajectoryBank y initial initialPositive seed t
          (mixtureCanonicalPath y initial initialPositive seed t) = s.model := congrArg Prod.snd ih
      let qB : I → PMF X := fun i => posterior
          (mixtureTrajectoryBank y initial initialPositive seed t
            (mixtureCanonicalPath y initial initialPositive seed t) i).1
          (mixtureTrajectoryBank y initial initialPositive seed t
            (mixtureCanonicalPath y initial initialPositive seed t) i).2 (y i)
          (mixtureTrajectoryBank_evidence y initial initialPositive seed t
            (mixtureCanonicalPath y initial initialPositive seed t) i)
      have hq : qB = q := by
        dsimp only [qB]
        funext i
        exact posterior_congr_of_model_eq _ _ _ _ _ (congrFun hmodel i)
      change (batchMStep qB y F, F (batchMStep qB y F)) =
        (batchMStep q y F, F (batchMStep q y F))
      rw [hq]

/-- Модель, выбранная каноническим путём с меняющимся банком, — в точности модель, несомая зависимым
состоянием, при том же индексе времени. -/
theorem mixtureTrajectory_selected_model {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) (t : ℕ) :
    mixtureTrajectoryBank y initial initialPositive seed t
        (mixtureCanonicalPath y initial initialPositive seed t) =
      mixtureTrajectoryModel y initial initialPositive seed t := by
  exact congrArg Prod.snd (mixtureTrajectory_replay y initial initialPositive seed t)

private theorem mixtureTrajectory_keep {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) (t : ℕ) :
    mixtureTrajectoryBank y initial initialPositive seed (t + 1) none =
      mixtureTrajectoryBank y initial initialPositive seed t
        (mixtureCanonicalPath y initial initialPositive seed t) := by
  calc
    _ = mixtureTrajectoryModel y initial initialPositive seed t := by
      funext i
      exact mixtureModel_zero _ _ _ _
    _ = _ := (mixtureTrajectory_selected_model y initial initialPositive seed t).symm

private theorem mixtureTrajectory_close {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) (t : ℕ)
    (d : Option (Fin n)) (i : I) :
    (posterior
      (mixtureTrajectoryBank y initial initialPositive seed t
        (mixtureCanonicalPath y initial initialPositive seed t) i).1
      (mixtureTrajectoryBank y initial initialPositive seed t
        (mixtureCanonicalPath y initial initialPositive seed t) i).2 (y i)
      (mixtureTrajectoryBank_evidence y initial initialPositive seed t
        (mixtureCanonicalPath y initial initialPositive seed t) i)).support ⊆
    (posterior (mixtureTrajectoryBank y initial initialPositive seed (t + 1) d i).1
      (mixtureTrajectoryBank y initial initialPositive seed (t + 1) d i).2 (y i)
      (mixtureTrajectoryBank_evidence y initial initialPositive seed (t + 1) d i)).support := by
  let s := mixtureState y initial initialPositive seed t
  have hmodel : mixtureTrajectoryBank y initial initialPositive seed t
      (mixtureCanonicalPath y initial initialPositive seed t) = s.model :=
    mixtureTrajectory_selected_model y initial initialPositive seed t
  have hp := posterior_congr_of_model_eq _ _ (y i)
    (mixtureTrajectoryBank_evidence y initial initialPositive seed t
      (mixtureCanonicalPath y initial initialPositive seed t) i) (s.positive i)
    (congrFun hmodel i)
  rw [hp]
  exact mixtureFamily_support y s.model s.positive (seed t) d i

/-- Настоящая интеграция: удержанные целые модели и замкнутость носителя апостериорного
распределения делают фактический NLL канонического пути антитонным. -/
theorem mixtureTrajectory_nll_antitone {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (y : I → Y) (initial : I → PMF X × (X → PMF Y))
    (initialPositive : ∀ i, 0 < observationEvidence (initial i).1 (initial i).2 (y i))
    (seed : ℕ → Option (Fin n) → I → PMF X × (X → PMF Y)) :
    Antitone (changingEMPathNLL y (mixtureTrajectoryBank y initial initialPositive seed)
      (mixtureTrajectoryBank_evidence y initial initialPositive seed) none) := by
  exact changingEMPath_nll_antitone y (mixtureTrajectoryBank y initial initialPositive seed)
    (mixtureTrajectoryBank_evidence y initial initialPositive seed) none (fun _ => none)
    (mixtureTrajectory_keep y initial initialPositive seed)
    (mixtureTrajectory_close y initial initialPositive seed)

end Hagi.Contracts.MixtureEMTrajectory


/-! Канонические траектории обобщённого EM с конечным замкнутым семейством и заново вычисленными
точными текущими апостериорными распределениями. Аддитивный NLL наблюдений неотрицателен и
невозрастает, в конце концов постоянен, и его исторический инфимум достигается. Для фиксированного
семейства кандидатов и наблюдений нулевое падение NLL влечёт равенство обновлённых апостериорных
распределений и равенство следующего канонически выбранного индекса. Не утверждается ни совместная
независимость, ни глобальный оптимум правдоподобия, ни сходимость непрерывных параметров, ни
устойчивость модели при смене семейства, ни объём вычислений.

-/


set_option relaxedAutoImplicit false

open Hagi.Prelude
open Hagi.Probability
open Hagi.Probability.FiniteBayes
open Hagi.Probability.FiniteLogScore
open Hagi.Probability.FiniteEM
open Hagi.Probability.FiniteMultiEM
open Filter Topology
open scoped BigOperators ENNReal

namespace Hagi.Contracts.FiniteEMTrajectory

private noncomputable def currentPosterior {A I X Y : Type} [Fintype X]
    (y : I → Y) (c : A → I → PMF X × (X → PMF Y))
    (hE : ∀ a i, 0 < observationEvidence (c a i).1 (c a i).2 (y i))
    (a : A) : I → PMF X :=
  fun i => posterior (c a i).1 (c a i).2 (y i) (hE a i)

section
variable {A I X Y : Type} [Fintype A] [Nonempty A] [Fintype I] [Fintype X]
variable (y : I → Y) (c : A → I → PMF X × (X → PMF Y))
variable (hE : ∀ a i, 0 < observationEvidence (c a i).1 (c a i).2 (y i))
variable (hClose : ∀ base candidate i,
  (posterior (c base i).1 (c base i).2 (y i) (hE base i)).support ⊆
  (posterior (c candidate i).1 (c candidate i).2 (y i) (hE candidate i)).support)
variable (a₀ : A)

/-- Рекурсивный выбор глобального кандидата по заново вычисленному апостериорному распределению. -/
noncomputable def finiteEMPath (y : I → Y)
    (c : A → I → PMF X × (X → PMF Y))
    (hE : ∀ a i, 0 < observationEvidence (c a i).1 (c a i).2 (y i))
    (a₀ : A) : ℕ → A
  | 0 => a₀
  | n + 1 => batchMStep
      (currentPosterior y c hE (finiteEMPath y c hE a₀ n)) y c

/-- Аддитивное отрицательное логарифмическое свидетельство наблюдения на глобальном кандидате. -/
noncomputable def finiteEMPathNLL (n : ℕ) : ℝ :=
  ∑ i, -Real.log (observationEvidence
    (c (finiteEMPath y c hE a₀ n) i).1
    (c (finiteEMPath y c hE a₀ n) i).2 (y i)).toReal

/-- Аддитивный NLL наблюдений выбранного пути неотрицателен. -/
theorem finiteEMPath_nll_nonneg (n : ℕ) :
    0 ≤ finiteEMPathNLL y c hE a₀ n := by
  exact total_negativeLogEvidence_nonneg
    (c (finiteEMPath y c hE a₀ n)) y

include hClose in
/-- Замкнутость носителя делает NLL канонического выбранного пути невозрастающим. -/
theorem finiteEMPath_nll_antitone :
    Antitone (finiteEMPathNLL y c hE a₀) := by
  apply antitone_nat_of_succ_le
  intro n
  simpa only [finiteEMPath, finiteEMPathNLL, currentPosterior] using
    (current_totalNegativeLogEvidence_le_batchMStep
      (currentPosterior y c hE (finiteEMPath y c hE a₀ n)) y c hE
      (fun d i => hClose (finiteEMPath y c hE a₀ n) d i)
      (finiteEMPath y c hE a₀ n) (fun _ => rfl))

private theorem finiteEMPath_range_finite :
    (Set.range (finiteEMPathNLL y c hE a₀)).Finite := by
  let V : A → ℝ := fun a => ∑ i, -Real.log
    (observationEvidence (c a i).1 (c a i).2 (y i)).toReal
  apply (Set.finite_range V).subset
  rintro z ⟨n, rfl⟩
  exact ⟨finiteEMPath y c hE a₀ n, rfl⟩

private theorem eventually_constant_of_antitone_finite_range
    (E : ℕ → ℝ) (hanti : Antitone E) (hfinite : (Set.range E).Finite) :
    ∃ N, ∀ t ≥ N, E t = E N := by
  obtain ⟨z, ⟨N, hN⟩, hmin⟩ :=
    Set.exists_min_image (Set.range E) id hfinite (Set.range_nonempty E)
  subst z
  refine ⟨N, ?_⟩
  intro t ht
  exact le_antisymm (hanti ht) (hmin (E t) (Set.mem_range_self t))

end


section
variable {A I X Y : Type} [Fintype A] [Nonempty A] [Fintype I] [Fintype X]
variable (y : I → Y) (c : A → I → PMF X × (X → PMF Y))
variable (hE : ∀ a i, 0 < observationEvidence (c a i).1 (c a i).2 (y i))
variable (hClose : ∀ base candidate i,
  (posterior (c base i).1 (c base i).2 (y i) (hE base i)).support ⊆
  (posterior (c candidate i).1 (c candidate i).2 (y i) (hE candidate i)).support)
variable (a₀ : A)

include hClose

/-- Плоский шаг NLL фиксирует следующий выбор равенством апостериорных распределений. -/
theorem finiteEMPath_succ_eq_of_nll_eq (n : ℕ)
    (hflat : finiteEMPathNLL y c hE a₀ (n + 1) = finiteEMPathNLL y c hE a₀ n) :
    finiteEMPath y c hE a₀ (n + 2) = finiteEMPath y c hE a₀ (n + 1) := by
  let a := finiteEMPath y c hE a₀ n
  let q := currentPosterior y c hE a
  let b := batchMStep q y c
  have hS : ∀ d i, (q i).support ⊆
      (posterior (c d i).1 (c d i).2 (y i) (hE d i)).support :=
    fun d i => hClose a d i
  have hM : 0 ≤
      (∑ i, ceDef (fromPMF (q i)) (jointMass (c a i).1 (c a i).2 (y i))) -
      ∑ i, ceDef (fromPMF (q i)) (jointMass (c b i).1 (c b i).2 (y i)) := by
    exact sub_nonneg.mpr ((batchMStep_spec q y c hE hS).2 a)
  have hKL : ∀ i, 0 ≤ klDef (fromPMF (q i))
      (fromPMF (posterior (c b i).1 (c b i).2 (y i) (hE b i))) :=
    fun i => fromPMF_kl_nonneg _ _ (hClose a b i)
  have hnflat :
      (∑ i, ((-Real.log (observationEvidence (c a i).1 (c a i).2 (y i)).toReal) -
        (-Real.log (observationEvidence (c b i).1 (c b i).2 (y i)).toReal))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have ha : finiteEMPathNLL y c hE a₀ n =
        ∑ i, -Real.log (observationEvidence (c a i).1 (c a i).2 (y i)).toReal := rfl
    rw [← show finiteEMPathNLL y c hE a₀ (n + 1) =
        ∑ i, -Real.log (observationEvidence (c b i).1 (c b i).2 (y i)).toReal by
      rfl]
    rw [← ha, hflat, sub_self]
  have hdrop := total_negativeLogEvidence_drop_eq
    (c a) (c b) y (hE a) (hE b) (fun i => hClose a b i)
  rw [hnflat] at hdrop
  have hKLsum_nonneg : 0 ≤ ∑ i, klDef (fromPMF (q i))
      (fromPMF (posterior (c b i).1 (c b i).2 (y i) (hE b i))) :=
    Finset.sum_nonneg (fun i _ => hKL i)
  have hKLsum : (∑ i, klDef (fromPMF (q i))
      (fromPMF (posterior (c b i).1 (c b i).2 (y i) (hE b i)))) = 0 := by
    dsimp only [q, currentPosterior] at hM hKLsum_nonneg ⊢
    exact le_antisymm (by linarith) hKLsum_nonneg
  have hKLzero : ∀ i, klDef (fromPMF (q i))
      (fromPMF (posterior (c b i).1 (c b i).2 (y i) (hE b i))) = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hKL j)).mp hKLsum i (Finset.mem_univ i)
  have hposterior : ∀ i, posterior (c b i).1 (c b i).2 (y i) (hE b i) =
      posterior (c a i).1 (c a i).2 (y i) (hE a i) := by
    intro i
    exact (fromPMF_kl_eq_zero_iff (q i)
      (posterior (c b i).1 (c b i).2 (y i) (hE b i))
      (hClose a b i)).mp (hKLzero i)
  have hq : currentPosterior y c hE b = currentPosterior y c hE a :=
    funext hposterior
  change batchMStep (currentPosterior y c hE b) y c =
    batchMStep (currentPosterior y c hE a) y c
  exact congrArg (fun r => batchMStep r y c) hq

/-- Путь канонически выбранного индекса для фиксированного семейства в конце концов постоянен. -/
theorem finiteEMPath_eventually_constant :
    ∃ N, ∀ n ≥ N, finiteEMPath y c hE a₀ n = finiteEMPath y c hE a₀ N := by
  obtain ⟨N, hN⟩ := eventually_constant_of_antitone_finite_range
    (finiteEMPathNLL y c hE a₀) (finiteEMPath_nll_antitone y c hE hClose a₀)
    (finiteEMPath_range_finite y c hE a₀)
  refine ⟨N + 1, ?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      have hflat : finiteEMPathNLL y c hE a₀ ((m - 1) + 1) =
          finiteEMPathNLL y c hE a₀ (m - 1) := by
        calc
          _ = finiteEMPathNLL y c hE a₀ N := hN ((m - 1) + 1) (by omega)
          _ = _ := (hN (m - 1) (by omega)).symm
      have hstep := finiteEMPath_succ_eq_of_nll_eq
        y c hE hClose a₀ (m - 1) hflat
      rw [show (m - 1) + 2 = m + 1 by omega,
        show (m - 1) + 1 = m by omega] at hstep
      exact hstep.trans ih

/-- Антитонный NLL выбранного пути на конечном множестве в конце концов постоянен. -/
theorem finiteEMPath_nll_eventually_constant :
    ∃ N, ∀ n ≥ N, finiteEMPathNLL y c hE a₀ n = finiteEMPathNLL y c hE a₀ N :=
  eventually_constant_of_antitone_finite_range
    (finiteEMPathNLL y c hE a₀) (finiteEMPath_nll_antitone y c hE hClose a₀)
    (finiteEMPath_range_finite y c hE a₀)

/-- Неотрицательный антитонный NLL пути сходится к своему историческому инфимуму. -/
theorem finiteEMPath_nll_tendsto_ciInf :
    Filter.Tendsto (finiteEMPathNLL y c hE a₀) Filter.atTop
      (nhds (⨅ n, finiteEMPathNLL y c hE a₀ n)) :=
  Hagi.Contracts.ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg
    (finiteEMPathNLL y c hE a₀) (finiteEMPath_nll_antitone y c hE hClose a₀)
    (finiteEMPath_nll_nonneg y c hE a₀)

/-- Исторический инфимум пути достигается на некотором выбранном индексе. -/
theorem finiteEMPath_nll_ciInf_attainment :
    ∃ N, finiteEMPathNLL y c hE a₀ N = ⨅ n, finiteEMPathNLL y c hE a₀ n := by
  obtain ⟨N, hN⟩ := finiteEMPath_nll_eventually_constant y c hE hClose a₀
  refine ⟨N, le_antisymm ?_ ?_⟩
  · apply le_ciInf
    intro t
    rcases le_total N t with ht | ht
    · rw [hN t ht]
    · exact (finiteEMPath_nll_antitone y c hE hClose a₀) ht
  · apply ciInf_le
    refine ⟨0, ?_⟩
    rintro z ⟨t, rfl⟩
    exact finiteEMPath_nll_nonneg y c hE a₀ t

end


end Hagi.Contracts.FiniteEMTrajectory

/-! # Факторизованный конечный выбор по complete-CE среди удержанных смесей

Для каждого юнита выбирается одна метка удержанной смеси путём минимизации полной перекрёстной
энтропии на точном текущем апостериорном распределении по конечной сетке `Option (Fin n)`.
Независимые скалярные целевые функции оценивают снизу каждый вектор меток, совпадают с целевой
функцией фактического вектора `batchMStep` и влекут невозрастание суммарного NLL наблюдений
относительно текущей модели. Прозрачные мощности таблицы ячеек и векторной области считают лишь
абстрактных кандидатов, а не следы вычислений, время исполнения или вычислительные ресурсы.

-/


set_option relaxedAutoImplicit false

open Hagi.Prelude
open Hagi.Probability
open Hagi.Probability.FiniteBayes
open Hagi.Probability.FiniteLogScore
open Hagi.Probability.FiniteEM
open Hagi.Probability.FiniteMultiEM
open Hagi.Contracts.MixtureEMTrajectory
open scoped BigOperators ENNReal

namespace Hagi.Contracts.FactorizedMixtureEM

/-- Точное апостериорное распределение текущей модели юнита на его фиксированном наблюдении. -/
noncomputable def mixtureCurrentPosterior {I X Y : Type} [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i)) (i : I) :
    PMF X :=
  posterior (old i).1 (old i).2 (obs i) (hold i)

/-- Банк удержанных категориальных смесей, индексированный векторами. Вспомогательные пары
априорного распределения/канала могут произвольно зависеть и от метки, и от юнита. -/
noncomputable def mixtureVectorBank {n : ℕ} {I X Y : Type} [Fintype X]
    (old : I → PMF X × (X → PMF Y))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y))
    (a : I → Option (Fin n)) : I → PMF X × (X → PMF Y) := fun i =>
  mixtureModel (mixtureGridWeight (a i)) (mixtureGridWeight_le_one (a i))
    (old i).1 (old i).2 (aux (a i) i).1 (aux (a i) i).2

/-- Полная CE на одном юните и одной метке по точному текущему апостериорному распределению и сырой
совместной массе соответствующей одноюнитной удержанной смеси. -/
noncomputable def mixtureUnitScore {n : ℕ} {I X Y : Type} [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y)) :
    (Σ _ : I, Option (Fin n)) → ℝ := fun j =>
  ceDef (fromPMF (mixtureCurrentPosterior obs old hold j.1))
    (jointMass (mixtureVectorBank old aux (fun _ => j.2) j.1).1
      (mixtureVectorBank old aux (fun _ => j.2) j.1).2 (obs j.1))

/-- Существующий конечный `mStep`, независимо на каждом юните и по полной одноюнитной сетке меток.
-/
noncomputable def factorizedMixtureLabels {n : ℕ} {I X Y : Type} [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y)) :
    I → Option (Fin n) := fun i =>
  mStep (mixtureCurrentPosterior obs old hold i) (obs i)
    (fun a => mixtureVectorBank old aux (fun _ => a) i)

/-- Каждый вектор удержанных смесей имеет положительное свидетельство наблюдения; требуется лишь
положительность старого свидетельства. -/
theorem mixtureVectorBank_evidence_pos {n : ℕ} {I X Y : Type} [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y))
    (a : I → Option (Fin n)) (i : I) :
    0 < observationEvidence (mixtureVectorBank old aux a i).1
      (mixtureVectorBank old aux a i).2 (obs i) := by
  exact mixtureModel_evidence_pos (mixtureGridWeight (a i))
    (mixtureGridWeight_lt_one (a i)) (old i).1 (old i).2
    (aux (a i) i).1 (aux (a i) i).2 (obs i) (hold i)

/-- Каждый вектор-кандидат сохраняет носитель точного старого апостериорного распределения. -/
theorem mixtureVectorBank_posterior_support {n : ℕ} {I X Y : Type} [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y))
    (a : I → Option (Fin n)) (i : I) :
    (mixtureCurrentPosterior obs old hold i).support ⊆
      (posterior (mixtureVectorBank old aux a i).1
        (mixtureVectorBank old aux a i).2 (obs i)
        (mixtureVectorBank_evidence_pos obs old hold aux a i)).support := by
  exact mixtureModel_posterior_support (mixtureGridWeight (a i))
    (mixtureGridWeight_lt_one (a i)) (old i).1 (old i).2
    (aux (a i) i).1 (aux (a i) i).2 (obs i) (hold i)

/-- Выбранная метка минимизирует скалярную полную CE на каждом юните. -/
theorem factorizedMixtureLabels_score_le {n : ℕ} {I X Y : Type} [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y))
    (i : I) (a : Option (Fin n)) :
    mixtureUnitScore obs old hold aux
        ⟨i, factorizedMixtureLabels obs old hold aux i⟩ ≤
      mixtureUnitScore obs old hold aux ⟨i, a⟩ := by
  let c : Option (Fin n) → PMF X × (X → PMF Y) :=
    fun b => mixtureVectorBank old aux (fun _ => b) i
  have hE : ∀ b, 0 < observationEvidence (c b).1 (c b).2 (obs i) := by
    intro b
    exact mixtureVectorBank_evidence_pos obs old hold aux (fun _ => b) i
  have hS : ∀ b, (mixtureCurrentPosterior obs old hold i).support ⊆
      (posterior (c b).1 (c b).2 (obs i) (hE b)).support := by
    intro b
    exact mixtureVectorBank_posterior_support obs old hold aux (fun _ => b) i
  exact (mStep_spec (mixtureCurrentPosterior obs old hold i) (obs i) c hE hS).2 a

/-- Независимые выборы минимизируют сумму по полной декартовой векторной области, включая настоящую
пустую сумму, когда тип юнитов пуст. -/
theorem factorizedMixture_total_le {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y))
    (alternative : I → Option (Fin n)) :
    (∑ i, mixtureUnitScore obs old hold aux
        ⟨i, factorizedMixtureLabels obs old hold aux i⟩) ≤
      ∑ i, mixtureUnitScore obs old hold aux ⟨i, alternative i⟩ := by
  apply Finset.sum_le_sum
  intro i _hi
  exact factorizedMixtureLabels_score_le obs old hold aux i (alternative i)

open Classical in
/-- Выбранная целевая функция на юнит равна целевой функции фактического глобального вектора
`batchMStep`; равенство выбранных меток или моделей не утверждается. -/
theorem factorizedMixture_eq_batchMStep_objective
    {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y)) :
    (∑ i, mixtureUnitScore obs old hold aux
        ⟨i, factorizedMixtureLabels obs old hold aux i⟩) =
      ∑ i, ceDef (fromPMF (mixtureCurrentPosterior obs old hold i))
        (jointMass
          (mixtureVectorBank old aux
            (batchMStep (mixtureCurrentPosterior obs old hold) obs
              (mixtureVectorBank old aux)) i).1
          (mixtureVectorBank old aux
            (batchMStep (mixtureCurrentPosterior obs old hold) obs
              (mixtureVectorBank old aux)) i).2 (obs i)) := by
  let q := mixtureCurrentPosterior obs old hold
  let c := mixtureVectorBank old aux
  have hE : ∀ a i, 0 < observationEvidence (c a i).1 (c a i).2 (obs i) := by
    intro a i
    exact mixtureVectorBank_evidence_pos obs old hold aux a i
  have hS : ∀ a i, (q i).support ⊆
      (posterior (c a i).1 (c a i).2 (obs i) (hE a i)).support := by
    intro a i
    exact mixtureVectorBank_posterior_support obs old hold aux a i
  apply le_antisymm
  · exact factorizedMixture_total_le obs old hold aux (batchMStep q obs c)
  · exact (batchMStep_spec q obs c hE hS).2
      (factorizedMixtureLabels obs old hold aux)

/-- Факторизованная сумма ограничена каждым диагональным значением счёта с общей меткой. -/
theorem factorizedMixture_shared_le {n : ℕ} {I X Y : Type} [Fintype I] [Fintype X]
    (obs : I → Y) (old : I → PMF X × (X → PMF Y))
    (hold : ∀ i, 0 < observationEvidence (old i).1 (old i).2 (obs i))
    (aux : Option (Fin n) → I → PMF X × (X → PMF Y))
    (a : Option (Fin n)) :
    (∑ i, mixtureUnitScore obs old hold aux
        ⟨i, factorizedMixtureLabels obs old hold aux i⟩) ≤
      ∑ i, mixtureUnitScore obs old hold aux ⟨i, a⟩ := by
  exact factorizedMixture_total_le obs old hold aux (fun _ => a)

/-- Прозрачная мощность скалярной таблицы юнит/метка. -/
theorem mixtureUnitQuery_card {I : Type} [Fintype I] (n : ℕ) :
    Fintype.card (Σ _ : I, Option (Fin n)) = Fintype.card I * (n + 1) := by
  classical
  simp only [Fintype.card_sigma, mixtureGrid_card]
  simp

open Classical in
/-- Прозрачная мощность полной области кандидатов с векторными метками. -/
theorem mixtureVectorCandidate_card {I : Type} [Fintype I] (n : ℕ) :
    Fintype.card (I → Option (Fin n)) = (n + 1) ^ Fintype.card I := by
  simp only [Fintype.card_fun, mixtureGrid_card]

end Hagi.Contracts.FactorizedMixtureEM
