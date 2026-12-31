/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Probability.GibbsCore
import Hagi.Probability.GibbsCooling
import Hagi.Probability.EntropyConvexity
import Hagi.Probability.FannesPinsker
import Hagi.Probability.ChernoffCGF
import Hagi.Probability.MomentBounds
import Hagi.Probability.Freedman
import Hagi.Probability.MirrorHedgeGibbs
import Hagi.Probability.FreedmanMarkov
import Hagi.Math.Foundations.Hoeffding
open Hagi.Math


/-!
# MWU-канон

Каноническое семейство MirrorHedge/MWU в одном файле: одношаговый
анализ потенциала MWU, оценки выбранных потерь, тождества MSE
выбранного градиента, суррогатные сертификаты.

`MirrorHedgeGibbs` — отдельный модуль; `Hagi.Optimization.MirrorHedge` —
потребитель слоя 3.
-/

/-!
# MWU-потенциал

Одношаговый анализ экспоненциальных весов, логарифм нормировочной
константы, double/sqrt-оценки.
-/

namespace Hagi.Probability


/-!
# MWU — мост к multiplicative weights

Одношаговый потенциал-анализ экспоненциальных весов
(hedge-ядро без рядов, RAG-опора: arXiv 2608.09389,
EW-regret ≤ M√(2 ln A·T)). База:
базовый зазор Гиббса (`gibbs_energy_gap_crude`). Здесь: логарифм
нормировочной константы после одного обновления
весов контролируется потерями:
ln Z' ≥ −2η·⟨ℓ⟩_w при η·ℓ ≤ 1/2.
Ключ: (1+2x)(1−x) ≥ 1 при x ≤ 1/2 ⟹
e^{−2x} ≤ 1−x (без calculus).
-/

open Finset Real

theorem mwu_potential_step {V : Type*} [Fintype V]
    [Nonempty V] (w : V → ℝ) (ℓ : V → ℝ) (η : ℝ)
    (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hℓ : ∀ v, 0 ≤ ℓ v) (hη : 0 < η)
    (hsmall : ∀ v, η * ℓ v ≤ 1/2) :
    Real.log (∑ v, w v * Real.exp (-(η * ℓ v)))
      ≥ -2 * η * (∑ v, w v * ℓ v) := by
  set L : ℝ := ∑ v, w v * ℓ v with hL
  -- per-v: 1 - ηℓ v <= exp(-(η ℓ v))
  have hper : ∀ v : V, 1 - η * ℓ v ≤ Real.exp (-(η * ℓ v)) :=
    fun v => Real.one_sub_le_exp_neg (η * ℓ v)
  -- weighted: sum w (1 - ηℓ) <= Z'
  have hsum1 : ∑ v, w v * (1 - η * ℓ v)
      ≤ ∑ v, w v * Real.exp (-(η * ℓ v)) :=
    Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hper v) (le_of_lt (hw v)))
  -- sum w (1 - ηℓ) = 1 - η L
  have hterm : ∀ v : V, w v * (1 - η * ℓ v)
      = w v - w v * (η * ℓ v) := fun v => by ring
  have hsplit : ∑ v, w v * (1 - η * ℓ v)
      = ∑ v, w v - ∑ v, w v * (η * ℓ v) := by
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_sub_distrib]
  have hmul : ∑ v, w v * (η * ℓ v) = η * L := by
    rw [hL, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [hw1] at hsplit
  rw [hsplit, hmul] at hsum1
  -- x := η L in [0, 1/2]
  have hLnn : (0:ℝ) ≤ L :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (hw v)) (hℓ v))
  have hx : (0:ℝ) ≤ η * L := mul_nonneg (le_of_lt hη) hLnn
  have hxle : η * L ≤ 1/2 := by
    -- η L = Σ w (η ℓ) <= Σ w (1/2) = 1/2
    have hterm2 : ∀ v : V, w v * (η * ℓ v) ≤ w v * (1/2) :=
      fun v => mul_le_mul_of_nonneg_left (hsmall v) (le_of_lt (hw v))
    calc η * L = ∑ v, w v * (η * ℓ v) := hmul.symm
      _ ≤ ∑ v, w v * (1/2) := Finset.sum_le_sum (fun v _ => hterm2 v)
      _ = 1/2 := by
          rw [Finset.sum_congr rfl (fun v _ => mul_comm (w v) ((1:ℝ)/2)),
            ← Finset.mul_sum, hw1, mul_one]
  -- exp(-2x) <= 1 - x for x in [0, 1/2]
  have he2 : Real.exp (-(2*(η*L))) ≤ 1 - η*L := by
    have h1 := Real.add_one_le_exp (2*(η*L))
    have hmul2 : (1 + 2*(η*L)) * (1 - η*L) ≥ 1 := by
      have hxs : (η*L)^2 ≤ (η*L)/2 := by nlinarith [hxle, hx]
      nlinarith [hxs, hx]
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (exp_pos (2*(η*L)))).mpr
      (by nlinarith [h1, hmul2,
        mul_nonneg (exp_pos (2*(η*L))).le (show (0:ℝ) ≤ 1 - η*L by linarith)])
  -- log chain
  have hlog := Real.log_le_log (exp_pos (-(2*(η*L)))) (le_trans he2 hsum1)
  rw [Real.log_exp] at hlog
  linarith

/-- **Нижняя грань потенциала **: ln Z' ≤ −η·ℓ_min — вклад
   минимизатора потерь доминирует: e^{−ηℓ_v} ≤ e^{−ηℓ_min} почленно ⟹ Z' ≤
   e^{−ηℓ_min}. Вместе с верхней гранью потенциала: −η·ℓ_min ≤ −ln Z' ≤ 2η·⟨ℓ⟩_w —
   потенциал зажат с обеих сторон. -/
theorem mwu_potential_lower {V : Type*} [Fintype V]
    [Nonempty V] (w : V → ℝ) (ℓ : V → ℝ) (η : ℝ)
    (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hη : 0 < η) :
    ∃ vmin : V, Real.log (∑ v, w v * Real.exp (-(η * ℓ v)))
      ≤ -(η * ℓ vmin) := by
  obtain ⟨vmin, hvmin⟩ : ∃ vmin : V, ∀ v : V, ℓ vmin ≤ ℓ v := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset V) ℓ
      Finset.univ_nonempty
    exact ⟨a, fun v => ha v (Finset.mem_univ v)⟩
  refine ⟨vmin, ?_⟩
  -- для каждого v: exp(-(η ℓ v)) <= exp(-(η ℓ vmin))
  have hper : ∀ v : V, Real.exp (-(η * ℓ v)) ≤ Real.exp (-(η * ℓ vmin)) := by
    intro v
    apply Real.exp_le_exp.mpr
    have h1 : ℓ vmin ≤ ℓ v := hvmin v
    have h2 : -(η * ℓ v) ≤ -(η * ℓ vmin) := by
      have : η * ℓ vmin ≤ η * ℓ v :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hη)
      linarith
    exact h2
  -- граница взвешенной суммы
  have hsum : ∑ v, w v * Real.exp (-(η * ℓ v))
      ≤ ∑ v, w v * Real.exp (-(η * ℓ vmin)) :=
    Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hper v) (le_of_lt (hw v)))
  -- = exp(...) * sum w = exp(...)
  have hsplit : ∑ v, w v * Real.exp (-(η * ℓ vmin))
      = Real.exp (-(η * ℓ vmin)) * ∑ v, w v := by
    rw [Finset.sum_congr rfl (fun v _ => mul_comm (w v) (Real.exp (-(η * ℓ vmin)))),
      Finset.mul_sum]
  rw [hw1, mul_one] at hsplit
  rw [hsplit] at hsum
  -- log mono
  have hZpos : (0:ℝ) < ∑ v, w v * Real.exp (-(η * ℓ v)) :=
    Finset.sum_pos (fun v _ => mul_pos (hw v) (exp_pos _))
      ⟨vmin, Finset.mem_univ _⟩
  have hlog := Real.log_le_log hZpos hsum
  rwa [Real.log_exp] at hlog

/-- **Сертификат зажатия потенциала **: η·ℓ_min ≤ −ln Z' ≤ 2η·⟨ℓ⟩_w
   — одна теорема для потребителя (композиция `mwu_potential_lower` и верхней грани). Следствие: ℓ_min
   ≤ 2⟨ℓ⟩_w — одношаговая гарантия без-регретности; многошаговый телескоп
   построится на ней индукцией. -/
theorem mwu_potential_squeeze {V : Type*} [Fintype V]
    [Nonempty V] (w : V → ℝ) (ℓ : V → ℝ) (η : ℝ)
    (hw : ∀ v, 0 < w v) (hw1 : ∑ v, w v = 1)
    (hℓ : ∀ v, 0 ≤ ℓ v) (hη : 0 < η)
    (hsmall : ∀ v, η * ℓ v ≤ 1/2) :
    ∃ vmin : V, η * ℓ vmin
      ≤ -(Real.log (∑ v, w v * Real.exp (-(η * ℓ v))))
      ∧ -(Real.log (∑ v, w v * Real.exp (-(η * ℓ v))))
        ≤ 2 * η * (∑ v, w v * ℓ v) := by
  obtain ⟨vmin, hlow⟩ := mwu_potential_lower w ℓ η hw hw1 hη
  have hhigh := mwu_potential_step w ℓ η hw hw1 hℓ hη hsmall
  refine ⟨vmin, ?_, ?_⟩
  · linarith
  · linarith

/-- **MWU с uniform-стартом **: специализация на веса 1/n —
   классический hedge с равномерным начальным распределением над экспертами
   V. Кумулятивные потери ℓ := L (сумма по шагам) дают телескопический
   потенциал: η·L_min ≤ −ln W ≤ 2η·⟨L⟩_{unif}. -/
theorem mwu_uniform_squeeze {V : Type*} [Fintype V]
    [Nonempty V] (ℓ : V → ℝ) (η : ℝ)
    (hℓ : ∀ v, 0 ≤ ℓ v) (hη : 0 < η)
    (hsmall : ∀ v, η * ℓ v ≤ 1/2) :
    ∃ vmin : V, η * ℓ vmin
      ≤ -(Real.log (∑ v : V, (1/(Fintype.card V : ℝ))
          * Real.exp (-(η * ℓ v))))
      ∧ -(Real.log (∑ v : V, (1/(Fintype.card V : ℝ))
          * Real.exp (-(η * ℓ v))))
        ≤ 2 * η * (∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v) := by
  have hw : ∀ v : V, (0:ℝ) < 1/(Fintype.card V : ℝ) := by
    intro v
    apply div_pos (by norm_num)
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Classical.arbitrary V⟩)
  have hw1 : ∑ v : V, (1/(Fintype.card V : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ]
    have hn : (0:ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Classical.arbitrary V⟩)
    rw [nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hn)]
  exact mwu_potential_squeeze (fun _ => 1/(Fintype.card V : ℝ)) ℓ η hw hw1 hℓ hη hsmall

/-- **Классический ln n-член **:
−ln W ≤ ln n + η·L_min для uniform-hedge
(W ≥ (1/n)·e^{−ηL_min} через
один член суммы).
Вместе с `mwu_uniform_squeeze` (верхняя
2η-грань): полная regret-пара
для экспоненциальных
весов: ln n + ηL_min ≥ −ln W ≥ ηL_min —
запас на инициализацию ровно
ln n. -/
theorem mwu_potential_upper_uniform {V : Type*} [Fintype V]
    [Nonempty V] (ℓ : V → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ vmin : V, -(Real.log (∑ v : V, (1/(Fintype.card V : ℝ))
        * Real.exp (-(η * ℓ v))))
      ≤ Real.log (Fintype.card V : ℝ) + η * ℓ vmin := by
  obtain ⟨vmin, hvmin⟩ : ∃ vmin : V, ∀ v : V, ℓ vmin ≤ ℓ v := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset V) ℓ
      Finset.univ_nonempty
    exact ⟨a, fun v => ha v (Finset.mem_univ v)⟩
  refine ⟨vmin, ?_⟩
  have hn : (0:ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Classical.arbitrary V⟩)
  have hZpos : (0:ℝ) < ∑ v : V, (1/(Fintype.card V : ℝ))
      * Real.exp (-(η * ℓ v)) :=
    Finset.sum_pos (fun v _ => mul_pos (by positivity) (exp_pos _))
      ⟨vmin, Finset.mem_univ _⟩
  have hsingle : (1/(Fintype.card V : ℝ)) * Real.exp (-(η * ℓ vmin))
      ≤ ∑ v : V, (1/(Fintype.card V : ℝ)) * Real.exp (-(η * ℓ v)) :=
    single_le_sum (f := fun v => (1/(Fintype.card V : ℝ))
      * Real.exp (-(η * ℓ v)))
      (fun v _ => mul_nonneg (by positivity) (exp_pos _).le)
      (Finset.mem_univ vmin)
  have hpos2 : (0:ℝ) < (1/(Fintype.card V : ℝ))
      * Real.exp (-(η * ℓ vmin)) :=
    mul_pos (by positivity) (exp_pos _)
  have hlog := Real.log_le_log hpos2 hsingle
  have hsplit : Real.log ((1/(Fintype.card V : ℝ))
      * Real.exp (-(η * ℓ vmin)))
      = -(Real.log (Fintype.card V : ℝ) + η * ℓ vmin) := by
    have hne1 : (1/(Fintype.card V : ℝ)) ≠ 0 := by positivity
    have hne2 : Real.exp (-(η * ℓ vmin)) ≠ 0 := by positivity
    rw [Real.log_mul hne1 hne2, Real.log_exp,
      Real.log_div (one_ne_zero) (ne_of_gt hn), Real.log_one,
      zero_sub, neg_add_eq_sub]
    ring
  rw [hsplit] at hlog
  linarith

/-- **Телескоп MWU-весов **: ∏_{t<T} e^{−η·ℓ_t(v)} = e^{−η·∑_{t<T}
   ℓ_t(v)} (индукция, exp_add). Замкнутая форма ненормированных
   экспоненциальных весов: u_T(v) = e^{−ηL_v}. Соединяется с `mwu_uniform_squeeze`/`mwu_potential_upper_uniform` (W =
   (1/n)∑ e^{−ηL_v}) — полная многошаговая механика. -/
theorem mwu_prod_exp {V : Type*} (ℓs : ℕ → V → ℝ) (η : ℝ)
    (T : ℕ) (v : V) :
    ∏ t ∈ Finset.range T, Real.exp (-(η * ℓs t v))
      = Real.exp (-(η * ∑ t ∈ Finset.range T, ℓs t v)) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ_comm, Finset.sum_range_succ, ih,
      ← Real.exp_add]
    congr 1
    ring

/-- **Замкнутая форма разбиения **: ∑_v ∏_t e^{−ηℓ_t(v)} = ∑_v
   e^{−ηL_v} (почленная композиция `mwu_prod_exp`). Ненормированная статистика
   алгоритма — чисто Гиббс-статистика кумулятивных потерь: мост MWU ↔ Гиббс
   замыкается на уровне разбиения. -/
theorem mwu_partition_sum {V : Type*} [Fintype V] (ℓs : ℕ → V → ℝ) (η : ℝ)
    (T : ℕ) :
    ∑ v : V, ∏ t ∈ Finset.range T, Real.exp (-(η * ℓs t v))
      = ∑ v : V, Real.exp (-(η * ∑ t ∈ Finset.range T, ℓs t v)) :=
  Finset.sum_congr rfl (fun v _ => mwu_prod_exp ℓs η T v)


/-- **Гиббс = hedge при η = 1/T ** мост вертикалей:
   hedge-сертификат Гиббс-статистики: (1/T)E_min ≤ −ln((1/n)∑e^{−E/T}) ≤
   2(1/T)⟨E⟩_unif. Температура — обратный learning rate: охлаждение
   термостата = ускорение обучения. Вся MWU-механика
   автоматически переносится на термодинамику. -/
theorem gibbs_hedge_squeeze {V : Type*} [Fintype V]
    [Nonempty V] (E : V → ℝ) (T : ℝ) (hT : 0 < T)
    (hE : ∀ v, 0 ≤ E v)
    (hsmall : ∀ v, (1/T) * E v ≤ 1/2) :
    ∃ vmin : V, (1/T) * E vmin
      ≤ -(Real.log ((1/(Fintype.card V : ℝ))
          * ∑ v : V, Real.exp (-(E v)/T)))
      ∧ -(Real.log ((1/(Fintype.card V : ℝ))
          * ∑ v : V, Real.exp (-(E v)/T)))
        ≤ 2 * (1/T) * (∑ v : V, (1/(Fintype.card V : ℝ)) * E v) := by
  have hkey : ∀ v : V, Real.exp (-(E v)/T)
      = Real.exp (-((1/T) * E v)) := by
    intro v
    congr 1
    field_simp
  rw [Finset.sum_congr rfl (fun v _ => hkey v), Finset.mul_sum]
  have hη : (0:ℝ) < 1/T := by positivity
  exact mwu_uniform_squeeze E (1/T) hE hη hsmall
/-- **Двойная верхняя грань **: −ln W ≤ min(2η·⟨ℓ⟩_unif, ln n +
   η·ℓ_min) — две конкурирующие оценки в одной теореме: база для
   η-оптимизации (уравнивание двух членов даёт классический оптимальный
   learning rate). -/
theorem mwu_double_upper {V : Type*} [Fintype V]
    [Nonempty V] (ℓ : V → ℝ) (η : ℝ)
    (hℓ : ∀ v, 0 ≤ ℓ v) (hη : 0 < η)
    (hsmall : ∀ v, η * ℓ v ≤ 1/2) :
    ∃ vmin : V,
      -(Real.log ((1/(Fintype.card V : ℝ))
          * ∑ v : V, Real.exp (-(η * ℓ v))))
        ≤ 2 * η * (∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v)
      ∧ -(Real.log ((1/(Fintype.card V : ℝ))
          * ∑ v : V, Real.exp (-(η * ℓ v))))
        ≤ Real.log (Fintype.card V : ℝ) + η * ℓ vmin := by
  obtain ⟨_, _, h2⟩ := mwu_uniform_squeeze ℓ η hℓ hη hsmall
  rw [← Finset.mul_sum] at h2
  obtain ⟨vmin, h3⟩ := mwu_potential_upper_uniform ℓ η hη
  rw [← Finset.mul_sum] at h3
  exact ⟨vmin, h2, h3⟩

/-- **η-сбалансированная граница **:
−ln W ≤ 2√(η·⟨ℓ⟩·ln n) при
η·⟨ℓ⟩ ≤ ln n (равновесие
двух оценок `mwu_double_upper` через
среднее геометрическое:
f ≤ X, f ≤ Y, f ≥ 0 ⟹ f² ≤ XY;
Y ≤ 2 ln n при балансе).
Классическая структура
regret-границ MWU. -/
theorem mwu_sqrt_bound {V : Type*} [Fintype V]
    [Nonempty V] (ℓ : V → ℝ) (η : ℝ)
    (hℓ : ∀ v, 0 ≤ ℓ v) (hη : 0 < η)
    (hsmall : ∀ v, η * ℓ v ≤ 1/2)
    (hn : (0:ℝ) < Real.log (Fintype.card V : ℝ))
    (hbal : η * (∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v)
      ≤ Real.log (Fintype.card V : ℝ)) :
    -(Real.log ((1/(Fintype.card V : ℝ))
        * ∑ v : V, Real.exp (-(η * ℓ v))))
      ≤ 2 * Real.sqrt (η * (∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v)
        * Real.log (Fintype.card V : ℝ)) := by
  obtain ⟨_, h2, _⟩ := mwu_double_upper ℓ η hℓ hη hsmall
  set Lbar : ℝ := ∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v with hL
  -- explicit minimizer
  obtain ⟨v0, hv0⟩ : ∃ v0 : V, ∀ v : V, ℓ v0 ≤ ℓ v := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image
      (Finset.univ : Finset V) ℓ Finset.univ_nonempty
    exact ⟨a, fun v => ha v (Finset.mem_univ v)⟩
  have hLnn : (0:ℝ) ≤ Lbar :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) (hℓ v))
  -- прямая граница: -log W <= log n + eta * Lbar
  have hminle : ℓ v0 ≤ Lbar := by
    have hsumle : (Fintype.card V : ℝ)
        * ((1/(Fintype.card V : ℝ)) * ℓ v0)
        ≤ ∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v := by
      calc (Fintype.card V : ℝ)
          * ((1/(Fintype.card V : ℝ)) * ℓ v0)
          = ∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v0 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ v : V, (1/(Fintype.card V : ℝ)) * ℓ v :=
            Finset.sum_le_sum (fun v _ =>
              mul_le_mul_of_nonneg_left (hv0 v) (by positivity))
    have hrewrite : (Fintype.card V : ℝ)
        * ((1/(Fintype.card V : ℝ)) * ℓ v0) = ℓ v0 := by
      field_simp
    rw [hrewrite] at hsumle
    rw [hL]
    exact hsumle
  set f : ℝ := -(Real.log ((1/(Fintype.card V : ℝ))
      * ∑ v : V, Real.exp (-(η * ℓ v)))) with hfdef
  have hη0 : (0:ℝ) ≤ η := le_of_lt hη
  have hf : (0:ℝ) ≤ f := by
    have hW : (1/(Fintype.card V : ℝ))
        * ∑ v : V, Real.exp (-(η * ℓ v)) ≤ 1 := by
      have hle : ∑ v : V, Real.exp (-(η * ℓ v))
          ≤ (Fintype.card V : ℝ) := by
        calc ∑ v : V, Real.exp (-(η * ℓ v))
            ≤ ∑ v : V, (1:ℝ) :=
              Finset.sum_le_sum (fun v _ =>
                Real.exp_le_one_iff.mpr
                  (neg_nonpos.mpr (mul_nonneg hη0 (hℓ v))))
          _ = (Fintype.card V : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_one]
      have hnn : (0:ℝ) < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Classical.arbitrary V⟩)
      have hone : (1/(Fintype.card V : ℝ))
          * (Fintype.card V : ℝ) = 1 := by field_simp
      have hstep := mul_le_mul_of_nonneg_left hle
        (by positivity : (0:ℝ) ≤ 1/(Fintype.card V : ℝ))
      have := hstep.trans_eq hone
      exact this
    have hWpos : (0:ℝ) < (1/(Fintype.card V : ℝ))
        * ∑ v : V, Real.exp (-(η * ℓ v)) :=
      mul_pos (by positivity)
        (Finset.sum_pos (fun v _ => exp_pos _) ⟨v0, Finset.mem_univ _⟩)
    have hlog := Real.log_le_log hWpos hW
    rw [Real.log_one] at hlog
    simp only [hfdef]
    linarith
  have hupper2 : f
      ≤ Real.log (Fintype.card V : ℝ) + η * Lbar := by
    have hstep : η * ℓ v0 ≤ η * Lbar :=
      mul_le_mul_of_nonneg_left hminle hη0
    have hsingle : (1/(Fintype.card V : ℝ)) * Real.exp (-(η * ℓ v0))
        ≤ (1/(Fintype.card V : ℝ))
          * ∑ v : V, Real.exp (-(η * ℓ v)) := by
      rw [Finset.mul_sum]
      exact single_le_sum
        (f := fun v => (1/(Fintype.card V : ℝ))
          * Real.exp (-(η * ℓ v)))
        (fun v _ => mul_nonneg (by positivity) (exp_pos _).le)
        (Finset.mem_univ v0)
    have hpos2 : (0:ℝ) < (1/(Fintype.card V : ℝ))
        * Real.exp (-(η * ℓ v0)) :=
      mul_pos (by positivity) (exp_pos _)
    have hlog := Real.log_le_log hpos2 hsingle
    have hsplit : Real.log ((1/(Fintype.card V : ℝ))
        * Real.exp (-(η * ℓ v0)))
        = -(Real.log (Fintype.card V : ℝ) + η * ℓ v0) := by
      have hne1 : (1/(Fintype.card V : ℝ)) ≠ 0 := by positivity
      have hne2 : Real.exp (-(η * ℓ v0)) ≠ 0 := by positivity
      have hnn : (0:ℝ) < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Classical.arbitrary V⟩)
      rw [Real.log_mul hne1 hne2, Real.log_exp,
        Real.log_div (one_ne_zero) (ne_of_gt hnn), Real.log_one,
        zero_sub, neg_add_eq_sub]
      ring
    rw [hsplit] at hlog
    simp only [hfdef] at hlog ⊢
    linarith
  -- геометрическая комбинация: f^2 <= X * Y, где X = 2 eta Lbar, Y = log n + eta Lbar
  have hXY : f * f ≤ (2 * η * Lbar) * (Real.log (Fintype.card V : ℝ)
      + η * Lbar) :=
    mul_le_mul h2 hupper2 hf
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hη0) hLnn)
  -- Y <= 2 log n
  have hY : Real.log (Fintype.card V : ℝ) + η * Lbar
      ≤ 2 * Real.log (Fintype.card V : ℝ) := by linarith
  have hprod : (2 * η * Lbar) * (Real.log (Fintype.card V : ℝ) + η * Lbar)
      ≤ (2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)))
        * (2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ))) := by
    have hsq : (2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)))
        * (2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)))
        = 4 * (η * Lbar * Real.log (Fintype.card V : ℝ)) := by
      have h1 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ η * Lbar
        * Real.log (Fintype.card V : ℝ))
      calc (2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)))
          * (2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)))
          = 4 * (Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ))
            * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ))) := by
            ring
        _ = 4 * (η * Lbar * Real.log (Fintype.card V : ℝ)) := by
            rw [← sq, h1]
    rw [hsq]
    nlinarith [hbal, hLnn, hn, le_of_lt hη, hY]
  -- f = sqrt(f^2) <= sqrt(prod) = 2 sqrt(...)
  have hfsq : Real.sqrt (f * f) = f := by
    rw [← sq f, Real.sqrt_sq hf]
  rw [← hfsq]
  calc Real.sqrt (f * f)
      ≤ Real.sqrt ((2 * η * Lbar) * (Real.log (Fintype.card V : ℝ)
        + η * Lbar)) := Real.sqrt_le_sqrt hXY
    _ ≤ Real.sqrt ((2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)))
        * (2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)))) :=
        Real.sqrt_le_sqrt hprod
    _ = 2 * Real.sqrt (η * Lbar * Real.log (Fintype.card V : ℝ)) := by
        have h2 := Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2 * Real.sqrt
          (η * Lbar * Real.log (Fintype.card V : ℝ)))
        rw [← sq, h2]




/-- **Йенсен для потенциала MWU (безусловная нижняя грань).** Для любых `η`, `ℓ`:
`ln Σ_v w_v e^{−ηℓ_v} ≥ −η·⟨w, ℓ⟩`. Усиливает `mwu_potential_step` (там `−2η⟨ℓ⟩` и `ηℓ ≤ 1/2`). -/
theorem mwu_potential_jensen {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (ℓ : V → ℝ) (η : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) :
    -η * (∑ v, w v * ℓ v) ≤ Real.log (∑ v, w v * Real.exp (-(η * ℓ v))) := by
  have hnn : ∀ v ∈ Finset.univ, 0 ≤ w v * Real.exp (-(η * ℓ v)) := fun v _ =>
    mul_nonneg (hw v) (Real.exp_pos _).le
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
    (by rw [hw1]; exact one_ne_zero)
  have hw₀ : 0 < w v₀ := lt_of_le_of_ne (hw v₀) (Ne.symm hv₀)
  have hZ : 0 < ∑ v, w v * Real.exp (-(η * ℓ v)) :=
    Finset.sum_pos' hnn ⟨v₀, Finset.mem_univ v₀, mul_pos hw₀ (Real.exp_pos _)⟩
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := w) (p := fun v => -(η * ℓ v))
    (fun v _ => hw v) (by simpa using hw1) (fun v _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have hlog := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.exp_sum, Real.log_prod (fun x _ => (Real.exp_pos _).ne')] at hlog
  simp only [Real.log_exp] at hlog
  have hsum : (∑ x ∈ Finset.univ, w x * -(η * ℓ x)) = -η * ∑ v, w v * ℓ v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsum] at hlog
  exact hlog
/-- **Хёфдинг для потенциала MWU (верхняя грань).** Для любых `η > 0`, `ℓ ∈ [m, M]`:
`ln Σ_v w_v e^{−ηℓ_v} ≤ −η·⟨w, ℓ⟩ + η²(M − m)²/8`. Вместе с Йенсеном — двусторонняя оценка. -/
theorem mwu_potential_hoeffding {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (ℓ : V → ℝ) (η m M : ℝ)
    (hη : 0 ≤ η) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hlo : ∀ v, m ≤ ℓ v) (hhi : ∀ v, ℓ v ≤ M) :
    Real.log (∑ v, w v * Real.exp (-(η * ℓ v))) ≤ -η * (∑ v, w v * ℓ v) + (η * (M - m)) ^ 2 / 8 := by
  have h := Hagi.Foundations.mgf_hoeffding_ab w (fun v => -(η * ℓ v)) hw hw1 (-(η * M)) (-(η * m))
    (fun v => by nlinarith [mul_le_mul_of_nonneg_left (hhi v) hη])
    (fun v => by nlinarith [mul_le_mul_of_nonneg_left (hlo v) hη])
  have hsum : (∑ v, w v * -(η * ℓ v)) = -η * ∑ v, w v * ℓ v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsum] at h
  have hsq : (-(η * m) - -(η * M)) ^ 2 = (η * (M - m)) ^ 2 := by ring
  rw [hsq] at h
  exact h

end Hagi.Probability


/-!
# MirrorHedgeMWUSelectedLoss

Selected-loss семейство: inverse-propensity выбранные потери, selectedLossMSE, оптимальная propensity и характеризация нуля MSE.
-/

namespace Hagi.Probability

open Finset Real

open Classical in
/-- Выбранная потеря с обратными весами сворачивается к фиксированной
потере цели за счёт сокращения конечной суммы. Это тождество конечной
суммы не использует ни нормировку, ни неотрицательность, ни непустоту гипотезы. -/
theorem selectedLoss_sum_real {V : Type*} [Fintype V]
    (p ℓ : V → ℝ) (b : V) (hb : p b ≠ 0) :
    ∑ a, p a * (if a = b then ℓ a / p a else 0) = ℓ b := by
  classical
  simp_rw [mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq' b]
  exact mul_div_cancel₀ (ℓ b) hb

open Classical in
/-- При PMF наблюдение только потери выбранного действия с обратной
propensity даёт в точности его ожидание для каждого фиксированного рычага
с положительной вероятностью выбора. Это не утверждение о дисперсии или regret. -/
theorem pmfMean_selectedLoss {V : Type*} [Fintype V]
    (p : PMF V) (ℓ : V → ℝ) (b : V) (hb : p b ≠ 0) :
    pmfMean p (fun a => if a = b then ℓ a / (p a).toReal else 0) = ℓ b := by
  have hbReal : (p b).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hb, p.apply_ne_top b⟩
  exact selectedLoss_sum_real (fun a => (p a).toReal) ℓ b hbReal


open scoped Classical in
/-- Если целевая потеря равна нулю, её выбранный оценщик с обратными
весами равен нулю, даже когда propensity этой цели равна нулю. Иначе
достаточно ненулевой propensity: рычаги с нулевой потерей наблюдать не нужно. -/
theorem selectedLoss_sum_real_support {V : Type*} [Fintype V]
    (p ℓ : V → ℝ) (b : V) (hb : p b ≠ 0 ∨ ℓ b = 0) :
    ∑ a, p a * (if a = b then ℓ a / p a else 0) = ℓ b := by
  classical
  rcases hb with hb | hzero
  · exact selectedLoss_sum_real p ℓ b hb
  · simp_rw [mul_ite, mul_zero]
    rw [Fintype.sum_ite_eq' b]
    simp [hzero]

open scoped Classical in
/-- Несмещённость на конечном PMF требует только propensity, нужной,
чтобы восстановить фиксированную цель. У нулевой цели может быть нулевая вероятность выбора. -/
theorem pmfMean_selectedLoss_support {V : Type*} [Fintype V]
    (p : PMF V) (ℓ : V → ℝ) (b : V) (hb : p b ≠ 0 ∨ ℓ b = 0) :
    pmfMean p (fun a => if a = b then ℓ a / (p a).toReal else 0) = ℓ b := by
  exact selectedLoss_sum_real_support (fun a => (p a).toReal) ℓ b
    (hb.imp (fun hb => ENNReal.toReal_ne_zero.mpr ⟨hb, p.apply_ne_top b⟩)
      (fun hzero => hzero))

open scoped Classical in
/-- Точная конечная дисперсия одного наблюдения с обратной propensity.
При нулевой целевой потере обе части равны нулю даже при нулевой
propensity. Это не верхняя оценка дисперсии и не утверждение о снижении цены вычислений. -/
theorem pmfMean_selectedLoss_variance {V : Type*} [Fintype V]
    (p : PMF V) (ℓ : V → ℝ) (b : V) (hb : p b ≠ 0 ∨ ℓ b = 0) :
    pmfMean p (fun a => (if a = b then ℓ a / (p a).toReal else 0) ^ 2)
      - (pmfMean p (fun a => if a = b then ℓ a / (p a).toReal else 0)) ^ 2
      = (ℓ b) ^ 2 * (1 / (p b).toReal - 1) := by
  have hmean :
      pmfMean p (fun a =>
        if a = b then ℓ a / (p a).toReal else 0) = ℓ b :=
    pmfMean_selectedLoss_support p ℓ b hb
  rw [hmean]
  by_cases hpb : p b = 0
  · have hzeroLoss : ℓ b = 0 :=
      hb.elim (fun hne => (hne hpb).elim) (fun hzero => hzero)
    have hzero : ∀ a,
        (if a = b then ℓ a / (p a).toReal else 0) = 0 := by
      intro a
      split_ifs with ha
      · subst a
        simp [hzeroLoss]
      · rfl
    simp [pmfMean, hzero, hzeroLoss]
  · have hpbReal : (p b).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpb, p.apply_ne_top b⟩
    have hmoment :
        pmfMean p (fun a =>
          (if a = b then ℓ a / (p a).toReal else 0) ^ 2)
          = (ℓ b) ^ 2 / (p b).toReal := by
      calc
        pmfMean p (fun a =>
            (if a = b then ℓ a / (p a).toReal else 0) ^ 2)
            = ∑ a, if a = b then
                (p a).toReal * (ℓ a / (p a).toReal) ^ 2 else 0 := by
          simp only [pmfMean]
          apply Finset.sum_congr rfl
          intro a _
          split_ifs <;> simp [div_pow]
        _ = (p b).toReal * (ℓ b / (p b).toReal) ^ 2 := by
          rw [Fintype.sum_ite_eq' b]
        _ = (ℓ b) ^ 2 / (p b).toReal := by
          rw [div_pow]
          field_simp [hpbReal]
    rw [hmoment]
    ring


open scoped Classical

/-- Ожидаемая сумма покоординатных квадратов ошибок одного выбранного
наблюдения для фиксированного конечного вектора потерь. PmfMean линеен, поэтому
это же задаёт его ожидаемую евклидову квадратичную ошибку; независимость не утверждается. -/
noncomputable def selectedLossMSE {V : Type*} [Fintype V]
    (p : PMF V) (ℓ : V → ℝ) : ℝ :=
  ∑ b, pmfMean p (fun a =>
    ((if a = b then ℓ a / (p a).toReal else 0) - ℓ b) ^ 2)

/-- Propensity, пропорциональная величине потери. Положительный
нормализатор даёт настоящий PMF, включая нулевую propensity для нулевых
потерь. Эта нормированная конструкция — для одного фиксированного конечного вектора потерь. -/
noncomputable def selectedLoss_optimalPropensity {V : Type*} [Fintype V]
    (ℓ : V → ℝ) (hL : 0 < ∑ i, |ℓ i|) : PMF V := by
  let q : V → ℝ := fun i => |ℓ i| / ∑ a, |ℓ a|
  have hq_nonneg : ∀ i, 0 ≤ q i := by
    intro i
    exact div_nonneg (abs_nonneg (ℓ i)) hL.le
  have hq_sum : ∑ i, q i = 1 := by
    dsimp [q]
    calc
      (∑ i, |ℓ i| / ∑ a, |ℓ a|) = (∑ i, |ℓ i|) / ∑ a, |ℓ a| :=
        (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hL.ne'
  refine PMF.ofFintype (fun i => ENNReal.ofReal (q i)) ?_
  calc
    ∑ i, ENNReal.ofReal (q i) = ENNReal.ofReal (∑ i, q i) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => hq_nonneg i)).symm
    _ = 1 := by rw [hq_sum, ENNReal.ofReal_one]

@[simp] theorem selectedLoss_optimalPropensity_apply {V : Type*} [Fintype V]
    (ℓ : V → ℝ) (hL : 0 < ∑ i, |ℓ i|) (b : V) :
    (selectedLoss_optimalPropensity ℓ hL b).toReal =
      |ℓ b| / ∑ i, |ℓ i| := by
  change (ENNReal.ofReal (|ℓ b| / ∑ i, |ℓ i|)).toReal =
    |ℓ b| / ∑ i, |ℓ i|
  exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg (ℓ b)) hL.le)

/-- Точный критерий при носителе по целям. Формула отождествляет MSE
суммы покоординатных ошибок со следом маргинальных дисперсий;
утверждений о независимости ковариаций или о скалярной полной дисперсии нет. -/
theorem selectedLossMSE_eq_sum {V : Type*} [Fintype V]
    (p : PMF V) (ℓ : V → ℝ)
    (h_support : ∀ b, p b ≠ 0 ∨ ℓ b = 0) :
    selectedLossMSE p ℓ =
      (∑ b, (ℓ b) ^ 2 / (p b).toReal) - ∑ b, (ℓ b) ^ 2 := by
  unfold selectedLossMSE
  calc
    ∑ b, pmfMean p (fun a =>
        ((if a = b then ℓ a / (p a).toReal else 0) - ℓ b) ^ 2)
        = ∑ b, (ℓ b) ^ 2 * (1 / (p b).toReal - 1) := by
      apply Finset.sum_congr rfl
      intro b _
      have hmean := pmfMean_selectedLoss_support p ℓ b (h_support b)
      have hvar := pmfMean_selectedLoss_variance p ℓ b (h_support b)
      rw [pmfMean_sq_sub, hmean]
      rw [hmean] at hvar
      linarith
    _ = (∑ b, (ℓ b) ^ 2 / (p b).toReal) - ∑ b, (ℓ b) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Точная MSE, достигаемая propensity, пропорциональной величине
потери. Нулевые потери могут иметь нулевую массу без потери несмещённости. -/
theorem selectedLoss_optimalPropensity_mse {V : Type*} [Fintype V]
    (ℓ : V → ℝ) (hL : 0 < ∑ i, |ℓ i|) :
    selectedLossMSE (selectedLoss_optimalPropensity ℓ hL) ℓ =
      (∑ i, |ℓ i|) ^ 2 - ∑ i, (ℓ i) ^ 2 := by
  have h_support : ∀ b,
      selectedLoss_optimalPropensity ℓ hL b ≠ 0 ∨ ℓ b = 0 := by
    intro b
    by_cases hzero : ℓ b = 0
    · exact Or.inr hzero
    · apply Or.inl
      have hne : (selectedLoss_optimalPropensity ℓ hL b).toReal ≠ 0 := by
        rw [selectedLoss_optimalPropensity_apply]
        exact div_ne_zero (abs_ne_zero.mpr hzero) hL.ne'
      exact (ENNReal.toReal_ne_zero.mp hne).1
  rw [selectedLossMSE_eq_sum _ _ h_support]
  have hsecond : ∑ b,
      (ℓ b) ^ 2 / (selectedLoss_optimalPropensity ℓ hL b).toReal =
        ∑ b, |ℓ b| * ∑ i, |ℓ i| := by
    apply Finset.sum_congr rfl
    intro b _
    rw [selectedLoss_optimalPropensity_apply]
    by_cases hzero : ℓ b = 0
    · simp [hzero]
    · rw [← sq_abs]
      field_simp [abs_ne_zero.mpr hzero, hL.ne']
  rw [hsecond, ← Finset.sum_mul]
  ring

/-- Глобальный конечный оптимум MSE среди поддержанных PMF, доказан через
безопасный при нулях конечный Коши–Буняковского, а не через оптимальность стационарной точки. -/
theorem selectedLoss_optimalPropensity_mse_le {V : Type*} [Fintype V]
    (ℓ : V → ℝ) (hL : 0 < ∑ i, |ℓ i|)
    (q : PMF V) (h_support : ∀ b, q b ≠ 0 ∨ ℓ b = 0) :
    selectedLossMSE (selectedLoss_optimalPropensity ℓ hL) ℓ ≤
      selectedLossMSE q ℓ := by
  have hCS : (∑ i, |ℓ i|) ^ 2 ≤
      (∑ i, (ℓ i) ^ 2 / (q i).toReal) * ∑ i, (q i).toReal := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _
      exact div_nonneg (sq_nonneg (ℓ i)) ENNReal.toReal_nonneg
    · intro i _
      exact ENNReal.toReal_nonneg
    · intro i _
      by_cases hzero : (q i).toReal = 0
      · have hqi : q i = 0 := by
          have hz : q i = 0 ∨ q i = ⊤ :=
            (ENNReal.toReal_eq_zero_iff (q i)).mp hzero
          exact hz.resolve_right (q.apply_ne_top i)
        have hloss : ℓ i = 0 := (h_support i).elim
          (fun hne => (hne hqi).elim) (fun hzero => hzero)
        simp [hzero, hloss]
      · rw [sq_abs]
        exact le_of_eq (div_mul_cancel₀ ((ℓ i) ^ 2) hzero).symm
  have hbound : (∑ i, |ℓ i|) ^ 2 ≤
      ∑ i, (ℓ i) ^ 2 / (q i).toReal := by
    simpa only [pmf_weight_sum q, mul_one] using hCS
  rw [selectedLoss_optimalPropensity_mse,
    selectedLossMSE_eq_sum q ℓ h_support]
  linarith


open scoped Classical

/-- MSE выбранных координат — сумма ожиданий неотрицательных
квадратов ошибок, поэтому она неотрицательна для любых конечных PMF и потерь. -/
theorem selectedLossMSE_nonneg {V : Type*} [Fintype V]
    (p : PMF V) (ℓ : V → ℝ) : 0 ≤ selectedLossMSE p ℓ := by
  unfold selectedLossMSE
  apply Finset.sum_nonneg
  intro b _
  apply pmfMean_nonneg
  intro a _
  exact sq_nonneg _

/-- Нулевая суммарная абсолютная потеря означает, что каждая
фиксированная потеря равна нулю. Нормировка не нужна, ненулевая выбранная координата невозможна. -/
theorem selectedLossMSE_eq_zero_of_abs_sum_eq_zero {V : Type*} [Fintype V]
    (p : PMF V) (ℓ : V → ℝ) (hL : ∑ i, |ℓ i| = 0) :
    selectedLossMSE p ℓ = 0 := by
  have hzero (b : V) : ℓ b = 0 := by
    have habs : |ℓ b| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => abs_nonneg (ℓ i))).mp hL b (Finset.mem_univ b)
    exact abs_eq_zero.mp habs
  simp [selectedLossMSE, hzero]

/-- В ветке нулевого нормализатора у каждого данного PMF нулевая MSE,
и потому он минимизатор. Это явно избегает утверждения о единственности. -/
theorem selectedLossMSE_le_of_abs_sum_eq_zero {V : Type*} [Fintype V]
    (p q : PMF V) (ℓ : V → ℝ)
    (hL : ∑ i, |ℓ i| = 0) :
    selectedLossMSE p ℓ ≤ selectedLossMSE q ℓ := by
  rw [selectedLossMSE_eq_zero_of_abs_sum_eq_zero p ℓ hL]
  exact selectedLossMSE_nonneg q ℓ

/-- При положительной суммарной величине потерь пропорциональный потерям
PMF — единственное поддержанное предложение с наименьшей MSE. Доказательство
восстанавливает отношения постоянных ненулевых весов строгим неравенством
Йенсена; потери с нулевым весом покрыты данным носителем, а не условием полной положительности. -/
theorem selectedLoss_optimalPropensity_eq_of_mse_eq {V : Type*} [Fintype V]
    (ℓ : V → ℝ) (hL : 0 < ∑ i, |ℓ i|)
    (q : PMF V) (h_support : ∀ b, q b ≠ 0 ∨ ℓ b = 0)
    (h_mse : selectedLossMSE (selectedLoss_optimalPropensity ℓ hL) ℓ =
      selectedLossMSE q ℓ) :
    selectedLoss_optimalPropensity ℓ hL = q := by
  have hmul (i : V) :
      (q i).toReal * (|ℓ i| / (q i).toReal) = |ℓ i| := by
    by_cases hzero : (q i).toReal = 0
    · have hqi : q i = 0 :=
        ((ENNReal.toReal_eq_zero_iff (q i)).mp hzero).resolve_right
          (q.apply_ne_top i)
      have hloss : ℓ i = 0 := (h_support i).elim
        (fun hne => (hne hqi).elim) (fun hz => hz)
      simp [hzero, hloss]
    · calc
        (q i).toReal * (|ℓ i| / (q i).toReal) =
            |ℓ i| / (q i).toReal * (q i).toReal := mul_comm _ _
        _ = |ℓ i| := div_mul_cancel₀ _ hzero
  have hsq (i : V) :
      (q i).toReal * (|ℓ i| / (q i).toReal) ^ 2 =
        (ℓ i) ^ 2 / (q i).toReal := by
    by_cases hzero : (q i).toReal = 0
    · have hqi : q i = 0 :=
        ((ENNReal.toReal_eq_zero_iff (q i)).mp hzero).resolve_right
          (q.apply_ne_top i)
      have hloss : ℓ i = 0 := (h_support i).elim
        (fun hne => (hne hqi).elim) (fun hz => hz)
      simp [hzero, hloss]
    · calc
        (q i).toReal * (|ℓ i| / (q i).toReal) ^ 2 =
            ((q i).toReal * (|ℓ i| / (q i).toReal)) *
              (|ℓ i| / (q i).toReal) := by ring
        _ = |ℓ i| * (|ℓ i| / (q i).toReal) := by rw [hmul i]
        _ = |ℓ i| ^ 2 / (q i).toReal := by ring
        _ = (ℓ i) ^ 2 / (q i).toReal := by rw [sq_abs]
  have hmean : ∑ i, (q i).toReal * (|ℓ i| / (q i).toReal) =
      ∑ i, |ℓ i| := by
    apply Finset.sum_congr rfl
    intro i _
    exact hmul i
  have hsecond : ∑ i, (q i).toReal * (|ℓ i| / (q i).toReal) ^ 2 =
      ∑ i, (ℓ i) ^ 2 / (q i).toReal := by
    apply Finset.sum_congr rfl
    intro i _
    exact hsq i
  rw [selectedLoss_optimalPropensity_mse] at h_mse
  have hobjective := selectedLossMSE_eq_sum q ℓ h_support
  have hvalue : (∑ i, (ℓ i) ^ 2 / (q i).toReal) =
      (∑ i, |ℓ i|) ^ 2 := by
    linarith
  have hjensen := (strictConvexOn_pow (n := 2) (by norm_num)).map_sum_eq_iff'
    (t := Finset.univ)
    (w := fun i => (q i).toReal)
    (p := fun i => |ℓ i| / (q i).toReal)
    (fun i _ => ENNReal.toReal_nonneg)
    (pmf_weight_sum q)
    (fun i _ => div_nonneg (abs_nonneg (ℓ i)) ENNReal.toReal_nonneg)
  have hw_eq : ∀ b, (q b).toReal ≠ 0 →
      |ℓ b| / (q b).toReal = ∑ i, |ℓ i| := by
    have hsquare : (∑ i, (q i).toReal * (|ℓ i| / (q i).toReal)) ^ 2 =
        ∑ i, (q i).toReal * (|ℓ i| / (q i).toReal) ^ 2 := by
      rw [hmean, hsecond, hvalue]
    have hj := hjensen.mp hsquare
    intro b hb
    have hb_eq := hj b (Finset.mem_univ b) hb
    simpa only [smul_eq_mul, hmean] using hb_eq
  apply PMF.ext
  intro b
  apply (ENNReal.toReal_eq_toReal_iff'
    ((selectedLoss_optimalPropensity ℓ hL).apply_ne_top b)
    (q.apply_ne_top b)).mp
  rw [selectedLoss_optimalPropensity_apply]
  by_cases hzero : (q b).toReal = 0
  · have hqi : q b = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q b)).mp hzero).resolve_right
        (q.apply_ne_top b)
    have hloss : ℓ b = 0 := (h_support b).elim
      (fun hne => (hne hqi).elim) (fun hz => hz)
    simp [hzero, hloss]
  · apply (div_eq_iff hL.ne').mpr
    calc
      |ℓ b| = (∑ i, |ℓ i|) * (q b).toReal :=
        (div_eq_iff hzero).mp (hw_eq b hzero)
      _ = (q b).toReal * ∑ i, |ℓ i| := mul_comm _ _

/-- Оптимальная propensity при положительном нормализаторе поддерживает
каждую ненулевую координату цели. Нулевая propensity вынуждает потерю цели обратиться в нуль. -/
theorem selectedLoss_optimalPropensity_support {V : Type*} [Fintype V]
    (ell : V → ℝ) (hL : 0 < ∑ i, |ell i|) :
    ∀ b, selectedLoss_optimalPropensity ell hL b ≠ 0 ∨ ell b = 0 := by
  intro b
  by_cases hzero : ell b = 0
  · exact Or.inr hzero
  · apply Or.inl
    have hne : (selectedLoss_optimalPropensity ell hL b).toReal ≠ 0 := by
      rw [selectedLoss_optimalPropensity_apply]
      exact div_ne_zero (abs_ne_zero.mpr hzero) hL.ne'
    exact (ENNReal.toReal_ne_zero.mp hne).1

/-- При положительной суммарной абсолютной потере оптимальный поддержанный
оценщик имеет нулевую MSE ровно тогда, когда его propensity — масса
в одной точке. Конечный критерий по следу не утверждает ни детерминированности
вещественных потерь вообще, ни дешевизны потерь, использованных для нормировки. -/
theorem selectedLoss_optimalPropensity_mse_eq_zero_iff_apply_eq_one
    {V : Type*} [Fintype V] (ell : V → ℝ) (hL : 0 < ∑ i, |ell i|) :
    selectedLossMSE (selectedLoss_optimalPropensity ell hL) ell = 0 ↔
      ∃ b, selectedLoss_optimalPropensity ell hL b = 1 := by
  classical
  let q : V → ℝ := fun b =>
    (selectedLoss_optimalPropensity ell hL b).toReal
  have hq_apply (b : V) : q b = |ell b| / ∑ i, |ell i| := by
    dsimp [q]
    rw [selectedLoss_optimalPropensity_apply]
  have hq_nonneg (b : V) : 0 ≤ q b := ENNReal.toReal_nonneg
  have hq_sum : ∑ b, q b = 1 := by
    simpa only [q] using pmf_weight_sum (selectedLoss_optimalPropensity ell hL)
  have hq_le_one (b : V) : q b ≤ 1 := by
    calc
      q b ≤ ∑ a, q a := Finset.single_le_sum
        (fun a _ => hq_nonneg a) (Finset.mem_univ b)
      _ = 1 := hq_sum
  have hmul (b : V) : q b * (∑ i, |ell i|) = |ell b| := by
    rw [hq_apply]
    exact div_mul_cancel₀ _ hL.ne'
  have hsq (b : V) :
      (ell b) ^ 2 = (∑ i, |ell i|) ^ 2 * (q b) ^ 2 := by
    calc
      (ell b) ^ 2 = |ell b| ^ 2 := (sq_abs _).symm
      _ = (q b * (∑ i, |ell i|)) ^ 2 :=
        congrArg (fun x : ℝ => x ^ 2) (hmul b).symm
      _ = (∑ i, |ell i|) ^ 2 * (q b) ^ 2 := by ring
  have hsquares : ∑ b, (ell b) ^ 2 =
      ∑ b, (∑ i, |ell i|) ^ 2 * (q b) ^ 2 := by
    exact Finset.sum_congr rfl (fun b _ => hsq b)
  have hmse : selectedLossMSE (selectedLoss_optimalPropensity ell hL) ell =
      (∑ i, |ell i|) ^ 2 * ∑ b, q b * (1 - q b) := by
    rw [selectedLoss_optimalPropensity_mse]
    calc
      (∑ i, |ell i|) ^ 2 - ∑ b, (ell b) ^ 2 =
          (∑ i, |ell i|) ^ 2 * (∑ b, q b) -
            ∑ b, (∑ i, |ell i|) ^ 2 * (q b) ^ 2 := by
        rw [hq_sum, mul_one, hsquares]
      _ = (∑ b, (∑ i, |ell i|) ^ 2 * q b) -
            ∑ b, (∑ i, |ell i|) ^ 2 * (q b) ^ 2 := by
        rw [Finset.mul_sum]
      _ = ∑ b, ((∑ i, |ell i|) ^ 2 * q b -
            (∑ i, |ell i|) ^ 2 * (q b) ^ 2) :=
        (Finset.sum_sub_distrib _ _).symm
      _ = ∑ b, (∑ i, |ell i|) ^ 2 * (q b * (1 - q b)) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (∑ i, |ell i|) ^ 2 * ∑ b, q b * (1 - q b) :=
        (Finset.mul_sum _ _ _).symm
  constructor
  · intro hmse_zero
    have hsum_zero : ∑ b, q b * (1 - q b) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hL.ne')
      rwa [← hmse]
    have hterm_zero (b : V) : q b * (1 - q b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        mul_nonneg (hq_nonneg a) (sub_nonneg.mpr (hq_le_one a)))).mp
          hsum_zero b (Finset.mem_univ b)
    have hq_zero_or_one (b : V) : q b = 0 ∨ q b = 1 := by
      rcases mul_eq_zero.mp (hterm_zero b) with hb | hb
      · exact Or.inl hb
      · exact Or.inr (sub_eq_zero.mp hb).symm
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := q) (by rw [hq_sum]; exact one_ne_zero)
    have hbq : q b = 1 := (hq_zero_or_one b).resolve_left hb
    refine ⟨b, ?_⟩
    apply (ENNReal.toReal_eq_toReal_iff'
      ((selectedLoss_optimalPropensity ell hL).apply_ne_top b)
      ENNReal.one_ne_top).mp
    change q b = (1 : ENNReal).toReal
    rw [hbq, ENNReal.toReal_one]
  · rintro ⟨b, hb⟩
    have hbq : q b = 1 := by
      change (selectedLoss_optimalPropensity ell hL b).toReal = 1
      rw [hb, ENNReal.toReal_one]
    have hothers : ∀ a, a ≠ b → q a = 0 := by
      intro a ha
      have hadd := Finset.add_sum_erase Finset.univ q (Finset.mem_univ b)
      rw [hbq, hq_sum] at hadd
      have hzero : ∑ x ∈ Finset.univ.erase b, q x = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => hq_nonneg x)).mp hzero a
          (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
    rw [hmse]
    have hzero : ∀ a, q a * (1 - q a) = 0 := by
      intro a
      by_cases ha : a = b
      · subst a
        rw [hbq]
        ring
      · rw [hothers a ha]
        ring
    rw [Finset.sum_eq_zero (fun a _ => hzero a), mul_zero]


/-- При положительной суммарной абсолютной потере оптимальный
поддержанный оценщик имеет нулевую MSE ровно тогда, когда есть ровно
одна действительно ненулевая координата потерь (все остальные равны нулю). -/
theorem selectedLoss_optimalPropensity_mse_eq_zero_iff_single_nonzero
    {V : Type*} [Fintype V] (ell : V → ℝ) (hL : 0 < ∑ i, |ell i|) :
    selectedLossMSE (selectedLoss_optimalPropensity ell hL) ell = 0 ↔
      ∃ b, ell b ≠ 0 ∧ ∀ a, a ≠ b → ell a = 0 := by
  classical
  rw [selectedLoss_optimalPropensity_mse_eq_zero_iff_apply_eq_one]
  constructor
  · rintro ⟨b, hb⟩
    have hbne : ell b ≠ 0 := by
      intro hzero
      have hbreal : (selectedLoss_optimalPropensity ell hL b).toReal = 1 :=
        (ENNReal.toReal_eq_one_iff _).mpr hb
      rw [selectedLoss_optimalPropensity_apply, hzero, abs_zero, zero_div] at hbreal
      exact zero_ne_one hbreal
    refine ⟨b, hbne, ?_⟩
    intro a ha
    have hnot : a ∉ (selectedLoss_optimalPropensity ell hL).support := by
      rw [((selectedLoss_optimalPropensity ell hL).apply_eq_one_iff b).mp hb]
      simp [ha]
    have ha0 : selectedLoss_optimalPropensity ell hL a = 0 :=
      ((selectedLoss_optimalPropensity ell hL).apply_eq_zero_iff a).mpr hnot
    have hareal : (selectedLoss_optimalPropensity ell hL a).toReal = 0 := by
      rw [ha0, ENNReal.toReal_zero]
    rw [selectedLoss_optimalPropensity_apply] at hareal
    exact abs_eq_zero.mp ((div_eq_zero_iff.mp hareal).resolve_right (ne_of_gt hL))
  · rintro ⟨b, hb, hothers⟩
    refine ⟨b, ?_⟩
    apply (ENNReal.toReal_eq_one_iff _).mp
    have hsum : ∑ i, |ell i| = |ell b| := by
      apply Fintype.sum_eq_single b
      intro a ha
      rw [hothers a ha, abs_zero]
    rw [selectedLoss_optimalPropensity_apply, hsum]
    exact div_self (abs_ne_zero.mpr hb)


/-- При положительной суммарной абсолютной потере оптимальный
поддержанный оценщик строго побеждает нормированный равномерный эталон
ровно тогда, когда не все величины потерь равны. -/
theorem selectedLoss_optimalPropensity_mse_lt_uniform_iff
    {V : Type*} [Fintype V] (ell : V → ℝ)
    (hL : 0 < ∑ i, |ell i|) (q : PMF V)
    (h_unit : ∀ b, (q b).toReal = 1 / (Fintype.card V : ℝ)) :
    selectedLossMSE (selectedLoss_optimalPropensity ell hL) ell <
      selectedLossMSE q ell ↔ ¬ (∀ i j, |ell i| = |ell j|) := by
  obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun i => |ell i|) hL.ne'
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)
  have hq (b : V) : q b ≠ 0 := by
    apply (ENNReal.toReal_ne_zero.mp ?_).1
    rw [h_unit]
    exact one_div_ne_zero hcard.ne'
  have h_support : ∀ b, q b ≠ 0 ∨ ell b = 0 :=
    fun b => Or.inl (hq b)
  have hle := selectedLoss_optimalPropensity_mse_le ell hL q h_support
  constructor
  · intro hlt hconst
    have hL_const : (∑ i, |ell i|) =
        (Fintype.card V : ℝ) * |ell o| := by
      calc
        (∑ i, |ell i|) = ∑ _i : V, |ell o| :=
          Finset.sum_congr rfl (fun i _ => hconst i o)
        _ = (Fintype.card V : ℝ) * |ell o| := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpq : selectedLoss_optimalPropensity ell hL = q := by
      apply PMF.ext
      intro b
      apply (ENNReal.toReal_eq_toReal_iff'
        ((selectedLoss_optimalPropensity ell hL).apply_ne_top b)
        (q.apply_ne_top b)).mp
      rw [selectedLoss_optimalPropensity_apply, h_unit,
        hconst b o, hL_const]
      field_simp [hcard.ne', ho]
    exact (ne_of_lt hlt) (congrArg (fun p => selectedLossMSE p ell) hpq)
  · intro hnot
    apply lt_of_le_of_ne hle
    intro heq
    apply hnot
    have hpq := selectedLoss_optimalPropensity_eq_of_mse_eq
      ell hL q h_support heq
    have hnorm (i : V) : |ell i| / (∑ j, |ell j|) =
        1 / (Fintype.card V : ℝ) := by
      rw [← selectedLoss_optimalPropensity_apply ell hL i, hpq, h_unit]
    intro i j
    apply mul_right_cancel₀ hL.ne'
    exact (div_eq_div_iff hL.ne' hL.ne').mp
      ((hnorm i).trans (hnorm j).symm)



end Hagi.Probability


/-!
# MirrorHedgeMWUSelectedGradient

Selected-gradient семейство: selectedGradientMSE/selectedMeanGradientMSE (включая приватные леммы trace и optimalPropensity_value), оценки через upper-bound propensity.
-/

namespace Hagi.Probability

open Finset Real

open scoped Classical

/-- Ожидаемая квадратичная евклидова ошибка одного выбранного с обратной
propensity вектора для фиксированной цели «полная сумма». Это цель
вида суммы, а не утверждение о среднем арифметическом или ковариационной матрице. -/
noncomputable def selectedGradientMSE {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I) : ℝ :=
  pmfMean p (fun b => ‖(p b).toReal⁻¹ • g b - ∑ a, g a‖ ^ 2)

/-- Покоординатное разложение следа квадратичной ошибки выбранного вектора. -/
private theorem selectedGradientMSE_trace {B I : Type*}
    [Fintype B] [Fintype I] (p : PMF B) (m : B → EuclideanSpace ℝ I)
    (v : EuclideanSpace ℝ I) :
    pmfMean p (fun b => ‖(p b).toReal⁻¹ • m b - v‖ ^ 2) =
      ∑ i, pmfMean p (fun b =>
        ((p b).toReal⁻¹ * m b i - v i) ^ 2) := by
  unfold pmfMean
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (∑ b, (p b).toReal *
        ∑ i, (((p b).toReal⁻¹ • m b - v) i) ^ 2) =
        ∑ b, ∑ i, (p b).toReal *
          ((p b).toReal⁻¹ * m b i - v i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
    _ = ∑ i, ∑ b, (p b).toReal *
          ((p b).toReal⁻¹ * m b i - v i) ^ 2 := Finset.sum_comm

/-- Точная MSE выбранного градиента при носителе по целям. Нулевые
градиенты могут иметь нулевую propensity; без носителя такой замкнутой формы нет. -/
theorem selectedGradientMSE_eq_sum {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I)
    (h_support : ∀ b, p b ≠ 0 ∨ g b = 0) :
    selectedGradientMSE p g =
      (∑ b, ‖g b‖ ^ 2 / (p b).toReal) - ‖∑ a, g a‖ ^ 2 := by
  have hmean (i : I) :
      pmfMean p (fun b => (p b).toReal⁻¹ * g b i) = (∑ a, g a) i := by
    unfold pmfMean
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : p b = 0
    · have hzero : g b = 0 := (h_support b).elim (fun hne => (hne hb).elim) (fun hzero => hzero)
      simp [hb, hzero]
    · have hbReal : (p b).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hb, p.apply_ne_top b⟩
      field_simp
  have hmoment (i : I) :
      pmfMean p (fun b => ((p b).toReal⁻¹ * g b i) ^ 2) =
        ∑ b, (g b i) ^ 2 / (p b).toReal := by
    unfold pmfMean
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : p b = 0
    · have hzero : g b = 0 := (h_support b).elim (fun hne => (hne hb).elim) (fun hzero => hzero)
      simp [hb, hzero]
    · have hbReal : (p b).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hb, p.apply_ne_top b⟩
      field_simp
  have hcomponent (i : I) :
      pmfMean p (fun b => ((p b).toReal⁻¹ * g b i - (∑ a, g a) i) ^ 2) =
        (∑ b, (g b i) ^ 2 / (p b).toReal) - ((∑ a, g a) i) ^ 2 := by
    rw [pmfMean_sq_sub, hmean, hmoment]
    ring
  unfold selectedGradientMSE
  rw [selectedGradientMSE_trace p g (∑ a, g a)]
  simp_rw [hcomponent]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  · calc
      (∑ b, ∑ i, (g b i) ^ 2 / (p b).toReal) =
          ∑ b, (∑ i, (g b i) ^ 2) / (p b).toReal := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_div]
      _ = ∑ b, ‖g b‖ ^ 2 / (p b).toReal := by
        apply Finset.sum_congr rfl
        intro b _
        rw [EuclideanSpace.real_norm_sq_eq]
  · rw [EuclideanSpace.real_norm_sq_eq]

/-- Точная MSE, достигаемая пропорциональной норме propensity выбранного градиента. -/
private theorem selectedGradientMSE_optimalPropensity_value {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) :
    selectedGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g =
      (∑ b, ‖g b‖) ^ 2 - ‖∑ a, g a‖ ^ 2 := by
  have h_support : ∀ b,
      selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL) b ≠ 0 ∨ g b = 0 := by
    simpa only [abs_norm, norm_eq_zero] using
      selectedLoss_optimalPropensity_support (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)
  rw [selectedGradientMSE_eq_sum _ _ h_support]
  have hsecond : ∑ b, ‖g b‖ ^ 2 /
      (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL) b).toReal =
        ∑ b, ‖g b‖ * ∑ a, ‖g a‖ := by
    apply Finset.sum_congr rfl
    intro b _
    rw [selectedLoss_optimalPropensity_apply]
    simp only [abs_norm]
    by_cases hzero : g b = 0
    · simp [hzero]
    · field_simp [norm_eq_zero, hL.ne', hzero]
  rw [hsecond, ← Finset.sum_mul]
  ring

/-- Предложение, пропорциональное норме, минимизирует MSE выбранного
градиента среди всех конечных PMF с носителем по целям. -/
theorem selectedGradientMSE_optimalPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_support : ∀ b, q b ≠ 0 ∨ g b = 0) :
    selectedGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g ≤
      selectedGradientMSE q g := by
  have scalar_support : ∀ b, q b ≠ 0 ∨ ‖g b‖ = 0 := by
    simpa only [norm_eq_zero] using h_support
  rw [selectedGradientMSE_optimalPropensity_value g hL,
    selectedGradientMSE_eq_sum q g h_support]
  have scalar_le := selectedLoss_optimalPropensity_mse_le
    (fun b => ‖g b‖) (by simpa only [abs_norm] using hL) q scalar_support
  simp only [selectedLoss_optimalPropensity_mse,
    selectedLossMSE_eq_sum q (fun b => ‖g b‖) scalar_support,
    abs_norm] at scalar_le
  linarith

/-- Пропорциональный норме выбор строго улучшает нормированный
равномерный выбор ровно тогда, когда у некоторых градиентов батча разные евклидовы нормы. -/
theorem selectedGradientMSE_optimalPropensity_lt_uniform_iff {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_unit : ∀ b, (q b).toReal = 1 / (Fintype.card B : ℝ)) :
    selectedGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g <
      selectedGradientMSE q g ↔ ¬ (∀ i j, ‖g i‖ = ‖g j‖) := by
  obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun b => ‖g b‖) hL.ne'
  have hcard : (0 : ℝ) < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)
  have support_q : ∀ b, q b ≠ 0 ∨ g b = 0 := by
    intro b
    apply Or.inl
    apply (ENNReal.toReal_ne_zero.mp ?_).1
    rw [h_unit]
    exact one_div_ne_zero hcard.ne'
  have scalar_support : ∀ b, q b ≠ 0 ∨ ‖g b‖ = 0 := by
    simpa only [norm_eq_zero] using support_q
  calc
    selectedGradientMSE
          (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g <
        selectedGradientMSE q g ↔
        selectedLossMSE
          (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL))
          (fun b => ‖g b‖) < selectedLossMSE q (fun b => ‖g b‖) := by
      rw [selectedGradientMSE_optimalPropensity_value g hL,
        selectedGradientMSE_eq_sum q g support_q,
        selectedLoss_optimalPropensity_mse,
        selectedLossMSE_eq_sum q (fun b => ‖g b‖) scalar_support]
      simp only [abs_norm]
      constructor <;> intro h <;> linarith
    _ ↔ ¬ (∀ i j, |‖g i‖| = |‖g j‖|) :=
      selectedLoss_optimalPropensity_mse_lt_uniform_iff
        (fun b => ‖g b‖) (by simpa only [abs_norm] using hL) q h_unit
    _ ↔ ¬ (∀ i j, ‖g i‖ = ‖g j‖) := by simp only [abs_norm]


/-- Ожидаемая квадратичная евклидова ошибка оценщика среднего
арифметического, полученного из одного выбранного с обратной propensity градиента батча. -/
noncomputable def selectedMeanGradientMSE {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I) : ℝ :=
  (Fintype.card B : ℝ)⁻¹ ^ 2 * selectedGradientMSE p g

/-- На непустом конечном батче MSE масштабированной суммы градиентов —
в точности ожидаемая квадратичная ошибка для оценщика `(n*q)⁻¹ • g` и цели `n⁻¹ • G`.
Гипотеза о носителе не нужна: это алгебра, включая нулевые массы. -/
theorem selectedMeanGradientMSE_eq_sum {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I)
    (h_card : 0 < Fintype.card B) :
    selectedMeanGradientMSE p g =
      pmfMean p (fun b =>
        ‖((Fintype.card B : ℝ) * (p b).toReal)⁻¹ • g b -
          (Fintype.card B : ℝ)⁻¹ • ∑ a, g a‖ ^ 2) := by
  have h_card_real : (0 : ℝ) < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr h_card
  have h_scale (b : B) :
      ‖((Fintype.card B : ℝ) * (p b).toReal)⁻¹ • g b -
          (Fintype.card B : ℝ)⁻¹ • ∑ a, g a‖ ^ 2 =
        (Fintype.card B : ℝ)⁻¹ ^ 2 *
          ‖(p b).toReal⁻¹ • g b - ∑ a, g a‖ ^ 2 := by
    have hvector :
        ((Fintype.card B : ℝ) * (p b).toReal)⁻¹ • g b -
            (Fintype.card B : ℝ)⁻¹ • ∑ a, g a =
          (Fintype.card B : ℝ)⁻¹ •
            ((p b).toReal⁻¹ • g b - ∑ a, g a) := by
      simp only [smul_sub, smul_smul]
      rw [mul_inv_rev, mul_comm ((p b).toReal⁻¹) ((Fintype.card B : ℝ)⁻¹)]
    rw [hvector, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos h_card_real]
    ring
  unfold selectedMeanGradientMSE selectedGradientMSE
  rw [← pmfMean_const_mul]
  apply congrArg (pmfMean p)
  funext b
  exact (h_scale b).symm

/-- Пропорциональный норме выбор минимизирует MSE выбранного градиента
для среднего арифметического среди всех конечных конкурентов с носителем по целям. -/
theorem selectedMeanGradientMSE_optimalPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_support : ∀ b, q b ≠ 0 ∨ g b = 0) :
    selectedMeanGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
          (by simpa only [abs_norm] using hL)) g ≤
      selectedMeanGradientMSE q g := by
  unfold selectedMeanGradientMSE
  exact mul_le_mul_of_nonneg_left
    (selectedGradientMSE_optimalPropensity_le g hL q h_support) (sq_nonneg _)

/-- Выбор со средним арифметическим строго улучшает нормированный
равномерный выбор ровно тогда, когда евклидовы нормы градиентов батча не все равны. -/
theorem selectedMeanGradientMSE_optimalPropensity_lt_uniform_iff
    {B I : Type*} [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_unit : ∀ b, (q b).toReal = 1 / (Fintype.card B : ℝ)) :
    selectedMeanGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
          (by simpa only [abs_norm] using hL)) g <
      selectedMeanGradientMSE q g ↔ ¬ (∀ i j, ‖g i‖ = ‖g j‖) := by
  obtain ⟨o, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun b => ‖g b‖) hL.ne'
  have h_card : (0 : ℝ) < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)
  have hfactor : (0 : ℝ) < (Fintype.card B : ℝ)⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos_of_pos h_card)
  unfold selectedMeanGradientMSE
  constructor
  · intro h
    apply (selectedGradientMSE_optimalPropensity_lt_uniform_iff
      g hL q h_unit).mp
    exact lt_of_mul_lt_mul_left h hfactor.le
  · intro h
    exact mul_lt_mul_of_pos_left
      ((selectedGradientMSE_optimalPropensity_lt_uniform_iff
        g hL q h_unit).mpr h) hfactor


open scoped Classical BigOperators
open Real

/-- Любая верхняя оценка нормы даёт неотрицательный вес распределения, и
нулевой вес вынуждает соответствующий градиент обратиться в нуль. Для
индуцированной propensity след выбранного градиента не превосходит
квадрата оценки полной нормы минус квадрат нормы суммы целевых градиентов. -/
theorem selectedGradientMSE_upperBoundPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (a : B → ℝ) (hA : 0 < ∑ b, |a b|) (h_bound : ∀ b, ‖g b‖ ≤ a b) :
    selectedGradientMSE (selectedLoss_optimalPropensity a hA) g ≤
      (∑ b, |a b|) ^ 2 - ‖∑ b, g b‖ ^ 2 := by
  let p := selectedLoss_optimalPropensity a hA
  have h_zero (b : B) (hb : |a b| = 0) : g b = 0 := by
    have ha : a b = 0 := abs_eq_zero.mp hb
    have hn : ‖g b‖ ≤ 0 := by simpa only [ha] using h_bound b
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have h_support : ∀ b, p b ≠ 0 ∨ g b = 0 := by
    intro b
    by_cases hb : |a b| = 0
    · exact Or.inr (h_zero b hb)
    · apply Or.inl
      apply (ENNReal.toReal_ne_zero.mp ?_).1
      dsimp only [p]
      rw [selectedLoss_optimalPropensity_apply]
      exact div_ne_zero hb hA.ne'
  have hpoint (b : B) :
      ‖g b‖ ^ 2 / (p b).toReal ≤ (∑ c, |a c|) * |a b| := by
    dsimp only [p]
    rw [selectedLoss_optimalPropensity_apply]
    by_cases hb : |a b| = 0
    · simp [h_zero b hb, hb]
    · have hbpos : 0 < |a b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hb)
      have hsquare : ‖g b‖ ^ 2 ≤ |a b| ^ 2 := by
        nlinarith [norm_nonneg (g b), h_bound b, sq_abs (a b)]
      rw [div_div_eq_mul_div]
      apply (div_le_iff₀ hbpos).2
      calc
        ‖g b‖ ^ 2 * (∑ c, |a c|) ≤ |a b| ^ 2 * (∑ c, |a c|) :=
          mul_le_mul_of_nonneg_right hsquare hA.le
        _ = (∑ c, |a c|) * |a b| * |a b| := by ring
  have hsum : (∑ b, ‖g b‖ ^ 2 / (p b).toReal) ≤ (∑ b, |a b|) ^ 2 := by
    calc
      (∑ b, ‖g b‖ ^ 2 / (p b).toReal) ≤ ∑ b, (∑ c, |a c|) * |a b| :=
        Finset.sum_le_sum (fun b _ => hpoint b)
      _ = (∑ c, |a c|) * ∑ b, |a b| := (Finset.mul_sum _ _ _).symm
      _ = (∑ b, |a b|) ^ 2 := by ring
  change selectedGradientMSE p g ≤ (∑ b, |a b|) ^ 2 - ‖∑ b, g b‖ ^ 2
  rw [selectedGradientMSE_eq_sum p g h_support]
  exact sub_le_sub_right hsum _

/-- Ошибка среднего арифметического наследует верхнюю оценку propensity
с точным масштабом — квадратом обратного числа элементов, без отдельной
посылки положительности числа элементов. -/
theorem selectedMeanGradientMSE_upperBoundPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (a : B → ℝ) (hA : 0 < ∑ b, |a b|) (h_bound : ∀ b, ‖g b‖ ≤ a b) :
    selectedMeanGradientMSE (selectedLoss_optimalPropensity a hA) g ≤
      (Fintype.card B : ℝ)⁻¹ ^ 2 *
        ((∑ b, |a b|) ^ 2 - ‖∑ b, g b‖ ^ 2) := by
  unfold selectedMeanGradientMSE
  exact mul_le_mul_of_nonneg_left
    (selectedGradientMSE_upperBoundPropensity_le g a hA h_bound) (sq_nonneg _)


end Hagi.Probability


/-!
# MirrorHedgeCertificates

Суррогатные сертификаты Гиббса : сохранение сертификата при нижней оценке энтропии, bridge-тождество, декомпозиция зазора, compounding-оценки, mutual information и amortized policy bound.
-/

namespace Hagi.Probability

open Finset Real Filter

open Finset Real

open Finset Real in
/-- **Безопасность суррогата с нижней оценкой энтропии **:
если оценка энтропии Ĥ никогда не превышает истинную h,
то суррогатная свободная энергия E − Ĥ мажорирует
истинную E − h, и сертификат неожиданности s ≤ E − h
сохраняется по построению. -/
theorem proxy_cert_preserved (E h hhat s : ℝ)
    (hlow : hhat ≤ h) (hcert : s ≤ E - h) :
    s ≤ E - hhat := by
  linarith

/-- **Потеря сертификата для суррогата с верхней оценкой
энтропии **: если суррогат строго превышает
истинную энтропию и истинная свободная энергия в точности
отвечает сертификату, суррогатная свободная энергия
оказывается строго ниже него — граница AIF не
гарантируется (arXiv 2607.13612, Prop 2(ii)). -/
theorem proxy_cert_lost (E h hhat s : ℝ)
    (hup : h < hhat) (hexact : E - h = s) :
    E - hhat < s := by
  linarith

/-- **Мост сертификатов Гиббса **: на
равновесии Гиббса сертификат неожиданности
s ≤ F = −T·ln Z (тождество `gibbs_free_energy_identity`) сохраняется любым
суррогатом с нижней оценкой энтропии Ĥ ≤ T·S_γ. -/
theorem gibbs_cert_bridge {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (E : V → ℝ) (T : ℝ)
    (hT : 0 < T) (hhat s : ℝ)
    (hlow : hhat ≤ T * (-(∑ v : V, (Real.exp (-(E v)/T)
      / ∑ v : V, Real.exp (-(E v)/T))
      * Real.log (Real.exp (-(E v)/T)
        / ∑ v : V, Real.exp (-(E v)/T)))))
    (hcert : s ≤ -T * Real.log (∑ v : V,
      Real.exp (-(E v)/T))) :
    s ≤ (∑ v : V, (Real.exp (-(E v)/T)
        / ∑ v : V, Real.exp (-(E v)/T)) * E v) - hhat := by
  have hid := gibbs_free_energy_identity E T hT
  linarith

open Real in
/-- **Разложение зазора на три источника **:
зазор между суррогатной и истинной свободной энергией точно
разлагается на ошибку калибровки априорного распределения, смещение
оценщика и запас оптимизации (arXiv 2607.13612, Prop 1). -/
theorem gap_decomposition (F Fhat g1 g2 g3 : ℝ)
    (hgap : Fhat - F = g1 + g2 + g3) :
    abs (Fhat - F) = abs (g1 + g2 + g3) := by
  rw [hgap]

/-- **Смещение оценщика неположительно для суррогата с нижней
оценкой энтропии **: Gap II = Ĥ − h ≤ 0 всякий раз, когда
суррогат занижает энтропию. -/
theorem gapII_nonpos (h hhat : ℝ) (hlow : hhat ≤ h) :
    hhat - h ≤ 0 := by
  linarith

/-- **Плавная деградация, линейный запас **:
если источники зазора удовлетворяют |g1| ≤ c1, |g2| ≤ c2,
|g3| ≤ c3, то зазор между суррогатом и истиной подчиняется
оценке треугольника (arXiv 2607.13612, Cor 2(i)). -/
theorem gap_graceful (F Fhat g1 g2 g3 c1 c2 c3 : ℝ)
    (hgap : Fhat - F = g1 + g2 + g3)
    (h1 : abs g1 ≤ c1) (h2 : abs g2 ≤ c2)
    (h3 : abs g3 ≤ c3) :
    abs (Fhat - F) ≤ c1 + c2 + c3 := by
  rw [hgap, add_assoc]
  calc abs (g1 + (g2 + g3))
      ≤ abs g1 + abs (g2 + g3) :=
        abs_add_le g1 (g2 + g3)
    _ ≤ abs g1 + (abs g2 + abs g3) := by
        have := abs_add_le g2 g3
        linarith
    _ ≤ c1 + c2 + c3 := by
        linarith [h1, h2, h3]

open Real in
/-- **Накопление ошибки авторегрессии **:
если предиктор L-липшицев и каждый шаг отображает
e_t ↦ e_{t+1} ≤ L·e_t, исполненная ошибка за H шагов
растёт геометрически (arXiv 2607.13612, Thm 2(ii),
структура L^{2H} в квадратичной метрике). -/
theorem compounding_bound (L : ℝ) (hL : 0 ≤ L)
    (e : ℕ → ℝ) (he : ∀ t, e (t+1) ≤ L * e t)
    (n : ℕ) : e n ≤ L^n * e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 := he n
      calc e (n+1) ≤ L * e n := h1
        _ ≤ L * (L^n * e 0) := by
            exact mul_le_mul_of_nonneg_left ih hL
        _ = L^(n+1) * e 0 := by
            rw [pow_succ]; ring

/-- **Накопление в квадратичной метрике есть L^(2H) **:
в квадратичной метрике та же рекурсия шага даёт
e_H^2 ≤ (L^2)^H·e_0^2 — член O(L^(2H)) из
arXiv 2607.13612, Thm 2(ii). -/
theorem compounding_sq (L : ℝ) (hL : 0 ≤ L)
    (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (hsq : ∀ t, e (t+1)^2 ≤ (L^2) * e t^2)
    (n : ℕ) : e n^2 ≤ (L^2)^n * e 0^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 := hsq n
      have hL2 : (0:ℝ) ≤ L^2 := by nlinarith [hL]
      calc e (n+1)^2 ≤ L^2 * e n^2 := h1
        _ ≤ L^2 * ((L^2)^n * e 0^2) := by
            exact mul_le_mul_of_nonneg_left ih hL2
        _ = (L^2)^(n+1) * e 0^2 := by
            rw [pow_succ]; ring

open Finset Real in
/-- **Взаимная информация неотрицательна **:
I(X;Y) = KL(ρ ‖ μ₁×μ₂) ≥ 0 — информация, которую совместное
распределение несёт о зависимости своих маргиналов,
никогда не опускается ниже нуля
(прямое применение `finite_kl_nonneg`; эквивалентно `entropy_subadditive`). -/
theorem mutual_info_nonneg {V W : Type*} [Fintype V]
    [Fintype W] [Nonempty V] [Nonempty W]
    [DecidableEq V] [DecidableEq W]
    (ρ : V × W → ℝ)
    (hρ : ∀ p, 0 < ρ p) (hρ1 : ∑ p : V × W, ρ p = 1) :
    (0:ℝ) ≤ ∑ p : V × W, ρ p * Real.log
      (ρ p / ((∑ w : W, ρ (p.1, w))
        * (∑ v : V, ρ (v, p.2)))) := by
  set μ₁ : V → ℝ := fun v => ∑ w : W, ρ (v, w) with hμ₁
  set μ₂ : W → ℝ := fun w => ∑ v : V, ρ (v, w) with hμ₂
  have hμ₁pos : ∀ v, 0 < μ₁ v := by
    intro v
    have := Finset.sum_pos (fun w _ => hρ (v, w))
      ⟨Classical.arbitrary W, Finset.mem_univ _⟩
    rw [hμ₁]; exact this
  have hμ₂pos : ∀ w, 0 < μ₂ w := by
    intro w
    have := Finset.sum_pos (fun v _ => hρ (v, w))
      ⟨Classical.arbitrary V, Finset.mem_univ _⟩
    rw [hμ₂]; exact this
  set γ : V × W → ℝ := fun p => μ₁ p.1 * μ₂ p.2 with hγ
  have hγpos : ∀ p, 0 < γ p := fun p => by
    rw [hγ]; exact mul_pos (hμ₁pos p.1) (hμ₂pos p.2)
  have hμ₁s : ∑ v : V, μ₁ v = 1 := by
    rw [hμ₁, ← Fintype.sum_prod_type]; exact hρ1
  have hμ₂s : ∑ w : W, μ₂ w = 1 := by
    rw [hμ₂, Finset.sum_comm, ← Fintype.sum_prod_type]; exact hρ1
  have hγ1 : ∑ p : V × W, γ p = 1 := by
    show ∑ p : V × W, μ₁ p.1 * μ₂ p.2 = 1
    rw [Fintype.sum_prod_type]
    have hrow : ∀ v : V,
        ∑ w : W, μ₁ (v, w).1 * μ₂ (v, w).2 = μ₁ v := by
      intro v
      simp only []
      rw [← Finset.mul_sum, hμ₂s, mul_one]
    rw [Finset.sum_congr rfl (fun v _ => hrow v)]
    exact hμ₁s
  -- KL-выражение по определению совпадает с выражением в
  have hKL := finite_kl_nonneg ρ γ hρ hρ1 hγpos hγ1
  exact hKL

/-- **Потолок EFE **: ожидаемая свободная энергия
разлагается как G = P − I с прагматической ценностью P и
эпистемической (информационной) частью I ≥ 0; следовательно, EFE
никогда не превышает прагматическую ценность —
зазор состояние–эпистемика в точности равен взаимной
информации (структура Prop 6 из arXiv 2607.13612). -/
theorem efe_ceiling (G P I : ℝ)
    (hdecomp : G = P - I) (hI : 0 ≤ I) :
    G ≤ P := by
  linarith

open Real in
/-- **Гарантия политики для амортизированной EFE **: если
обученный суррогат Ĝ равномерно приближает истинную
ожидаемую свободную энергию с запасом c, политика,
минимизирующая Ĝ, исполняется в пределах 2c от оптимума
(структура Prop 7 из arXiv 2607.13612). -/
theorem amortized_policy_bound {Pol : Type*}
    (Ghat G : Pol → ℝ) (pih pis : Pol) (c : ℝ)
    (happrox : ∀ pi, abs (Ghat pi - G pi) ≤ c)
    (hmin : ∀ pi, Ghat pih ≤ Ghat pi) :
    G pih ≤ G pis + 2 * c := by
  have hA : ∀ pi : Pol, Ghat pi - G pi ≤ c :=
    fun pi => (abs_le.mp (happrox pi)).2
  have hB : ∀ pi : Pol, G pi - Ghat pi ≤ c :=
    fun pi => by
      have h := abs_le.mp (happrox pi)
      linarith
  have h3 := hmin pis
  linarith [hA pih, hA pis, hB pih]
/-- Достаточное условие посылки `η·ℓ ≤ 1/2` через клип потерь: ℓ(v) ≤ L и η ≤ 1/(2L)
дают её для всех v (HAGI_v2: клип 10, η = 0.05 — ровно граница). -/
theorem mwu_small_of_clip {V : Type*} [Fintype V] (ℓ : V → ℝ) (η L : ℝ) (hL : 0 < L)
    (hclip : ∀ v, ℓ v ≤ L) (hη : 0 ≤ η) (hηL : η ≤ 1 / (2 * L)) : ∀ v, η * ℓ v ≤ 1/2 := by
  intro v
  have : η * ℓ v ≤ η * L := mul_le_mul_of_nonneg_left (hclip v) hη
  have h2 : η * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right hηL (le_of_lt hL)
  have h3 : (1 / (2 * L)) * L = 1 / 2 := by field_simp
  rw [h3] at h2
  linarith

/-- **Цена пятого эксперта в regret-границе MWU.** Граница `mwu_sqrt_bound` зависит
от числа экспертов только через `√(η·L̄·ln N)`. Добавление одного точного эксперта
(N = 4 → 5) увеличивает границу не более чем на `√(η·L̄)`: корень субаддитивен,
а `ln(5/4) ≤ 1/4`. Если новый эксперт точен (его потери равны 0, как у словарного
эксперта на обучающем потоке), regret относительно него ограничен этой величиной. -/
theorem mwu_sqrt_bound_add_expert {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) :
    2 * Real.sqrt (η * L * Real.log 5)
      ≤ 2 * Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L) := by
  have hprod : 0 ≤ η * L := mul_nonneg hη.le hL
  have hlog : Real.log 5 = Real.log 4 + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; field_simp
  have hsmall : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num] at this
    exact this
  have hlogpos : (0 : ℝ) ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
  have h4 : (0 : ℝ) ≤ Real.log 4 := by positivity
  have hadd : η * L * Real.log 5 = η * L * Real.log 4 + η * L * Real.log (5 / 4) := by
    rw [hlog]; ring
  have hsq1 := Real.sq_sqrt (mul_nonneg hprod h4)
  have hsq2 := Real.sq_sqrt (mul_nonneg hprod hlogpos)
  have hle : η * L * Real.log 4 + η * L * Real.log (5 / 4)
      ≤ (Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L * Real.log (5 / 4))) ^ 2 := by
    have hsquare : (Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L * Real.log (5 / 4))) ^ 2
        = (Real.sqrt (η * L * Real.log 4)) ^ 2
          + (Real.sqrt (η * L * Real.log (5 / 4))) ^ 2
          + 2 * Real.sqrt (η * L * Real.log 4) * Real.sqrt (η * L * Real.log (5 / 4)) := by ring
    rw [hsquare, hsq1, hsq2]
    have hn : 0 ≤ 2 * Real.sqrt (η * L * Real.log 4) * Real.sqrt (η * L * Real.log (5 / 4)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  have hs1 : Real.sqrt (η * L * Real.log 5)
      ≤ Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L * Real.log (5 / 4)) := by
    rw [hadd]
    exact (Real.sqrt_le_sqrt hle).trans
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le
  have hs2 : Real.sqrt (η * L * Real.log (5 / 4)) ≤ Real.sqrt (η * L) / 2 := by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsmall hprod)
    have hsplit : η * L * (1 / 4) = (Real.sqrt (η * L) / 2) ^ 2 := by
      have := Real.sq_sqrt hprod; nlinarith
    rw [hsplit, Real.sqrt_sq (by positivity)] at this
    exact this
  linarith

/-- **Сертифицируемый шаг Mirror-Hedge.** Граница `mwu_sqrt_bound` требует `η·L ≤ 1/2`
  (`hsmall`). Автотюнер code-agent выбрал `η = 0.25` при `L = 8` ради `−4 B`: `η·L = 2`,
  шаг **вне сертификата** (граница регрета не применима). Сертифицированный максимум
  при `L = 8` — `η = 1/16`. -/
theorem hedge_eta_certified_spec (L : ℝ) (hL : 0 < L) (η : ℝ) :
    η * L ≤ 1/2 ↔ η ≤ 1/2 / L := by
  constructor
  · intro h; rw [le_div_iff₀ hL]; linarith
  · intro h; rw [le_div_iff₀ hL] at h; linarith

/-- `(0.25, 8)` не сертифицирован: `0.25·8 = 2 > 1/2`. -/
theorem hedge_eta_025_L8_not_certified : ¬ ((0.25 : ℝ) * 8 ≤ 1/2) := by norm_num

/-- `(1/16, 8)` сертифицирован (граница достигается). -/
theorem hedge_eta_1_16_L8_certified : ((1/16 : ℝ) * 8 ≤ 1/2) ∧
    ∀ η : ℝ, 1/2 / 8 < η → ¬ (η * 8 ≤ 1/2) := by
  refine ⟨by norm_num, fun η hη => ?_⟩
  have h8 : (1/16 : ℝ) * 8 = 1/2 := by norm_num
  have hη' : (1/16 : ℝ) < η := by
    rw [show (1/16 : ℝ) = 1/2/8 by norm_num]; exact hη
  intro hcontra
  linarith

end Hagi.Probability
