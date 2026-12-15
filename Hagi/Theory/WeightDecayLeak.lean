/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Theory.Continual
import Mathlib.Tactic

set_option relaxedAutoImplicit false

/-!
# Утечка weight decay — инвариант памяти GPM при затухании

Грань проекции weight decay: в отличие от
`Hagi.Step.WeightDecay` (затухание как неявный шар НОРМЫ), здесь
вопрос в том, ГДЕ живёт шаг затухания относительно
защищённого подпространства непрерывного обучения.

* `wd_proj_preserves`: ПРОЕЦИРУЕМЫЙ weight decay — обновление
  `W ← W − ηλ·(W − W·P)` (затухание только в дополнении к
  GPM-защищённой оболочке, `W − W·P = W·P⊥`) оставляет защищённую
  (параллельную) компоненту `W·P` инвариантной ТОЧНО. Это
  машинно-проверенная форма измеренного в эксперименте HAGI_v2
  проецированного SubspaceLeak 5.68e-15 (измерено) — численный нуль вместо точного.
* `naive_decay_leak`: НАИВНЫЙ weight decay `W ← (1 − ηλ)·W`
  сжимает защищённую компоненту на ТОЧНЫЙ множитель
  (1 − ηλ) < 1 — строгая утечка памяти (наивный SubspaceLeak
  1.945 эксперимента). Затухание тянет память старой задачи
  к нулю, ВКЛЮЧАЯ защищённые направления.
* `wd_gpm_step_sound`: полный шаг GPM — произвольное
  обновление в дополнении `ΔC` (проекция момента / полярный NS-
  оператор / проецированный EF21: любой чёрный ящик с `ΔC·P = 0`)
  плюс проецированный weight decay — сохраняет защищённую
  компоненту точно.

Гипотеза на проектор — только идемпотентность `P * P = P`
(слабее, чем `Pᵀ = P` из `proj_compl_orth`; симметрия
никогда не используется — строки `W` проецируются справа).

Потребляет `Hagi.Theory.Continual` (`nrm`); импорт внутри того же слоя
в `Hagi/Theory` — разрешённый DAG папок.
-/

open scoped Matrix
open Hagi.Theory.GPMRelaxed

namespace Hagi.Theory.WeightDecayLeak

variable {m n : ℕ}

/-- **nrm_smul**: норма строки `Hagi.Theory.GPMRelaxed.nrm`
абсолютно однородна — масштабирование скаляром масштабирует норму. -/
theorem nrm_smul (a : ℝ) (v : Fin n → ℝ) :
    nrm (a • v) = |a| * nrm v := by
  have hn : (0:ℝ) ≤ ∑ i, v i * v i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsum : (∑ i, (a • v) i * (a • v) i) = a * a * ∑ i, v i * v i := by
    have hcongr : (∑ i, (a • v) i * (a • v) i)
        = ∑ i, a * a * (v i * v i) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, Finset.mul_sum]
  show Real.sqrt (∑ i, (a • v) i * (a • v) i)
    = |a| * Real.sqrt (∑ i, v i * v i)
  rw [hsum, Real.sqrt_mul (mul_self_nonneg a),
    Real.sqrt_mul_self_eq_abs a]

/-- **proj_compl_mul_cancel**: для идемпотентного проектора
дополнение обнуляет защищённую оболочку справа:
`(1 − P) * P = 0`. Чистая алгебра, симметрия не нужна. -/
theorem proj_compl_mul_cancel (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P * P = P) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - P) * P = 0 := by
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - P) * P
      = (1 : Matrix (Fin n) (Fin n) ℝ) * P - P * P := Matrix.sub_mul _ _ _
  rw [h1, Matrix.one_mul, hP, sub_self]

/-- **wd_compl_annihilates**: компонента в дополнении
`W − W * P = W·P⊥` имеет нулевую параллельную проекцию — применённое
к ней затухание не может затронуть защищённую оболочку. -/
theorem wd_compl_annihilates (W : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) :
    (W - W * P) * P = 0 := by
  have e1 : W - W * P = W * ((1 : Matrix (Fin n) (Fin n) ℝ) - P) := by
    conv_lhs => arg 1; rw [← Matrix.mul_one (W : Matrix (Fin m) (Fin n) ℝ)]
    exact (Matrix.mul_sub W (1 : Matrix (Fin n) (Fin n) ℝ) P).symm
  rw [e1, Matrix.mul_assoc, proj_compl_mul_cancel P hP, Matrix.mul_zero]

/-- **wd_proj_preserves (invariant)**: ПРОЕЦИРУЕМЫЙ weight
  decay — `W' = W − ηλ • (W − W * P)`, т.е. затухание только в
дополнении `W − W * P = W·P⊥` защищённой оболочки —
оставляет защищённую (параллельную) компоненту `W * P` ТОЧНО
инвариантной. Строка эксперимента с проецированным затуханием
(SubspaceLeak 5.68e-15, измерено) — этот точный нуль с точностью до плавающей точки. -/
theorem wd_proj_preserves (W : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (c : ℝ) :
    (W - c • (W - W * P)) * P = W * P := by
  rw [Matrix.sub_mul, Matrix.smul_mul, wd_compl_annihilates W P hP,
    smul_zero, sub_zero]

/-- **naive_decay_parallel**: НАИВНЫЙ weight decay
`W ← (1 − c) • W` действует на защищённую компоненту как умножение
на скаляр с ТЕМ ЖЕ множителем `(1 − c)` — затухание тянет
память к нулю, включая защищённые направления. -/
theorem naive_decay_parallel (W : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    ((1 - c) • W) * P = (1 - c) • (W * P) := by
  exact Matrix.smul_mul _ _ _

/-- **naive_decay_norm (exact leak identity)**: при
`0 ≤ c ≤ 1` наивно затухающая защищённая компонента каждой строки
имеет норму РОВНО `(1 − c) * ‖row of W * P‖` — память сжимается
на точный множитель затухания, а не по оценке. -/
theorem naive_decay_norm (W : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc1 : c ≤ 1) (i : Fin m) :
    nrm ((((1 - c) • W) * P) i) = (1 - c) * nrm ((W * P) i) := by
  rw [naive_decay_parallel]
  show nrm ((1 - c) • (W * P) i) = (1 - c) * nrm ((W * P) i)
  rw [nrm_smul, abs_of_nonneg (by linarith)]

/-- **naive_decay_leak (strict)**: если защищённая
компонента строки `i` нетривиальна и `0 < c < 1`, один наивный
шаг weight decay СТРОГО сжимает её — строгая утечка памяти. Это
теорема за наивным SubspaceLeak 1.945 эксперимента:
без проектирования затухания в дополнение защита GPM
не защищает. -/
theorem naive_decay_leak (W : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (i : Fin m)
    (hne : nrm ((W * P) i) ≠ 0) :
    nrm ((((1 - c) • W) * P) i) < nrm ((W * P) i) := by
  have hpos : 0 < nrm ((W * P) i) :=
    lt_of_le_of_ne (by unfold nrm; exact Real.sqrt_nonneg _)
      (Ne.symm hne)
  rw [naive_decay_norm W P c hc1.le i]
  have hlt : (1 - c) * nrm ((W * P) i) < 1 * nrm ((W * P) i) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  linarith

/-- **compl_step_preserves**: любое обновление, целиком живущее
в дополнении к защищённой оболочке (`ΔC * P = 0`), оставляет
защищённую компоненту точно инвариантной — интерфейс чёрного ящика
для проекции момента, полярных/NS-операторов и
проецированных компрессоров EF21: одна гипотеза, без внутренностей. -/
theorem compl_step_preserves (W ΔC : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hC : ΔC * P = 0) :
    (W + ΔC) * P = W * P := by
  rw [Matrix.add_mul, hC, add_zero]

/-- **wd_gpm_step_sound (main)**: ПОЛНЫЙ шаг непрерывного
обучения GPM — обновление в дополнении `ΔC` (любой из механизмов
в проецированной форме, хранится как чёрный ящик `ΔC * P = 0`)
с последующим ПРОЕЦИРУЕМЫМ weight decay — сохраняет защищённую
компоненту точно. Композиция `compl_step_preserves` с
`wd_proj_preserves`: при проецированном затухании weight decay никогда
не разрушает память старой задачи, которую защищает проекция GPM. -/
theorem wd_gpm_step_sound (W ΔC : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P * P = P) (hC : ΔC * P = 0) (c : ℝ) :
    (W - ΔC - c • (W - W * P)) * P = W * P := by
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, hC,
    wd_compl_annihilates W P hP, smul_zero, sub_zero, sub_zero]

/-- Мультипликативное затухание `(1 − ηλ)^T` за `T` шагов не опускается ниже
`1 − T·ηλ` (Bernoulli). Измерено (scripts/ab_wd_quant.py): 60 шагов, η = 3e-3,
λ ∈ [1e-5, 1e-2] дают `T·ηλ ≤ 1.8e-3` — норма весов 16.17 при всех λ,
квантованный CE 3.0326 → 3.0330. В этом горизонте λ не влияет на веса:
«оптимальный λ» — вопрос горизонта `T`, а не подбора. -/
theorem decay_horizon (eta lam : ℝ) (h : eta * lam ≤ 1) (T : ℕ) :
    1 - T * (eta * lam) ≤ (1 - eta * lam) ^ T := by
  have := one_add_mul_le_pow (a := -(eta * lam)) (by linarith) T
  convert this using 1 <;> ring_nf
/-- Необходимое условие: чтобы за `T` шагов усадить вес на долю `ρ`, шаг затухания
должен быть не меньше `ρ/(T·η)` — иначе Bernoulli `(1 − x)^T ≥ 1 − Tx` не даёт
нужной усадки. Код (`λ = 1e-4`, `η = 3e-3`, `T = 60`): `ρ ≤ T·ηλ = 1.8e-3` — за
цикл усадка не больше 0.2 %, λ не влияет на веса (honest gap закрыт: λ
выбирается из цели `(ρ, T)`, а не подбирается). -/
theorem decay_lambda_ge (eta lam rho : ℝ) (hη : 0 < eta) (T : ℕ) (hT : 0 < T) (_hrho : 0 ≤ rho)
    (hhl : eta * lam ≤ 1) (h : (1 - eta * lam) ^ T ≤ 1 - rho) : rho / (eta * T) ≤ lam := by
  have h1 : 1 - T * (eta * lam) ≤ 1 - rho := le_trans (decay_horizon eta lam hhl T) h
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [div_le_iff₀ (mul_pos hη hT')]
  have h2 : rho ≤ (T : ℝ) * (eta * lam) := by linarith
  calc lam * (eta * (T : ℝ)) = (T : ℝ) * (eta * lam) := by ring
    _ ≥ rho := h2

end Hagi.Theory.WeightDecayLeak
