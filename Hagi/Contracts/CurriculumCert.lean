/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Contracts.ComputeToQuality
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Сертификаты учебной программы: фазовый учёт и цепочки зависимостей

Такт учебной программы: доказуемо ли важен ПОРЯДОК данных? Честный ответ
имеет две половины, обе приземлились как теоремы:

* БЕЗ ЗАВИСИМОСТИ ОТ ПОРЯДКА (отрицательный результат, сформулированный
  точно): в рамках фазового учёта скоростей — фиксированное двухфазное
  расписание, где каждая фаза есть интервал сертифицированных шагов со СВОИМ
  равномерным спуском (посылка о скорости спуска на фазу на интерфейсе
  носителя, скомпонованная в точности как `steps_to_quality` на фазу), —
  полная оценка есть СИММЕТРИЧНАЯ сумма `n₁·d₁ + n₂·d₂`, а идеализированный
  итог `curriculumTotal Δ₁ Δ₂ d₁ d₂ = Δ₁/d₁ + Δ₂/d₂` коммутирует
  (`curriculumTotal_comm`). Сертификат не может различить порядки фаз
  (`curriculum_phase_accounting_swap`):
  порядок сам по себе НЕ сертифицирован
  как значимый в разложении на сумму.

* С ЗАВИСИМОСТЬЮ ОТ ПОРЯДКА (где порядок КОНСТИТУТИВЕН): единственный честный
  механизм — посылка разогрева: скорость более поздней фазы может быть
  сертифицирована только ПРИ УСЛОВИИ конечной точки более ранней фазы
  (например, условия зазора, разблокированные при качестве `q₁`).
  `curriculum_
  dependency_chain` несёт посылку спуска второй фазы как УСЛОВНУЮ,
  (`objective (t n₁) ≤ q₁ → d₂ ≤ drop`), сертификат фазы 1 её разряжает, а
  фаза 2 телескопируется от СВОЕЙ конечной точки (посылка зазора в `t n₁`, а
  не в `t 0`). ОБРАТНЫЙ порядок не медленнее — он НЕ СЕРТИФИЦИРОВАН: у
  условной посылки нет разряженного антецедента. Содержание — сертификация, а
  не оптимальность.

Носители (все приземлились, ЦИТИРУЮТСЯ, не доказываются заново)
`Hagi.Model.CEDescent` (скорость спуска: на безопасном шаге сертифицированный
спуск в точности `2·A²/R²` по `ceOneHot_safeStep_le_
residual` — no constant is baked in here) `Hagi.Cert.CertStepGen`
(поле спуска + `trajectory_telescope_gen`) `Hagi.Contracts.ComputeToQuality`
(`steps_to_quality`, `budget_telescope_gen`).

Честный охват: фиксированное двухфазное расписание (нет адаптивного выбора
учебной программы: двухфазная форма несёт всё содержание); только
детерминированные посылки спуска (интерфейс); нет утверждения, что
сертифицировано ⇒ эмпирически лучше; числа живут только в числовых леммах
`Anchor`.
-/

set_option linter.style.header false

namespace Hagi.Contracts.CurriculumCert

variable {S TaskId : Type*}
variable (M : Hagi.Cert.SystemMetrics S TaskId) (obl : Hagi.Cert.StepObligations TaskId)

/-! ## Идеализированный двухфазный итог (учёт, свободный от порядка) -/

/-- **Учебный итог** — идеализированный
учётный функционал с минимальным свидетелем по
фазам: фаза i вносит `Δᵢ/dᵢ` (её зазор над её равномерным сертифицированным спуском;
форма `totalComputeProduct` на фазу). -/
noncomputable def curriculumTotal (Δ₁ Δ₂ d₁ d₂ : ℝ) : ℝ := Δ₁ / d₁ + Δ₂ / d₂

/-- **Отрицательный результат без зависимости от порядка, точная форма**:
идеализированный двухфазный итог КОММУТИРУЕТ — `curriculumTotal Δ₁ Δ₂ d₁ d₂ =
curriculumTotal Δ₂ Δ₁ d₂ d₁`.
В разложении на сумму ничто не различает порядок фаз: значение сертификата расписания
учебной программы симметрично (честный предел фазового учёта скоростей). -/
theorem curriculumTotal_comm (Δ₁ Δ₂ d₁ d₂ : ℝ) :
    curriculumTotal Δ₁ Δ₂ d₁ d₂ = curriculumTotal Δ₂ Δ₁ d₂ d₁ := by
  unfold curriculumTotal; ring

/-! ## ГЛАВНАЯ 1: фазовый учёт скоростей (без зависимости от порядка) -/

/-- **ГЛАВНАЯ 1 — фазовый учёт учебной программы**: смешанная двухфазная учебная
программа на ОДНОЙ траектории (фаза 1 =
сертифицированные шаги [0, n₁) с равномерным
спуском `d₁`; фаза 2 = шаги [n₁, n₁+n₂) с равномерным спуском `d₂`) закрывает полный
зазор СУММОЙ спусков по фазам: при `Δ₀ = objective (t 0) − ε ≤ n₁·d₁ + n₂·d₂` пол
качества достигается после `n₁+n₂` шагов. Оценка есть симметричная сумма — см.
`curriculum_phase_accounting_swap` о том, что это утверждает и НЕ утверждает о
порядке. -/
theorem curriculum_phase_accounting (deltaLevel : S → ℝ)
    (ε d₁ d₂ : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd1 : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps j).drop)
    (hd2 : ∀ j ∈ Finset.range n₂, d₂ ≤ (steps (n₁ + j)).drop)
    (hgap : M.objective (t 0) - ε ≤ n₁ * d₁ + n₂ * d₂) :
    M.objective (t (n₁ + n₂)) ≤ ε := by
  have htel := Hagi.Cert.trajectory_telescope_gen M obl deltaLevel (n₁ + n₂) t steps
  rw [Finset.sum_range_add (fun j => (steps j).drop) n₁ n₂] at htel
  have h1 : n₁ * d₁ ≤ ∑ j ∈ Finset.range n₁, (steps j).drop := by
    calc n₁ * d₁ = ∑ _j ∈ Finset.range n₁, d₁ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range n₁, (steps j).drop := Finset.sum_le_sum hd1
  have h2 : n₂ * d₂ ≤ ∑ j ∈ Finset.range n₂, (steps (n₁ + j)).drop := by
    calc n₂ * d₂ = ∑ _j ∈ Finset.range n₂, d₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range n₂, (steps (n₁ + j)).drop := Finset.sum_le_sum hd2
  linarith

/-- **ГЛАВНАЯ 1, следствие о перестановке — честное утверждение без зависимости от
порядка**: ТО ЖЕ заключение верно для расписания с переставленными фазами (сначала
шаги с `d₂`, их `n₂`, затем `n₁` шагов с `d₁`) при переставленных посылках на
интервалах. Сертификат не может различить два порядка: фазовый учёт скоростей
доказуемо СИММЕТРИЧЕН — порядок сам по себе НЕ сертифицирован как значимый в
разложении на сумму (отрицательный результат этого такта, сформулированный как
теорема, а не спрятанный). -/
theorem curriculum_phase_accounting_swap (deltaLevel : S → ℝ)
    (ε d₁ d₂ : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd2' : ∀ j ∈ Finset.range n₂, d₂ ≤ (steps j).drop)
    (hd1' : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps (n₂ + j)).drop)
    (hgap : M.objective (t 0) - ε ≤ n₂ * d₂ + n₁ * d₁) :
    M.objective (t (n₂ + n₁)) ≤ ε :=
  curriculum_phase_accounting M obl deltaLevel ε d₂ d₁ n₂ n₁ t steps hd2' hd1' hgap

/-! ## ГЛАВНАЯ 2: цепочка зависимостей (где порядок КОНСТИТУТИВЕН) -/

/-- **ГЛАВНАЯ 2 — цепочка зависимостей учебной программы**: двухфазный
сертификат, упорядоченный по зависимостям. Фаза 1 имеет БЕЗУСЛОВНУЮ скорость
`d₁` и закрывается до промежуточного гейта `q₁`
(`objective (t 0) − q₁ ≤ n₁·d₁` ⟹ `objective (t n₁) ≤ q₁`
`steps_to_quality`). Скорость `d₂` фазы 2 — фазово-условная величина
`d₂(q₁)`: её посылка спуска сертифицирована ТОЛЬКО ПРИ конечной точке фазы 1
(`hd2` — УСЛОВНАЯ посылка: `objective (t n₁) ≤ q₁ → d₂ ≤ drop_j`; прочтение
как разогрева: например, условия зазора, разблокированные при качестве q₁).
Цепочка замыкается по построению:
сертификат фазы 1 РАЗРЯЖАЕТ условие, а фаза
2 телескопируется от СВОЕЙ конечной точки (посылка зазора есть
`objective (t n₁) − ε ≤ n₂·d₂`, измеренная на выходе фазы 1, а не в `t 0` —
учёт цепочки).

Честный охват: ОБРАТНЫЙ порядок не медленнее — он НЕ СЕРТИФИЦИРОВАН: при
обратном порядке фаз у условной посылки нет разряженного антецедента (ничто
не сертифицирует `objective ≤ q₁` на новой границе фаз). Содержание —
сертификация, а не оптимальность; идеализированный итог с зависимостью
`Δ₁/d₁ + Δ₂/d₂(q₁)` НЕ симметричен относительно итога `curriculumTotal_comm`
— второе слагаемое вычисляется в достигнутом качестве. -/
theorem curriculum_dependency_chain (deltaLevel : S → ℝ)
    (ε q₁ d₁ d₂ : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd1 : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps j).drop)
    (hgap1 : M.objective (t 0) - q₁ ≤ n₁ * d₁)
    (hd2 : ∀ j ∈ Finset.range n₂,
      M.objective (t n₁) ≤ q₁ → d₂ ≤ (steps (n₁ + j)).drop)
    (hgap2 : M.objective (t n₁) - ε ≤ n₂ * d₂) :
    M.objective (t n₁) ≤ q₁ ∧ M.objective (t (n₁ + n₂)) ≤ ε := by
  refine ⟨Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
    q₁ d₁ n₁ t steps hd1 hgap1, ?_⟩
  exact Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
    ε d₂ n₂ (fun j => t (n₁ + j)) (fun j => steps (n₁ + j))
    (fun j hj => hd2 j hj
      (Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
        q₁ d₁ n₁ t steps hd1 hgap1)) hgap2

/-! ## Сертификат упаковки -/

/-- **ГЛАВНАЯ 3 — сертификат учебной программы** (три книги в форме
`compute_budget_certificate`): расписание, упорядоченное по зависимостям, одновременно
закрывает ПРОМЕЖУТОЧНЫЙ гейт (`objective (t n₁) ≤ q₁`), ОКОНЧАТЕЛЬНЫЙ пол
(`objective (t (n₁+n₂)) ≤ ε`, цепочка) и вычислительную книгу в точности
(`budget (t (n₁+n₂)) = budget (t 0) −
(n₁+n₂)·W` `budget_telescope_gen`
по конкатенированному расписанию). Один сертификат, три книги. -/
theorem curriculum_certificate (deltaLevel : S → ℝ)
    (ε q₁ d₁ d₂ W : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd1 : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps j).drop)
    (hgap1 : M.objective (t 0) - q₁ ≤ n₁ * d₁)
    (hd2 : ∀ j ∈ Finset.range n₂,
      M.objective (t n₁) ≤ q₁ → d₂ ≤ (steps (n₁ + j)).drop)
    (hgap2 : M.objective (t n₁) - ε ≤ n₂ * d₂)
    (hW : ∀ j ∈ Finset.range (n₁ + n₂), (steps j).budgetSpend = W) :
    M.objective (t n₁) ≤ q₁
      ∧ M.objective (t (n₁ + n₂)) ≤ ε
      ∧ M.budget (t (n₁ + n₂)) = M.budget (t 0) - (n₁ + n₂) * W := by
  refine ⟨(curriculum_dependency_chain M obl deltaLevel ε q₁ d₁ d₂ n₁ n₂ t
    steps hd1 hgap1 hd2 hgap2).1, ?_, ?_⟩
  · exact (curriculum_dependency_chain M obl deltaLevel ε q₁ d₁ d₂ n₁ n₂ t
      steps hd1 hgap1 hd2 hgap2).2
  · have hbt := Hagi.Contracts.ComputeToQuality.budget_telescope_gen M obl
      deltaLevel (n₁ + n₂) t steps
    rw [Finset.sum_congr rfl (fun j hj => hW j hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add] at hbt
    exact hbt

/-! ## Числовые якоря: Δ₁ = Δ₂ = 1, d₁ = 0.1, d₂ = 0.05 после q₁ -/

namespace Anchor

/-- Учебный итог якоря: при зазоре фазы 1 равном 1 и скорости 1/10 и зазоре фазы 2
равном 1 при скорости разогрева 1/20 (= 0.05, сертифицированной только после q₁)
идеализированный итог равен 10 + 20 = 30 сертифицированных шагов (norm_num). -/
theorem anchor_total : curriculumTotal 1 1 ((1 : ℝ) / 10) ((1 : ℝ) / 20) = 30 := by
  unfold curriculumTotal; norm_num

/-- Якорь, ПЕРЕСТАВЛЕННЫЙ: учёт без зависимости от порядка даёт ТО ЖЕ число 30 при
обмене фаз — симметрия `curriculumTotal_comm` на якорных значениях (norm_num).
Заметьте, это только прочтение УЧЁТА: оно
НЕ сертифицирует переставленное расписание
при посылке зависимости `d₂(q₁)` (тот сертификат не переносится — пункт честности
ГЛАВНОЙ 2). -/
theorem anchor_total_swap :
    curriculumTotal 1 1 ((1 : ℝ) / 20) ((1 : ℝ) / 10) = 30 := by
  unfold curriculumTotal; norm_num

end Anchor

section CurriculumKKT

/-- **ККТ-оптимум распределения шагов по доменам (CurriculumScheduler).** Для
`F(d) = Σ_i Δ_i/d_i` (выигрыш на шаг) при `Σ d_i = D`, `d_i > 0`, `Δ_i > 0`: минимум
достигается при `d_i ∝ √Δ_i` и равен `(Σ √Δ_i)²/D`. Нижняя граница — Коши–Буняковский:
`(Σ √Δ_i)² = (Σ (√Δ_i/√d_i)·√d_i)² ≤ (Σ Δ_i/d_i)·D`. Это обосновывает доли OR-Tools
(`{'D0': 1, 'D1': 3, …}`): домен с бо́льшим Δ_i получает `√Δ_i`-пропорционально больше шагов. -/
theorem curriculum_steps_kkt_lower (n : ℕ) (Δ d : Fin n → ℝ) (D : ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hd : ∀ i, 0 < d i) (hsum : (∑ i, d i) = D) :
    (∑ i, Real.sqrt (Δ i)) ^ 2 ≤ (∑ i, Δ i / d i) * D := by
  have hsq : ∀ i, 0 < Real.sqrt (Δ i) * Real.sqrt (d i) := fun i => mul_pos (Real.sqrt_pos.2 (hΔ i)) (Real.sqrt_pos.2 (hd i))
  -- Коши–Буняковский: (Σ a_i b_i)² ≤ (Σ a_i²)(Σ b_i²), a_i = √Δ_i/√d_i, b_i = √d_i
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (Δ i) / Real.sqrt (d i)) (fun i => Real.sqrt (d i))
  have ha : ∀ i, (Real.sqrt (Δ i) / Real.sqrt (d i)) ^ 2 = Δ i / d i := by
    intro i
    rw [div_pow, Real.sq_sqrt (hΔ i).le, Real.sq_sqrt (hd i).le]
  have hb : ∀ i, (Real.sqrt (d i)) ^ 2 = d i := fun i => Real.sq_sqrt (hd i).le
  have hab : ∀ i, (Real.sqrt (Δ i) / Real.sqrt (d i)) * Real.sqrt (d i) = Real.sqrt (Δ i) := by
    intro i
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 (hd i)))]
  simp only [ha, hb, hab, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin] at hC
  rw [← hsum]
  nlinarith [hC]

/-- **Оптимум достигается при `d_i = D·√Δ_i/Σ√Δ_j`.** Тогда `Σ Δ_i/d_i = (Σ√Δ_i)²/D`. -/
theorem curriculum_steps_kkt_attained (n : ℕ) (Δ : Fin n → ℝ) (D : ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hD : 0 < D) (hS : 0 < ∑ j, Real.sqrt (Δ j)) :
    let d : Fin n → ℝ := fun i => D * Real.sqrt (Δ i) / (∑ j, Real.sqrt (Δ j))
    (∑ i, d i) = D ∧ (∑ i, Δ i / d i) = (∑ i, Real.sqrt (Δ i)) ^ 2 / D := by
  intro d
  constructor
  · unfold d
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ (ne_of_gt hS)]
  · have hdi : ∀ i, 0 < d i := fun i => div_pos (mul_pos hD (Real.sqrt_pos.2 (hΔ i))) hS
    have h1 : ∀ i, Δ i / d i = Real.sqrt (Δ i) * (∑ j, Real.sqrt (Δ j)) / D := by
      intro i
      unfold d
      have hs : Real.sqrt (Δ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hΔ i))
      field_simp [ne_of_gt hD, hs, ne_of_gt hS]
      rw [Real.sq_sqrt (hΔ i).le]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, ← Finset.sum_mul, div_eq_mul_inv]
    ring

/-- **Двойственная оценка с учётом забывания (ККТ).** Задача: min `Σ Δ_i/d_i`
при `Σ d_i = D`, `Σ w_i d_i ≤ W` (w_i = ρ_i — коэффициент забывания домена, W ≤ 0.10·D).
Лагранжиан `L = ΣΔ/d + λ(Σd − D) + μ(Σw d − W)`; стационарность: `d_i = √(Δ_i/(λ+μw_i))`.
Для любых λ ≥ 0, μ ≥ 0 с `λD + μW > 0` верна двойственная нижняя граница
`F(d) ≥ (Σ √(Δ_i(λ+μw_i)))²/(λD + μW)` — Коши с `a_i = √(Δ_i/d_i)`, `b_i = √(v_i d_i)`, `v = λ+μw`.
При μ = 0, λ = 1 — 14j. Максимум по (λ, μ) — точное значение (сильная двойственность,
F выпукла). Домен с большим забыванием w_i получает долю `∝ √(Δ_i/(λ+μw_i))` — меньше. -/
theorem curriculum_forget_dual_bound (n : ℕ) (Δ d w : Fin n → ℝ) (D W lam mu : ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 ≤ w i)
    (hD : 0 < D) (hW : 0 ≤ W) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsum : (∑ i, d i) = D) (hforget : (∑ i, w i * d i) ≤ W) :
    (∑ i, Real.sqrt (Δ i * (lam + mu * w i))) ^ 2
      ≤ (∑ i, Δ i / d i) * (lam * D + mu * W) := by
  have hv : ∀ i, 0 ≤ lam + mu * w i := fun i => add_nonneg hlam (mul_nonneg hmu (hw i))
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (Δ i / d i)) (fun i => Real.sqrt ((lam + mu * w i) * d i))
  have ha : ∀ i, Real.sqrt (Δ i / d i) ^ 2 = Δ i / d i := fun i => Real.sq_sqrt (div_pos (hΔ i) (hd i)).le
  have hb : ∀ i, Real.sqrt ((lam + mu * w i) * d i) ^ 2 = (lam + mu * w i) * d i :=
    fun i => Real.sq_sqrt (mul_nonneg (hv i) (hd i).le)
  have hab : ∀ i, Real.sqrt (Δ i / d i) * Real.sqrt ((lam + mu * w i) * d i)
      = Real.sqrt (Δ i * (lam + mu * w i)) := by
    intro i
    rw [← Real.sqrt_mul (div_pos (hΔ i) (hd i)).le]
    congr 1
    field_simp [ne_of_gt (hd i)]
  simp only [ha, hb, hab] at hC
  have hsumw : (∑ i, (lam + mu * w i) * d i) = lam * D + mu * (∑ i, w i * d i) := by
    have hterm : ∀ i, (lam + mu * w i) * d i = lam * d i + mu * (w i * d i) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
      ← Finset.mul_sum]
  rw [hsumw] at hC
  have hF : 0 ≤ ∑ i, Δ i / d i := Finset.sum_nonneg fun i _ => (div_pos (hΔ i) (hd i)).le
  refine hC.trans (mul_le_mul_of_nonneg_left ?_ hF)
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hforget hmu)

/-- **Проверка забывания: шум измерения скорости забывания.** Для домена i CE до/после D чужих
шагов измеряется с ошибкой ≤ ε (пробный батч, Clopper–Pearson 14n). Истинная скорость
`w = (CE_after − CE_before)/D`, измеренная `ŵ = (ĈE_after − ĈE_before)/D`; тогда
`|ŵ − w| ≤ 2ε/D` — при D ≥ 2ε/δ_w шум ≤ δ_w. Для 14m (Σ w d ≤ W) это даёт робастность:
при W ≥ Σ d·ŵ + 2ε/D·Σd ограничение забывания выполнено и для истинных w. -/
theorem forget_rate_noise_bound (CEb CEa ĈEb ĈEa D ε : ℝ)
    (hD : 0 < D) (hε : 0 ≤ ε) (hb : |ĈEb - CEb| ≤ ε) (ha : |ĈEa - CEa| ≤ ε) :
    |(ĈEa - ĈEb) / D - (CEa - CEb) / D| ≤ 2 * ε / D := by
  have h1 : (ĈEa - ĈEb) - (CEa - CEb) = (ĈEa - CEa) - (ĈEb - CEb) := by ring
  rw [← sub_div, h1, abs_div, abs_of_pos hD]
  have h2 : |(ĈEa - CEa) - (ĈEb - CEb)| ≤ 2 * ε :=
    calc |(ĈEa - CEa) - (ĈEb - CEb)| ≤ |ĈEa - CEa| + |ĈEb - CEb| := abs_sub _ _
      _ ≤ ε + ε := add_le_add ha hb
      _ = 2 * ε := by ring
  exact (div_le_div_of_nonneg_right h2 hD.le)

end CurriculumKKT



end Hagi.Contracts.CurriculumCert
