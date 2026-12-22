/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Hagi.Model.SoftmaxPerturb
import Hagi.Architecture.GpmBasisMerge

/-!
# RepairLoop — цикл ремонта забывания: блоки растут, наихудшая CE не растёт

`unified.py`: пока `max_i (post_i − pre_i) > WORST_TOL` и лимит блоков
позволяет — добавить блок-тождество, обучить только его на окнах старых
доменов, мерить заново; нет улучшения → снять блок (точный откат) и стоп.

* `step` — раунд: принять (`k+1`, `f'`) только если `f' < f` и `k < max`;
  иначе откат (`k`, `f`);
* `loop` — структурная рекурсия по топливу `T` ⇒ завершение за ≤ `T` раундов;
* `loop_blocks_bounds` — `k ≤ blocks ≤ max`;
* `loop_f_le` — наихудшая CE не возрастает: каждый принятый раунд её снижает,
  каждый отклонённый — возвращает прежнюю;
* `no_tol_guarantee` — честная граница: допуск не гарантирован — при стагнации
  выше `tol` цикл завершается с `f > tol`; код фиксирует остаток откатом.
-/

namespace Hagi.Unified.RepairLoop

/-- Один раунд ремонта: принять блок, если наихудшая CE строго упала и лимит
блоков не исчерпан; иначе — откат (снять блок, сохранить `k` и `f`). -/
noncomputable def step (max : ℕ) (k : ℕ) (f f' : ℝ) : ℕ × ℝ :=
  if f' < f ∧ k < max then (k + 1, f') else (k, f)
theorem step_k_bounds (max k : ℕ) (f f' : ℝ) (hk : k ≤ max) :
    k ≤ (step max k f f').1 ∧ (step max k f f').1 ≤ max := by
  unfold step
  split
  · rename_i h; omega
  · exact ⟨le_refl k, hk⟩
theorem step_f_le (max k : ℕ) (f f' : ℝ) : (step max k f f').2 ≤ f := by
  unfold step
  split
  · rename_i h; linarith [h.1]
  · exact le_refl f
/-- Цикл по топливу `T`: structural recursion; стоп при откате или исчерпании. -/
noncomputable def loop : ℕ → ℕ → ℕ → ℝ → (ℕ → ℝ) → ℕ × ℝ
  | 0, _, k, f, _ => (k, f)
  | T + 1, max, k, f, f' =>
    let r := step max k f (f' T)
    if r.1 = k then r else loop T max r.1 r.2 f'
theorem loop_blocks_bounds (T max k : ℕ) (f : ℝ) (f' : ℕ → ℝ) (hk : k ≤ max) :
    k ≤ (loop T max k f f').1 ∧ (loop T max k f f').1 ≤ max := by
  induction T generalizing k f with
  | zero => exact ⟨le_refl k, hk⟩
  | succ T ih =>
    rw [loop]
    have hb := step_k_bounds max k f (f' T) hk
    by_cases hstop : (step max k f (f' T)).1 = k
    · simp only [hstop, if_true]; exact ⟨le_refl k, hk⟩
    · simp only [hstop, ite_false]
      rcases ih (step max k f (f' T)).1 (step max k f (f' T)).2 hb.2 with ⟨h1, h2⟩
      exact ⟨hb.1.trans h1, h2⟩
theorem loop_f_le (T max k : ℕ) (f : ℝ) (f' : ℕ → ℝ) : (loop T max k f f').2 ≤ f := by
  induction T generalizing k f with
  | zero => exact le_refl f
  | succ T ih =>
    rw [loop]
    have hf := step_f_le max k f (f' T)
    by_cases hstop : (step max k f (f' T)).1 = k
    · simp only [hstop, if_true]; exact hf
    · simp only [hstop, ite_false]
      exact (ih _ _).trans hf

/-- Цикл ремонта НЕ гарантирует достижения допуска: если наихудшая CE
стагнирует выше `tol` (кандидат не лучше текущего), цикл завершается с
`f > tol` — остаток забывания, который код фиксирует откатом. -/
theorem no_tol_guarantee (max : ℕ) (f : ℝ) (hf : 0 < f) (tol : ℝ) (htol : tol < f)
    (T : ℕ) (hT : 0 < T) :
    let f' : ℕ → ℝ := fun _ => f
    (loop T max 0 f f').2 = f ∧ tol < (loop T max 0 f f').2 := by
  intro f'
  have hstep : step max 0 f (f' 0) = (0, f) := by
    unfold step
    have : ¬ (f' 0 < f ∧ 0 < max) := by
      intro h
      linarith [show f' 0 = f from rfl]
    simp [this]
  induction T with
  | zero => simp [loop, htol]
  | succ T ih =>
    rw [loop]
    have hr : (step max 0 f (f' 0)).1 = 0 := by rw [hstep]
    rw [ite_eq_left hr, hstep]
    exact ⟨rfl, htol⟩

section ReplayPeriod

/-! **Период реплея против затухания памяти.**
Между повторениями домена проходит `t` тактов; запись в защищённом подпространстве
затухает как `(1 − β)ᵗ` (`Hagi.External.MemT.GDN2Spectral.gdn2_forget_pow`), поэтому
забывание ≤ `δ` достигается за `t ≥ log δ / log (1 − β)` тактов — период реплея
обратно пропорционален `−log (1 − β)`: чем быстрее память, тем чаще повтор. -/

/-- Остаточная доля записи `(1 − β)ᵗ` не выше допуска `δ` ⇔ прошло достаточно тактов. -/
theorem replay_period_iff (β δ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t : ℕ) : (1 - β) ^ t ≤ δ ↔ Real.log δ / Real.log (1 - β) ≤ t := by
  have h1p : 0 < 1 - β := by linarith
  have hl1 : Real.log (1 - β) < 0 := by
    have h := Real.log_le_sub_one_of_pos h1p
    linarith
  have hld : Real.log δ < 0 := by
    have h := Real.log_le_sub_one_of_pos hδ
    linarith
  have hpos : 0 < (1 - β) ^ t := pow_pos h1p t
  rw [(Real.log_le_log_iff hpos hδ).symm, Real.log_pow]
  constructor <;> intro h
  · exact (div_le_iff_of_neg hl1).2 h
  · exact (div_le_iff_of_neg hl1).1 h

/-- Период реплея сокращается с ростом `β` (быстрое забывание требует частого повтора). -/
theorem replay_period_antitone_beta (β₁ β₂ δ : ℝ) (hβ1 : 0 < β₁) (hβ12 : β₁ ≤ β₂)
    (hβ2 : β₂ < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.log δ / Real.log (1 - β₂) ≤ Real.log δ / Real.log (1 - β₁) := by
  have h1 : 0 < 1 - β₂ := by linarith
  have h2 : 0 < 1 - β₁ := by linarith
  have hlog : Real.log (1 - β₂) ≤ Real.log (1 - β₁) := Real.log_le_log h1 (by linarith)
  have hneg1 : Real.log (1 - β₁) < 0 := by
    have h := Real.log_le_sub_one_of_pos h2
    have : 1 - β₁ < 1 := by linarith
    linarith
  have hneg2 : Real.log (1 - β₂) < 0 := by
    have h := Real.log_le_sub_one_of_pos h1
    have : 1 - β₂ < 1 := by linarith
    linarith
  have hld : Real.log δ < 0 := by
    have h := Real.log_le_sub_one_of_pos hδ
    linarith
  have e1 : Real.log δ / Real.log (1 - β₂) = (-Real.log δ) / (-Real.log (1 - β₂)) := by ring
  have e2 : Real.log δ / Real.log (1 - β₁) = (-Real.log δ) / (-Real.log (1 - β₁)) := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (neg_nonneg.mpr hld.le) (neg_pos.mpr hneg1) (neg_le_neg hlog)

/-- Забывание домена за `t` тактов: затухание памяти плюс линейная интерференция от
обновлений остальных доменов (`u` — интенсивность обновлений, `κ` — цена шага). -/
noncomputable def forgetting (β u κ : ℝ) (t : ℕ) : ℝ :=
  (1 - (1 - β) ^ t) + κ * u * t

/-- **Раздельный допуск:** если затухание ≤ `δD` и интерференция ≤ `δI`, то забывание
не превосходит суммы; реплей уменьшает только первое слагаемое. -/
theorem forgetting_split (β u κ : ℝ) (t : ℕ) (δD δI : ℝ)
    (h1 : 1 - (1 - β) ^ t ≤ δD) (h2 : κ * u * t ≤ δI) :
    forgetting β u κ t ≤ δD + δI := by
  unfold forgetting; linarith

/-- **Интерференция задаёт жёсткий потолок периода:** при интенсивности `u > 0` и
цене `κ > 0` допустимый период не выше `δI / (κ·u)`, как бы ни было медленным затухание. -/
theorem replay_period_interference_cap (u κ : ℝ) (hu : 0 < u) (hκ : 0 < κ)
    (t : ℕ) (δI : ℝ) (h : κ * u * t ≤ δI) : (t : ℝ) ≤ δI / (κ * u) := by
  have hpos : 0 < κ * u := mul_pos hκ hu
  exact (le_div_iff₀ hpos).2 (by nlinarith [h])

/-- **Реплей не лечит интерференцию:** при `u > 0`, `κ > 0` и `β ∈ [0, 1]` забывание
не ограничено (интерференция линейна), хотя затухание ограничено единицей. -/
theorem forgetting_unbounded_of_interference (β u κ : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hu : 0 < u) (hκ : 0 < κ) (M : ℝ) : ∃ t : ℕ, M < forgetting β u κ t := by
  have hpos : 0 < κ * u := mul_pos hκ hu
  obtain ⟨t, ht⟩ := exists_nat_gt ((M + 1) / (κ * u))
  refine ⟨t, ?_⟩
  have hb : 0 ≤ 1 - β := by linarith
  have hpow : (1 - β) ^ t ≤ 1 := by
    exact pow_le_one₀ hb (by linarith)
  have hk : M + 1 < κ * u * t := by
    have := (div_lt_iff₀ hpos).1 ht
    nlinarith
  unfold forgetting
  push_cast
  nlinarith

/-- **Цена интерференции ограничена потерянной долей градиента:** если шаг по чужому
подпространству меняет выход не более чем в `L·ρ_lost·G2²` (липшицева связь, `G2` (средняя энергия градиента) — средняя
энергия градиента, `ρ_lost` — доля, спроецированная на защищённый базис), то цена такта
`κ·u ≤ L·u·ρ_lost·G2²`. -/
theorem interference_kappa_via_projection (L u ρ G2 κ : ℝ) (hu : 0 ≤ u)
    (h : κ ≤ L * ρ * G2 ^ 2) : κ * u ≤ L * u * ρ * G2 ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_left h hu]

/-- **Полная защита убивает интерференцию:** при `ρ_lost = 0` цена такта равна нулю,
и потолок периода исчезает — реплей нужен только против затухания. -/
theorem interference_zero_of_full_protection (L u G2 κ : ℝ) (hκ : 0 ≤ κ)
    (h : κ ≤ L * 0 * G2 ^ 2) : κ * u = 0 := by
  have : κ = 0 := by nlinarith
  rw [this, zero_mul]

section ReplayWidenBudget

/-! **Бюджет «реплей или расширение».** Интерференция за период `T` равна `L·ρ₀·G2·u·T / k`
(`k` — число защищённых направлений, потерянная доля убывает как `ρ₀/k`); допуск `δ`
требует `k·T ≥ C := L·ρ₀·G2·u/δ`. Цена такта: `c_w·k` (проекция) + `c_r·T` (реплей —
стоимость **растёт** с периодом: забывание за `T` тактов ремонтируется
пропорционально `T`, 
`c_block·T`, см. ниже; исправлено по аудиту 1.1.4 — ранее здесь стояло `c_r/T`).
Ограничение ниже взято в форме `k·T = C` (не `≥`): при `c_r·T` и `k·T ≥ C` минимум
лежит на границе `k·T = C`, поэтому оптимум — внутренний баланс.
Оптимум — баланс: `k = √(c_r·C/c_w)`, `T = √(c_w·C/c_r)`, цена `2·√(c_w·c_r·C)`. -/

/-- Цена такта `c_w·k + c_r·T` при ограничении `k·T = C` не ниже `2·√(c_w·c_r·C)` (AM-GM). -/
theorem replay_widen_cost_lower (cw cr C k T : ℝ) (hcw : 0 < cw) (hcr : 0 < cr)
    (hC : 0 < C) (hk : 0 < k) (hT : 0 < T) (h : k * T = C) :
    2 * Real.sqrt (cw * cr * C) ≤ cw * k + cr * T := by
  have hamgm : 2 * Real.sqrt (cw * k * (cr * T)) ≤ cw * k + cr * T := by
    have ha : 0 ≤ cw * k := mul_nonneg hcw.le hk.le
    have hb : 0 ≤ cr * T := mul_nonneg hcr.le hT.le
    nlinarith [Real.sq_sqrt (mul_nonneg ha hb), sq_nonneg (cw * k - cr * T), mul_nonneg ha hb]
  rw [show cw * k * (cr * T) = cw * cr * (k * T) by ring, h] at hamgm
  exact hamgm

/-- Оптимум достигается: `k = √(c_r·C/c_w)`, `T = √(c_w·C/c_r)`. -/
theorem replay_widen_opt_exists (cw cr C : ℝ) (hcw : 0 < cw) (hcr : 0 < cr) (hC : 0 < C) :
    ∃ k T : ℝ, 0 < k ∧ 0 < T ∧ k * T = C ∧
      cw * k + cr * T = 2 * Real.sqrt (cw * cr * C) := by
  have hcrC : 0 ≤ cr * C := mul_nonneg hcr.le hC.le
  have hcwC : 0 ≤ cw * C := mul_nonneg hcw.le hC.le
  have hcw2 : 0 ≤ cw ^ 2 := sq_nonneg cw
  have hcr2 : 0 ≤ cr ^ 2 := sq_nonneg cr
  have hk : 0 < Real.sqrt (cr * C / cw) := Real.sqrt_pos.2 (div_pos (mul_pos hcr hC) hcw)
  have hT : 0 < Real.sqrt (cw * C / cr) := Real.sqrt_pos.2 (div_pos (mul_pos hcw hC) hcr)
  refine ⟨Real.sqrt (cr * C / cw), Real.sqrt (cw * C / cr), hk, hT, ?_, ?_⟩
  · -- k * T = C
    have hs1 : Real.sqrt (cr * C / cw) ^ 2 = cr * C / cw := Real.sq_sqrt (div_nonneg hcrC hcw.le)
    have hs2 : Real.sqrt (cw * C / cr) ^ 2 = cw * C / cr := Real.sq_sqrt (div_nonneg hcwC hcr.le)
    have hprod : (Real.sqrt (cr * C / cw) * Real.sqrt (cw * C / cr)) ^ 2 = C ^ 2 := by
      rw [mul_pow, hs1, hs2]; field_simp
    exact (sq_eq_sq₀ (mul_nonneg hk.le hT.le) hC.le).1 hprod
  · -- cw * k = √(cw·cr·C)
    have he1 : cw * Real.sqrt (cr * C / cw) = Real.sqrt (cw * cr * C) := by
      have e : cw ^ 2 * (cr * C / cw) = cw * cr * C := by field_simp
      calc cw * Real.sqrt (cr * C / cw)
          = Real.sqrt (cw ^ 2) * Real.sqrt (cr * C / cw) := by rw [Real.sqrt_sq hcw.le]
        _ = Real.sqrt (cw ^ 2 * (cr * C / cw)) := (Real.sqrt_mul hcw2 _).symm
        _ = Real.sqrt (cw * cr * C) := by rw [e]
    have he2 : cr * Real.sqrt (cw * C / cr) = Real.sqrt (cw * cr * C) := by
      have e : cr ^ 2 * (cw * C / cr) = cw * cr * C := by field_simp
      calc cr * Real.sqrt (cw * C / cr)
          = Real.sqrt (cr ^ 2) * Real.sqrt (cw * C / cr) := by rw [Real.sqrt_sq hcr.le]
        _ = Real.sqrt (cr ^ 2 * (cw * C / cr)) := (Real.sqrt_mul hcr2 _).symm
        _ = Real.sqrt (cw * cr * C) := by rw [e]
    rw [he1, he2]; ring

/-- Доля потерянной энергии: хвост спектра за вычетом первых `k` направлений. -/
noncomputable def rhoLost (σ : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, σ i ^ 2 - ∑ i ∈ Finset.range k, σ i ^ 2) /
    ∑ i ∈ Finset.range n, σ i ^ 2

/-- **Явный вид `ρ_lost(k)`:** это доля энергии хвоста `Σ_{i≥k} σ_i²` (при `k ≤ n`). -/
theorem rhoLost_eq_tail (σ : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n)
    (htot : 0 < ∑ i ∈ Finset.range n, σ i ^ 2) :
    rhoLost σ n k = (∑ i ∈ Finset.range (n - k), σ (k + i) ^ 2) / ∑ i ∈ Finset.range n, σ i ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  unfold rhoLost
  rw [hm, Finset.sum_range_add, add_sub_cancel_left]
  simp [Nat.add_sub_cancel]

/-- **Шаг убывания:** `ρ_lost(k) − ρ_lost(k+1) = σ_k² / E` — каждое добавленное направление
срезает ровно долю своей энергии; `ρ₀ = ρ_lost(1) = 1 − σ_0²/E`. -/
theorem rhoLost_succ (σ : ℕ → ℝ) (n k : ℕ) :
    rhoLost σ n k - rhoLost σ n (k + 1) = σ k ^ 2 / ∑ i ∈ Finset.range n, σ i ^ 2 := by
  unfold rhoLost
  have h1 : ∑ i ∈ Finset.range (k + 1), σ i ^ 2 = ∑ i ∈ Finset.range k, σ i ^ 2 + σ k ^ 2 := by
    rw [Finset.sum_range_succ]
  rw [h1, div_sub_div_same]
  congr 1
  ring

/-- `ρ₀ = ρ_lost(1) = 1 − σ_0² / E`: первый сингулярный вектор — главная часть защиты. -/
theorem rhoLost_one (σ : ℕ → ℝ) (n : ℕ) (htot : 0 < ∑ i ∈ Finset.range n, σ i ^ 2) :
    rhoLost σ n 1 = 1 - σ 0 ^ 2 / ∑ i ∈ Finset.range n, σ i ^ 2 := by
  have h := rhoLost_succ σ n 0
  have h0 : rhoLost σ n 0 = 1 := by
    unfold rhoLost
    simp [htot.ne']
  rw [h0] at h
  linarith

/-- `ρ_lost` монотонно убывает по числу защищённых направлений `k` (спектр произвольный). -/
theorem rhoLost_mono (σ : ℕ → ℝ) (n k : ℕ)
    (htot : 0 < ∑ i ∈ Finset.range n, σ i ^ 2) :
    rhoLost σ n (k + 1) ≤ rhoLost σ n k := by
  unfold rhoLost
  rw [div_le_div_iff₀ htot htot]
  have h1 : ∑ i ∈ Finset.range (k + 1), σ i ^ 2 = ∑ i ∈ Finset.range k, σ i ^ 2 + σ k ^ 2 := by
    rw [Finset.sum_range_succ]
  rw [h1]
  have : ∑ i ∈ Finset.range n, σ i ^ 2 - (∑ i ∈ Finset.range k, σ i ^ 2 + σ k ^ 2) ≤
      ∑ i ∈ Finset.range n, σ i ^ 2 - ∑ i ∈ Finset.range k, σ i ^ 2 := by linarith [sq_nonneg (σ k)]
  exact mul_le_mul_of_nonneg_right this htot.le

/-- **Неустранимая интерференция ставит пол цены:** если хвост спектра ограничен снизу
`ρ_lost(k) ≥ ρ_min > 0` (интерференция не исчезает ни при каком `k`), то при допуске
`k·T ≥ K·ρ_lost(k)` цена такта не ниже `2·√(c_w·c_r·K·ρ_min)` — учащение реплея и
расширение базиса не могут опустить цену ниже этого пола. -/
theorem replay_widen_floor_of_residual (cw cr K rmin k T Ck : ℝ)
    (hcw : 0 < cw) (hcr : 0 < cr) (hK : 0 < K) (hrmin : 0 < rmin)
    (hk : 0 < k) (hT : 0 < T) (hCk : K * rmin ≤ Ck) (h : k * T = Ck) :
    2 * Real.sqrt (cw * cr * K * rmin) ≤ cw * k + cr * T := by
  have hamgm : 2 * Real.sqrt (cw * k * (cr * T)) ≤ cw * k + cr * T := by
    have ha : 0 ≤ cw * k := mul_nonneg hcw.le hk.le
    have hb : 0 ≤ cr * T := mul_nonneg hcr.le hT.le
    nlinarith [Real.sq_sqrt (mul_nonneg ha hb), sq_nonneg (cw * k - cr * T), mul_nonneg ha hb]
  rw [show cw * k * (cr * T) = cw * cr * (k * T) by ring, h] at hamgm
  have hmon : cw * cr * K * rmin ≤ cw * cr * Ck := by
    have := mul_le_mul_of_nonneg_left hCk (mul_nonneg hcw.le hcr.le)
    nlinarith
  have hsqrt : Real.sqrt (cw * cr * K * rmin) ≤ Real.sqrt (cw * cr * Ck) :=
    Real.sqrt_le_sqrt hmon
  exact le_trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hamgm

/-- Цена в вещественном оптимуме `k* = √(c_r·C/c_w)` равна `2·√(c_w·c_r·C)`. -/
theorem replay_widen_cost_at_kstar (cw cr C : ℝ) (hcw : 0 < cw) (hcr : 0 < cr) (hC : 0 < C) :
    cw * Real.sqrt (cr * C / cw) + cr * (C / Real.sqrt (cr * C / cw)) =
      2 * Real.sqrt (cw * cr * C) := by
  have hcrC : 0 ≤ cr * C := mul_nonneg hcr.le hC.le
  have hcwC : 0 ≤ cw * C := mul_nonneg hcw.le hC.le
  have hcw2 : 0 ≤ cw ^ 2 := sq_nonneg cw
  have hcr2 : 0 ≤ cr ^ 2 := sq_nonneg cr
  have hk : 0 < Real.sqrt (cr * C / cw) := Real.sqrt_pos.2 (div_pos (mul_pos hcr hC) hcw)
  have he1 : cw * Real.sqrt (cr * C / cw) = Real.sqrt (cw * cr * C) := by
    have e : cw ^ 2 * (cr * C / cw) = cw * cr * C := by field_simp
    calc cw * Real.sqrt (cr * C / cw)
        = Real.sqrt (cw ^ 2) * Real.sqrt (cr * C / cw) := by rw [Real.sqrt_sq hcw.le]
      _ = Real.sqrt (cw ^ 2 * (cr * C / cw)) := (Real.sqrt_mul hcw2 _).symm
      _ = Real.sqrt (cw * cr * C) := by rw [e]
  have hCk : C / Real.sqrt (cr * C / cw) = Real.sqrt (cw * C / cr) := by
    apply (div_eq_iff (ne_of_gt hk)).2
    rw [← Real.sqrt_mul (div_nonneg hcwC hcr.le)]
    congr 1
    field_simp
    exact (Real.sqrt_sq hC.le).symm
  rw [hCk]
  have he2 : cr * Real.sqrt (cw * C / cr) = Real.sqrt (cw * cr * C) := by
    have e : cr ^ 2 * (cw * C / cr) = cw * cr * C := by field_simp
    calc cr * Real.sqrt (cw * C / cr)
        = Real.sqrt (cr ^ 2) * Real.sqrt (cw * C / cr) := by rw [Real.sqrt_sq hcr.le]
      _ = Real.sqrt (cr ^ 2 * (cw * C / cr)) := (Real.sqrt_mul hcr2 _).symm
      _ = Real.sqrt (cw * cr * C) := by rw [e]
  rw [he1, he2]; ring

/-- **Округление числа направлений вверх до целого теряет не больше `c_w`:** если
вещественный оптимум `k* = √(c_r·C/c_w)` не превышает целого `m`, то цена `f(m)` превышает
оптимум не более чем на `c_w·(m − k*) ≤ c_w`. -/
theorem replay_widen_rounding_up (cw cr C m : ℝ) (hcw : 0 < cw) (hcr : 0 < cr)
    (hC : 0 < C) (hm : 0 < m) (hle : Real.sqrt (cr * C / cw) ≤ m) :
    cw * m + cr * (C / m) ≤ 2 * Real.sqrt (cw * cr * C) + cw * (m - Real.sqrt (cr * C / cw)) := by
  have hk : 0 < Real.sqrt (cr * C / cw) := Real.sqrt_pos.2 (div_pos (mul_pos hcr hC) hcw)
  have hdiv : cr * (C / m) ≤ cr * (C / Real.sqrt (cr * C / cw)) := by
    have : 1 / m ≤ 1 / Real.sqrt (cr * C / cw) := by
      exact (one_div_le_one_div_of_le hk hle)
    have hC' : C / m ≤ C / Real.sqrt (cr * C / cw) := by
      rw [div_le_iff₀ hm]
      have h1 : Real.sqrt (cr * C / cw) * (C / Real.sqrt (cr * C / cw)) = C := by
        field_simp
      have h2 := mul_le_mul_of_nonneg_right hle (div_nonneg hC.le hk.le)
      nlinarith
    exact mul_le_mul_of_nonneg_left hC' hcr.le
  have heq := replay_widen_cost_at_kstar cw cr C hcw hcr hC
  nlinarith

/-- **Округление периода вверх сохраняет допуск и стоит меньше `c_r`:** если
`T* = C/k` (допуск `k·T* = C`) и `T* ≤ n < T* + 1` (ближайшее целое сверху), то
`k·n ≥ C` (допуск выполнен) и цена такта `c_w·k + c_r·n` (ремонт растёт с периодом,
модель 19k) меньше цены при `T*` плюс `c_r`. -/
theorem replay_period_rounding_up (cw cr C k n : ℝ) (hcw : 0 < cw) (hcr : 0 < cr) (hC : 0 < C)
    (hk : 0 < k) (hle : C / k ≤ n) (hlt : n < C / k + 1) :
    k * n ≥ C ∧ cw * k + cr * n < cw * k + cr * (C / k) + cr := by
  have htol : k * n ≥ C := by
    have h := (div_le_iff₀ hk).1 hle
    nlinarith
  refine ⟨htol, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hlt hcr
  nlinarith

/-- **Дискретный рецепт «реплей или расширение»** (модель 19k: цена такта `c_w·k + c_r·T`,
ремонт растёт с периодом): `k = m ≥ k*`, `T = n ≥ T* = C/m` ⇒ допуск `m·n ≥ C`
выполнен, а цена не выше оптимума `2·√(c_w·c_r·C)` плюс надбавка за округление
`c_w·(m − k*) + c_r·(n − C/m)` — каждое слагаемое < своей цены (дробные части < 1). -/
theorem replay_widen_recipe (cw cr C m n : ℝ) (hcw : 0 < cw) (hcr : 0 < cr) (hC : 0 < C)
    (hm : 0 < m) (hn : 0 < n) (hks : Real.sqrt (cr * C / cw) ≤ m) (hle : C / m ≤ n) :
    m * n ≥ C ∧ cw * m + cr * n ≤ 2 * Real.sqrt (cw * cr * C) +
      cw * (m - Real.sqrt (cr * C / cw)) + cr * (n - C / m) := by
  have ht := replay_widen_rounding_up cw cr C m hcw hcr hC hm hks
  have htol : m * n ≥ C := by
    have h := (div_le_iff₀ hm).1 hle
    nlinarith
  refine ⟨htol, ?_⟩
  have hk : 0 < Real.sqrt (cr * C / cw) := Real.sqrt_pos.2 (div_pos (mul_pos hcr hC) hcw)
  have hCm : 0 ≤ C / m := div_nonneg hC.le hm.le
  nlinarith

theorem step_k_le_succ (max k : ℕ) (f f' : ℝ) : (step max k f f').1 ≤ k + 1 := by
  unfold step
  split
  · rename_i hcond; omega
  · omega

/-- `loop` с топливом `T` добавляет не более `T` блоков. -/
theorem loop_growth_le_fuel (T max k : ℕ) (f : ℝ) (f' : ℕ → ℝ) (hk : k ≤ max) :
    (loop T max k f f').1 ≤ k + T := by
  induction T generalizing k f with
  | zero => exact le_refl k
  | succ T ih =>
    rw [loop]
    have hb := step_k_bounds max k f (f' T) hk
    have h1 := step_k_le_succ max k f (f' T)
    by_cases hstop : (step max k f (f' T)).1 = k
    · simp only [hstop, if_true]
      have h := hstop
      omega
    · simp only [hstop, ite_false]
      have := ih (step max k f (f' T)).1 (step max k f (f' T)).2 hb.2
      omega

/-- **Стоимость ремонта за период ≤ `c_block·T`:** `loop` с топливом `T` добавляет не более
`T` блоков (`loop_growth_le_fuel`), значит при цене блока `c_block` ≥ 0 стоимость ремонта
`c_block·(blocks_after − blocks_before)` не превышает `c_block·T` — это слагаемое `c_r·T`
модели 19k с `c_r = c_block`. -/
theorem repair_cost_le_fuel (T max k : ℕ) (f : ℝ) (f' : ℕ → ℝ) (hk : k ≤ max)
    (cb : ℝ) (hcb : 0 ≤ cb) :
    cb * (((loop T max k f f').1 : ℝ) - k) ≤ cb * T := by
  have hb := (loop_blocks_bounds T max k f f' hk).1
  have hg := loop_growth_le_fuel T max k f f' hk
  have hr : (((loop T max k f f').1 : ℝ) - k) ≤ T := by
    have h' : (loop T max k f f').1 - k ≤ T := by omega
    exact_mod_cast h'
  exact mul_le_mul_of_nonneg_left hr hcb

/-- **Стоимость ремонта ≤ `c_block·(max − k)`:** блоков не больше ёмкости. -/
theorem repair_cost_le_capacity (T max k : ℕ) (f : ℝ) (f' : ℕ → ℝ) (hk : k ≤ max)
    (cb : ℝ) (hcb : 0 ≤ cb) :
    cb * (((loop T max k f f').1 : ℝ) - k) ≤ cb * ((max : ℝ) - k) := by
  have hb := (loop_blocks_bounds T max k f f' hk).2
  have hr : ((loop T max k f f').1 : ℝ) - k ≤ (max : ℝ) - k :=
    sub_le_sub_right (mod_cast hb : ((loop T max k f f').1 : ℝ) ≤ max) k
  exact mul_le_mul_of_nonneg_left hr hcb

/-- **Эффективная цена ремонта:** стоимость за период ограничена и топливом, и ёмкостью:
`≤ c_block·min(T, max − k)`; поэтому слагаемое модели 19k `c_r·T` выполняется с
`c_r_eff = c_block·min(T, max − k)/T ≤ c_block`. -/
theorem repair_cost_le_min (T max k : ℕ) (f : ℝ) (f' : ℕ → ℝ) (hk : k ≤ max)
    (cb : ℝ) (hcb : 0 ≤ cb) :
    cb * (((loop T max k f f').1 : ℝ) - k) ≤ cb * min (T : ℝ) ((max : ℝ) - k) := by
  have h1 := repair_cost_le_fuel T max k f f' hk cb hcb
  have h2 := repair_cost_le_capacity T max k f f' hk cb hcb
  rcases le_total ((max : ℝ) - k) (T : ℝ) with h | h
  · rw [min_eq_right h]; exact h2
  · rw [min_eq_left h]; exact h1

section MemoryBudget

/-- Цена такта как функция числа направлений: `c_w·k + c_r·C/k` (реплей при `T = C/k`). -/
noncomputable def widenCost (cw cr C k : ℝ) : ℝ := cw * k + cr * C / k

/-- `widenCost` не возрастает по `k` на `(0, k* = √(c_r·C/c_w)]`. -/
theorem widenCost_antitone_below_kstar (cw cr C k₁ k₂ : ℝ) (hcw : 0 < cw) (hcr : 0 < cr)
    (hC : 0 < C) (h1 : 0 < k₁) (hle : k₁ ≤ k₂) (hks : k₂ ≤ Real.sqrt (cr * C / cw)) :
    widenCost cw cr C k₂ ≤ widenCost cw cr C k₁ := by
  have hk : 0 < Real.sqrt (cr * C / cw) := Real.sqrt_pos.2 (div_pos (mul_pos hcr hC) hcw)
  have h2 : 0 < k₂ := lt_of_lt_of_le h1 hle
  have hsq : Real.sqrt (cr * C / cw) ^ 2 = cr * C / cw :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hcr.le hC.le) hcw.le)
  -- разность цен: cw·(k₂ − k₁) + c_r·C·(1/k₂ − 1/k₁) = (k₂ − k₁)·(c_w − c_r·C/(k₁·k₂))
  have hprod : k₁ * k₂ ≤ cr * C / cw := by
    nlinarith [mul_le_mul hle hks h2.le h2.le]
  have hfrac : cr * C / (k₁ * k₂) ≥ cw := by
    apply (le_div_iff₀ (mul_pos h1 h2)).2
    have := mul_le_mul_of_nonneg_left hprod hcw.le
    have ecw : cw * (cr * C / cw) = cr * C := by field_simp
    nlinarith
  have hdiff : cw * (k₂ - k₁) + cr * C * (1 / k₂ - 1 / k₁) ≤ 0 := by
    have e : 1 / k₂ - 1 / k₁ = (k₁ - k₂) / (k₁ * k₂) := by
      field_simp
    rw [e]
    have hnum : 0 ≤ k₂ - k₁ := sub_nonneg.mpr hle
    have hprod' : 0 < k₁ * k₂ := mul_pos h1 h2
    have : cr * C * ((k₁ - k₂) / (k₁ * k₂)) = -(cr * C / (k₁ * k₂)) * (k₂ - k₁) := by
      field_simp
      ring
    rw [this]
    have hm := mul_le_mul_of_nonneg_left hfrac hnum
    nlinarith
  unfold widenCost
  have e2 : cr * C / k₂ - cr * C / k₁ = cr * C * (1 / k₂ - 1 / k₁) := by
    field_simp
  linarith

/-- **Бюджет памяти `k ≤ k_mem`:** минимум цены на `(0, min(k*, k_mem)]` достигается в
`k = min(k*, k_mem)` — если памяти хватает, берём оптимум; иначе упираемся в потолок. -/
theorem widenCost_min_at_clamp (cw cr C kmem : ℝ) (hcw : 0 < cw) (hcr : 0 < cr)
    (hC : 0 < C) (hkmem : 0 < kmem) (k : ℝ) (hk : 0 < k) (hle : k ≤ kmem) :
    widenCost cw cr C (min (Real.sqrt (cr * C / cw)) kmem) ≤ widenCost cw cr C k := by
  rcases le_total kmem (Real.sqrt (cr * C / cw)) with h | h
  · rw [min_eq_right h]
    exact widenCost_antitone_below_kstar cw cr C k kmem hcw hcr hC hk hle h
  · rw [min_eq_left h]
    have hT : k * (C / k) = C := by field_simp
    have hlo := replay_widen_cost_lower cw cr C k (C / k) hcw hcr hC hk (div_pos hC hk) hT
    have heq := replay_widen_cost_at_kstar cw cr C hcw hcr hC
    have e2 : cr * (C / Real.sqrt (cr * C / cw)) = cr * C / Real.sqrt (cr * C / cw) := by field_simp
    unfold widenCost
    rw [e2] at heq
    rw [show cr * C / k = cr * (C / k) by field_simp]
    linarith

/-- **Полный дискретный рецепт с потолком памяти:** пусть `kc = min(k*, k_mem)`; целые
`m ∈ [kc, k_mem]`, `n ≥ C/m`. Тогда допуск `m·n ≥ C` выполнен, `m` допустим по памяти,
цена такта `c_w·m + c_r·n` не превышает `f(kc) + c_r·(n − C/m)`: в пределах потолка
`f` не возрастает, поэтому округление `k` вверх бесплатно, платим только за округление
периода (`< c_r` при `n < C/m + 1`). -/
theorem replay_widen_recipe_clamped (cw cr C kmem m n : ℝ) (hcw : 0 < cw) (hcr : 0 < cr)
    (hC : 0 < C) (hkmem : 0 < kmem) (hm : 0 < m) (hn : 0 < n)
    (hlo : min (Real.sqrt (cr * C / cw)) kmem ≤ m) (hhi : m ≤ kmem) (hle : C / m ≤ n) :
    m * n ≥ C ∧ cw * m + cr * n ≤ widenCost cw cr C (min (Real.sqrt (cr * C / cw)) kmem) +
      cw * (m - min (Real.sqrt (cr * C / cw)) kmem) + cr * (n - C / m) := by
  have htol : m * n ≥ C := by
    have h := (div_le_iff₀ hm).1 hle
    nlinarith
  refine ⟨htol, ?_⟩
  have hk : 0 < Real.sqrt (cr * C / cw) := Real.sqrt_pos.2 (div_pos (mul_pos hcr hC) hcw)
  have hkc : 0 < min (Real.sqrt (cr * C / cw)) kmem := lt_min hk hkmem
  have e1 : cr * C / m = cr * C * (1 / m) := by simp [div_eq_mul_inv]
  have e2 : cr * C / min (Real.sqrt (cr * C / cw)) kmem = cr * C * (1 / min (Real.sqrt (cr * C / cw)) kmem) := by simp [div_eq_mul_inv]
  have hdiv : cr * C / m ≤ cr * C / min (Real.sqrt (cr * C / cw)) kmem := by
    have hm' : 1 / m ≤ 1 / min (Real.sqrt (cr * C / cw)) kmem := (one_div_le_one_div_of_le hkc hlo)
    have := mul_le_mul_of_nonneg_left hm' (mul_nonneg hcr.le hC.le)
    rw [e1, e2]
    exact this
  have e3 : cr * (n - C / m) = cr * n - cr * C / m := by ring
  have e4 : cw * (m - min (Real.sqrt (cr * C / cw)) kmem) = cw * m - cw * min (Real.sqrt (cr * C / cw)) kmem := by ring
  rw [e3, e4]
  unfold widenCost
  linarith [hdiv]

/-- **Инвариантность оптимума к единицам измерения цен:** при общем масштабе `λ > 0`
(`c_w, c_r → λ·c_w, λ·c_r`) оптимальное число направлений `k*` и период `T*` не меняются,
цена масштабируется в `λ`. Цены можно измерять в любых единицах (такты, секунды, flops). -/
theorem replay_widen_scale_invariant (cw cr C lam : ℝ) (hcw : 0 < cw) (hcr : 0 < cr)
    (hC : 0 < C) (hlam : 0 < lam) :
    Real.sqrt ((lam * cr) * C / (lam * cw)) = Real.sqrt (cr * C / cw) ∧
      Real.sqrt ((lam * cw) * C / (lam * cr)) = Real.sqrt (cw * C / cr) ∧
      2 * Real.sqrt ((lam * cw) * (lam * cr) * C) = lam * (2 * Real.sqrt (cw * cr * C)) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (lam * cr) * C / (lam * cw) = cr * C / cw := by field_simp
    rw [e]
  · have e : (lam * cw) * C / (lam * cr) = cw * C / cr := by field_simp
    rw [e]
  · have hnn : 0 ≤ cw * cr * C := by positivity
    have e : (lam * cw) * (lam * cr) * C = lam ^ 2 * (cw * cr * C) := by ring
    rw [e, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    ring

/-- **Цена направления измерима как `t_p(k)/k`:** если время проекции на `k` направлений
линейно `t_p(k) = α·d·k` (flops ∝ k·d), то `c_w = α·d = t_p(k)/k` при любом `k > 0`. -/
theorem cw_measurable_linear (ad k tp : ℝ) (had : 0 < ad) (hk : 0 < k)
    (hlin : tp = ad * k) : tp / k = ad := by
  rw [hlin, mul_div_cancel_right₀ ad (ne_of_gt hk)]

end MemoryBudget

/-- **Энергетический потолок (ATP):** план «реплей или расширение» с допуском `k·n ≥ C`
осуществим при бюджете такта `A` (цена `c_w·k + c_r·n ≤ A`) ⇔ минимум цены
`2·√(c_w·c_r·C) ≤ A`. Если энергия не покрывает даже оптимум — учащение реплея или
рост базиса бесполезны; выход только в снижении `C` (меньше интерференции: GPM-защита,
меньше `u`) или в росте бюджета. -/
theorem atp_feasible_iff (cw cr C A : ℝ) (hcw : 0 < cw) (hcr : 0 < cr) (hC : 0 < C)
    (hA : 0 < A) :
    (∃ k n : ℝ, 0 < k ∧ 0 < n ∧ k * n ≥ C ∧ cw * k + cr * n ≤ A) ↔
      2 * Real.sqrt (cw * cr * C) ≤ A := by
  constructor
  · rintro ⟨k, n, hk, hn, hkn, hcost⟩
    -- цена убывает по допуску: при k·n > C можно уменьшить n до C/k
    have hCk : 0 < C / k := div_pos hC hk
    have hle : C / k ≤ n := (div_le_iff₀ hk).2 (by nlinarith)
    have hcost' : cw * k + cr * (C / k) ≤ cw * k + cr * n := by
      have : cr * (C / k) ≤ cr * n := mul_le_mul_of_nonneg_left hle hcr.le
      have e : cr * (C / k) = cr * C / k := by field_simp
      linarith
    have hT : k * (C / k) = C := by field_simp
    have hlo := replay_widen_cost_lower cw cr C k (C / k) hcw hcr hC hk hCk hT
    linarith
  · intro hA'
    obtain ⟨k, n, hk, hn, hkn, heq⟩ := replay_widen_opt_exists cw cr C hcw hcr hC
    exact ⟨k, n, hk, hn, le_of_eq hkn.symm, heq ▸ hA'⟩

/-- **Потолки по осям:** при бюджете `A` число направлений ≤ `A/c_w`, период ≤ `A/c_r`. -/
theorem atp_axis_caps (cw cr A k n : ℝ) (hcw : 0 < cw) (hcr : 0 < cr)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hcost : cw * k + cr * n ≤ A) : k ≤ A / cw ∧ n ≤ A / cr := by
  constructor
  · apply (le_div_iff₀ hcw).2
    have : 0 ≤ cr * n := mul_nonneg hcr.le hn
    linarith
  · apply (le_div_iff₀ hcr).2
    have : 0 ≤ cw * k := mul_nonneg hcw.le hk
    linarith

end ReplayWidenBudget

section ForgettingTol

/-- **Допуск забывания из бюджета качества.** Забывание домена `j` на долю `δ_j` поднимает
его CE не более чем на `L·δ_j` (липшицева связь); вклад домена в среднюю потерю —
`u_j·L·δ_j` (`u` — доля токенов домена). Тогда средняя потеря ≤ `L·Σ u_j δ_j`, и
равномерный допуск `δ_j ≤ ε/L` достаточен для бюджета качества `ε`.

Средняя потеря качества ≤ `L·Σ u_j δ_j`. -/
theorem mean_damage_le {n : ℕ} (L : ℝ) (hL : 0 ≤ L) (u δ d : Fin n → ℝ)
    (hu : ∀ j, 0 ≤ u j)
    (hstep : ∀ j, d j ≤ L * δ j) :
    ∑ j, u j * d j ≤ L * ∑ j, u j * δ j := by
  calc ∑ j, u j * d j ≤ ∑ j, u j * (L * δ j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep j) (hu j)
    _ = L * ∑ j, u j * δ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- **Равномерный допуск достаточен:** если каждый `δ_j ≤ ε/L` и доли суммируются в 1,
то средняя потеря ≤ `ε`. -/
theorem tol_uniform_suffices {n : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 ≤ ε)
    (u δ d : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (hsum : ∑ j, u j = 1)
    (hd : ∀ j, 0 ≤ δ j) (hstep : ∀ j, d j ≤ L * δ j)
    (htol : ∀ j, δ j ≤ ε / L) :
    ∑ j, u j * d j ≤ ε := by
  have h := mean_damage_le L hL.le u δ d hu hstep
  have h2 : ∑ j, u j * δ j ≤ ∑ j, u j * (ε / L) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (htol j) (hu j)
  have h3 : ∑ j, u j * (ε / L) = ε / L := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [h3] at h2
  have h4 : L * (ε / L) = ε := by field_simp
  nlinarith

/-- **Допуск растёт с бюджетом качества и падает с чувствительностью:** `ε₁ ≤ ε₂ ⇒
ε₁/L ≤ ε₂/L`; при фиксированном `ε` чем больше `L`, тем меньше допустимое забывание. -/
theorem tol_antitone {L ε₁ ε₂ : ℝ} (hL : 0 < L) (h : ε₁ ≤ ε₂) : ε₁ / L ≤ ε₂ / L :=
  div_le_div_of_nonneg_right h hL.le

/-- **Экономия от неравномерного допуска:** при штрафе за допуск `Σ c_j δ_j` минимум штрафа
при `Σ u_j δ_j ≥ D` (требуемое «забывание не меньше D» — ремонт должен поглотить D)
равномерным не является; достаточное условие оптимальности — пропорциональность `c_j ∝ u_j`
(тогда любой допуск с `Σ u_j δ_j = D` даёт штраф `c·D`). -/
theorem tol_cost_proportional {n : ℕ} (c D : ℝ) (u δ : Fin n → ℝ)
    (hD : ∑ j, u j * δ j = D) :
    ∑ j, (c * u j) * δ j = c * D := by
  calc ∑ j, (c * u j) * δ j = ∑ j, c * (u j * δ j) :=
          Finset.sum_congr rfl fun j _ => by ring
    _ = c * ∑ j, u j * δ j := by rw [Finset.mul_sum]
    _ = c * D := by rw [hD]

/-- **Чувствительность CE к забыванию — константа `L_ce = 2·g`:** если сдвиг логитов
от забывания на долю `δ` ограничен `|h_i| ≤ g·δ` (`g` — передача памяти в логит:
норма выходной проекции на состояние), то по `ce_lipschitz_inf_two` `|ΔCE| ≤ (2·g)·δ`;
подставляя в `tol_uniform_suffices` с `L = 2·g`: допуск `δ = ε/(2·g)` достаточен, и он
обратно пропорционален передаче — более влиятельная память требует более частого реплея. -/
theorem forget_to_ce {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (y : V) (z h : V → ℝ) (g δ : ℝ) (hb : ∀ i, |h i| ≤ g * δ) :
    |Hagi.Model.SoftmaxPerturb.ceOneHot y (fun i => z i + h i) -
      Hagi.Model.SoftmaxPerturb.ceOneHot y z| ≤ (2 * g) * δ := by
  have := Hagi.Model.SoftmaxPerturb.ce_lipschitz_inf_two y z h (g * δ) hb
  nlinarith

/-- Итог: бюджет качества `ε` при передаче `g` обеспечивается допуском `ε/(2·g)`. -/
theorem tol_from_logit_gain {n : ℕ} (g ε : ℝ) (hg : 0 < g) (hε : 0 ≤ ε)
    (u δ d : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (hsum : ∑ j, u j = 1) (hd : ∀ j, 0 ≤ δ j)
    (hstep : ∀ j, d j ≤ (2 * g) * δ j) (htol : ∀ j, δ j ≤ ε / (2 * g)) :
    ∑ j, u j * d j ≤ ε :=
  tol_uniform_suffices (2 * g) ε (by linarith) hε u δ d hu hsum hd hstep htol

section DomainSchedule

/-! **Расписание чередования доменов.** Забывание домена `j` за его период `T_j` растёт
с `T_j`, а ущерб — квадратично (`L_j·T_j²`, модель RepairShare); сумма периодов
фиксирована (`Σ T_j = T`). Тогда минимум `Σ L_j·T_j²` равен `T²/Σ (1/L_j)` и достигается
на `T_j ∝ 1/L_j`: чувствительные домены (большая `L`) повторяются чаще. -/

/-- **Нижняя граница цены расписания (Коши–Буняковский):** `(Σ T_j)² ≤ (Σ L_j T_j²)·(Σ 1/L_j)`. -/
theorem schedule_cost_lower {m : ℕ} [Nonempty (Fin m)] (L T : Fin m → ℝ) (hL : ∀ j, 0 < L j) :
    (∑ j, T j) ^ 2 ≤ (∑ j, L j * T j ^ 2) * ∑ j, 1 / L j := by
  have hs : 0 < ∑ j, 1 / L j := Finset.sum_pos (fun j _ => one_div_pos.mpr (hL j)) Finset.univ_nonempty
  have hsqrt : ∀ j, 0 < Real.sqrt (L j) := fun j => Real.sqrt_pos.2 (hL j)
  -- Коши–Буняковский: (Σ a_j b_j)² ≤ (Σ a_j²)(Σ b_j²), a_j = √L_j·T_j, b_j = 1/√L_j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j => Real.sqrt (L j) * T j) (fun j => 1 / Real.sqrt (L j))
  have ha : ∀ j, (Real.sqrt (L j) * T j) ^ 2 = L j * T j ^ 2 := by
    intro j; rw [mul_pow, Real.sq_sqrt (hL j).le]
  have hb : ∀ j, (1 / Real.sqrt (L j)) ^ 2 = 1 / L j := by
    intro j
    rw [one_div_pow, Real.sq_sqrt (hL j).le]
  have hab : ∀ j, Real.sqrt (L j) * T j * (1 / Real.sqrt (L j)) = T j := by
    intro j
    have : Real.sqrt (L j) ≠ 0 := ne_of_gt (hsqrt j)
    field_simp
  simp only [ha, hb, hab] at hcs
  exact hcs

/-- **Оптимум расписания:** `T_j = T·(1/L_j)/Σ(1/L_i)` даёт сумму `T` и цену `T²/Σ(1/L_j)`. -/
theorem schedule_opt_exists {m : ℕ} [Nonempty (Fin m)] (T : ℝ) (L : Fin m → ℝ) (hL : ∀ j, 0 < L j) :
    ∃ Tj : Fin m → ℝ, (∑ j, Tj j = T) ∧
      (∑ j, L j * Tj j ^ 2) * (∑ j, 1 / L j) = T ^ 2 := by
  have hS : 0 < ∑ i, 1 / L i := Finset.sum_pos (fun j _ => one_div_pos.mpr (hL j)) Finset.univ_nonempty
  refine ⟨fun j => T * (1 / L j) / (∑ i, 1 / L i), ?_, ?_⟩
  · -- Σ T·(1/L_j)/S = T·S/S = T
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ T (ne_of_gt hS)
  · -- Σ L_j·(T/(L_j·S))² = T²/S²·Σ 1/L_j = T²/S
    have e : ∀ j, L j * (T * (1 / L j) / (∑ i, 1 / L i)) ^ 2 =
        T ^ 2 / (∑ i, 1 / L i) ^ 2 * (1 / L j) := by
      intro j
      have hLj : L j ≠ 0 := ne_of_gt (hL j)
      field_simp
    rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum]
    have hS2 : (∑ i, 1 / L i) ≠ 0 := ne_of_gt hS
    field_simp

end DomainSchedule

end ForgettingTol

section ReplayPigeonhole

/-! ### Голубиный гнездо повторов: почему приём ломается с ростом книги

Измерение HAGI_v2 §24.22: 62 % доменов откатаны по `regression`, доля откатов растёт
9 % → 93 % с номером домена; повтор старых на шаг приёма ≈ 175 байт на домен.
Причина — арифметика бюджета: `B = REPLAY_FRAC·L` не растёт с числом доменов `D`.

-/

/-- **Голубиный гнездо повторов.** При бюджете `B` повторов на шаг и `D` старых доменах
существует домен с числом повторов не выше `B/D`. -/
theorem replay_exists_starved (D : ℕ) (hD : 0 < D) (alloc : Fin D → ℝ) (B : ℝ)
    (hsum : ∑ j, alloc j = B) : ∃ j : Fin D, alloc j ≤ B / D := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : (D : ℝ) * (B / D) < ∑ j, alloc j := by
    calc (D : ℝ) * (B / D) = ∑ _j : Fin D, B / D := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ < ∑ j, alloc j := Finset.sum_lt_sum (fun j _ => (hcon j).le)
          ⟨⟨0, hD⟩, Finset.mem_univ _, hcon ⟨0, hD⟩⟩
  have h2 : (D : ℝ) * (B / D) = B := by field_simp
  rw [h2, hsum] at hlt
  exact lt_irrefl _ hlt

/-- **Ломается ли приём.** Если каждому домену для удержания забывания в допуске нужно
не менее `m` повторов за шаг, а бюджет даёт в среднем `B/D < m`, то какой бы ни была
раскладка `alloc`, найдётся домен с недостатком повторов — приём будет откатан. -/
theorem admission_breakdown (D : ℕ) (hD : 0 < D) (alloc : Fin D → ℝ) (B m : ℝ)
    (hsum : ∑ j, alloc j = B) (havg : B / D < m) :
    ∃ j : Fin D, alloc j < m := by
  rcases replay_exists_starved D hD alloc B hsum with ⟨j, hj⟩
  exact ⟨j, by linarith [hj, havg]⟩

/-- **Необходимый бюджет повторов.** Если раскладка даёт каждому домену не менее `m`
повторов, то бюджет не меньше `m·D`: он обязан расти линейно по числу доменов. -/
theorem replay_budget_linear (D : ℕ) (alloc : Fin D → ℝ) (B m : ℝ)
    (hsum : ∑ j, alloc j = B) (halloc : ∀ j : Fin D, m ≤ alloc j) : m * D ≤ B := by
  have e : (m : ℝ) * D = ∑ _j : Fin D, m := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
  rw [e]
  calc ∑ _j : Fin D, m ≤ ∑ j, alloc j := Finset.sum_le_sum (fun j _ => halloc j)
    _ = B := hsum

/-- **Порог числа доменов.** При фиксированном бюджете `B` и потребности `m` при
`D ≤ B/m` равная раскладка `alloc j = B/D` даёт каждому домену не менее `m` повторов. -/
theorem admission_threshold (D : ℕ) (hD : 0 < D) (B m : ℝ) (hm : 0 < m)
    (hle : (D : ℝ) ≤ B / m) : ∀ _j : Fin D, m ≤ B / D := by
  intro _j
  have h : (D * m : ℝ) ≤ B := (le_div_iff₀ hm).mp hle
  apply (le_div_iff₀ (by exact_mod_cast hD)).2
  nlinarith [mul_comm (m : ℝ) (D : ℝ)]

/-- **Сколько доменов можно защитить полностью.** При бюджете `B`, неотрицательных
квотах и потребности `m > 0` число доменов с квотой `≥ m` не превосходит `B/m`
(какое бы подмножество ни выбиралось). -/
theorem protected_count_le (D : ℕ) (alloc : Fin D → ℝ) (B m : ℝ)
    (hnn : ∀ j, 0 ≤ alloc j) (hsum : ∑ j, alloc j = B) (hm : 0 < m) :
    (Finset.univ.filter (fun j => m ≤ alloc j)).card ≤ B / m := by
  have hle : m * ((Finset.univ.filter (fun j => m ≤ alloc j)).card : ℝ) ≤ B := by
    calc (m : ℝ) * ((Finset.univ.filter (fun j => m ≤ alloc j)).card : ℝ)
        = ∑ j ∈ Finset.univ.filter (fun j => m ≤ alloc j), m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => m ≤ alloc j), alloc j :=
          Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j, alloc j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun j => m ≤ alloc j) Finset.univ) (fun j _ _ => hnn j)
      _ = B := hsum
  have h2 : ((Finset.univ.filter (fun j => m ≤ alloc j)).card : ℝ) * m ≤ B := by
    rw [mul_comm] at hle
    exact hle
  have h3 : ((Finset.univ.filter (fun j => m ≤ alloc j)).card : ℝ) ≤ B / m :=
    (le_div_iff₀ hm).2 h2
  exact_mod_cast h3

/-- **Незащищённые остаются всегда при большом `D`.** Если `B/m + 1 ≤ D`, то в любой
раскладке найдётся домен с квотой `< m` — worst-гейт обязан проверить его и,
при вреде выше допуска, откатить. -/
theorem unprotected_exists_of_large_book (D : ℕ) (alloc : Fin D → ℝ) (B m : ℝ)
    (hnn : ∀ j, 0 ≤ alloc j) (hsum : ∑ j, alloc j = B) (hm : 0 < m) (hD : B / m + 1 ≤ D) :
    ∃ j : Fin D, alloc j < m := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hcard : (Finset.univ.filter (fun j => m ≤ alloc j)).card = D := by
    rw [Finset.filter_eq_self.2 (fun j _ => hcon j), Finset.card_univ, Fintype.card_fin]
  have hle := protected_count_le D alloc B m hnn hsum hm
  rw [hcard] at hle
  have hcast : (D : ℝ) ≤ B / m := by exact_mod_cast hle
  have hlt : B / m + 1 ≤ (D : ℝ) := by exact_mod_cast hD
  linarith

/-- **Храповик скользящего якоря.** Если на каждом приёме прирост CE домена не больше
допуска `τ` worst-гейта (якорь прироста — модель перед приёмом, он сдвигается каждый
раз), то после `T` приёмов дрейф от исходного уровня не превосходит `τ·T` — растёт
линейно, а не сходится. -/
theorem ratchet_drift_le (c : ℕ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (h : ∀ t, c (t + 1) ≤ c t + τ) (T : ℕ) :
    c T ≤ c 0 + τ * T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 : c (T + 1) ≤ c T + τ := h T
    have h3 : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by norm_cast
    rw [h3]
    nlinarith [hτ, ih, h1]

/-- **Якорный гейт не может сработать раньше `A/τ` приёмов**: если якорный допуск `A`
и на каждом шаге прирост ≤ `τ > 0`, то до шага `T < A/τ` дрейф строго меньше `A`
(худший случай — каждый шаг прирастает ровно на `τ`). -/
theorem anchor_gate_not_before (c : ℕ → ℝ) (τ A : ℝ) (hτ : 0 < τ) (hA : 0 < A)
    (h : ∀ t, c (t + 1) ≤ c t + τ) (h0 : c 0 = 0) (T : ℕ) (hT : (T : ℝ) < A / τ) :
    c T < A := by
  have hd : c T ≤ τ * T := by
    have hle := ratchet_drift_le c τ (le_of_lt hτ) h T
    rw [h0, zero_add] at hle
    exact hle
  have hm : τ * (T : ℝ) < τ * (A / τ) := mul_lt_mul_of_pos_left hT hτ
  rw [mul_div_cancel₀ _ (ne_of_gt hτ)] at hm
  exact lt_of_le_of_lt hd hm

/-- **Радиус запаса на шум растёт по числу сравнений.** Односторонний радиус
`r(L) = √(2σ²L/n) + b·L/n` (`L = ln(m/δ)` — логарифм числа сравнений `m` в поправке
Бонферрони) монотонно не убывает по `L ≥ 0`: чем больше доменов сравнивается, тем
больше должен быть радиус. Если в коде `L` зафиксирована на `m₀ = 16`, а сравнивается
`m = 1546` доменов, то реальный радиус занижен — гейт видит меньше, чем заявлено. -/
theorem radius_mono_bonferroni (sig2 b n L1 L2 : ℝ) (hs : 0 ≤ sig2) (hb : 0 ≤ b)
    (hn : 0 < n) (h1 : 0 ≤ L1) (hL : L1 ≤ L2) :
    Real.sqrt (2 * sig2 * L1 / n) + b * L1 / n ≤ Real.sqrt (2 * sig2 * L2 / n) + b * L2 / n := by
  have hs1 : 0 ≤ 2 * sig2 * L1 / n := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) h1) (le_of_lt hn)
  have h2n : 0 ≤ L2 := le_trans h1 hL
  have hs2 : 0 ≤ 2 * sig2 * L2 / n := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) h2n) (le_of_lt hn)
  have hsq : 2 * sig2 * L1 / n ≤ 2 * sig2 * L2 / n := by
    gcongr
  have h1' : Real.sqrt (2 * sig2 * L1 / n) ≤ Real.sqrt (2 * sig2 * L2 / n) :=
    Real.sqrt_le_sqrt hsq
  have h2' : b * L1 / n ≤ b * L2 / n := by gcongr
  linarith

/-- **Однородность радиуса Бернстайна.** При сжатии шума в `k` раз (дисперсия `σ² → k²σ²`,
диапазон `b → k·b`) односторонний радиус `√(2σ²L/n) + b·L/n` сжимается во столько же раз.
Поэтому выигрыш от парной опоры и клипа пропорционален уменьшению σ разности. -/
theorem radius_homogeneous (sig2 b n L k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (2 * (k ^ 2 * sig2) * L / n) + (k * b) * L / n =
      k * (Real.sqrt (2 * sig2 * L / n) + b * L / n) := by
  have h1 : Real.sqrt (2 * (k ^ 2 * sig2) * L / n) = k * Real.sqrt (2 * sig2 * L / n) := by
    have e : 2 * (k ^ 2 * sig2) * L / n = k ^ 2 * (2 * sig2 * L / n) := by field_simp
    rw [e, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
  rw [h1]
  ring

/-- **Клип не увеличивает радиус.** Если после клипа дисперсия не выросла (`σ'² ≤ σ²`)
и диапазон ограничен (`2c ≤ b`), то радиус' ≤ радиуса; вместе с однородностью это
означает: радиус' ≤ k·радиус при σ' = k·σ. -/
theorem radius_clip_le (sig2 sig2' b c n L : ℝ) (hn : 0 < n) (hs : 0 ≤ sig2') (hs2 : sig2' ≤ sig2)
    (hc : 0 ≤ 2 * c) (hcb : 2 * c ≤ b) (hL : 0 ≤ L) :
    Real.sqrt (2 * sig2' * L / n) + (2 * c) * L / n ≤
      Real.sqrt (2 * sig2 * L / n) + b * L / n := by
  have h1 : 2 * sig2' * L / n ≤ 2 * sig2 * L / n := by gcongr
  have h2 : Real.sqrt (2 * sig2' * L / n) ≤ Real.sqrt (2 * sig2 * L / n) := Real.sqrt_le_sqrt h1
  have h3 : (2 * c) * L / n ≤ b * L / n := by gcongr <;> exact hn.le
  linarith

/-- **Тождество пар.** Сумма квадратов попарных разностей равна `2n·Σ(zᵢ − avg)²` —
выборочная дисперсия (в радиусе Бернстайна) есть средний квадрат разности двух
независимых копий. -/
theorem sum_pair_sq (n : ℕ) (hn : n ≠ 0) (z : Fin n → ℝ) :
    ∑ i, ∑ j, (z i - z j) ^ 2 = 2 * n * ∑ i, (z i - (∑ k, z k) / n) ^ 2 := by
  have key : ∀ i, (z i - (∑ k, z k) / n) ^ 2 =
      (z i) ^ 2 - 2 * z i * ((∑ k, z k) / n) + ((∑ k, z k) / n) ^ 2 := by
    intro i; ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hpair : ∀ i, ∑ j, (z i - z j) ^ 2 =
      (n : ℝ) * (z i) ^ 2 - 2 * z i * (∑ j, z j) + ∑ j, (z j) ^ 2 := by
    intro i
    have e : ∀ j, (z i - z j) ^ 2 = (z i) ^ 2 - 2 * z i * z j + (z j) ^ 2 := fun j => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  have hSS : (∑ x, ∑ x_1, z x * z x_1) = (∑ x, z x) * (∑ x_1, z x_1) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq]
  have hSS' : (∑ x, z x) * (∑ x, z x) = (∑ x, z x) ^ 2 := by rw [sq]
  simp only [nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, hSS, hSS', Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hnR : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

/-- Клип в `[-c, c]`. -/
def clipc (c x : ℝ) : ℝ := min c (max (-c) x)

theorem clipc_mono (c : ℝ) : Monotone (clipc c) := by
  intro a b h
  unfold clipc
  exact min_le_min le_rfl (max_le_max le_rfl h)

theorem le_clipc_of_le (c x : ℝ) (hx : x ≤ c) : x ≤ clipc c x := by
  unfold clipc
  exact le_min hx (le_max_right (-c) x)

theorem clipc_le_of_neg_le (c x : ℝ) (hx : -c ≤ x) : clipc c x ≤ x := by
  unfold clipc
  exact min_le_right c (max (-c) x) |>.trans_eq (max_eq_right hx)

theorem clipc_eq_c_of_c_le (c x : ℝ) (hx : c ≤ x) : clipc c x = c := by
  unfold clipc
  exact min_eq_left (le_trans hx (le_max_right (-c) x))

theorem clipc_eq_neg_of_le_neg (c x : ℝ) (hc : 0 ≤ c) (hx : x ≤ -c) : clipc c x = -c := by
  unfold clipc
  rw [max_eq_left hx]
  have hcc : -c ≤ c := by linarith [hc]
  exact min_eq_right hcc

/-- При `a ≤ b`: `clip b − clip a ≤ b − a` (ширина после клипа не растёт). -/
theorem clipc_sub_le (c a b : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : clipc c b - clipc c a ≤ b - a := by
  by_cases hb : b ≤ -c
  · have ha : a ≤ -c := h.trans hb
    rw [clipc_eq_neg_of_le_neg c b hc hb, clipc_eq_neg_of_le_neg c a hc ha]
    simp [h]
  · by_cases hx : a ≤ c
    · have h1 := clipc_le_of_neg_le c b (le_of_lt (not_le.mp hb))
      have h2 := le_clipc_of_le c a hx
      linarith
    · have ha : clipc c a = c := clipc_eq_c_of_c_le c a (le_of_lt (not_le.mp hx))
      have hb' : clipc c b = c := clipc_eq_c_of_c_le c b (le_trans (le_of_lt (not_le.mp hx)) h)
      rw [ha, hb']
      simp [h]

/-- **Клип 1-Липшицев.** -/
theorem clipc_lipschitz (c a b : ℝ) (hc : 0 ≤ c) : |clipc c a - clipc c b| ≤ |a - b| := by
  rcases lt_or_ge a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 (clipc_mono c h.le)), abs_of_nonpos (sub_nonpos.2 h.le)]
    have := clipc_sub_le c a b hc h.le
    linarith
  · rw [abs_of_nonneg (sub_nonneg.2 (clipc_mono c h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact clipc_sub_le c b a hc h

/-- **Клип не увеличивает выборочную дисперсию.** `Σᵢ (clip zᵢ − avg(clip z))² ≤
Σᵢ (zᵢ − avg z)²` — посылка `radius_clip_le` (20ae) закрыта. -/
theorem clipc_var_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : n ≠ 0) (z : Fin n → ℝ) :
    ∑ i, (clipc c (z i) - (∑ k, clipc c (z k)) / n) ^ 2 ≤
      ∑ i, (z i - (∑ k, z k) / n) ^ 2 := by
  have hpair_le : ∑ i, ∑ j, (clipc c (z i) - clipc c (z j)) ^ 2 ≤ ∑ i, ∑ j, (z i - z j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact sq_le_sq.mpr (clipc_lipschitz c (z i) (z j) hc)
  have hL := sum_pair_sq n hn (fun i => clipc c (z i))
  have hR := sum_pair_sq n hn z
  have hpos : (0 : ℝ) < 2 * n := by positivity
  rw [hL, hR] at hpair_le
  exact le_of_mul_le_mul_left hpair_le hpos

/-- Односторонний клип сверху: `minc c x = min c x` (в коде — `clip(d, None, c)`). -/
def minc (c x : ℝ) : ℝ := min c x

theorem minc_mono (c : ℝ) : Monotone (minc c) := fun a b h => min_le_min le_rfl h

/-- **Односторонний клип 1-Липшицев** (без условия на знак `c`). -/
theorem minc_lipschitz (c a b : ℝ) : |minc c a - minc c b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, a ≤ b → minc c b - minc c a ≤ b - a := by
    intro a b h
    by_cases hb : b ≤ c
    · unfold minc
      simp only [min_eq_right hb, min_eq_right (h.trans hb)]
      linarith [h]
    · by_cases ha : a ≤ c
      · unfold minc
        simp only [min_eq_left (le_of_lt (not_le.mp hb)), min_eq_right ha]
        linarith
      · unfold minc
        simp only [min_eq_left (le_trans (le_of_lt (not_le.mp ha)) h),
          min_eq_left (le_of_lt (not_le.mp ha))]
        linarith [h]
  rcases lt_or_ge a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 (minc_mono c h.le)), abs_of_nonpos (sub_nonpos.2 h.le)]
    have := key a b h.le
    linarith
  · rw [abs_of_nonneg (sub_nonneg.2 (minc_mono c h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key b a h

/-- **Односторонний клип не увеличивает выборочную дисперсию.** -/
theorem minc_var_le (c : ℝ) (n : ℕ) (hn : n ≠ 0) (z : Fin n → ℝ) :
    ∑ i, (minc c (z i) - (∑ k, minc c (z k)) / n) ^ 2 ≤
      ∑ i, (z i - (∑ k, z k) / n) ^ 2 := by
  have hpair_le : ∑ i, ∑ j, (minc c (z i) - minc c (z j)) ^ 2 ≤ ∑ i, ∑ j, (z i - z j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact sq_le_sq.mpr (minc_lipschitz c (z i) (z j))
  have hL := sum_pair_sq n hn (fun i => minc c (z i))
  have hR := sum_pair_sq n hn z
  have hpos : (0 : ℝ) < 2 * n := by positivity
  rw [hL, hR] at hpair_le
  exact le_of_mul_le_mul_left hpair_le hpos

/-- **Откатанные выпадают из защиты.** Защищённое множество после приёма —
`P \ R` (откатанные `R ⊆ P` удаляются, никто не добавляется); тогда незащищённое
множество (дополнение) есть `Pᶜ ∪ R`: незащищённых не убывает, а при каждом откате
прибавляется ровно `|R|`. -/
theorem unprotected_grows {D : Type*} [DecidableEq D] [Fintype D]
    (P R : Finset D) (hR : R ⊆ P) :
    (P \ R)ᶜ = Pᶜ ∪ R ∧ ((P \ R)ᶜ : Finset D).card = Pᶜ.card + R.card := by
  have hset : (P \ R)ᶜ = Pᶜ ∪ R := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
    tauto
  refine ⟨hset, ?_⟩
  rw [hset, Finset.card_union_of_disjoint]
  exact Finset.disjoint_right.2 fun x hx hxc => absurd (hR hx) (Finset.mem_compl.1 hxc)

/-- `2·Σ_{t<T} t = T·(T−1)` — без деления, поэтому не нужна чётность. -/
theorem two_mul_sum_fin (T : ℕ) : 2 * (∑ t : Fin T, (t : ℝ)) = (T : ℝ) * ((T : ℝ) - 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ]
    rw [Fin.sum_univ_eq_sum_range] at ih
    push_cast
    linarith

/-- **Квадратичная цена роста модели на домен.** Если размер после `t` приёмов
`s₀ + t·δ` (каждый домен добавляет `δ`), а стоимость приёма пропорциональна размеру
(`κ·s`), то совокупная стоимость первых `T` приёмов равна
`κ·T·s₀ + κ·δ·T(T−1)/2` — квадратична по `T`, тогда как при постоянном размере
линейна (`κ·T·s₀`). -/
theorem cumulative_cost_quadratic (s0 δ κ : ℝ) (T : ℕ) :
    ∑ t : Fin T, κ * (s0 + t * δ) =
      κ * T * s0 + κ * δ * ((T : ℝ) * ((T : ℝ) - 1)) / 2 := by
  have hn := two_mul_sum_fin T
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_mul]
  have hcast : ((T : ℕ) : ℝ) = (T : ℝ) := by norm_cast
  rw [hcast, ← hn]
  field_simp

open InnerProductSpace in
/-- **Вред шага по чужой целевой функции.** Шаг `x' = x − η·g` (здесь `g` — любое
направление спуска, например градиент L_c (холодная) на «холодных» состояниях) изменяет
квадратичную `L_w(x) = ½‖x − w‖²` («тёплая» функция, по которой судит гейт) на
`−η⟨x − w, g⟩ + (η²/2)‖g‖²`. Вред (L_w растёт) возникает, когда
`⟨x − w, g⟩ < (η/2)‖g‖²` — в частности при противоположных градиентах. -/
theorem cross_objective_step (n : ℕ) (x w g : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    (1 / 2 : ℝ) * ‖(x - η • g) - w‖ ^ 2 - (1 / 2 : ℝ) * ‖x - w‖ ^ 2 =
      -η * (⟪x - w, g⟫_ℝ) + (η ^ 2 / 2) * ‖g‖ ^ 2 := by
  have hsub : (x - η • g) - w = (x - w) - η • g := by abel
  rw [hsub]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm w x,
    real_inner_comm w g, real_inner_comm g x, smul_eq_mul]
  ring

open InnerProductSpace in
/-- **Условие вреда.** Если направление шага почти ортогонально или противоположно
градиенту «тёплой» функции — `⟨x − w, g⟩ < (η/2)‖g‖²` — то шаг по нему строго
увеличивает `L_w`: гейт, меряющий `L_w`, увидит вред, даже если шаг был верным
спуском для `L_c`. -/
theorem cross_objective_harm (n : ℕ) (x w g : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (hη : 0 < η) (h : (⟪x - w, g⟫_ℝ) < (η / 2) * ‖g‖ ^ 2) :
    (1 / 2 : ℝ) * ‖x - w‖ ^ 2 < (1 / 2 : ℝ) * ‖(x - η • g) - w‖ ^ 2 := by
  have e := cross_objective_step n x w g η
  have hmul := mul_lt_mul_of_pos_left h hη
  nlinarith [e, hmul]

open InnerProductSpace in
/-- **Противоположные градиенты — достаточное условие вреда при малом шаге.** Если
`⟨x − w, g⟩ ≤ 0`, то при любом `η > 0` шаг по `g` не уменьшает `L_w`. -/
theorem cross_objective_harm_of_nonpos (n : ℕ) (x w g : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (hη : 0 ≤ η) (h : (⟪x - w, g⟫_ℝ) ≤ 0) :
    (1 / 2 : ℝ) * ‖x - w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖(x - η • g) - w‖ ^ 2 := by
  have e := cross_objective_step n x w g η
  have hsq : (0 : ℝ) ≤ ‖g‖ ^ 2 := sq_nonneg _
  have hmul : η * (⟪x - w, g⟫_ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη h
  nlinarith [e, hmul, hsq]

/-- **Неподвижная точка чередования двух целевых функций.** Чередование градиентных
шагов с шагом `η` по `L_c(x) = ½‖x − c‖²` («холодная») и `L_w(x) = ½‖x − w‖²`
(«тёплая») за два шага даёт `x ↦ (1−η)²·x + η(1−η)(c + w) + η²·w`. При `η ≠ 0, 2`
единственная неподвижная точка — `x* = ((1−η)·c + w)/(2 − η) = α·c + β·w`, где
`α = (1−η)/(2−η)`, `β = 1/(2−η)` — выпуклая комбинация `c` и `w` с **положительными**
весами при `η < 1`. Чередование с «чужой» функцией сходится к компромиссу между
ними (при `η → 0` — к середине `(c + w)/2`), а не к оптимуму `w` «тёплой» функции,
по которой судит гейт. -/
theorem alternation_fixed_point (c w x η : ℝ) (hη0 : η ≠ 0) (hη : η ≠ 2)
    (h : (1 - η) ^ 2 * x + η * (1 - η) * (c + w) + η ^ 2 * w = x) :
    x = ((1 - η) * c + w) / (2 - η) ∧
      (1 - η) / (2 - η) + 1 / (2 - η) = 1 := by
  have hden : (2 - η : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hkey : η * (2 - η) * x = η * ((1 - η) * c + w) := by
    linear_combination -(h)
  have hx : (2 - η) * x = (1 - η) * c + w := by
    have h' : η * ((2 - η) * x) = η * ((1 - η) * c + w) := by simpa only [mul_assoc] using hkey
    exact mul_left_cancel₀ hη0 h'
  refine ⟨?_, ?_⟩
  · field_simp
    linarith [hx]
  · field_simp
    ring

/-- **Неподвижная точка смешанного потока.** Если доля `p` шагов идёт по «холодной»
функции (к `c`), а `1 − p` — по «тёплой» (к `w`), средний поток
`x ↦ x − η·(p·(x − c) + (1 − p)·(x − w))` при `η ≠ 0` имеет единственную неподвижную
точку `x* = p·c + (1 − p)·w`. -/
theorem mixed_flow_fixed_point (c w x η p : ℝ) (hp : p + (1 - p) = 1) (hη : η ≠ 0)
    (h : x - η * (p * (x - c) + (1 - p) * (x - w)) = x) :
    x = p * c + (1 - p) * w := by
  have hz : η * (p * (x - c) + (1 - p) * (x - w)) = 0 := by linarith [h]
  have hinner : p * (x - c) + (1 - p) * (x - w) = 0 := by
    exact (mul_eq_zero.1 hz).resolve_left hη
  have hexpand : (p + (1 - p)) * x = p * c + (1 - p) * w := by linarith [hinner]
  rw [hp] at hexpand
  linarith [hexpand]

/-- **Вред по «тёплой» функции квадратичен по доле холодных шагов.** В неподвижной
точке смешанного потока `L_w(x*) − L_w(w) = (p²/2)·(c − w)²`: доля `p = 1/K` холодных
шагов даёт вред `1/(2K²)` от квадрата расстояния между оптимумами. -/
theorem mixed_flow_harm (c w p : ℝ) :
    (1 / 2 : ℝ) * ((p * c + (1 - p) * w) - w) ^ 2 = (p ^ 2 / 2) * (c - w) ^ 2 := by
  have h : (p * c + (1 - p) * w) - w = p * (c - w) := by ring
  rw [h]
  ring

/-- **Слепота гейта к незащищённым.** Если гейт проверяет только домены из `P`, а
приём вредит в точности доменам из `H`, то вред не обнаружен ровно тогда, когда
`H ⊆ Pᶜ` (ни один повреждённый домен не проверяется). -/
theorem blind_to_unprotected {D : Type*} [DecidableEq D] [Fintype D] (P H : Finset D) :
    H ⊆ Pᶜ ↔ ∀ x ∈ H, x ∉ P := by
  constructor
  · intro h x hx; exact Finset.mem_compl.1 (h hx)
  · intro h x hx; exact Finset.mem_compl.2 (h x hx)

/-- Если вред нанесён только откатанным (`H ⊆ R ⊆ P`), то после приёма он весь
лежит в незащищённом множестве `(P \ R)ᶜ`: гейт, проверяющий только `P \ R`,
этот вред не видит. -/
theorem harm_on_rolled_back_blind {D : Type*} [DecidableEq D] [Fintype D]
    (P R H : Finset D) (hRP : R ⊆ P) (hHR : H ⊆ R) :
    H ⊆ (P \ R)ᶜ := by
  intro x hx
  rw [Finset.mem_compl, Finset.mem_sdiff]
  rintro ⟨_hxP, hxR⟩
  exact hxR (hHR hx)

/-- Профиль сосредоточенного вреда: половина окон +10 нат, половина без изменений. -/
def concentratedHarm (n : ℕ) (i : ℕ) : ℝ := if (2 * i < n) then 10 else 0

/-- `concentratedHarm` равен 10 ровно на первой половине и 0 на второй. -/
theorem concentratedHarm_eq (k i : ℕ) :
    concentratedHarm (2 * k) i = if i < k then 10 else 0 := by
  unfold concentratedHarm
  by_cases h : i < k
  · simp [h, Nat.mul_lt_mul_left (by decide : (0:ℕ) < 2), h]
  · simp [h]

/-- **Клип-проверка пропускает сосредоточенный вред.** Для профиля «половина окон
+10, половина 0» (`n = 2k` окон) средний клипнутый в `[-1, 1]` вред равен `1/2`,
отрицательный хвост равен `0`, поэтому клип-гейт даёт `harm = 1/2 − r ≤ 0.25` при
любом `r ≥ 0.25`: вред не обнаружен, хотя доля окон с вредом больше 2 нат равна `1/2`. -/
theorem clip_misses_concentrated (k : ℕ) (hk : 0 < k) (r : ℝ) (hr : 0.25 ≤ r) :
    (∑ i ∈ Finset.range (2 * k), min 1 (max (-1) (concentratedHarm (2 * k) i))) / (2 * k) - r ≤
        0.25 ∧
      (∑ i ∈ Finset.range (2 * k), if 2 < concentratedHarm (2 * k) i then (1 : ℝ) else 0) /
        (2 * k) = 1 / 2 := by
  have hclip : ∀ i, min 1 (max (-1) (concentratedHarm (2 * k) i)) = if i < k then 1 else 0 := by
    intro i
    rw [concentratedHarm_eq]
    split <;> norm_num
  have hind : ∀ i, (if 2 < concentratedHarm (2 * k) i then (1 : ℝ) else 0) = if i < k then 1 else 0 := by
    intro i
    rw [concentratedHarm_eq]
    split <;> norm_num
  simp only [hclip, hind]
  have hset : {i ∈ Finset.range (2 * k) | i < k} = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h; exact ⟨by omega, h⟩
  have hsum : (∑ i ∈ Finset.range (2 * k), (if i < k then (1 : ℝ) else 0)) = k := by
    rw [Finset.sum_boole, hset, Finset.card_range]
  rw [hsum]
  constructor
  · field_simp
    linarith
  · field_simp

/-- **«Принять с локальной защитой» доминирует «откатеть всё», когда вред
сосредоточен.** Полная цель — сумма CE по старым доменам плюс вес `lam` на CE
нового. Откат: цель равна `base`. Приём с локальной защитой жертв: на доменах вне
`H` выигрыш `g i ≥ 0` (CE падает), на жертвах `H` остаточный вред `h i ≥ 0` после
защиты, новый домен даёт выигрыш `lam·gnew ≥ 0`, защита стоит `c ≥ 0`. Если
`∑_{i∉H} g i + lam·gnew > c + ∑_{i∈H} h i`, принять с защитой строго лучше отката. -/
theorem accept_with_protection_dominates {D : Type*} [DecidableEq D] [Fintype D]
    (H : Finset D) (g h : D → ℝ) (lam gnew c base : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) (hlam : 0 ≤ lam) (hgnew : 0 ≤ gnew) (hc : 0 ≤ c)
    (hcond : ∑ i ∈ Hᶜ, g i + lam * gnew > c + ∑ i ∈ H, h i) :
    base - (∑ i ∈ Hᶜ, g i + lam * gnew) + c + ∑ i ∈ H, h i < base := by
  linarith [hcond]

/-- **Следствие: принять с GPM-защитой жертвы.** Если вред сосредоточен на `H` и
защита жертвы — GPM-проекция шага (по
`Hagi.Architecture.GpmBasisMerge.gpm_step_invariant_on_span` выход на защищённом
span не меняется, то есть остаточный вред `h i = 0` на `H`), условие доминирования
упрощается: выигрыш на остальных и на новом домене больше цены защиты `c` (по
`gpm_step_cost_rank_k` — `O(k·d)` на строку). Тогда «принять с защитой» строго лучше
отката всего приёма. -/
theorem accept_with_gpm_protection {D : Type*} [DecidableEq D] [Fintype D]
    (H : Finset D) (g : D → ℝ) (lam gnew c base : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hlam : 0 ≤ lam) (hgnew : 0 ≤ gnew) (hc : 0 ≤ c)
    (hcond : ∑ i ∈ Hᶜ, g i + lam * gnew > c) :
    base - (∑ i ∈ Hᶜ, g i + lam * gnew) + c < base := by
  have hzero : ∑ i ∈ H, (0 : ℝ) = 0 := Finset.sum_const_zero
  have h := accept_with_protection_dominates H g (fun _ => (0 : ℝ)) lam gnew c base
    hg (fun _ => le_rfl) hlam hgnew hc (by simp [hcond])
  simpa [hzero] using h

/-- **Одиночный вред накапливается без защиты.** Если правило допускает приём при
доказанном вреде менее чем на `s` доменах (например, `s = 2`) и каждый такой приём
оставляет до `s − 1` жертв с вредом `h ≥ 0` каждая, то после `T` приёмов суммарный
невосстановленный вред по старым доменам не превосходит `(s − 1)·h·T` — растёт
**линейно по `T`**, тогда как «принять с защитой» (20ax) ограничивает его ценой
защиты. Правило корректно только при наличии восстановления жертв (повтор/ремонт). -/
theorem lone_harm_accumulates (s : ℕ) (h : ℝ) (T : ℕ)
    (harm : ℕ → ℝ) (hh : ∀ t, 0 ≤ harm t)
    (hbound : ∀ t, harm t ≤ (s - 1) * h) :
    ∑ t : Fin T, harm t ≤ T * ((s - 1) * h) := by
  calc ∑ t : Fin T, harm t ≤ ∑ _t : Fin T, ((s - 1) * h) :=
        Finset.sum_le_sum fun t _ => hbound t
    _ = T * ((s - 1) * h) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Линейность не ограничена:** при `h > 0`, `s ≥ 2` и хотя бы одном вреде на приём
(`harm t = h`) сумма равна `(s − 1)·h·T` и не ограничена по `T`. -/
theorem lone_harm_unbounded (s : ℕ) (hs : 2 ≤ s) (h : ℝ) (hh : 0 < h) (T : ℕ) :
    ∑ t : Fin T, ((s - 1 : ℕ) : ℝ) * h = ((T * (s - 1) : ℕ) : ℝ) * h := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Восстановление ограничивает накопление одиночного вреда.** Если каждый приём
добавляет вред ≤ `h`, а после приёма доля `r ∈ (0, 1]` накопленного вреда
восстанавливается, то остаточный вред после `T` приёмов удовлетворяет рекуррентности
`H_{t+1} ≤ (1 − r)·H_t + h` и потому `H_T ≤ h / r` — **ограничен**, в отличие от
`lone_harm_accumulates` (без восстановления `r = 0`). -/
theorem lone_harm_bounded_of_recovery (h r : ℝ) (hh : 0 ≤ h) (hr0 : 0 < r) (hr1 : r ≤ 1) (T : ℕ)
    (H : ℕ → ℝ) (h0 : H 0 = 0)
    (hrec : ∀ t, H (t + 1) ≤ (1 - r) * H t + h) :
    H T ≤ h / r := by
  have key : ∀ t : ℕ, H t ≤ h / r := by
    intro t
    induction t with
    | zero => simp [h0, div_nonneg hh hr0.le]
    | succ t ih =>
      have h2 : (1 - r) * (h / r) + h = h / r := by field_simp; ring
      have hstep : (1 - r) * H t + h ≤ (1 - r) * (h / r) + h := by
        gcongr <;> linarith [hr1]
      have h1 : H (t + 1) ≤ h / r := by
        have := le_trans (hrec t) hstep
        rw [h2] at this
        exact this
      exact h1
  exact key T

/-- Фитнес генома: `-CE_new - w·CE_old - λ·cost` (меньше CE — лучше). -/
def genomeFitness (w lam ceNew ceOld cost : ℝ) : ℝ := -ceNew - w * ceOld - lam * cost

/-- **Фитнес без слагаемого удержания слеп к забыванию.** При `w = 0` значение фитнеса
не зависит от `CE_old` — геном с любым, сколь угодно большим вредом старым доменам
оценивается так же, как с нулевым вредом. -/
theorem fitness_blind_to_retention (lam ceNew cost o1 o2 : ℝ) :
    genomeFitness 0 lam ceNew o1 cost = genomeFitness 0 lam ceNew o2 cost := by
  unfold genomeFitness
  ring

/-- **С удержанием — Парето по забыванию.** При `w > 0`, равных `CE_new` и цене геном
с строго меньшим `CE_old` строго лучше. -/
theorem fitness_retention_pareto (w lam ceNew c o1 o2 : ℝ) (hw : 0 < w)
    (h : o1 < o2) :
    genomeFitness w lam ceNew o2 c < genomeFitness w lam ceNew o1 c := by
  unfold genomeFitness
  nlinarith [mul_lt_mul_of_pos_left h hw]

/-- **Граница компромисса.** Геном `A` выучивает новый чанк лучше на `δ`, но вредит
старым на `Δ`; геном `B` — без вреда и без выигрыша. При `w·Δ > δ` геном `A` хуже:
вес удержания задаёт обмен «нат на новом» на «нат на старом». -/
theorem fitness_retention_tradeoff (w lam cB δ Δ : ℝ) (hw : 0 < w)
    (hδ : 0 < δ) (hΔ : δ < w * Δ) :
    genomeFitness w lam (cB - δ) (cB + Δ) cB < genomeFitness w lam cB cB cB := by
  unfold genomeFitness
  nlinarith [hΔ]

section RawGate

/-- **Оценка для сырого порога по максимуму.** Вероятность того, что ни в одном из `D`
независимых доменов индикатор не сработал, равна `(1 − p)^D`, и она не больше `1 / (1 + pD)`.
Поэтому вероятность хотя бы одного срабатывания не меньше `pD / (1 + pD)`: сырой порог
«хотя бы в одном домене» по книге из сотен доменов срабатывает почти всегда. -/
theorem one_sub_pow_le (D : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ D * (1 + (D : ℝ) * p) ≤ 1 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hD : (0:ℝ) ≤ D := Nat.cast_nonneg D
    have hnn : (0:ℝ) ≤ (1 - p) ^ D := pow_nonneg (by linarith) D
    have hstep : (1 - p) ^ (D + 1) * (1 + ((D:ℝ) + 1) * p) =
        (1 - p) ^ D * (1 + (D:ℝ) * p) - (1 - p) ^ D * (p ^ 2 * ((D:ℝ) + 1)) := by
      rw [pow_succ]; ring
    rw [Nat.cast_add, Nat.cast_one] at *
    rw [hstep]
    have hneg : (0:ℝ) ≤ (1 - p) ^ D * (p ^ 2 * ((D:ℝ) + 1)) :=
      mul_nonneg hnn (mul_nonneg (sq_nonneg p) (by linarith))
    linarith

/-- Вероятность хотя бы одного срабатывания не меньше `pD / (1 + pD)`. -/
theorem raw_gate_any_lower (D : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (D : ℝ) * p / (1 + (D : ℝ) * p) ≤ 1 - (1 - p) ^ D := by
  have h := one_sub_pow_le D hp0.le hp1
  have hpos : (0:ℝ) < 1 + (D:ℝ) * p := by positivity
  have hnn : (0:ℝ) ≤ (1 - p) ^ D := pow_nonneg (by linarith) D
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg hnn hpos.le]

/-- **Возврат при повторных попытках.** Если гейт отклоняет хороший домен с вероятностью
`β` независимо при каждой попытке, то вероятность быть принятым хотя бы раз за `k` попыток
равна `1 − β^k`: монотонна по `k` и не превосходит единицы. -/
theorem retry_eventually_accepted (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ) :
    1 - β ^ (k + 1) = (1 - β ^ k) + β ^ k * (1 - β) ∧ 1 - β ^ k ≤ 1 := by
  constructor
  · ring
  · have : (0:ℝ) ≤ β ^ k := pow_nonneg hβ0 k
    linarith

/-- Предельная выгода `(k+1)`-й попытки `β^k · (1 − β)` не убывает быстрее геометрической:
при `β = 0.45` попытки дают 0.55, 0.25, 0.11 — после двух попыток выгода меньше 12%
на попытку, поэтому больше двух попыток на текст не оправдано. -/
theorem retry_marginal_geometric (β : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    β ^ k * (1 - β) = β ^ (k - 1) * (β * (1 - β)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  subst hm
  simp [pow_add, mul_comm, mul_left_comm, mul_assoc]

end RawGate

end ReplayPigeonhole

end ReplayPeriod


/-- Отбор кода: без замера — защищаем; с замером — только доказанный прирост > tol. -/
noncomputable def gpmProtect {D : Type*} (cert : D → Option ℝ) (tol : ℝ) (x : D) : Bool :=
  match cert x with
  | none => true
  | some c => tol < c

/-- Снять защиту можно только по замеру. -/
theorem gpmProtect_false_implies_measured {D : Type*} (cert : D → Option ℝ) (tol : ℝ) (x : D)
    (h : gpmProtect cert tol x = false) : ∃ c, cert x = some c := by
  rcases hcert : cert x with _ | c
  · simp [gpmProtect, hcert] at h
  · exact ⟨c, rfl⟩

/-- Отбор по нижней границе не ограничивает истинный вред незащищённых: при любом пороге и
любом `M` найдутся вред `≥ M` и радиус, при которых домен остаётся без защиты. -/
theorem gpmProtect_unbounded_unprotected (tol M : ℝ) :
    ∃ harm radius : ℝ, M ≤ harm ∧ harm - radius ≤ tol ∧
      ∀ x : Unit, gpmProtect (fun _ => some (harm - radius)) tol x = false := by
  have hprot : ∀ x : Unit,
      gpmProtect (fun _ => some (M + |tol| + 1 - (M + |tol| + 1 - tol))) tol x = false := by
    intro x; unfold gpmProtect; simp
  exact ⟨M + |tol| + 1, M + |tol| + 1 - tol, by linarith [abs_nonneg tol], by linarith, hprot⟩
end Hagi.Unified.RepairLoop
