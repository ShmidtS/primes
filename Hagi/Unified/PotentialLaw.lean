/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

/-!
# PotentialLaw — единый закон принятия изменений (синтез аудита, §4.3)

Любое изменение состояния системы `S ↦ T(S, a)` — градиентный шаг, новый
эксперт, Net2Widen, квантование, замена ядра JIT — описывается одной схемой:
сертификат даёт `L (t+1) ≤ L t − γ t + ε t`, ресурсы меняются на `ΔC t`,
и потенциал `Φ = L + λ·C` строго убывает, когда гарантированное
улучшение `γ` перекрывает совокупную ошибку `ε` и цену ресурсов `λ·ΔC`.

Здесь всё скалярно (одна ось потерь, одна ось ресурсов, `λ ≥ 0`);
векторный случай — поточечная сумма по осям.

* `potential_sub` — точная оценка спада через телескопинг.
* `potential_descent` — закон принятия: `γ t > ε t + λ·ΔC t ⇒ Φ убывает`.
* `potential_accept_iff` — принятые шаги в сумме не хуже `Σ(ε + λΔC − γ)`.
* `potential_reject_no_certificate` — шаг без сертификата улучшения (`γ ≤ 0`:
  Net2Widen, рост без обучения) закон не принимает. Рост сам по себе НЕ
  увеличивает потенциал и не уменьшает: он может лишь добавить `ε + λ·ΔC`
  (`potential_step_bound` при `γ = 0`); без обучения новых параметров
  выигрыша `γ` нет.
* `rollback_restores` — точный откат `T(S, a); rollback = id` возвращает Φ.
* `potentialVec_descent` — векторный потенциал `Φ = Σⱼ (Lⱼ + λⱼ·Cⱼ)`: если
  `Σⱼ (εⱼ + λⱼ·ΔCⱼ) < Σⱼ γⱼ`, потенциал строго убывает.
* `potentialVec_dup_axis` — две оси, считающие один ресурс, равны одной оси
  с ценой `λ₀ + λ₁` (двойной учёт памяти = удвоенная цена, не «запас»).
-/

namespace Hagi.Unified

/-- Потенциал `Φ = L + λ·C`. -/
noncomputable def potential (lam L C : ℝ) : ℝ := L + lam * C

/-- **Спад потенциала за счёт сертификата шага.** -/
theorem potential_step_bound (lam lt l1 ct c1 ge ep dc : ℝ)
    (hL : l1 ≤ lt - ge + ep) (hC : c1 ≤ ct + dc) (hl : 0 ≤ lam) :
    potential lam l1 c1 ≤ potential lam lt ct - (ge - ep - lam * dc) := by
  unfold potential
  have := mul_le_mul_of_nonneg_left hC hl
  linarith

/-- **Единый закон принятия изменений.** Если сертификат шага даёт
`L ↓ на γ − ε`, ресурсы растут не более чем на `ΔC`, и
`γ > ε + λ·ΔC`, то потенциал строго убывает. -/
theorem potential_descent (lam lt l1 ct c1 ge ep dc : ℝ)
    (hL : l1 ≤ lt - ge + ep) (hC : c1 ≤ ct + dc) (hl : 0 ≤ lam)
    (hstep : ep + lam * dc < ge) :
    potential lam l1 c1 < potential lam lt ct := by
  have h := potential_step_bound lam lt l1 ct c1 ge ep dc hL hC hl
  have hpos : 0 < ge - ep - lam * dc := by linarith
  linarith

/-- **Закон сохранения потенциала (телескопинг).** После `n` шагов
`Φ ≤ Φ₀ − Σ (γ − ε − λΔC)`. -/
theorem potential_telescope (lam : ℝ) (L C ge ep dc : ℕ → ℝ)
    (hL : ∀ t, L (t + 1) ≤ L t - ge t + ep t)
    (hC : ∀ t, C (t + 1) ≤ C t + dc t) (hl : 0 ≤ lam) (n : ℕ) :
    potential lam (L n) (C n)
      ≤ potential lam (L 0) (C 0) - ∑ t ∈ Finset.range n, (ge t - ep t - lam * dc t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := potential_step_bound lam (L n) (L (n + 1)) (C n) (C (n + 1))
      (ge n) (ep n) (dc n) (hL n) (hC n) hl
    rw [Finset.sum_range_succ]
    linarith

/-- **Накопленный эффект принятых шагов.** Если все шаги приняты по закону
`γ > ε + λΔC`, то `Φₙ ≤ Φ₀ − Σ(γ − ε − λΔC) < Φ₀` при `n ≥ 1`. -/
theorem potential_accepted (lam : ℝ) (L C ge ep dc : ℕ → ℝ)
    (hL : ∀ t, L (t + 1) ≤ L t - ge t + ep t)
    (hC : ∀ t, C (t + 1) ≤ C t + dc t) (hl : 0 ≤ lam)
    (hacc : ∀ t, ep t + lam * dc t < ge t) {n : ℕ} (hn : 1 ≤ n) :
    potential lam (L n) (C n) < potential lam (L 0) (C 0) := by
  have h := potential_telescope lam L C ge ep dc hL hC hl n
  have hterm : ∀ t, 0 < ge t - ep t - lam * dc t := fun t => by linarith [hacc t]
  have hsum : 0 < ∑ t ∈ Finset.range n, (ge t - ep t - lam * dc t) := by
    exact Finset.sum_pos' (fun t _ => le_of_lt (hterm t)) ⟨0, Finset.mem_range.2 hn, hterm 0⟩
  linarith

/-- **Рост не бесплатен.** Шаг без сертификата улучшения (`γ ≤ 0`:
Net2Widen, новый эксперт, квантование, замена ядра) не может быть принят
по единому закону: предпосылка `ε + λΔC < γ` несовместима с `ε ≥ 0`,
`λ ≥ 0`, `ΔC ≥ 0`. -/
theorem potential_reject_no_certificate (lam ge ep dc : ℝ) (hge : ge ≤ 0)
    (he : 0 ≤ ep) (hl : 0 ≤ lam) (hd : 0 ≤ dc) :
    ¬ ep + lam * dc < ge := by
  have := mul_nonneg hl hd
  linarith

/-- **Шаг без улучшения потерь не уменьшает потенциал** при неотрицательных
`ε`, `λ`, `ΔC`: `L` не упало (`L₀ ≤ L₁`) ⇒ `Φ₀ ≤ Φ₁`. -/
theorem potential_mono_of_no_loss_drop (lam lt l1 ct c1 : ℝ)
    (hL : lt ≤ l1) (hC : ct ≤ c1) (hl : 0 ≤ lam) :
    potential lam lt ct ≤ potential lam l1 c1 := by
  unfold potential
  have := mul_le_mul_of_nonneg_left hC hl
  linarith

/-- **Точный откат.** Если операция `f` меняет состояние, а `r` — точный
откат (`r ∘ f = id`), потенциал восстанавливается. -/
theorem rollback_restores (Φ : σ → ℝ) (f r : σ → σ) (hr : ∀ s, r (f s) = s) (s : σ) :
    Φ (r (f s)) = Φ s := by rw [hr]


/-! ### Приём по нижней доверительной границе (аудит §4.2)

Абстрактно: `G ω` — истинный выигрыш, `lcb ω` — его нижняя граница,
`dc ω` — цена ресурсов. Правило приёма: `lcb > λ·dc`. -/

open scoped ENNReal
section LCB
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G lcb : Ω → ℝ)

/-- **Корректность приёма.** Если граница валидна (`lcb ≤ G` п.в.), то каждый
принятый шаг (`λ·dc < lcb`) имеет истинный выигрыш больше цены. -/
theorem accept_sound (lam : ℝ) (dc : Ω → ℝ) (hvalid : ∀ᵐ ω ∂μ, lcb ω ≤ G ω) :
    ∀ᵐ ω ∂μ, lam * dc ω < lcb ω → lam * dc ω < G ω := by
  filter_upwards [hvalid] with ω h
  exact fun hacc => hacc.trans_le h

/-- **Бюджет ошибок (union bound).** Если на шаге `t` неверная граница
(`lcb > G`) имеет вероятность ≤ `α t`, то среди первых `n` шагов неверная
граница встретится с вероятностью ≤ `Σ_{t<n} α t`. -/
theorem false_accept_bound (α : ℕ → ℝ≥0∞) (n : ℕ)
    (hα : ∀ t, μ {ω | lcb ω > G ω} ≤ α t) :
    μ {ω | ∃ t ∈ Finset.range n, lcb ω > G ω} ≤ ∑ t ∈ Finset.range n, α t := by
  have h : {ω | ∃ t ∈ Finset.range n, lcb ω > G ω}
      = ⋃ t ∈ Finset.range n, {ω | lcb ω > G ω} := by
    ext ω; simp
  rw [h]
  exact measure_biUnion_finset_le (Finset.range n) _ |>.trans
    (Finset.sum_le_sum fun t _ => hα t)

/-- **Anytime-верность (α-spending).** Если `Σ α t ≤ δ`, то вероятность
«хоть раз граница неверна» не больше `δ`; на дополнении все принятые шаги
(по `accept_sound`) истинны. Измеримость множеств-нарушений — предпосылка. -/
theorem anytime_valid (α : ℕ → ℝ≥0∞) (δ : ℝ≥0∞)
    (hmeas : MeasurableSet {ω | lcb ω > G ω})
    (hα : ∀ t, μ {ω | lcb ω > G ω} ≤ α t)
    (hsum : ∑' t, α t ≤ δ) :
    μ {ω | ∃ _t : ℕ, lcb ω > G ω} ≤ δ := by
  have hset (n : ℕ) : MeasurableSet {ω | ∃ t ∈ Finset.range n, lcb ω > G ω} := by
    have h : {ω | ∃ t ∈ Finset.range n, lcb ω > G ω}
        = ⋃ t ∈ Finset.range n, {ω | lcb ω > G ω} := by ext ω; simp
    rw [h]; exact MeasurableSet.biUnion ((Finset.range n).finite_toSet.countable : {b | b ∈ Finset.range n}.Countable) fun t _ => hmeas
  have hmono : Monotone (fun n => {ω | ∃ t ∈ Finset.range n, lcb ω > G ω}) :=
    fun a b hab ω hω => by
      obtain ⟨t, ht, hlt⟩ := hω
      exact ⟨t, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 ht) hab), hlt⟩
  have hbound : ∀ n, μ {ω | ∃ t ∈ Finset.range n, lcb ω > G ω}
      ≤ ∑ t ∈ Finset.range n, α t :=
    fun n => false_accept_bound μ G lcb α n hα
  have hU : {ω | ∃ t : ℕ, lcb ω > G ω}
      = ⋃ n, {ω | ∃ t ∈ Finset.range n, lcb ω > G ω} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t + 1, ⟨t, Finset.mem_range.2 (Nat.lt_succ_self t), ht⟩⟩
    · rintro ⟨n, t, _, ht⟩; exact ⟨t, ht⟩
  rw [hU, Monotone.measure_iUnion hmono]
  refine le_trans (iSup_le fun n => le_trans (hbound n) (sum_le_tsum (Finset.range n))) hsum
end LCB

/-! ### Векторный потенциал (несколько осей потерь и ресурсов) -/

/-- Векторный потенциал `Φ = Σⱼ (Lⱼ + λⱼ·Cⱼ)` по осям `j`. -/
noncomputable def potentialVec (lam L C : Fin n → ℝ) : ℝ := ∑ j, potential (lam j) (L j) (C j)

/-- **Векторный закон принятия.** По каждой оси — сертификат скалярного шага;
если сумма гарантированных улучшений больше суммы ошибок и цен ресурсов,
векторный потенциал строго убывает. -/
theorem potentialVec_descent (lam lt l1 ct c1 ge ep dc : Fin n → ℝ)
    (hl : ∀ j, 0 ≤ lam j)
    (hL : ∀ j, l1 j ≤ lt j - ge j + ep j) (hC : ∀ j, c1 j ≤ ct j + dc j)
    (hsum : (∑ j, (ep j + lam j * dc j)) < ∑ j, ge j) :
    potentialVec lam l1 c1 < potentialVec lam lt ct := by
  have hstep : ∀ j, potential (lam j) (l1 j) (c1 j)
      ≤ potential (lam j) (lt j) (ct j) - (ge j - ep j - lam j * dc j) :=
    fun j => potential_step_bound (lam j) (lt j) (l1 j) (ct j) (c1 j) (ge j) (ep j) (dc j)
      (hL j) (hC j) (hl j)
  unfold potentialVec
  have h1 : ∑ j, potential (lam j) (l1 j) (c1 j)
      ≤ ∑ j, (potential (lam j) (lt j) (ct j) - (ge j - ep j - lam j * dc j)) :=
    Finset.sum_le_sum fun j _ => hstep j
  have h2 : ∑ j, (potential (lam j) (lt j) (ct j) - (ge j - ep j - lam j * dc j))
      = ∑ j, potential (lam j) (lt j) (ct j) - ∑ j, (ge j - ep j - lam j * dc j) := by
    rw [Finset.sum_sub_distrib]
  rw [h2] at h1
  have h4 : ∑ j, (ep j + lam j * dc j) = (∑ j, ep j) + ∑ j, lam j * dc j :=
    Finset.sum_add_distrib
  have h3 : ∑ j, (ge j - ep j - lam j * dc j) = ∑ j, ge j - ∑ j, (ep j + lam j * dc j) := by
    rw [h4, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [h3] at h1
  have h5 : (∑ j, potential (lam j) (lt j) (ct j) - (∑ j, ge j - ∑ j, (ep j + lam j * dc j)))
      < ∑ j, potential (lam j) (lt j) (ct j) := by
    linarith
  exact lt_of_le_of_lt h1 h5
/-- **Дублирующая ось ресурсов = удвоенная цена.** Если в векторном потенциале
две оси считают один и тот же ресурс (`C₁ = C₀`) и вторая не несёт своей оси
потерь (`L₁ = 0`), результат равен скалярному потенциалу с ценой `λ₀ + λ₁`.
В коде: `λ_B·δB/0.10` (трекер Ψ₅) и цена блока mem_cost — одна память;
учёт обеих — это удвоение `λ` для блоков роста, а не «запас». -/
theorem potentialVec_dup_axis (l0 l1 L C : ℝ) :
    potentialVec (n := 2) (fun j => if j = 0 then l0 else l1) (fun j => if j = 0 then L else (0:ℝ))
        (fun _ => C) = potential (l0 + l1) L C := by
  unfold potentialVec
  rw [Fin.sum_univ_two]
  unfold potential
  simp
  ring

end Hagi.Unified
