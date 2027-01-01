/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Model.FastArch3Transfer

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
* `transfer_step_bound`/`transfer_descent` — перенос стека с Lipschitz-константами
  `Ls` (стек FastArch3) и `Lh` (голова): `ε = Lh·Ls·dist x x'`; приём, если
  `γ > ε + λ·ΔC`.
* `loop_potential_mono` — инвариант цикла «приём | точный откат»: `Φ` не возрастает;
* `loop_accepts_terminate` — на конечном пространстве бесконечная цепочка приёмов
  невозможна.
* `potentialMDL` — **единый Lyapunov–MDL контракт (P1.1)**: `Φ = L_val + λ_bit·B_range
  + λ_comp·C_step` (два ресурса); `potentialMDL_descent` — закон принятия по двум ресурсам
  `γ > ε + λ_bit·Δb + λ_comp·Δc`; `potentialMDL_telescope` — телескопинг;
  `potentialMDL_bits_only`/`potentialMDL_comp_only` — проекции к `potential`.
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

Абстрактно: `G t ω` — истинный выигрыш на шаге `t`, `lcb t ω` — его нижняя граница,
`dc ω` — цена ресурсов. Правило приёма: `lcb > λ·dc`. -/

open scoped ENNReal NNReal
section LCB
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G lcb : ℕ → Ω → ℝ)

/-- **Корректность приёма.** Если на шаге `t` граница валидна (`lcb t ≤ G t` п.в.), то
каждый принятый шаг (`λ·dc < lcb t`) имеет истинный выигрыш больше цены. -/
theorem accept_sound (t : ℕ) (lam : ℝ) (dc : Ω → ℝ)
    (hvalid : ∀ᵐ ω ∂μ, lcb t ω ≤ G t ω) :
    ∀ᵐ ω ∂μ, lam * dc ω < lcb t ω → lam * dc ω < G t ω := by
  filter_upwards [hvalid] with ω h
  exact fun hacc => hacc.trans_le h

/-- **Бюджет ошибок (union bound).** События нарушений индексированы по шагу `t`;
если `μ {lcb t > G t} ≤ α t`, то среди первых `n` шагов неверная граница
встретится с вероятностью ≤ `Σ_{t<n} α t` (сумма нетривиальна по `t`). -/
theorem false_accept_bound (α : ℕ → ℝ≥0∞) (n : ℕ)
    (hα : ∀ t, μ {ω | lcb t ω > G t ω} ≤ α t) :
    μ {ω | ∃ t ∈ Finset.range n, lcb t ω > G t ω} ≤ ∑ t ∈ Finset.range n, α t := by
  have h : {ω | ∃ t ∈ Finset.range n, lcb t ω > G t ω}
      = ⋃ t ∈ Finset.range n, {ω | lcb t ω > G t ω} := by
    ext ω; simp
  rw [h]
  exact measure_biUnion_finset_le (Finset.range n) _ |>.trans
    (Finset.sum_le_sum fun t _ => hα t)

/-- **Anytime-верность (α-spending).** Если `Σ α t ≤ δ`, то вероятность
«хоть раз граница неверна» не больше `δ`; на дополнении все принятые шаги
(по `accept_sound`) истинны. Измеримость множеств-нарушений — предпосылка. -/
theorem anytime_valid (α : ℕ → ℝ≥0∞) (δ : ℝ≥0∞)
    (hmeas : ∀ t, MeasurableSet {ω | lcb t ω > G t ω})
    (hα : ∀ t, μ {ω | lcb t ω > G t ω} ≤ α t)
    (hsum : ∑' t, α t ≤ δ) :
    μ {ω | ∃ t : ℕ, lcb t ω > G t ω} ≤ δ := by
  have hset (n : ℕ) : MeasurableSet {ω | ∃ t ∈ Finset.range n, lcb t ω > G t ω} := by
    have h : {ω | ∃ t ∈ Finset.range n, lcb t ω > G t ω}
        = ⋃ t ∈ Finset.range n, {ω | lcb t ω > G t ω} := by ext ω; simp
    rw [h]
    exact MeasurableSet.biUnion
      ((Finset.range n).finite_toSet.countable : {b | b ∈ Finset.range n}.Countable)
      fun t _ => hmeas t
  have hmono : Monotone (fun n => {ω | ∃ t ∈ Finset.range n, lcb t ω > G t ω}) :=
    fun a b hab ω hω => by
      obtain ⟨t, ht, hlt⟩ := hω
      exact ⟨t, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 ht) hab), hlt⟩
  have hbound : ∀ n, μ {ω | ∃ t ∈ Finset.range n, lcb t ω > G t ω}
      ≤ ∑ t ∈ Finset.range n, α t :=
    fun n => false_accept_bound μ G lcb α n hα
  have hU : {ω | ∃ t : ℕ, lcb t ω > G t ω}
      = ⋃ n, {ω | ∃ t ∈ Finset.range n, lcb t ω > G t ω} := by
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

/-! ### Перенос стека (C.3 ↔ C.1): ошибка `ε = Lh·Ls·d` -/

/-- **Ошибка переноса стека в законе потенциала.** Перенос (новый блок,
инициализированный тождественно; квантование; замена ядра) меняет вход головы
на `d = dist x x'`; `H (S x) ≤ lt − ge` — шаг без переноса снижает потери
на `ge` (потери `lt` → `lt − ge`). Стек `S` — `Ls`-липшицев, голова `H` — `Lh`-липшицева;
тогда ошибка трансформации `ε = Lh·Ls·d` и сертификат шага для потенциала
выполнен автоматически. -/
theorem transfer_step_bound {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : X → Y) (Ls : ℝ≥0) (hS : LipschitzWith Ls S)
    (H : Y → ℝ) (Lh : ℝ≥0) (hH : LipschitzWith Lh H)
    (lam lt l1 ct c1 ge dc : ℝ) (x x' : X) (hl : 0 ≤ lam)
    (hl1 : l1 ≤ H (S x')) (hlt : H (S x) ≤ lt - ge) (hC : c1 ≤ ct + dc) :
    potential lam l1 c1 ≤ potential lam lt ct - (ge - Lh * Ls * dist x x' - lam * dc) := by
  have hcomp : dist (H (S x')) (H (S x)) ≤ Lh * Ls * dist x x' := by
    have h1 := hS.dist_le_mul x x'
    have h2 := hH.dist_le_mul (S x) (S x')
    calc dist (H (S x')) (H (S x)) = dist (H (S x)) (H (S x')) := dist_comm _ _
      _ ≤ Lh * dist (S x) (S x') := h2
      _ ≤ Lh * (Ls * dist x x') := mul_le_mul_of_nonneg_left h1 Lh.coe_nonneg
      _ = Lh * Ls * dist x x' := by ring
  have hc2 : H (S x') - H (S x) ≤ (Lh:ℝ) * (Ls:ℝ) * dist x x' := by
    rw [Real.dist_eq, abs_le] at hcomp
    have h2 := hcomp.2
    nlinarith
  have hL : l1 ≤ lt - ge + (Lh:ℝ) * (Ls:ℝ) * dist x x' := by
    calc l1 ≤ H (S x') := hl1
      _ = H (S x) + (H (S x') - H (S x)) := by ring
      _ ≤ (lt - ge) + (Lh:ℝ) * (Ls:ℝ) * dist x x' := add_le_add hlt hc2
  exact potential_step_bound lam lt l1 ct c1 ge ((Lh:ℝ) * (Ls:ℝ) * dist x x') dc hL hC hl

/-- **Спад потенциала при переносе.** Выигрыш `γ` перекрывает ошибку
переноса `Lh·Ls·d` и цену ресурсов — потенциал строго убывает. -/
theorem transfer_descent {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : X → Y) (Ls : ℝ≥0) (hS : LipschitzWith Ls S)
    (H : Y → ℝ) (Lh : ℝ≥0) (hH : LipschitzWith Lh H)
    (lam lt l1 ct c1 ge dc : ℝ) (x x' : X) (hl : 0 ≤ lam)
    (hl1 : l1 ≤ H (S x')) (hlt : H (S x) ≤ lt - ge) (hC : c1 ≤ ct + dc)
    (hstep : (Lh:ℝ) * (Ls:ℝ) * dist x x' + lam * dc < ge) :
    potential lam l1 c1 < potential lam lt ct := by
  have h := transfer_step_bound S Ls hS H Lh hH lam lt l1 ct c1 ge dc x x' hl hl1 hlt hC
  have hstep' : (Lh:ℝ) * (Ls:ℝ) * dist x x' + lam * dc < ge := by
    nlinarith
  linarith

/-! ### Замкнутый цикл (C.4): приём или точный откат -/

/-- Шаг замкнутого цикла: кандидат либо принят по закону (потенциал строго
убывает), либо отклонён с ТОЧНЫМ откатом (состояние не меняется). -/
def LoopStep (Φ : σ → ℝ) (S : ℕ → σ) (i : ℕ) : Prop :=
  Φ (S (i + 1)) < Φ (S i) ∨ S (i + 1) = S i

/-- **Инвариант цикла:** если каждый шаг — приём или точный откат, потенциал
не возрастает вдоль всей траектории. -/
theorem loop_potential_mono (Φ : σ → ℝ) (S : ℕ → σ) (h : ∀ i, LoopStep Φ S i)
    (n : ℕ) : Φ (S n) ≤ Φ (S 0) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases h n with hacc | hrb
    · exact le_trans hacc.le ih
    · rw [hrb]; exact ih

/-- Цепочка убываний анти-монотонна: `a < b ⇒ Φ (S b) < Φ (S a)`. -/
theorem loop_chain_antiMono {Φ : σ → ℝ} {S : ℕ → σ} (h : ∀ i, Φ (S (i + 1)) < Φ (S i)) :
    ∀ a b : ℕ, a < b → Φ (S b) < Φ (S a) := by
  intro a b hab
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hab' | hab'
    · exact (h b).trans (ih hab')
    · rw [← hab']; exact h a

/-- **Терминация приёмов на конечном пространстве:** бесконечная цепочка
принятых шагов невозможна — потенциал строго убывает, а состояний конечное
число. (Аналог `adopt_chain_terminates` для гейта `SelfEdit`.) -/
theorem loop_accepts_terminate [Fintype σ] (Φ : σ → ℝ) (S : ℕ → σ)
    (h : ∀ i, Φ (S (i + 1)) < Φ (S i)) : False := by
  have hinj : Function.Injective S := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt2 : Φ (S b) < Φ (S a) := loop_chain_antiMono h a b hlt
      rw [hab] at hlt2; exact lt_irrefl _ hlt2
    · have hgt2 : Φ (S a) < Φ (S b) := loop_chain_antiMono h b a hgt
      rw [hab] at hgt2; exact lt_irrefl _ hgt2
  have hcard : ∀ n : ℕ, n ≤ Fintype.card σ := fun n => by
    simpa using Fintype.card_le_of_injective (fun (i : Fin n) => S i)
      (fun a b hab2 => Fin.ext (hinj hab2))
  have := hcard (Fintype.card σ + 1)
  omega


/-- **Ослабленный инвариант цикла: откат достаточно по потенциалу.** Если на
каждом шаге потенциал не возрастает (приём — строгое убывание, откат —
восстановление `Φ`, но не обязательно всего состояния), то `Φ (S n) ≤ Φ (S 0)`.
Служебная память цикла (записи worst-гейта, израсходованный δ-бюджет) может
оставаться изменённой после отката, если она не входит в `Φ`. -/
theorem loop_potential_mono' (Φ : σ → ℝ) (S : ℕ → σ)
    (h : ∀ i, Φ (S (i + 1)) ≤ Φ (S i)) (n : ℕ) : Φ (S n) ≤ Φ (S 0) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (h n) ih

/-- **`LoopStep` влечёт неубывание потенциала** (ослабление точного отката). -/
theorem loopStep_le (Φ : σ → ℝ) (S : ℕ → σ) (i : ℕ) (h : LoopStep Φ S i) :
    Φ (S (i + 1)) ≤ Φ (S i) := by
  rcases h with hacc | hrb
  · exact hacc.le
  · rw [hrb]

/-- **Откат по параметрам достаточен, когда память не входит в потенциал.**
Состояние `s = (θ, mem)`; `Φ s = Φθ θ`; откат `r` восстанавливает параметры
(`(r (f s)).1 = s.1`), память может остаться любой. Тогда `Φ (r (f s)) = Φ s`. -/
theorem rollback_phi_sufficient {θ μ : Type*} (Φθ : θ → ℝ) (f r : θ × μ → θ × μ)
    (hr : ∀ s, (r (f s)).1 = s.1) (s : θ × μ) :
    (fun s => Φθ s.1) (r (f s)) = (fun s => Φθ s.1) s := by
  have h := hr s
  simp only [] at h ⊢
  rw [h]

/-- **Израсходованный на откатах бюджет не нарушает anytime-валидность.**
Если фактические траты `α'` не превосходят запланированных `α`, а сумма
запланированных ограничена `δ`, то и сумма фактических ограничена `δ`:
потеря `α` на отклонённых шагах лишь уменьшает остаток. -/
theorem budget_spent_le_planned {n : ℕ} (α α' : ℕ → ℝ≥0∞) (h : ∀ t, α' t ≤ α t)
    (δ : ℝ≥0∞) (hsum : ∑ t ∈ Finset.range n, α t ≤ δ) :
    ∑ t ∈ Finset.range n, α' t ≤ δ :=
  le_trans (Finset.sum_le_sum fun t _ => h t) hsum

/-- **Единый Lyapunov–MDL контракт (P1.1)**: потенциал с двумя ресурсами —
потеря `L_val`, битовая цена описания `B_range` (вес `λ_bit`) и вычислительный
шаг `C_step` (вес `λ_comp`): `Φ(θ,d,b) = L_val + λ_bit·B_range + λ_comp·C_step`. -/
noncomputable def potentialMDL (lamBit lamComp L B C : ℝ) : ℝ :=
  L + lamBit * B + lamComp * C

/-- Проекция: при `λ_comp = 0` контракт совпадает с `potential` по битам. -/
theorem potentialMDL_bits_only (lam L B C : ℝ) :
    potentialMDL lam 0 L B C = potential lam L B := by
  unfold potentialMDL potential; ring

/-- Проекция: при `λ_bit = 0` контракт совпадает с `potential` по вычислениям. -/
theorem potentialMDL_comp_only (lam L B C : ℝ) :
    potentialMDL 0 lam L B C = potential lam L C := by
  unfold potentialMDL potential; ring

/-- **Шаг по двум ресурсам.** Если `L ↓ на γ−ε`, биты растут ≤ `Δb`, вычисления ≤ `Δc`,
    то `Φ` падает не меньше чем на `γ − ε − λ_bit·Δb − λ_comp·Δc`. -/
theorem potentialMDL_step_bound (lamBit lamComp lt l1 bt b1 ct c1 ge ep db dc : ℝ)
    (hL : l1 ≤ lt - ge + ep) (hB : b1 ≤ bt + db) (hC : c1 ≤ ct + dc)
    (hlB : 0 ≤ lamBit) (hlC : 0 ≤ lamComp) :
    potentialMDL lamBit lamComp l1 b1 c1
      ≤ potentialMDL lamBit lamComp lt bt ct
        - (ge - ep - lamBit * db - lamComp * dc) := by
  unfold potentialMDL
  have h1 := mul_le_mul_of_nonneg_left hB hlB
  have h2 := mul_le_mul_of_nonneg_left hC hlC
  linarith

/-- **Единый закон принятия по двум ресурсам**: `γ > ε + λ_bit·Δb + λ_comp·Δc ⇒ Φ ↓`. -/
theorem potentialMDL_descent (lamBit lamComp lt l1 bt b1 ct c1 ge ep db dc : ℝ)
    (hL : l1 ≤ lt - ge + ep) (hB : b1 ≤ bt + db) (hC : c1 ≤ ct + dc)
    (hlB : 0 ≤ lamBit) (hlC : 0 ≤ lamComp)
    (hstep : ep + lamBit * db + lamComp * dc < ge) :
    potentialMDL lamBit lamComp l1 b1 c1 < potentialMDL lamBit lamComp lt bt ct := by
  have h := potentialMDL_step_bound lamBit lamComp lt l1 bt b1 ct c1 ge ep db dc
    hL hB hC hlB hlC
  linarith

/-- **Телескопинг по двум ресурсам.** После `n` шагов
    `Φₙ ≤ Φ₀ − Σ (γ − ε − λ_bit·Δb − λ_comp·Δc)`. -/
theorem potentialMDL_telescope (lamBit lamComp : ℝ) (L B C ge ep db dc : ℕ → ℝ)
    (hL : ∀ t, L (t + 1) ≤ L t - ge t + ep t)
    (hB : ∀ t, B (t + 1) ≤ B t + db t)
    (hC : ∀ t, C (t + 1) ≤ C t + dc t)
    (hlB : 0 ≤ lamBit) (hlC : 0 ≤ lamComp) (n : ℕ) :
    potentialMDL lamBit lamComp (L n) (B n) (C n)
      ≤ potentialMDL lamBit lamComp (L 0) (B 0) (C 0)
        - ∑ t ∈ Finset.range n, (ge t - ep t - lamBit * db t - lamComp * dc t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := potentialMDL_step_bound lamBit lamComp (L n) (L (n + 1))
      (B n) (B (n + 1)) (C n) (C (n + 1)) (ge n) (ep n) (db n) (dc n)
      (hL n) (hB n) (hC n) hlB hlC
    rw [Finset.sum_range_succ]
    linarith


end Hagi.Unified
