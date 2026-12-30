/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
open scoped Topology

/-!
# MixWeights — вес нейрона в смеси с символьной частью

HAGI_v2 mixed_loss (b0730e8): `loss = −log(W·p + (1−W)·q)` на верном байте, `p` —
нейрон, `q` — символьная часть (PPM/LZP), `W = HAGI_MIX_W`. Их замер: обучение через
смесь не меняет ошибку смеси и ухудшает нейрон (+0.01…+0.17 nat); вес нейрона в смеси
Хеджа 0.05–0.21. Здесь два ответа на вопрос «какой W лучший»:

* обучение: градиент по `p` равен `−W/m`, т.е. позиция получает вес `W·p/m ≤ 1`
  относительно CE; где символьная часть уверена, вес → 0, где `q = 0` — остаётся 1.
  Смесь-обучение = CE с подавлением известных позиций, а не «учёба вместе»;
  при `p ≪ q` эффективный шаг меньше в `p/q` раз — нейрон недоучен (их +0.1 nat);
* инференс: `F(W) = Σ −log m(W)` выпукла, минимум существует и единствен, если
  какая-то позиция имеет `p ≠ q`; всюду `p ≤ q` ⇒ лучший `W = 0`, всюду `p ≥ q` ⇒ `W = 1`.
  Оптимум — свойство потока (каких позиций больше), не константа;
* контроль через смесь (91c2eff): ошибка смеси ≤ −log q − log(1−W) при любом нейроне
  (`mix_gate_blind`) и реагирует на деградацию нейрона не сильнее `W·Δp/((1−W)·q)`
  (`mixloss_degradation_le`) — приём домена по смеси скрывает ослабление нейрона;
* вес mix_star ищется золотым сечением на выпуклой `F` (91c2eff+): инвариант
  «минимум в `[a, b]`» (`golden_invariant_left/right`), 40 итераций = точность `1e-8`
  (`golden_phi_lt`, `golden_40_error`) — корректно, лучше Хеджа (точный argmin против
  regret-гарантии).

Измерено на их коде (`scripts/ab_mix_w.py`, toy-домен, обученный нейрон против
символьного предиктора без модели): нейрон CE 0.249, символьная 0.107, символьная
лучше на 93 % позиций; кривая смеси по `W` выпукла, минимум внутренний при
`W = 0.20` (CE 0.105 < 0.107 при `W = 0` < 0.249 при `W = 1`) — совпадает с их весом
Хеджа 0.05–0.21. Вес позиции при обучении `W·p/m`: 0.58 (медиана 0.61, минимум 0.05)
при `W = 0.6`; 0.39 при `W = 0.4`.
-/

open scoped Topology
namespace Hagi.Information.MixWeights
/-- Смесь нейрона и символьной части (HAGI_v2 mixed_loss, HAGI_MIX_W = W):
`m = W·p + (1−W)·q`, потеря `−log m` на верном байте; `p` — вероятность нейрона
(зависит от параметров), `q` — символьной части (нет). -/
noncomputable def mixm (W p q : ℝ) : ℝ := W * p + (1 - W) * q
theorem mixm_pos (W p q : ℝ) (hW : 0 ≤ W) (hW1 : W ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    0 < mixm W p q := by
  have h1 : 0 ≤ W * p := mul_nonneg hW hp.le
  have h2 : 0 ≤ (1 - W) * q := mul_nonneg (sub_nonneg.mpr hW1) hq.le
  unfold mixm; nlinarith
/-- Градиент потери смеси по `p` есть `−W/m`; относительно CE-градиента `−1/p`
позиция получает вес `W·p/m ≤ 1`: смесь учит нейрон тем слабее, чем увереннее
символьная часть. Равенство ⇔ `W = 1` (при `q > 0`). -/
theorem mix_weight_ratio_le_one (W p q : ℝ) (hW : 0 < W) (hW1 : W ≤ 1) (hp : 0 < p)
    (hq : 0 < q) : W * p / mixm W p q ≤ 1 ∧ (W * p / mixm W p q = 1 ↔ W = 1) := by
  have hm := mixm_pos W p q hW.le hW1 hp hq
  constructor
  · rw [div_le_one hm]; unfold mixm; nlinarith
  · rw [div_eq_one_iff_eq hm.ne']; unfold mixm; constructor <;> intro h
    · nlinarith
    · subst h; simp [mixm]
/-- Где символьная часть даёт `q = 0` (остаток), вес позиции равен `1` при любом `W > 0`, `p > 0`. -/
theorem mix_weight_residual (W p : ℝ) (hW : 0 < W) (hp : 0 < p) : W * p / mixm W p 0 = 1 := by
  unfold mixm; simp only [mul_zero, add_zero]; exact div_self (mul_ne_zero hW.ne' hp.ne')
theorem mixm_tendsto (p q : ℝ) : Filter.Tendsto (fun W : ℝ => mixm W p q) (nhds (0:ℝ)) (nhds q) := by
  have h1 : Filter.Tendsto (fun W : ℝ => W * p) (nhds (0:ℝ)) (nhds 0) := by
    simpa using Filter.Tendsto.mul (f := fun W : ℝ => W) (g := fun _ : ℝ => p)
      (Filter.tendsto_id (x := nhds (0:ℝ))) tendsto_const_nhds
  have h2 : Filter.Tendsto (fun W : ℝ => (1 - W) * q) (nhds (0:ℝ)) (nhds q) := by
    have h := Filter.Tendsto.mul (f := fun W : ℝ => 1 - W) (g := fun _ : ℝ => q)
      ((tendsto_const_nhds (x := (1:ℝ))).sub (Filter.tendsto_id (x := nhds (0:ℝ)))) tendsto_const_nhds
    simpa using h
  unfold mixm; simpa using h1.add h2
/-- При `q > 0` вес позиции стремится к `0` вместе с `W`: в пределе нейрон учит только остаток. -/
theorem mix_weight_tendsto_zero (p q : ℝ) (hq : 0 < q) :
    Filter.Tendsto (fun W : ℝ => W * p / mixm W p q) (nhds (0:ℝ)) (nhds 0) := by
  have e : (fun W : ℝ => W * p / mixm W p q) =ᶠ[nhds (0:ℝ)] fun W => W * (p / mixm W p q) := by
    filter_upwards [] with W; ring
  refine Filter.Tendsto.congr' e.symm ?_
  have hd : Filter.Tendsto (fun W : ℝ => p / mixm W p q) (nhds (0:ℝ)) (nhds (p / q)) :=
    Filter.Tendsto.div tendsto_const_nhds (mixm_tendsto p q) hq.ne'
  have h := Filter.Tendsto.mul (f := fun W : ℝ => W) (g := fun W : ℝ => p / mixm W p q) (a := 0) (b := p / q)
    (Filter.tendsto_id (x := nhds (0:ℝ))) hd
  convert h using 1 ; simp
/-- Потеря смеси на одной позиции как функция веса: `f(W) = −log m(W)`. -/
noncomputable def mixloss (W p q : ℝ) : ℝ := -Real.log (mixm W p q)
/-- `f` выпукла по `W` (AM–GM для `m` и монотонность логарифма). -/
theorem mixloss_convex (a b p q : ℝ) (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    mixloss ((a + b) / 2) p q ≤ (mixloss a p q + mixloss b p q) / 2 := by
  have ma : 0 < mixm a p q := mixm_pos a p q ha ha1 hp hq
  have mb : 0 < mixm b p q := mixm_pos b p q hb hb1 hp hq
  have mm : 0 < mixm ((a + b) / 2) p q := mixm_pos _ _ _ (by linarith) (by linarith) hp hq
  have hmid : mixm ((a + b) / 2) p q = (mixm a p q + mixm b p q) / 2 := by unfold mixm; ring
  have amgm : Real.sqrt (mixm a p q * mixm b p q) ≤ mixm ((a + b) / 2) p q := by
    rw [hmid, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [div_pow]
    nlinarith [sq_nonneg (mixm a p q - mixm b p q)]
  have hlog : Real.log (Real.sqrt (mixm a p q * mixm b p q)) ≤ Real.log (mixm ((a + b) / 2) p q) :=
    Real.log_le_log (Real.sqrt_pos.mpr (mul_pos ma mb)) amgm
  rw [Real.log_sqrt (mul_nonneg ma.le mb.le), Real.log_mul ma.ne' mb.ne'] at hlog
  unfold mixloss; linarith
/-- На одной позиции минимум — на границе: если нейрон не лучше символьной части
(`p ≤ q`), смесь с `W = 0` не хуже любого `W`. -/
theorem mixloss_le_of_p_le_q (W p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hW : 0 ≤ W)
    (hW1 : W ≤ 1) : mixloss 0 p q ≤ mixloss W p q := by
  have m0 : 0 < mixm 0 p q := by unfold mixm; simpa using hq
  have hm : mixm W p q ≤ mixm 0 p q := by
    have h := mul_le_mul_of_nonneg_left hpq hW; unfold mixm; nlinarith
  have hl := Real.log_le_log (mixm_pos W p q hW hW1 hp hq) hm
  unfold mixloss; linarith [hl]
/-- Строгая версия: при `p ≠ q` и `a < b` середина строго лучше концов — на одной позиции
минимум единственный (и лежит на границе, `mixloss_le_of_p_le_q`); по сумме позиций
с разными знаками `p − q` минимум единственный и внутренний. -/
theorem mixloss_strict_convex (a b p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (ha : 0 ≤ a)
    (hab : a < b) (hb1 : b ≤ 1) : mixloss ((a + b) / 2) p q < (mixloss a p q + mixloss b p q) / 2 := by
  have ma : 0 < mixm a p q := mixm_pos a p q ha (by linarith) hp hq
  have mb : 0 < mixm b p q := mixm_pos b p q (by linarith) hb1 hp hq
  have mm : 0 < mixm ((a + b) / 2) p q := mixm_pos _ _ _ (by linarith) (by linarith) hp hq
  have hmid : mixm ((a + b) / 2) p q = (mixm a p q + mixm b p q) / 2 := by unfold mixm; ring
  have hne : mixm a p q ≠ mixm b p q := by
    intro h; unfold mixm at h; have : (b - a) * (p - q) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact absurd (by linarith) (ne_of_lt hab)
    · exact hpq (by linarith)
  have hamgm : Real.sqrt (mixm a p q * mixm b p q) < mixm ((a + b) / 2) p q := by
    rw [hmid, Real.sqrt_lt (mul_nonneg ma.le mb.le) (by linarith)]
    rw [div_pow]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hlog := Real.log_lt_log (Real.sqrt_pos.mpr (mul_pos ma mb)) hamgm
  rw [Real.log_sqrt (mul_nonneg ma.le mb.le), Real.log_mul ma.ne' mb.ne'] at hlog
  unfold mixloss; linarith [hlog]
/-- Сумма по конечному набору позиций `i` (нейрон `P i`, символьная часть `Q i`). -/
noncomputable def mixsum (W : ℝ) {ι : Type*} (P Q : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, mixloss W (P i) (Q i)
/-- Выпуклость суммы (по `W ∈ [a, b]`). -/
theorem mixsum_convex {ι : Type*} (P Q : ι → ℝ) (s : Finset ι) (hP : ∀ i ∈ s, 0 < P i)
    (hQ : ∀ i ∈ s, 0 < Q i) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    mixsum ((a + b) / 2) P Q s ≤ (mixsum a P Q s + mixsum b P Q s) / 2 := by
  unfold mixsum
  conv_rhs => rw [add_div, Finset.sum_div, Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => by simpa [add_div] using mixloss_convex a b (P i) (Q i) (hP i hi) (hQ i hi) ha ha1 hb hb1
/-- Если всюду нейрон не лучше символьной части, лучший вес нейрона — ноль. -/
theorem mixsum_zero_best {ι : Type*} (P Q : ι → ℝ) (s : Finset ι) (hP : ∀ i ∈ s, 0 < P i)
    (hQ : ∀ i ∈ s, 0 < Q i) (hle : ∀ i ∈ s, P i ≤ Q i) (W : ℝ) (hW : 0 ≤ W) (hW1 : W ≤ 1) :
    mixsum 0 P Q s ≤ mixsum W P Q s := by
  unfold mixsum; exact Finset.sum_le_sum fun i hi =>
    mixloss_le_of_p_le_q W (P i) (Q i) (hP i hi) (hQ i hi) (hle i hi) hW hW1
/-- Единственность минимума суммы: если на какой-то позиции `P ≠ Q`, два разных веса
не могут оба быть минимумами (строгая выпуклость в середине). -/
theorem mixsum_min_unique {ι : Type*} (P Q : ι → ℝ) (s : Finset ι) (hP : ∀ i ∈ s, 0 < P i)
    (hQ : ∀ i ∈ s, 0 < Q i) (j : ι) (hj : j ∈ s) (hne : P j ≠ Q j) (W₁ W₂ : ℝ) (h₁ : 0 ≤ W₁) (h₁₁ : W₁ ≤ 1)
    (h₂ : 0 ≤ W₂) (h₂₂ : W₂ ≤ 1) (hl : W₁ < W₂)
    (hmin1 : ∀ W, 0 ≤ W → W ≤ 1 → mixsum W₁ P Q s ≤ mixsum W P Q s)
    (hmin2 : ∀ W, 0 ≤ W → W ≤ 1 → mixsum W₂ P Q s ≤ mixsum W P Q s) : False := by
  have hm := mixsum_convex P Q s hP hQ W₁ W₂ h₁ h₁₁ h₂ h₂₂
  have hstrict : mixsum ((W₁ + W₂) / 2) P Q s < (mixsum W₁ P Q s + mixsum W₂ P Q s) / 2 := by
    unfold mixsum at *
    conv_rhs => rw [add_div, Finset.sum_div, Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i hi => by simpa [add_div] using mixloss_convex W₁ W₂ (P i) (Q i) (hP i hi) (hQ i hi) h₁ h₁₁ h₂ h₂₂)
      ⟨j, hj, by simpa [add_div] using mixloss_strict_convex W₁ W₂ (P j) (Q j) (hP j hj) (hQ j hj) hne h₁ hl h₂₂⟩
  have hm1 := hmin1 ((W₁ + W₂) / 2) (by linarith) (by linarith)
  have hm2 := hmin2 ((W₁ + W₂) / 2) (by linarith) (by linarith)
  have : mixsum ((W₁ + W₂) / 2) P Q s ≥ (mixsum W₁ P Q s + mixsum W₂ P Q s) / 2 := by linarith
  linarith
theorem mixloss_continuousOn (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (fun W : ℝ => mixloss W p q) (Set.Icc (0:ℝ) 1) := by
  have hm : Continuous (fun W : ℝ => mixm W p q) := by
    unfold mixm
    refine Continuous.add ?_ ?_
    · exact continuous_id.mul (continuous_const (y := p))
    · exact ((continuous_const (y := (1:ℝ))).sub (continuous_id : Continuous (id : ℝ → ℝ))).mul (continuous_const (y := q))
  have hpos : ∀ W ∈ Set.Icc (0:ℝ) 1, mixm W p q ≠ 0 := fun W hW =>
    (mixm_pos W p q hW.1 hW.2 hp hq).ne'
  exact (((hm.continuousOn).log (s := Set.Icc (0:ℝ) 1) hpos)).neg
theorem mixsum_continuousOn {ι : Type*} [DecidableEq ι] (P Q : ι → ℝ) (s : Finset ι)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i) :
    ContinuousOn (fun W : ℝ => mixsum W P Q s) (Set.Icc (0:ℝ) 1) := by
  unfold mixsum
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    show ContinuousOn (fun W => mixloss W (P a) (Q a) + ∑ i ∈ s, mixloss W (P i) (Q i)) (Set.Icc (0:ℝ) 1)
    exact (mixloss_continuousOn (P a) (Q a) (hP a (Finset.mem_insert_self a s)) (hQ a (Finset.mem_insert_self a s))).add
      (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi)) (fun i hi => hQ i (Finset.mem_insert_of_mem hi)))
/-- Лучший вес существует: непрерывная сумма на компакте `[0, 1]` достигает минимума. -/
theorem mixsum_min_exists {ι : Type*} [DecidableEq ι] (P Q : ι → ℝ) (s : Finset ι)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i) :
    ∃ W₀ ∈ Set.Icc (0:ℝ) 1, ∀ W ∈ Set.Icc (0:ℝ) 1, mixsum W₀ P Q s ≤ mixsum W P Q s := by
  obtain ⟨W₀, hW₀, hmin⟩ := (isCompact_Icc).exists_isMinOn (Set.nonempty_Icc.2 (by norm_num))
    (mixsum_continuousOn P Q s hP hQ)
  exact ⟨W₀, hW₀, fun W hW => hmin hW⟩
/-- Строгая версия: если хоть на одной позиции нейрон строго хуже символьной части,
любой положительный вес нейрона строго хуже нулевого. -/
theorem mixsum_zero_strict {ι : Type*} (P Q : ι → ℝ) (s : Finset ι) (hP : ∀ i ∈ s, 0 < P i)
    (hQ : ∀ i ∈ s, 0 < Q i) (hle : ∀ i ∈ s, P i ≤ Q i) (j : ι) (hj : j ∈ s) (hlt : P j < Q j)
    (W : ℝ) (hW : 0 < W) (hW1 : W ≤ 1) : mixsum 0 P Q s < mixsum W P Q s := by
  have m0j : 0 < mixm 0 (P j) (Q j) := mixm_pos 0 _ _ (by norm_num) (by norm_num) (hP j hj) (hQ j hj)
  have hmj : mixm W (P j) (Q j) < mixm 0 (P j) (Q j) := by
    have h := mul_lt_mul_of_pos_left hlt hW; unfold mixm at *; nlinarith
  have mWj := mixm_pos W (P j) (Q j) hW.le hW1 (hP j hj) (hQ j hj)
  have hlj := Real.log_lt_log mWj hmj
  have hle : ∀ i ∈ s, mixloss 0 (P i) (Q i) ≤ mixloss W (P i) (Q i) := fun i hi =>
    mixloss_le_of_p_le_q W (P i) (Q i) (hP i hi) (hQ i hi) (hle i hi) hW.le hW1
  have hsj : mixloss 0 (P j) (Q j) < mixloss W (P j) (Q j) := by
    unfold mixloss at *; linarith [hlj]
  unfold mixsum
  exact Finset.sum_lt_sum hle ⟨j, hj, hsj⟩
/-- Симметрично: всюду нейрон не хуже и хоть раз строго — лучший вес `1`. -/
theorem mixsum_one_strict {ι : Type*} (P Q : ι → ℝ) (s : Finset ι) (hP : ∀ i ∈ s, 0 < P i)
    (hQ : ∀ i ∈ s, 0 < Q i) (hge : ∀ i ∈ s, Q i ≤ P i) (j : ι) (hj : j ∈ s) (hgt : Q j < P j)
    (W : ℝ) (hW : 0 ≤ W) (hW1 : W < 1) : mixsum 1 P Q s < mixsum W P Q s := by
  have key : ∀ V : ℝ, mixsum V Q P s = mixsum (1 - V) P Q s := by
    intro V; unfold mixsum mixloss mixm
    refine Finset.sum_congr rfl fun i _ => ?_; congr 1; ring
  have h := mixsum_zero_strict Q P s hQ hP hge j hj hgt (1 - W) (by linarith) (by linarith)
  rw [key (1 - W), key 0] at h; simpa using h
/-- Слепота контроля через смесь (HAGI_v2 91c2eff: нейрон 2.49 против 2.19 — смесь не
заметила). Ошибка смеси не превышает `−log q − log(1−W)` при любом нейроне: порог `τ`
на смесь принимает любой нейрон, если `−log q ≤ τ + log(1−W)`; при весе Хеджа нейрона
0.05–0.21 окно невидимости почти полное. -/
theorem mix_gate_blind (W p q : ℝ) (hW : 0 ≤ W) (hW1 : W < 1) (hp : 0 < p) (hq : 0 < q) :
    mixloss W p q ≤ -Real.log q - Real.log (1 - W) := by
  have hm := mixm_pos W p q hW hW1.le hp hq
  have hqle : (1 - W) * q ≤ mixm W p q := by unfold mixm; nlinarith [mul_nonneg hW hp.le]
  have h := Real.log_le_log (mul_pos (sub_pos.mpr hW1) hq) hqle
  rw [Real.log_mul (sub_pos.mpr hW1).ne' hq.ne'] at h
  unfold mixloss; linarith
/-- Деградация нейрона видна смеси не сильнее, чем `W·(p − p')/((1−W)·q)`: при малом
`W/(1−W)` (вес Хеджа) ошибка смеси почти не реагирует на ошибку нейрона. -/
theorem mixloss_degradation_le (W p p' q : ℝ) (hW : 0 ≤ W) (hW1 : W < 1) (hp : 0 < p)
    (hp' : 0 < p') (hq : 0 < q) (hpp' : p' ≤ p) :
    mixloss W p' q - mixloss W p q ≤ W * (p - p') / ((1 - W) * q) := by
  have hm := mixm_pos W p q hW hW1.le hp hq; have hm' := mixm_pos W p' q hW hW1.le hp' hq
  have hqle' : (1 - W) * q ≤ mixm W p' q := by unfold mixm; nlinarith [mul_nonneg hW hp'.le]
  have h1 : Real.log (mixm W p q) - Real.log (mixm W p' q) ≤ (mixm W p q - mixm W p' q) / mixm W p' q := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm hm')
    rw [Real.log_div hm.ne' hm'.ne'] at h
    have e : mixm W p q / mixm W p' q - 1 = (mixm W p q - mixm W p' q) / mixm W p' q := by field_simp
    linarith
  rw [le_div_iff₀ hm'] at h1
  rw [show mixm W p q - mixm W p' q = W * (p - p') by unfold mixm; ring] at h1
  have hq' : (0:ℝ) < (1 - W) * q := mul_pos (sub_pos.mpr hW1) hq
  rw [le_div_iff₀ hq']
  unfold mixloss
  by_cases hs : 0 ≤ Real.log (mixm W p q) - Real.log (mixm W p' q)
  · have hmul := mul_le_mul_of_nonneg_left h1 hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hpp') (mul_nonneg hW hq.le)]
  · have hle : (Real.log (mixm W p q) - Real.log (mixm W p' q)) * ((1 - W) * q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hs)) hq'.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hpp') (mul_nonneg hW hq.le)]
/-- Инвариант золотого сечения (HAGI_v2 val_ce: `mix_star` — минимум выпуклой `F` на `[0, 1]`):
если `F x₁ < F x₂`, то минимум лежит в `[a, x₂]` — правую границу сжимаем. -/
theorem golden_invariant_left (F : ℝ → ℝ) (a b x₁ x₂ w : ℝ) (ha : a ≤ x₁) (hx₁ : x₁ ≤ x₂)
    (hx₂ : x₂ ≤ b) (_hw : a ≤ w) (_hw2 : w ≤ b) (hmin : ∀ z ∈ Set.Icc a b, F w ≤ F z)
    (hconv : ∀ u v : ℝ, u ≤ v → ∀ c, u ≤ c → c ≤ v → F c ≤ (F u + F v) / 2)
    (hl : F x₁ < F x₂) : w ≤ x₂ := by
  by_contra h
  have hx₂w : x₂ ≤ w := le_of_lt (lt_of_not_ge h)
  have h2 : F x₂ ≤ (F x₁ + F w) / 2 := hconv x₁ w (le_trans hx₁ hx₂w) x₂ hx₁ hx₂w
  have h3 : F w ≤ F x₁ := hmin x₁ ⟨ha, le_trans hx₁ hx₂⟩
  linarith
/-- Симметрично: `F x₂ ≤ F x₁` ⇒ минимум в `[x₁, b]` — нужна строгая выпуклость
(`mixloss_strict_convex`: есть позиция с `p ≠ q`), иначе плато допускает минимум слева. -/
theorem golden_invariant_right (F : ℝ → ℝ) (a b x₁ x₂ w : ℝ) (ha : a ≤ x₁) (hx₁ : x₁ < x₂)
    (hx₂ : x₂ ≤ b) (_hw : a ≤ w) (_hw2 : w ≤ b) (hmin : ∀ z ∈ Set.Icc a b, F w ≤ F z)
    (hsconv : ∀ u v : ℝ, u < v → ∀ c, u < c → c < v → F c < (F u + F v) / 2)
    (hl : F x₂ ≤ F x₁) : x₁ ≤ w := by
  by_contra h
  have hw1 : w < x₁ := lt_of_not_ge h
  have h1 : F x₁ < (F w + F x₂) / 2 := hsconv w x₂ (lt_trans hw1 hx₁) x₁ hw1 hx₁
  have h3 : F w ≤ F x₂ := hmin x₂ ⟨le_trans ha hx₁.le, hx₂⟩
  linarith
/-- Точность золотого сечения: `φ = (√5 − 1)/2 < 5/8`, `(5/8)^40 < 1e-8` — 40 итераций
(HAGI_v2 val_ce) дают вес с точностью `1e-8`. -/
theorem golden_phi_lt : (Real.sqrt 5 - 1) / 2 < 5 / 8 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h1 : 1 < Real.sqrt 5 := by nlinarith
  have h5 : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]; linarith
theorem golden_40_error : ((5:ℝ) / 8) ^ 40 < 1e-8 := by
  have h : (5:ℕ) ^ 40 * 10 ^ 8 < 8 ^ 40 := by decide
  have e : (1e-8 : ℝ) = 1 / (10 ^ 8 : ℝ) := by norm_num
  rw [e, div_pow, div_lt_iff₀ (by norm_num : (0:ℝ) < 8 ^ 40), one_div, inv_mul_eq_div,
    lt_div_iff₀ (by norm_num : (0:ℝ) < 10 ^ 8)]
  have hr : ((5:ℝ) ^ 40) * (10 ^ 8 : ℝ) < (8:ℝ) ^ 40 := by exact_mod_cast h
  nlinarith

/-- Взвешенное обучение (отчёт hagi_opt §2.4): производная CE смеси по вероятности нейрона
`−W/m` равна весу позиции `w = W·p/m`, умноженному на производную собственной CE нейрона
`−1/p`: обучение нейрона «только на том, чего не знает символ», — это в точности градиент
смеси по `p`. -/
theorem mixloss_grad_eq_weighted (W p q : ℝ) (hW : 0 < W) (hW1 : W ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    -W / mixm W p q = (W * p / mixm W p q) * (-1 / p) := by
  have hm : mixm W p q ≠ 0 := ne_of_gt (mixm_pos W p q hW.le hW1 hp hq)
  field_simp [mixm]

/-- Производная `mixloss` по весу: `d/dW (−log m) = (q − p)/m`. -/
theorem mixloss_deriv (W p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hW : 0 < W) (hW1 : W < 1) :
    HasDerivAt (fun w => mixloss w p q) ((q - p) / mixm W p q) W := by
  have hm : ∀ w, mixm w p q = w * p + (1 - w) * q := fun w => rfl
  have hmW : 0 < mixm W p q := mixm_pos W p q hW.le hW1.le hp hq
  have h1 : HasDerivAt (fun w => mixm w p q) (p - q) W := by
    have h2 := ((hasDerivAt_id W |>.mul_const p).sub (hasDerivAt_id W |>.mul_const q)).add (hasDerivAt_const W q)
    convert h2 using 1
    · funext w; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; show w * p + (1 - w) * q = _; ring
    · ring
  have h3 := (Real.hasDerivAt_log (x := mixm W p q) (ne_of_gt hmW)).comp W h1
  have h3' : HasDerivAt (fun w => Real.log (mixm w p q)) ((mixm W p q)⁻¹ * (p - q)) W := h3
  have h4 : HasDerivAt (fun w => -Real.log (mixm w p q)) (-((mixm W p q)⁻¹ * (p - q))) W := h3'.neg
  unfold mixloss
  convert h4 using 1 ; rw [div_eq_mul_inv] ; ring
/-- Производная суммы по `W`: `d/dW mixsum(W) = Σ (q_i − p_i)/m_i(W)`. -/
theorem mixsum_deriv {ι : Type} [DecidableEq ι] (P Q : ι → ℝ) (s : Finset ι) (W : ℝ) (hW : 0 < W) (hW1 : W < 1)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i) :
    HasDerivAt (fun w => mixsum w P Q s) (∑ i ∈ s, (Q i - P i) / mixm W (P i) (Q i)) W := by
  unfold mixsum
  have h := HasDerivAt.sum (u := s) (fun i hi => mixloss_deriv W (P i) (Q i) (hP i hi) (hQ i hi) hW hW1)
  convert h using 1
  · funext w; simp [Finset.sum_apply]

section ArgminSide

/-! **С какой стороны от половины лежит оптимальный вес нейрона.**
Слагаемое производной суммы смеси `(Q − P)/mixm W P Q` не убывает по `W` (равенство
при `P = Q`): смесь строго выпукла. Поэтому знак производной в `1/2` определяет
сторону минимума: если в `1/2` производная `≤ 0`, то на всём `[0, 1/2]` она `≤ 0` —
минимум лежит в `[1/2, 1]`; если `≥ 0` — в `[0, 1/2]`. Критерий по одному замеру. -/

/-- Слагаемое производной не убывает по `W`; при `P ≠ Q` строго. -/
theorem mixterm_deriv_mono (P Q u v : ℝ) (hp : 0 < P) (hq : 0 < Q) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) (huv : u ≤ v) :
    (Q - P) / mixm u P Q ≤ (Q - P) / mixm v P Q := by
  have hmu : 0 < mixm u P Q := mixm_pos u P Q (by linarith) (by linarith) hp hq
  have hmv : 0 < mixm v P Q := mixm_pos v P Q (by linarith) (by linarith) hp hq
  rw [div_le_div_iff₀ hmu hmv]
  have hmix : mixm v P Q - mixm u P Q = (v - u) * (P - Q) := by unfold mixm; ring
  nlinarith [mul_nonneg (sq_nonneg (P - Q)) (sub_nonneg.2 huv), mul_pos hmu hmv]

/-- **Знак производной в `1/2` ⇔ сторона минимума:** если производная в `1/2` не
положительна, то она не положительна на всём `(0, 1/2]`. -/
theorem mixsum_deriv_nonpos_of_half {ι : Type} [DecidableEq ι] (P Q : ι → ℝ) (s : Finset ι)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i) (w : ℝ) (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    (h : ∑ i ∈ s, (Q i - P i) / mixm (1 / 2) (P i) (Q i) ≤ 0) :
    ∑ i ∈ s, (Q i - P i) / mixm w (P i) (Q i) ≤ 0 := by
  have hle := Finset.sum_le_sum (s := s) fun i _ =>
    mixterm_deriv_mono (P i) (Q i) w (1 / 2) (hP i ‹_›) (hQ i ‹_›) hw (by linarith)
      (by norm_num) (by norm_num) (by linarith)
  exact hle.trans h

/-- Симметрично: производная в `1/2` неотрицательна ⇒ неотрицательна на `[1/2, 1)`. -/
theorem mixsum_deriv_nonneg_of_half {ι : Type} [DecidableEq ι] (P Q : ι → ℝ) (s : Finset ι)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i) (w : ℝ) (hw : 1 / 2 ≤ w) (hw2 : w < 1)
    (h : 0 ≤ ∑ i ∈ s, (Q i - P i) / mixm (1 / 2) (P i) (Q i)) :
    0 ≤ ∑ i ∈ s, (Q i - P i) / mixm w (P i) (Q i) := by
  have hle := Finset.sum_le_sum (s := s) fun i _ =>
    mixterm_deriv_mono (P i) (Q i) (1 / 2) w (hP i ‹_›) (hQ i ‹_›) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
  exact h.trans hle

end ArgminSide


section PositionalWeight

/-! **Пер-позиционный вес смеси не хуже глобального.**
На каждой позиции лучший из концов (`W = 0` или `W = 1`) не хуже любого `W`; поэтому
выбор конца **по позиции** (`W_i = 1`, если `p_i ≤ q_i`, иначе `0`) не хуже любого
глобального `W`. Истинный пер-позиционный оптимум может быть внутренним (середина
бывает лучше обоих концов — в этом смысл смеси), поэтому пер-позиционный вес
`W_i ∈ [0, 1]` строго не хуже концевого. Глобальный `mix_w` в коде — ограничение
этого оптимума одной точкой для всех позиций. -/

/-- Локальный минимум смеси: лучший из концов. -/
noncomputable def mixlossBest (p q : ℝ) : ℝ := min (mixloss 0 p q) (mixloss 1 p q)

/-- **Пер-позиционный выбор не хуже любого глобального веса.** -/
theorem mixsum_ge_positional {ι : Type*} (P Q : ι → ℝ) (s : Finset ι)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i) (W : ℝ) (hW : 0 ≤ W) (hW1 : W ≤ 1) :
    ∑ i ∈ s, mixlossBest (P i) (Q i) ≤ mixsum W P Q s := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_total (P i) (Q i) with h | h
  · exact min_le_left _ _ |>.trans (mixloss_le_of_p_le_q W (P i) (Q i) (hP i ‹_›) (hQ i ‹_›) h hW hW1)
  · have hq : Q i ≤ P i := h
    have hsym : ∀ w : ℝ, mixloss w (Q i) (P i) = mixloss (1 - w) (P i) (Q i) := by
      intro w; unfold mixloss mixm; congr 1; ring
    have hswap := mixloss_le_of_p_le_q (1 - W) (Q i) (P i) (hQ i ‹_›) (hP i ‹_›) hq (by linarith) (by linarith)
    have h2 := hsym (1 - W)
    rw [show 1 - (1 - W) = W by ring] at h2
    rw [h2, hsym 0, sub_zero] at hswap
    exact min_le_right _ _ |>.trans hswap

/-- **Строгий проигрыш глобального веса на «чужой» позиции (символ лучше):** если
`p < q`, а глобальный вес `W > 0`, то `mixloss 0 < mixloss W`. -/
theorem mixloss_gt_best_of_lt (W p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p < q)
    (hW : 0 < W) (hW1 : W ≤ 1) : mixloss 0 p q < mixloss W p q := by
  have hm : 0 < mixm W p q := mixm_pos W p q hW.le hW1 hp hq
  have hlt : mixm W p q < mixm 0 p q := by
    have : W * p < W * q := mul_lt_mul_of_pos_left hpq hW
    unfold mixm
    nlinarith
  have h0 : 0 < mixm 0 p q := mixm_pos 0 p q (by norm_num) (by norm_num) hp hq
  have hl := Real.log_lt_log hm hlt
  unfold mixloss; linarith

/-- **Строгий проигрыш на «чужой» позиции (нейрон лучше):** `q < p`, `W < 1` ⇒
`mixloss 1 < mixloss W`. -/
theorem mixloss_lt_of_lt_right (W p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hW : 0 ≤ W) (hW1 : W < 1) : mixloss 1 p q < mixloss W p q := by
  have h := mixloss_gt_best_of_lt (1 - W) q p hq hp hqp (by linarith) (by linarith)
  have hsym : ∀ w : ℝ, mixloss w q p = mixloss (1 - w) p q := by
    intro w; unfold mixloss mixm; congr 1; ring
  rw [hsym 0, sub_zero, hsym (1 - W), sub_sub_cancel] at h
  exact h

/-- По-членная версия: лучший пер-позиционный вес не хуже любого глобального на позиции. -/
theorem mixlossBest_le (W p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hW : 0 ≤ W) (hW1 : W ≤ 1) :
    mixlossBest p q ≤ mixloss W p q := by
  unfold mixlossBest
  rcases le_total p q with h | h
  · exact (min_le_left _ _).trans (mixloss_le_of_p_le_q W p q hp hq h hW hW1)
  · have hsym : ∀ w : ℝ, mixloss w q p = mixloss (1 - w) p q := by
      intro w; unfold mixloss mixm; congr 1; ring
    have hswap := mixloss_le_of_p_le_q (1 - W) q p hq hp h (by linarith) (by linarith)
    rw [hsym (1 - W), sub_sub_cancel, hsym 0, sub_zero] at hswap
    exact (min_le_right _ _).trans hswap

/-- **Условие строгого выигрыша пер-позиционного веса:** если есть позиция `j₀`, где
нейрон строго лучше (`Q j₀ < P j₀`), и позиция `i₀`, где строго лучше символ
(`P i₀ < Q i₀`), то любой глобальный `W ∈ [0, 1]` строго проигрывает пер-позиционному
выбору. -/
theorem mixsum_strict_of_split_signs {ι : Type*} (P Q : ι → ℝ) (s : Finset ι)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (i₀ j₀ : ι) (hi₀ : i₀ ∈ s) (hj₀ : j₀ ∈ s)
    (hj : Q j₀ < P j₀) (hi : P i₀ < Q i₀) (W : ℝ) (hW : 0 ≤ W) (hW1 : W ≤ 1) :
    ∑ i ∈ s, mixlossBest (P i) (Q i) < mixsum W P Q s := by
  have hle : ∀ i ∈ s, mixlossBest (P i) (Q i) ≤ mixloss W (P i) (Q i) :=
    fun i hi' => mixlossBest_le W (P i) (Q i) (hP i hi') (hQ i hi') hW hW1
  unfold mixsum
  rcases eq_or_lt_of_le hW with hW0 | hWpos
  · -- W = 0 (чистый символ): строго на j₀, где нейрон лучше
    have hlt : mixloss 1 (P j₀) (Q j₀) < mixloss 0 (P j₀) (Q j₀) :=
      mixloss_lt_of_lt_right 0 (P j₀) (Q j₀) (hP j₀ hj₀) (hQ j₀ hj₀) hj (by norm_num) (by norm_num)
    rw [hW0] at hlt
    exact Finset.sum_lt_sum hle ⟨j₀, hj₀, lt_of_le_of_lt (min_le_right _ _) hlt⟩
  · -- W > 0: строго на i₀, где символ лучше
    have hlt : mixloss 0 (P i₀) (Q i₀) < mixloss W (P i₀) (Q i₀) :=
      mixloss_gt_best_of_lt W (P i₀) (Q i₀) (hP i₀ hi₀) (hQ i₀ hi₀) hi hWpos hW1
    exact Finset.sum_lt_sum hle ⟨i₀, hi₀, lt_of_le_of_lt (min_le_left _ _) hlt⟩

end PositionalWeight

/-! ## Доля голоса соседей (`sem`) — границы и сохранение распределения

`_sem_probs` (`hagi/models/optimal_lm.py:2111`) считает калиброванную долю голоса соседей

`λ = min(1, sem_lam · max(Δacc, 0) · s_max)`

где `Δacc` — разница долей верных предсказаний соседей и модели на окне
калибровки, `s_max` — косинус
ближайшего соседа. Итог смешивается как `out = (1 − λ)·mix + λ·q` (`:2129`).

Измерено (`docs/PRIORITY-FIXES.md`): голос соседей даёт `−0.1217` бит/б, `sem_lam = 2.5` — плато
`2.0…3.0`, `sem_k = 8 → 16` даёт `−0.00133` бит/б (парно), `sem_n` **неопределим**, `sem_cap = 2048`
оптимален.

`sem_share_le_one` — доля **не превосходит `1`** при любых входных данных: это и
есть причина потолка в
коде (прежний дефект: при `λ > 1` вес `(1 − λ)` становился отрицательным и выход переставал быть
распределением).
`sem_share_nonneg` — доля неотрицательна.
`sem_share_mono_in_gap` — доля не убывает по разнице точностей: чем чаще
соседи правы, тем больше их голос.
`sem_out_sum_one` — выпуклая комбинация двух распределений остаётся распределением (сумма `1`).

**Область.** Теоремы — об инвариантах выхода (неотрицательность, `1`), а не о качестве: оптимум
`sem_k`/`sem_lam` — замер, эти леммы лишь гарантируют, что смесь остаётся распределением при любых
значениях и что направление калибровки верное.
-/

/-- Калиброванная доля голоса соседей: `min 1 (λ₀ · Δ · s)`. -/
noncomputable def semShare (lam d s : ℝ) : ℝ := min 1 (lam * max d 0 * s)

/-- **Доля не превосходит единицы** — при любых аргументах. Именно это удерживает выход
    распределением: вес `(1 − λ)` не становится отрицательным. -/
theorem sem_share_le_one (lam d s : ℝ) : semShare lam d s ≤ 1 := by
  unfold semShare
  exact min_le_left _ _

/-- **Доля неотрицательна** при `0 ≤ λ`, `0 ≤ s`. -/
theorem sem_share_nonneg {lam d s : ℝ} (hl : 0 ≤ lam) (hs : 0 ≤ s) : 0 ≤ semShare lam d s := by
  unfold semShare
  have h : (0:ℝ) ≤ lam * max d 0 * s := by
    have h1 : (0:ℝ) ≤ max d 0 := le_max_right d 0
    exact mul_nonneg (mul_nonneg hl h1) hs
  exact le_min zero_le_one h

/-- **Доля не убывает по разнице точностей**: при большем преимуществе
    соседей их голос не меньше. -/
theorem sem_share_mono_in_gap {d₁ d₂ s : ℝ} (hd : d₁ ≤ d₂) (hs : 0 ≤ s) :
    semShare 1 d₁ s ≤ semShare 1 d₂ s := by
  unfold semShare
  have h1 : (0:ℝ) ≤ s := hs
  have hm : max d₁ 0 ≤ max d₂ 0 := max_le_max hd le_rfl
  have hmul : max d₁ 0 * s ≤ max d₂ 0 * s :=
    mul_le_mul_of_nonneg_right hm h1
  have hp : (1:ℝ) * max d₁ 0 * s = max d₁ 0 * s := by ring
  have hq : (1:ℝ) * max d₂ 0 * s = max d₂ 0 * s := by ring
  rw [hp, hq]
  exact min_le_min le_rfl hmul

/-- **Выпуклая комбинация распределений есть распределение**: если суммы `mix` и `q` равны `1`, то и
    сумма `(1 − λ)·mix + λ·q` равна `1` при любом `λ`. Следствие: смена доли соседей не ломает
    нормировку выхода (арифметический кодер получает полный носитель). -/
theorem sem_out_sum_one {ι : Type*} (s : Finset ι) (mix q : ι → ℝ) (lam : ℝ)
    (hm : ∑ i ∈ s, mix i = 1) (hq : ∑ i ∈ s, q i = 1) :
    ∑ i ∈ s, ((1 - lam) * mix i + lam * q i) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm, hq]
  ring

end Hagi.Information.MixWeights
