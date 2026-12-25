/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# TailGate — среднее хвостов против наихудшего домена

`unified.py` (8395dbc): гейт приёма по средней CE хвостов всех доменов
выключен по умолчанию — замер не показал выигрыша; вместо него
`WORST_TOL = 0.25` на наихудшем домене. Причина в агрегате: среднее скрывает
ухудшение отдельного домена (замер 1.56 → 1.85 при среднем 0.768 → 0.896).

* `tailMean` — средняя CE хвостов;
* `max_le_imp_mean_le` — гейт по наихудшему влечёт гейт по среднему;
* `mean_le_not_imp_max_le` — обратное неверно (контрпример из двух доменов).
-/

namespace Hagi.Unified.TailGate

/-- Средняя CE хвостов по доменам. -/
noncomputable def tailMean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n
/-- Гейт по наихудшему влечёт гейт по среднему. -/
theorem max_le_imp_mean_le {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) (tol : ℝ)
    (h : ∀ i, x i ≤ tol) : tailMean x ≤ tol := by
  unfold tailMean
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  calc ∑ i, x i ≤ ∑ _i : Fin n, tol := Finset.sum_le_sum fun i _ => h i
    _ = tol * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, Fintype.card_fin]
/-- Гейт по среднему НЕ влечёт гейт по наихудшему: домен 0 = 1.0, домен 1 = 0.0,
среднее 0.5 ≤ 0.5, но наихудший 1.0 > 0.5. -/
theorem mean_le_not_imp_max_le :
    tailMean (fun i : Fin 2 => if i = 0 then 1 else 0) ≤ 1/2 ∧
    ¬ (∀ i : Fin 2, (if i = 0 then (1:ℝ) else 0) ≤ 1/2) := by
  constructor
  · norm_num [tailMean, Fin.sum_univ_two]
  · intro h
    have := h 0
    norm_num at this

/-- Взвешенное среднее вреда по доменам (вес `w i` — число окон домена). -/
noncomputable def tailMeanW (n : ℕ) (w x : Fin n → ℝ) : ℝ := (∑ i, w i * x i) / ∑ i, w i

/-- ** Worst-гейт с пропусками.** Гейт проверяет только домены с `checked i = true`.
  Если на проверенных вред ≤ `tol`, то сумма вреда по книге раскладывается точно:
  проверенные — не выше `tol · Σ w`, пропущенные — без ограничения. -/
theorem harm_split_checked (n : ℕ) (w x : Fin n → ℝ) (checked : Fin n → Bool) (tol : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, checked i = true → x i ≤ tol) :
    ∑ i, w i * x i ≤ tol * ∑ i, (if checked i then w i else 0)
      + ∑ i, (if checked i then 0 else w i * x i) := by
  have key : ∀ i : Fin n, (if checked i then w i * x i else 0)
      ≤ (if checked i then w i * tol else 0) := by
    intro i; by_cases c : checked i = true
    · simp only [c, ite_true]; exact mul_le_mul_of_nonneg_left (h i c) (hw i)
    · simp [c]
  have hsplit : ∑ i, w i * x i
      = ∑ i : Fin n, (if checked i then w i * x i else 0) + ∑ i : Fin n, (if checked i then 0 else w i * x i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by by_cases c : checked i = true <;> simp [c]
  have htol : ∑ i, (if checked i then w i * tol else 0) = tol * ∑ i, (if checked i then w i else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases c : checked i = true <;> simp [c, mul_comm]
  calc ∑ i, w i * x i
      = ∑ i : Fin n, (if checked i then w i * x i else 0) + ∑ i : Fin n, (if checked i then 0 else w i * x i) := hsplit
    _ ≤ ∑ i : Fin n, (if checked i then w i * tol else 0) + ∑ i : Fin n, (if checked i then 0 else w i * x i) :=
        add_le_add (Finset.sum_le_sum fun i _ => key i) (le_refl _)
    _ = tol * ∑ i, (if checked i then w i else 0) + ∑ i, (if checked i then 0 else w i * x i) := by rw [htol]

/-- **С пропусками worst-гейт НЕ влечёт гейт по среднему** (в отличие от
`max_le_imp_mean_le`): проверен один домен из двух, его вред 0 ≤ `tol`, а вред
пропущенного 10 — среднее 5 при любом `tol < 5`. Это случай принятых повторов
с вредом 0.5–2.5 nat на доменах короче порога (21zz add.11). -/
theorem worst_gate_skipped_not_imp_mean (tol : ℝ) (htol : 0 ≤ tol) (htol5 : tol < 5) :
    (∀ i : Fin 2, (decide (i = 0) = true) → (fun i : Fin 2 => if i = 0 then (0:ℝ) else 10) i ≤ tol) ∧
    ¬ (tailMeanW 2 (fun _ => 1) (fun i : Fin 2 => if i = 0 then (0:ℝ) else 10) ≤ tol) := by
  refine ⟨fun i hi => ?_, fun h => ?_⟩
  · have : i = 0 := by simpa using hi
    subst this; simpa using htol
  · have h5 : tailMeanW 2 (fun _ => 1) (fun i : Fin 2 => if i = 0 then (0:ℝ) else 10) = 5 := by
      norm_num [tailMeanW, Fin.sum_univ_two]
    rw [h5] at h; linarith

/-- Знание домена: сколько CE ниже энтропии данных, `K = H₁ − CE`. -/
noncomputable def knowledge (h1 ce : ℝ) : ℝ := h1 - ce

/-- **Бюджет потерянного знания на невыученных доменах.** Если гейт судит домен только
когда знание больше `κ` (`K₀ > κ`), то домены с `K₀ ≤ κ` в гейт не попадают, и всё
знание, которое на них можно потерять, не превосходит `κ·Σ w` — взвешенная сумма
`wᵢ·K₀ᵢ` по невыученным доменам ограничена `κ` на единицу веса. -/
theorem knowledge_budget_unlearned (n : ℕ) (w K : Fin n → ℝ) (κ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, K i ≤ κ) :
    ∑ i, w i * K i ≤ κ * ∑ i, w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hK i) (hw i)).trans_eq (mul_comm _ _)

/-- **Потеря знания равна приросту CE:** K − K' = ceₚ − ce (энтропия данных не
меняется). Значит гейт по приросту знания отличается от гейта по приросту CE только
условием судимости — домен с K₀ ≤ κ не судится, потому что терять на нём можно не
больше `K₀ ≤ κ`; сам порог тот же. -/
theorem knowledge_loss_eq_ce_growth (h1 ce ce' : ℝ) :
    knowledge h1 ce - knowledge h1 ce' = ce' - ce := by
  unfold knowledge; ring

/-- **Невыученный домен не может потерять больше `κ`:** если `K₀ ≤ κ`, то для любого
ce' (при неотрицательном знании после шага) K₀ − K' ≤ κ — гейт с допуском `κ` по
потере знания его не заблокирует. -/
theorem unlearned_loss_le (h1 ce ce' κ : ℝ)
    (hk0 : knowledge h1 ce ≤ κ) (hk' : 0 ≤ knowledge h1 ce') :
    knowledge h1 ce - knowledge h1 ce' ≤ κ := by
  unfold knowledge at *
  linarith



/-- **Цена пропуска невыученного домена в worst-гейте.** Прирост CE на нём не
ограничен порогом `κ`: он равен `κ` только пока модель остаётся не хуже равномерной
(`K' ≥ 0`). Если после шага `K' < 0` (модель хуже равномерной), прирост доходит до
`κ + |K'|`. -/
theorem unlearned_ce_growth_le (h1 ce ce' κ : ℝ)
    (hk0 : knowledge h1 ce ≤ κ) :
    ce' - ce ≤ κ + max 0 (-knowledge h1 ce') := by
  have h0 : knowledge h1 ce - knowledge h1 ce' = ce' - ce := knowledge_loss_eq_ce_growth h1 ce ce'
  unfold knowledge at *
  by_cases hn : h1 - ce' < 0
  · rw [max_eq_right (neg_nonneg.mpr hn.le)]
    linarith
  · rw [max_eq_left (neg_nonpos.mpr (not_lt.mp hn))]
    linarith

/-- **Без условия «потеря знания неотрицательна» прирост CE на невыученном домене
неограничен:** `K₀ ≤ 0.3`, после шага CE = h₁ + 3 — прирост 3.1 при допуске 0.3. -/
theorem unlearned_ce_growth_unbounded :
    knowledge 2 (19/10) ≤ 3/10 ∧ knowledge 2 5 ≤ 0 ∧ (5:ℝ) - 19/10 > 3/10 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold knowledge; norm_num
  · unfold knowledge; norm_num
  · norm_num

/-- Доля приёмов после снятия доли `u` откатов (невыученные стражи, защита top-6):
было `p` принятых и `1−p` откатов, остаётся `(1−p)(1−u)` откатов. -/
noncomputable def acceptRate (p u : ℝ) : ℝ := p / (p + (1 - p) * (1 - u))

theorem den_pos (p u : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < p + (1 - p) * (1 - u) :=
  by nlinarith [mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hu1)]

/-- Снятие доли `u` откатов повышает долю приёмов (при `p ∈ (0,1)`, `u ∈ [0,1]`). -/
theorem acceptRate_ge (p u : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    p ≤ acceptRate p u := by
  unfold acceptRate
  rw [le_div_iff₀ (den_pos p u hp0 hp1 hu0 hu1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp1.le) hu0]

/-- **Откатов на один принятый домен после снятия доли `u`:** было `(1−p)/p`,
стало `(1−p)(1−u)/p = (1−u)·((1−p)/p)` — снимается ровно доля `u`, независимо от `p`. -/
theorem rollbacks_per_accept (p u : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    (1 - p) * (1 - u) / p = (1 - u) * ((1 - p) / p) ∧
      (1 - p) * (1 - u) / p ≤ (1 - p) / p := by
  have hne : p ≠ 0 := ne_of_gt hp0
  have heq : (1 - p) * (1 - u) / p = (1 - u) * ((1 - p) / p) := by
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hx : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1.le) hp0.le
  nlinarith [mul_nonneg hu0 hx]

/-- **Доля откатов среди всех шагов после снятия `u`** равна
`(1−p)(1−u) / (p + (1−p)(1−u))` и не выше исходной `1 − p`. -/
theorem rollback_share_after (p u : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - acceptRate p u = (1 - p) * (1 - u) / (p + (1 - p) * (1 - u)) ∧
      1 - acceptRate p u ≤ 1 - p := by
  have hd := den_pos p u hp0 hp1 hu0 hu1
  constructor
  · unfold acceptRate
    rw [one_sub_div (ne_of_gt hd)]
    congr 1
    ring
  · linarith [acceptRate_ge p u hp0 hp1 hu0 hu1]




/-- Среднее время на один поступивший домен: доля приёмов `p` (стоимость `ta`),
доля откатов `1 − p` (стоимость `tr`). В `retrain_breakeven` вызывается как
`timePerIngest (1 − p)`, где `p` — уже доля **откатов** (в `acceptRate` та же буква
означает долю приёмов — разные величины; уточнено по аудиту 1.1.6). -/
noncomputable def timePerIngest (p tr ta : ℝ) : ℝ := (1 - p) * tr + p * ta

/-- Доля времени, уходящая в откаты. -/
noncomputable def rollbackTimeShare (p tr ta : ℝ) : ℝ :=
  (1 - p) * tr / timePerIngest p tr ta

theorem timePerIngest_pos (p tr ta : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (htr : 0 ≤ tr) (hta : 0 < ta) :
    0 < timePerIngest p tr ta := by
  unfold timePerIngest
  have h1 : 0 ≤ (1 - p) * tr := mul_nonneg (sub_nonneg.mpr hp1) htr
  have h2 : 0 < p * ta := mul_pos hp0 hta
  linarith

/-- **Экономия времени от снятия доли `u` откатов равна `u · (доля времени в откатах).**
Книга (21zz add.31): доля времени в откатах 0.565 ⇒ снятие 20 % откатов экономит 11 % времени. -/
theorem time_saved_eq (p tr ta u : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (htr : 0 ≤ tr) (hta : 0 < ta) :
    (timePerIngest p tr ta - timePerIngest p ((1 - u) * tr) ta) / timePerIngest p tr ta
      = u * rollbackTimeShare p tr ta := by
  have hpos := timePerIngest_pos p tr ta hp0 hp1 htr hta
  unfold rollbackTimeShare timePerIngest
  have hT : (0:ℝ) < (1 - p) * tr + p * ta := hpos
  rw [div_eq_iff hT.ne']
  field_simp
  ring


/-- **Окупаемость доучивания старых доменов.** Если доля откатов падает с `p₂` до `p₁`
при подъёме выученности старых доменов выше порога, то за `N` приёмов экономится
`N·(p₂ − p₁)·(tr − ta)` времени (каждый неснятый откат стоит `tr` вместо `ta`); доучивание
`m` доменов по цене `r` каждый окупается, когда `m·r ≤ N·(p₂ − p₁)·(tr − ta)`. -/
theorem retrain_breakeven (N m : ℕ) (p₁ p₂ tr ta r : ℝ) (hp : p₁ ≤ p₂) (hta : ta ≤ tr) (_hr : 0 ≤ r)
    (h : (m : ℝ) * r ≤ N * (p₂ - p₁) * (tr - ta)) :
    (m : ℝ) * r ≤ N * (timePerIngest (1 - p₂) tr ta - timePerIngest (1 - p₁) tr ta) := by
  have h1 : (timePerIngest (1 - p₂) tr ta - timePerIngest (1 - p₁) tr ta) = (p₂ - p₁) * (tr -
  ta) := by
    unfold timePerIngest; ring
  rw [h1]
  have hnn := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hta)
  nlinarith


/-- **Серия откатов при независимых приёмах:** вероятность `L` откатов подряд равна `p^L`,
и `p^L ≤ exp(−L·(1−p))`. Книга (21zz add.41): `p = 0.63`, серия `L = 128` ⇒ не выше `exp(−47)` — при независимости невозможна; значит откаты идут режимами. -/
theorem streak_prob_le_exp (p : ℝ) (L : ℕ) (hp0 : 0 < p) :
    p ^ L ≤ Real.exp (-(L : ℝ) * (1 - p)) := by
  have hlog : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos hp0
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hpow : p ^ L = Real.exp ((L : ℝ) * Real.log p) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hp0 L)]
  rw [hpow, Real.exp_le_exp]
  calc (L : ℝ) * Real.log p ≤ (L : ℝ) * (p - 1) := mul_le_mul_of_nonneg_left hlog hL
    _ = -(L : ℝ) * (1 - p) := by ring


/-! **Порог гейта против ремонтной способности** (21zz add.42–43: приём доменов старое CE не снижает,
ремонт возвращает `r` за приём; приём с вредом `h ≤ τ` принимается). Чтобы старое CE книги не дрейфовало вверх,
средний вред **принятого** шага не должен превышать ремонтную способность: `E[h | h ≤ τ] ≤ r`.
Для равномерного на `[0, H]` вреда `E[h | h ≤ τ] = τ/2`, откуда `τ* = 2r`. -/

/-- **Среднее равномерного на сетке вреда среди принятых** — половина порога (с точностью до шага сетки):
`(1/(k+1))·Σ_{i≤k} (H·i/n) = H·k/(2n)`. -/
theorem uniform_gate_mean_eq (H : ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), H * i / n) / (k + 1) = H * k / (2 * n) := by
  have hsum : (∑ i ∈ Finset.range (k + 1), (i : ℝ)) = k * (k + 1) / 2 := by
    have h1 : (∑ i ∈ Finset.range (k + 1), (i : ℝ)) * 2 = k * (k + 1) := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        push_cast
        nlinarith
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact h1
  have hdist : (∑ i ∈ Finset.range (k + 1), H * i / n) = H / n * (∑ i ∈ Finset.range (k + 1), (i : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
  rw [hdist, hsum]
  field_simp

/-- **Порог гейта для равномерного вреда — удвоенная ремонтная способность:** при `k ≤ 2nr/H − 1`
(порог `k·H/n ≤ 2r`) средний вред принятого не превосходит `r`. -/
theorem uniform_gate_threshold (H : ℝ) (n k : ℕ) (r : ℝ)
    (hk : (k : ℝ) * H / n ≤ 2 * r) : (∑ i ∈ Finset.range (k + 1), H * i / n) / (k + 1) ≤ r := by
  rw [uniform_gate_mean_eq]
  have h : H * k / (2 * n) = (k * H / n) / 2 := by ring
  rw [h]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2)).2
  linarith [hk]


/-- **Адаптивный допуск: следствие закона баланса.** Вред равномерен на сетке `{H·i/n}`, приём
принимает шаг с вредом `≤ τ_k = k·H/n`, ремонт за приём возвращает `R`. Если `τ_k ≤ 2R`, то средний
вред принятого не превышает ремонт — условие `oldCE_supermart` (условное среднее `h − r ≤ 0`)
выполнено, и ожидаемое старое CE книги не растёт. -/
theorem adaptive_tol_balance (H : ℝ) (n k : ℕ) (R : ℝ)
    (hk : (k : ℝ) * H / n ≤ 2 * R) :
    (∑ i ∈ Finset.range (k + 1), H * i / n) / (k + 1) - R ≤ 0 := by
  have h := uniform_gate_threshold H n k R hk
  linarith

/-! ## Усечение блока: среднее клипрованных не видит катастрофу, veto по наихудшему обязательно

Правило `drop_block` (`unified.py`): `gain = price − mean(clip d) − rad > 0` и `worst ≤ tol`, где
`worst = max` неклипрованной разности. Ниже показано, почему veto по наихудшему — единственный
барьер против катастрофического забывания одного домена. -/

/-- Клип в `[-1, 1]`, как в коде (`np.clip(d_raw, -1.0, 1.0)`). -/
noncomputable def clipd (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clipd_of_gt (x : ℝ) (hx : 1 < x) : clipd x = 1 := by
  unfold clipd
  rw [min_eq_left hx.le]
  norm_num [max_eq_right hx.le]

theorem clipd_of_mem (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) : clipd x = x := by
  unfold clipd
  rw [min_eq_right hx2, max_eq_right hx1]

/-- **Контрпример.** Один домен ухудшается на `10` nat, каждый из остальных `m` доменов
улучшается на `1/m`. После клипа: первый даёт `1`, остальные `−1/m`, сумма клипрованных
равна нулю — среднее клипрованных «не видит» катастрофу, хотя наихудшее неклипрованное
ухудшение равно `10`. Критерий `price − mean(clip) − rad > 0` при `price > rad` принимает
удаление; veto `worst ≤ tol` — единственный барьер. -/
theorem clip_mean_zero_worst_ten (m : ℕ) (hm : 1 ≤ m) :
    let eps : ℝ := 1 / m
    (1 : ℝ) + m * clipd (-eps) = 0 ∧ -eps ≥ -1 ∧ eps ≤ 1 := by
  intro eps
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have heps : 0 < eps := by positivity
  have hle1 : eps ≤ 1 := by
    unfold eps
    rw [div_le_one hmR]
    exact_mod_cast hm
  have hneg1 : -eps ≥ -1 := by linarith
  refine ⟨?_, hneg1, hle1⟩
  rw [clipd_of_mem (-eps) (by linarith) (by linarith)]
  unfold eps
  field_simp
  ring

/-- **Veto по наихудшему.** Правило усечения кода: `gain > 0 ∧ worst ≤ tol`, где
`gain = price − mean(clip) − rad`. Если наихудшее неклипрованное ухудшение `worst > tol`,
блок не принят — при любой цене, любом среднем клипрованных и любом радиусе. -/
theorem drop_rejected_when_worst_exceeds (price meanClip rad worst tol : ℝ)
    (hworst : tol < worst) :
    ¬ (price - meanClip - rad > 0 ∧ worst ≤ tol) := by
  rintro ⟨_, hworst_le⟩
  linarith

theorem drop_rejected_when_gain_negative (price meanClip rad worst tol : ℝ)
    (hgain : price - meanClip - rad ≤ 0) :
    ¬ (price - meanClip - rad > 0 ∧ worst ≤ tol) := by
  rintro ⟨hgain_pos, _⟩
  linarith

end Hagi.Unified.TailGate
