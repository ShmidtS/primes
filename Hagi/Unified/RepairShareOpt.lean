/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Unified.RepairShare

/-!
# RepairShareOpt — водонапорение действительно minimax-оптимально

`RepairShare` даёт уровень `r` и доли `share c Δ r = (max 0 (1 − r/Δ))² / c²`, но не
доказано, что выравнивание остатков **минимизирует максимальный остаток**. Здесь: если
`r ∈ [0, min Δ]` таков, что `∑ share = 1`, то профиль `share` допустим и `resid ≤ r` всюду,
а любой другой профиль `y ≥ 0`, `∑ y = 1` имеет `maxᵢ resid ≥ r`.
Иначе: все остатки `< r` ⇒ `yᵢ > shareᵢ` ⇒ `∑ y > 1`.
-/

namespace Hagi.Unified.RepairShareOpt

open Hagi.Unified.RepairShare

theorem share_eq (c : ℝ) (Δ r : ℝ) :
    share c Δ r = ((max 0 (1 - r / Δ)) / c) ^ 2 := by
  unfold share; rw [div_pow]

theorem sqrt_share (c : ℝ) (hc : 0 < c) (Δ r : ℝ) :
    Real.sqrt (share c Δ r) = max 0 (1 - r / Δ) / c := by
  rw [share_eq, Real.sqrt_sq (div_nonneg (le_max_left _ _) hc.le)]

/-- Остаток при доле `share`: `resid c Δ (share) = Δ · (1 − (1 − r/Δ)₊)`. -/
theorem resid_share (c : ℝ) (hc : 0 < c) (Δ r : ℝ) :
    resid c Δ (share c Δ r) = Δ * (1 - max 0 (1 - r / Δ)) := by
  unfold resid
  rw [sqrt_share c hc]
  have hc' : c ≠ 0 := hc.ne'
  field_simp

/-- Остаток при доле `share` с уровнем `r ≤ Δ` равен `r`. -/
theorem share_resid_eq (c : ℝ) (hc : 0 < c) (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ)
    (hr : r ≤ Δ) : resid c Δ (share c Δ r) = r := by
  rw [resid_share c hc]
  have h : max 0 (1 - r / Δ) = 1 - r / Δ :=
    max_eq_right (sub_nonneg.mpr ((div_le_one hΔ).mpr hr))
  rw [h]
  field_simp
  ring

/-- Ключевая лемма: остаток `< r` при доле `y` влечёт `share c Δ r < y`. -/
theorem share_lt_of_resid_lt (c : ℝ) (hc : 0 < c) (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ)
    (hr : r ≤ Δ) (y : ℝ) (hy : 0 ≤ y)
    (hres : resid c Δ y < r) : share c Δ r < y := by
  rw [share_eq, max_eq_right (sub_nonneg.mpr ((div_le_one hΔ).mpr hr))]
  unfold resid at hres
  have hsqrt : (1 - r / Δ) / c < Real.sqrt y := by
    by_contra hcon
    have hle : Real.sqrt y ≤ (1 - r / Δ) / c := le_of_not_gt hcon
    have hsub : 0 ≤ 1 - r / Δ := sub_nonneg.mpr ((div_le_one hΔ).mpr hr)
    have h1 : c * Real.sqrt y ≤ 1 - r / Δ := by
      have h1' : c * Real.sqrt y ≤ c * ((1 - r / Δ) / c) :=
        mul_le_mul_of_nonneg_left hle hc.le
      have h2 : c * ((1 - r / Δ) / c) = 1 - r / Δ := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
      linarith
    have h6 : Δ * (r / Δ) = r := mul_div_cancel₀ _ hΔ.ne'
    have h7 : Δ * (c * Real.sqrt y) ≤ Δ * (1 - r / Δ) :=
      mul_le_mul_of_nonneg_left h1 hΔ.le
    have h8 : Δ * (1 - r / Δ) = Δ - r := by
      rw [mul_sub, h6]; ring
    rw [h8] at h7
    nlinarith
  have hsub : 0 ≤ 1 - r / Δ := sub_nonneg.mpr ((div_le_one hΔ).mpr hr)
  have hsq : ((1 - r / Δ) / c) ^ 2 < (Real.sqrt y) ^ 2 :=
    (sq_lt_sq₀ (div_nonneg hsub hc.le) (Real.sqrt_nonneg y)).mpr hsqrt
  rw [Real.sq_sqrt hy] at hsq
  exact hsq

/-- **Нижняя граница**: любой допустимый профиль имеет остаток `≥ r` хотя бы в одном домене. -/
theorem resid_max_ge (c : ℝ) (hc : 0 < c) (Δ : ℕ → ℝ) (hΔ : ∀ i, 0 < Δ i) (n : ℕ) (hn : 0 < n)
    (r : ℝ) (hrmin : ∀ i, r ≤ Δ i)
    (hsum : ∑ i : Fin n, share c (Δ i) r = 1)
    (y : ℕ → ℝ) (hy : ∀ i, 0 ≤ y i) (hysum : ∑ i : Fin n, y i = 1) :
    ∃ i : Fin n, r ≤ resid c (Δ i) (y i) := by
  by_contra hall
  push Not at hall
  have hgt : ∀ i : Fin n, share c (Δ i) r < y i :=
    fun i => share_lt_of_resid_lt c hc (Δ i) (hΔ i) r (hrmin i) (y i) (hy i) (hall i)
  have hsumlt : (∑ i : Fin n, share c (Δ i) r) < ∑ i : Fin n, y i :=
    Finset.sum_lt_sum (fun i _ => le_of_lt (hgt i))
      ⟨⟨0, hn⟩, Finset.mem_univ _, hgt _⟩
  rw [hsum, hysum] at hsumlt
  exact (lt_irrefl (1 : ℝ)) hsumlt

/-- **Minimax-оптимальность профиля `share`**: уровень `r` с `∑ share = 1` лежит в
`[0, min Δ]` ⇒ профиль `share` допустим, его максимум остатка равен `r`, а любой другой
допустимый профиль — не ниже. -/
theorem share_is_minimax (c : ℝ) (hc : 0 < c) (Δ : ℕ → ℝ) (hΔ : ∀ i, 0 < Δ i) (n : ℕ) (hn : 0 < n)
    (r : ℝ) (hrmin : ∀ i, r ≤ Δ i)
    (hsum : ∑ i : Fin n, share c (Δ i) r = 1) :
    (∀ i : Fin n, 0 ≤ share c (Δ i) r) ∧ (∑ i : Fin n, share c (Δ i) r = 1) ∧
      (∀ i : Fin n, resid c (Δ i) (share c (Δ i) r) = r) ∧
      ∀ y : ℕ → ℝ, (∀ i, 0 ≤ y i) → (∑ i : Fin n, y i = 1) →
        ∃ i : Fin n, r ≤ resid c (Δ i) (y i) :=
  ⟨fun i => by unfold share; positivity, hsum,
    fun i => share_resid_eq c hc (Δ i) (hΔ i) r (hrmin i),
    fun y hy hysum => resid_max_ge c hc Δ hΔ n hn r hrmin hsum y hy hysum⟩

/-- **Active-set обобщение** (`r` может превышать `Δ i`: такие домены получают
долю `0`, их остаток `Δ i` — вне игры). Если уровень `r` с `∑ share = 1` оставляет
хотя бы один активный домен (`r < Δ i`), то любой допустимый профиль `y` имеет
`∃ i, r ≤ resid c (Δ i) (y i)`. -/
theorem resid_max_ge_active (c : ℝ) (hc : 0 < c) (Δ : ℕ → ℝ) (hΔ : ∀ i, 0 < Δ i) (n : ℕ) (_hn : 0 < n)
    (r : ℝ) (hact : ∃ i : Fin n, r < Δ i)
    (hsum : ∑ i : Fin n, share c (Δ i) r = 1)
    (y : ℕ → ℝ) (hy : ∀ i, 0 ≤ y i) (hysum : ∑ i : Fin n, y i = 1) :
    ∃ i : Fin n, r ≤ resid c (Δ i) (y i) := by
  by_contra hall
  push Not at hall
  -- активный домен: доля строго больше
  obtain ⟨a, ha⟩ := hact
  have hgt : ∀ i : Fin n, r < Δ i → share c (Δ i) r < y i :=
    fun i hi => share_lt_of_resid_lt c hc (Δ i) (hΔ i) r (le_of_lt hi) (y i) (hy i) (hall i)
  have hle : ∀ i : Fin n, share c (Δ i) r ≤ y i := by
    intro i
    by_cases hi : r < Δ i
    · exact le_of_lt (hgt i hi)
    · have : share c (Δ i) r = 0 := by
        have hle' : share c (Δ i) r ≤ share c (Δ i) (Δ i) := share_mono c (Δ i) (hΔ i) (Δ i) r (le_of_not_gt hi)
        have h0 : share c (Δ i) (Δ i) = 0 := by
          unfold share
          simp [div_self (ne_of_gt (hΔ i))]
        rw [h0] at hle'
        exact le_antisymm hle' (by unfold share; positivity)
      rw [this]; exact hy i
  have hsumlt : (∑ i : Fin n, share c (Δ i) r) < ∑ i : Fin n, y i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨a, Finset.mem_univ _, hgt a ha⟩
  rw [hsum, hysum] at hsumlt
  exact (lt_irrefl (1 : ℝ)) hsumlt

/-- **Minimax-оптимальность в active-set**: при `∑ share = 1` и наличии активного
домена профиль `share` (с нулевыми долями у исключённых) минимаксимен. -/
theorem share_is_minimax_active (c : ℝ) (hc : 0 < c) (Δ : ℕ → ℝ) (hΔ : ∀ i, 0 < Δ i) (n : ℕ)
    (hn : 0 < n) (r : ℝ) (hact : ∃ i : Fin n, r < Δ i)
    (hsum : ∑ i : Fin n, share c (Δ i) r = 1) :
    (∀ i : Fin n, 0 ≤ share c (Δ i) r) ∧ (∑ i : Fin n, share c (Δ i) r = 1) ∧
      (∀ i : Fin n, r < Δ i → resid c (Δ i) (share c (Δ i) r) = r) ∧
      ∀ y : ℕ → ℝ, (∀ i, 0 ≤ y i) → (∑ i : Fin n, y i = 1) →
        ∃ i : Fin n, r ≤ resid c (Δ i) (y i) :=
  ⟨fun i => by unfold share; positivity, hsum,
    fun i hi => share_resid_eq c hc (Δ i) (hΔ i) r (le_of_lt hi),
    fun y hy hysum => resid_max_ge_active c hc Δ hΔ n hn r hact hsum y hy hysum⟩

/-- **Квота монотонна по стоимости домена** (unified.py `9da848f`: в стоимость `Δᵢ`
добавляется накопленный вред `hurtᵢ ≥ 0` от отклонённых раундов): при `Δ ≤ Δ'` (обе `> 0`,
`r ≥ 0`) доля `share c Δ r ≤ share c Δ' r` — добавление вреда не уменьшает квоту домена,
ремонт смещается к повреждаемым доменам. -/
theorem share_mono_Δ (c : ℝ) (hc : 0 < c) (Δ Δ' r : ℝ) (hΔ : 0 < Δ) (hΔ' : 0 < Δ')
    (hr : 0 ≤ r) (h : Δ ≤ Δ') : share c Δ r ≤ share c Δ' r := by
  rw [share_eq, share_eq]
  have hdiv : r / Δ' ≤ r / Δ := (div_le_div_iff₀ hΔ' hΔ).2 (by nlinarith)
  have h1 : max 0 (1 - r / Δ) ≤ max 0 (1 - r / Δ') := max_le_max (by linarith) (by linarith)
  have h2 : max 0 (1 - r / Δ) / c ≤ max 0 (1 - r / Δ') / c := div_le_div_of_nonneg_right h1 hc.le
  exact pow_le_pow_left₀ (div_nonneg (le_max_left _ _) hc.le) h2 2

/-- **Накопленный вред ограничен** (unified.py `9da848f`, `REPAIR_ROUNDS = 6`): если в каждом
отклонённом раунде прирост домена `≤ Δmax`, то за `k` раундов `hurt ≤ k·Δmax`. С экспоненциальным
затуханием `hurt ← β·hurt + прирост` (`β < 1`): `hurt ≤ Δmax/(1 − β)` — не зависит от числа
раундов (рекомендация при длинных эпизодах). -/
theorem hurt_total_bound (k : ℕ) (d : ℕ → ℝ) (hd : ∀ i, d i ≤ 1) :
    (∑ i ∈ Finset.range k, d i) ≤ k := by
  calc (∑ i ∈ Finset.range k, d i) ≤ ∑ _i ∈ Finset.range k, 1 :=
        Finset.sum_le_sum fun i _ => hd i
    _ = k := by simp

theorem hurt_decay_bound (β Δmax h : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1) (_hΔ : 0 ≤ Δmax)
    (hh : h ≤ Δmax / (1 - β)) : β * h + Δmax ≤ Δmax / (1 - β) := by
  have hinv : 0 < 1 - β := by linarith
  have h1 : β * h ≤ β * (Δmax / (1 - β)) := mul_le_mul_of_nonneg_left hh hβ
  have h2 : Δmax / (1 - β) * (1 - β) = Δmax := by field_simp
  rw [le_div_iff₀ hinv]
  have h3 : (β * (Δmax / (1 - β)) + Δmax) * (1 - β) ≤ Δmax / (1 - β) * (1 - β) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hinv.le, mul_nonneg hβ hinv.le]
  nlinarith [h2]


/-- **Вето «любой домен подорожал» опустошает ремонт** (unified.py `3c4885d`, 5.12; книга
21zz add.43: с 5.12 отклонено 93–100 % раундов ремонта против 24–37 % до). Раунд `k`
принимается по вето, если вред **всех** доменов `≤ τ`. Если в каждом раунде хотя бы один
домен (несовместимый страж, `apriori_harm_lower_anticoherent`) теряет больше `τ` —
не принят ни один раунд: `acceptedVeto = ∅`. -/
noncomputable def acceptedVeto (τ : ℝ) (n : ℕ) (d : ℕ → ℕ → ℝ) (m : ℕ) : Finset ℕ :=
  Finset.filter (fun k => ∀ i, i < n → d k i ≤ τ) (Finset.range m)

theorem acceptedVeto_eq_empty (τ : ℝ) (n m : ℕ) (d : ℕ → ℕ → ℝ)
    (hguard : ∀ k, ∃ i, i < n ∧ τ < d k i) : acceptedVeto τ n d m = ∅ := by
  rw [acceptedVeto, Finset.filter_eq_empty_iff]
  intro k _
  push Not
  obtain ⟨i, hi, hdi⟩ := hguard k
  exact ⟨i, hi, hdi⟩

/-- **Пропуски в худшем гейте — строго слабее вето.** Раунд, принятый вето (все домены
в пределах `τ`), принят и худшим гейтом с пропусками `S` (проверяются только домены вне
`S`); обратное неверно — в этом разница между 24–37 % и 93–100 % отклонённых раундов. -/
noncomputable def acceptedGate (τ : ℝ) (n : ℕ) (d : ℕ → ℕ → ℝ) (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  Finset.filter (fun k => ∀ i, i < n → i ∉ S → d k i ≤ τ) (Finset.range m)

theorem acceptedVeto_subset_acceptedGate (τ : ℝ) (n m : ℕ) (d : ℕ → ℕ → ℝ) (S : Finset ℕ) :
    acceptedVeto τ n d m ⊆ acceptedGate τ n d m S := by
  intro k hk
  rw [acceptedVeto, Finset.mem_filter] at hk
  rw [acceptedGate, Finset.mem_filter]
  exact ⟨hk.1, fun i hi _ => hk.2 i hi⟩

theorem share_nonneg (c Δ r : ℝ) : 0 ≤ share c Δ r := by
  unfold share
  positivity

/-- **Квота анти-тонна по уровню**: `r ≤ r'` ⇒ `share c Δ r' ≤ share c Δ r`
(`Δ, c > 0`). Вместе с `share_mono_Δ` даёт монотонность уровня ремонта. -/
theorem share_antitone_r (c : ℝ) (hc : 0 < c) (Δ r r' : ℝ) (hΔ : 0 < Δ) (_hr : 0 ≤ r')
    (h : r ≤ r') : share c Δ r' ≤ share c Δ r := by
  rw [share_eq, share_eq]
  have hdiv : r / Δ ≤ r' / Δ := (div_le_div_of_nonneg_right h hΔ.le)
  have h1 : max 0 (1 - r' / Δ) ≤ max 0 (1 - r / Δ) := max_le_max (by linarith) (by linarith)
  have h2 : max 0 (1 - r' / Δ) / c ≤ max 0 (1 - r / Δ) / c := div_le_div_of_nonneg_right h1 hc.le
  exact pow_le_pow_left₀ (div_nonneg (le_max_left _ _) hc.le) h2 2

/-- **Строгая анти-тонность на живом домене**: если `0 ≤ r' < r`, `r' < Δ` (доля
на уровне `r'` положительна), то `share c Δ r < share c Δ r'` (посылка `0 ≤ r'` не нужна). -/
theorem share_antitone_r_strict (c : ℝ) (hc : 0 < c) (Δ r r' : ℝ) (hΔ : 0 < Δ)
    (hlt : r' < r) (hlive : r' < Δ) : share c Δ r < share c Δ r' := by
  rw [share_eq, share_eq]
  have hlo : 0 < 1 - r' / Δ := sub_pos.2 ((div_lt_one hΔ).2 hlive)
  have hd : r' / Δ < r / Δ := (div_lt_div_of_pos_right hlt hΔ)
  have h1 : max 0 (1 - r / Δ) < 1 - r' / Δ := by
    rw [max_lt_iff]
    exact ⟨hlo, sub_lt_sub_left hd 1⟩
  have hmax : max 0 (1 - r' / Δ) = 1 - r' / Δ := max_eq_right hlo.le
  rw [hmax]
  have h2 : max 0 (1 - r / Δ) / c < (1 - r' / Δ) / c := div_lt_div_of_pos_right h1 hc
  have hnn : 0 ≤ max 0 (1 - r / Δ) / c := div_nonneg (le_max_left _ _) hc.le
  have hnn' : 0 ≤ (1 - r' / Δ) / c := div_nonneg hlo.le hc.le
  exact (sq_lt_sq₀ hnn hnn').2 h2

/-- **Мост O16 ↔ клип-радиус вреда: уровень водонапорения не убывает по стоимости
домена.** Если стоимости доменов растут (`Δ ≤ Δ'` поточечно — например, к остатку
добавлен клип-радиус вреда по EB-сертификату), то корень `r` уравнения
`∑ share 1 Δ r = 1` не превосходит корня `r'` для `Δ'`: потребность в ремонте
не может уменьшиться от роста измеренного вреда. -/
theorem waterfill_level_mono {m : ℕ} (Δ Δ' : Fin m → ℝ) (hΔ : ∀ j, 0 < Δ j)
    (hΔ' : ∀ j, 0 < Δ' j) (h : ∀ j, Δ j ≤ Δ' j) (r r' : ℝ) (hr : 0 ≤ r)
    (hroot : ∑ j, share 1 (Δ j) r = 1) (hroot' : ∑ j, share 1 (Δ' j) r' = 1) : r ≤ r' := by
  by_contra hcon
  have hlt : r' < r := lt_of_not_ge hcon
  have h1 : 1 ≤ ∑ j, share 1 (Δ' j) r :=
    le_of_eq_of_le hroot.symm (Finset.sum_le_sum (fun j _ =>
      share_mono_Δ 1 (by norm_num) (Δ j) (Δ' j) r (hΔ j) (hΔ' j) hr (h j)))
  have h2 : ∑ j, share 1 (Δ' j) r < ∑ j, share 1 (Δ' j) r' := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (by
      rw [hroot']; exact one_ne_zero)
    have hjp : 0 < share 1 (Δ' j) r' :=
      lt_of_le_of_ne (share_nonneg 1 (Δ' j) r') (Ne.symm hj)
    have hlive : r' < Δ' j := by
      by_contra hnot
      have hz : share 1 (Δ' j) r' = 0 := by
        have hge : 1 ≤ r' / Δ' j := (le_div_iff₀ (hΔ' j)).2 (by simpa using le_of_not_gt hnot)
        rw [share_eq, max_eq_left (sub_nonpos.2 hge)]
        norm_num
      rw [hz] at hjp
      exact lt_irrefl _ hjp
    classical
    rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun k => share 1 (Δ' k) r)
        (Finset.mem_univ j),
      ← Finset.sum_erase_add (s := Finset.univ) (f := fun k => share 1 (Δ' k) r')
        (Finset.mem_univ j)]
    exact add_lt_add_of_le_of_lt
      (Finset.sum_le_sum (fun k _ =>
        share_antitone_r 1 (by norm_num) (Δ' k) r' r (hΔ' k) hr hlt.le))
      (share_antitone_r_strict 1 (by norm_num) (Δ' j) r r' (hΔ' j) hlt hlive)
  linarith

/-- **Уровень водонапорения неотрицателен:** если `Δ > 0` и `∑ share 1 Δ r = 1`, то `0 ≤ r` —
при `r < 0` каждое слагаемое больше `1` (при `m = 0` сумма пуста и посылка ложна). -/
theorem waterfill_level_nonneg {m : ℕ} (Δ : Fin m → ℝ) (hΔ : ∀ i, 0 < Δ i) (r : ℝ)
    (hroot : ∑ k, share 1 (Δ k) r = 1) : 0 ≤ r := by
  by_contra hn
  have hrneg : r < 0 := by linarith
  have hm : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hroot
    exact zero_ne_one hroot
  have i : Fin m := ⟨0, hm⟩
  have hneg : r / Δ i < 0 := by
    have h0 : r < 0 * Δ i := by rw [zero_mul]; exact hrneg
    exact (div_lt_iff₀ (hΔ i)).2 h0
  have hpos : 0 < 1 - r / Δ i := by linarith
  have h1 : 1 < share 1 (Δ i) r := by
    rw [share_eq]
    simp only [max_eq_right hpos.le, div_one]
    have hs : (1 - r / Δ i) ^ 2 = 1 - 2 * (r / Δ i) + (r / Δ i) ^ 2 := by ring
    rw [hs]
    nlinarith [sq_nonneg (r / Δ i)]
  have h2 : share 1 (Δ i) r ≤ ∑ k, share 1 (Δ k) r :=
    Finset.single_le_sum (fun k _ => share_nonneg 1 (Δ k) r) (Finset.mem_univ i)
  rw [hroot] at h2
  linarith

/-- **Квота домена не убывает при росте его стоимости.** Если только стоимость домена `j`
 выросла (`Δ j ≤ Δ' j`, остальные равны), то на своём уровне водонапорения квота домена
 `j` не меньше исходной: ремонт перенаправляется на повреждённый домен. Это то, чего не
 давала `waterfill_level_mono` (только уровень). Числа: 0/20000 падений квоты. -/
theorem waterfill_quota_mono {m : ℕ} (Δ Δ' : Fin m → ℝ) (j : Fin m)
    (hΔ : ∀ i, 0 < Δ i) (hΔ' : ∀ i, 0 < Δ' i) (hsame : ∀ i, i ≠ j → Δ' i = Δ i)
    (hj : Δ j ≤ Δ' j) (r r' : ℝ) (hr : 0 ≤ r)
    (hroot : ∑ i, share 1 (Δ i) r = 1) (hroot' : ∑ i, share 1 (Δ' i) r' = 1) :
    share 1 (Δ j) r ≤ share 1 (Δ' j) r' := by
  classical
  have hΔ'j : Δ' j ≤ Δ' j := le_rfl
  have hle : ∀ i, Δ i ≤ Δ' i := by
    intro i
    by_cases h : i = j
    · subst h; exact hj
    · rw [hsame i h]
  have hr' : 0 ≤ r' := waterfill_level_nonneg Δ' hΔ' r' hroot'
  have hlev : r ≤ r' := waterfill_level_mono Δ Δ' hΔ hΔ' hle r r' hr hroot hroot'
  have _ := hr'
  have hrest : ∑ i ∈ Finset.univ.erase j, share 1 (Δ' i) r'
      ≤ ∑ i ∈ Finset.univ.erase j, share 1 (Δ i) r := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [hsame i hne]
    exact share_antitone_r 1 (by norm_num) (Δ i) r r' (hΔ i) hr' hlev
  have h1 := Finset.sum_erase_add (s := Finset.univ) (f := fun i => share 1 (Δ' i) r')
    (Finset.mem_univ j)
  have h2 := Finset.sum_erase_add (s := Finset.univ) (f := fun i => share 1 (Δ i) r)
    (Finset.mem_univ j)
  rw [hroot'] at h1
  rw [hroot] at h2
  linarith

/-- **Однородность водонапорения.** Масштабирование всех стоимостей на один множитель
`c ≠ 0` (`Δ → cΔ`) лишь масштабирует уровень (`r → c·r`) и оставляет квоты
неизменными: `share 1 (cΔ) (c r) = share 1 Δ r`. Следствие: пропорциональный рост
вреда на всех доменах ничего не перенаправляет (числа: 0/10000 отклонений), а
REPAIR_COST_RADIUS с радиусом **всем** доменам квоту повреждённого не гарантирует
(числа: падает в 1780/10000) — теорема `waterfill_quota_mono` верна лишь для одного
домена. -/
theorem share_scale_inv (c Δ r : ℝ) (hc : c ≠ 0) : share 1 (c * Δ) (c * r) = share 1 Δ r := by
  rw [share_eq, share_eq]
  have h : (c * r) / (c * Δ) = r / Δ := by field_simp
  rw [h]

/-- Уровень при масштабировании: если `r` — корень для `Δ`, то `c·r` — корень для `cΔ`. -/
theorem waterfill_level_scale {m : ℕ} (Δ : Fin m → ℝ) (c r : ℝ) (hc : c ≠ 0)
    (hroot : ∑ j, share 1 (Δ j) r = 1) :
    ∑ j, share 1 (c * Δ j) (c * r) = 1 := by
  rw [Finset.sum_congr rfl (fun j _ => share_scale_inv c (Δ j) r hc)]
  exact hroot



/-- Для `c = 1` и `1 − r/Δ ≥ 0` квота равна квадрату: `share 1 Δ r = (1 − r/Δ)²`. -/
theorem share_one_of_nonneg (Δ r : ℝ) (h : 0 ≤ 1 - r / Δ) :
    share 1 Δ r = (1 - r / Δ) ^ 2 := by
  unfold share
  rw [max_eq_right h]
  norm_num

/-- Частный случай `Δ = 1`. -/
theorem share_one_one_r (r : ℝ) (h : 0 ≤ 1 - r) : share 1 1 r = (1 - r) ^ 2 := by
  rw [share_one_of_nonneg 1 r (by simpa using h)]
  norm_num

/-- Значение квоты при `Δ = 1`, `r = 1 − 1/√2` равно `1/2`. -/
theorem share_one_one_sqrt :
    share 1 (1 : ℝ) (1 - 1 / Real.sqrt 2) = 1 / 2 := by
  have hp : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [share_one_one_r _ (by linarith)]
  rw [show 1 - (1 - 1 / Real.sqrt 2) = 1 / Real.sqrt 2 by ring, div_pow, one_pow, hsq2]

/-- **Контрпример к мультидоменной монотонности КВОТЫ.** Две стоимости растут
    поточечно (`(1,1) → (1,2)`), уровень водонапорения растёт (`1 − 1/√2 → 2/5`),
    но квота первого домена **падает** (`1/2 → 9/25`). `waterfill_quota_mono` требует,
    чтобы менялась ОДНА стоимость; при росте нескольких квота немонотонна. -/
theorem waterfill_quota_not_mono_two :
    ∃ (Δ Δ' : Fin 2 → ℝ) (r r' : ℝ),
      (∀ j, 0 < Δ j) ∧ (∀ j, 0 < Δ' j) ∧ (∀ j, Δ j ≤ Δ' j) ∧
      (∑ j, share 1 (Δ j) r = 1) ∧ (∑ j, share 1 (Δ' j) r' = 1) ∧
      share 1 (Δ' 0) r' < share 1 (Δ 0) r := by
  refine ⟨fun _ => (1 : ℝ), fun j => if j = 0 then (1 : ℝ) else 2,
      1 - 1 / Real.sqrt 2, 2 / 5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; norm_num
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · simp only [Fin.sum_univ_two, share_one_one_sqrt]
    norm_num
  · have h0 : share 1 (1 : ℝ) (2 / 5) = 9 / 25 := by
      rw [share_one_one_r _ (by norm_num)]; norm_num
    have h1 : share 1 (2 : ℝ) (2 / 5) = 16 / 25 := by
      rw [share_one_of_nonneg 2 (2 / 5) (by norm_num)]; norm_num
    have hne : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [Fin.sum_univ_two, hne, ↓reduceIte, h0, h1]
    norm_num
  · rw [show ((fun j : Fin 2 => if j = 0 then (1 : ℝ) else 2) 0) = 1 by simp,
      show ((fun _ : Fin 2 => (1 : ℝ)) 0) = 1 by rfl, share_one_one_sqrt]
    have h0 : share 1 (1 : ℝ) (2 / 5) = 9 / 25 := by
      rw [share_one_one_r _ (by norm_num)]; norm_num
    rw [h0]; norm_num

end Hagi.Unified.RepairShareOpt
