/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic

/-!
# ForgetCore: гейты забывания, вынесенные ниже контрактов

`forget`, `forgetGate` и их арифметика — чистая математика над векторами CE старых доменов, без
обращения к `Probability`/`GatePipeline`. Вынесено из `Hagi/Learning/ContinualForgetting.lean`, чтобы
`Unified/Rollback` (слой `6`) мог пользоваться `forget`, а `Learning` (слой `4`) перестал тянуть
`Contracts` (слой `7`). Тяжёлые теоремы (мост к концентрации, якоря) остаются в `Learning`.

Соответствие `unified.py`: `FORGET_TOL = 0` (любой прирост CE старого домена блокирует приём) и
`WORST_TOL = 0.25` (ремонт до наихудшего).
-/

open Finset

namespace Hagi.Cert.ForgetCore

/-- Забывание домена `i`: прирост CE старого домена после приёма (пост − пре). -/
def forget (pre post : Fin n → ℝ) (i : Fin n) : ℝ := post i - pre i
/-- Гейт забывания с допуском `tol`: на всех старых доменах прирост ≤ tol. -/
def forgetGate (pre post : Fin n → ℝ) (tol : ℝ) : Prop := ∀ i, forget pre post i ≤ tol
/-- `FORGET_TOL = 0` строг: гейт ⇔ ни один домен не подорожал. -/
theorem forgetGate_zero_iff (pre post : Fin n → ℝ) :
    forgetGate pre post 0 ↔ ∀ i, post i ≤ pre i := by
  unfold forgetGate forget
  constructor
  · intro h i; linarith [h i]
  · intro h i; linarith [h i]
/-- `FORGET_TOL = 0` влечёт любой неотрицательный допуск (в частности `WORST_TOL`). -/
theorem forgetGate_zero_imp (pre post : Fin n → ℝ) (tol : ℝ) (htol : 0 ≤ tol) :
    forgetGate pre post 0 → forgetGate pre post tol := by
  intro h i
  exact (h i).trans (by linarith)
/-- Допуск на наихудшем домене ограничивает среднее забывание тем же `tol`. -/
theorem forgetGate_imp_mean_le (pre post : Fin n → ℝ) (tol : ℝ) (hn : 0 < n)
    (h : forgetGate pre post tol) :
    (∑ i, forget pre post i) / n ≤ tol := by
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  calc ∑ i, forget pre post i ≤ ∑ _i : Fin n, tol := Finset.sum_le_sum fun i _ => h i
    _ = tol * n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, Fintype.card_fin]

/-- **Допуск с затуханием по накопленному вреду:** при уже накопленном вреде `S`
шаговый допуск равен `τ₀·(1 − S/B)` — убывает до нуля при приближении к бюджету `B`. -/
noncomputable def forgetTolDecay (τ₀ B S : ℝ) : ℝ := τ₀ * (1 - S / B)
/-- **Бюджет суммарного забывания.** Если вред каждого принятого приёма неотрицателен
и не превосходит затухающего допуска, а стартовый допуск `τ₀` не больше бюджета `B`,
то накопленный вред `S k` никогда не превышает `B` — при любом числе приёмов.
(Постоянный допуск, как в `forgetGate`, такой гарантии не даёт: `m·τ₀` растёт.) -/
theorem spent_le_budget {S h : ℕ → ℝ} {τ₀ B : ℝ} (hS0 : S 0 = 0)
    (hstep : ∀ k, S (k + 1) = S k + h k)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ forgetTolDecay τ₀ B (S k))
    (hB : 0 < B) (hτB : τ₀ ≤ B) : ∀ k, 0 ≤ S k ∧ S k ≤ B := by
  intro k
  induction k with
  | zero => rw [hS0]; exact ⟨le_refl 0, hB.le⟩
  | succ k ih =>
    obtain ⟨h0, hBk⟩ := ih
    obtain ⟨h0k, hle⟩ := hh k
    have hcoef : 0 ≤ 1 - τ₀ / B := by
      rw [sub_nonneg, div_le_one hB]; exact hτB
    have hmul : S k * (1 - τ₀ / B) ≤ B * (1 - τ₀ / B) :=
      mul_le_mul_of_nonneg_right hBk hcoef
    have hdec : forgetTolDecay τ₀ B (S k) = τ₀ - τ₀ * S k / B := by
      unfold forgetTolDecay; ring
    rw [hdec] at hle
    have hnext : S (k + 1) ≤ B := by
      rw [hstep]
      have hsplit : τ₀ * S k / B = S k * (τ₀ / B) := by field_simp
      rw [hsplit] at hle
      have hid : S k + (τ₀ - S k * (τ₀ / B)) = S k * (1 - τ₀ / B) + τ₀ := by ring
      have hidB : B * (1 - τ₀ / B) + τ₀ = B := by field_simp; ring
      calc S k + h k ≤ S k + (τ₀ - S k * (τ₀ / B)) := by linarith
        _ = S k * (1 - τ₀ / B) + τ₀ := hid
        _ ≤ B * (1 - τ₀ / B) + τ₀ := by linarith
        _ = B := hidB
    exact ⟨by rw [hstep]; linarith, hnext⟩
/-- **Постоянный допуск не ограничивает сумму:** при вреде ровно `τ₀` на приём
накопленный вред равен `m·τ₀` и растёт неограниченно. -/
theorem constant_tol_unbounded {S h : ℕ → ℝ} {τ₀ : ℝ}
    (hS0 : S 0 = 0) (hstep : ∀ k, S (k + 1) = S k + h k) (hh : ∀ k, h k = τ₀) (m : ℕ) :
    S m = m * τ₀ := by
  induction m with
  | zero => simp [hS0]
  | succ m ih => rw [hstep, hh, ih]; push_cast; ring

/-- **Бюджет с шумовым радиусом.** Если гейт принимает приём `k`, когда измеренный вред
не превосходит затухающего допуска **плюс радиус шума** `r k ≥ 0` (правило кода:
`harm − radius − τ·(1 − S/B) ≤ 0`), то накопленный вред не превышает бюджет
плюс сумму израсходованных радиусов: `S k ≤ B + Σ_{j<k} r j`. Без вычитания радиуса
гарантия была бы `S k ≤ B` (`spent_le_budget`). -/
theorem spent_le_budget_with_radius {S h r : ℕ → ℝ} {τ B : ℝ} (hS0 : S 0 = 0)
    (hstep : ∀ k, S (k + 1) = S k + h k)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ forgetTolDecay τ B (S k) + r k) (hr : ∀ k, 0 ≤ r k)
    (hB : 0 < B) (hτ : 0 ≤ τ) (hτB : τ ≤ B) : ∀ k, 0 ≤ S k ∧ S k ≤ B + ∑ j ∈ Finset.range k, r j := by
  intro k
  induction k with
  | zero => rw [hS0]; exact ⟨le_refl 0, by simp; exact hB.le⟩
  | succ k ih =>
    obtain ⟨h0, hBk⟩ := ih
    obtain ⟨h0k, hle⟩ := hh k
    have hcoef : 0 ≤ 1 - τ / B := by rw [sub_nonneg, div_le_one hB]; exact hτB
    have hdec : forgetTolDecay τ B (S k) = τ - τ * S k / B := by unfold forgetTolDecay; ring
    rw [hdec] at hle
    have hsplit : τ * S k / B = S k * (τ / B) := by field_simp
    rw [hsplit] at hle
    have hid : S k + (τ - S k * (τ / B) + r k) = S k * (1 - τ / B) + τ + r k := by ring
    have e1 : B * (1 - τ / B) = B - τ := by
      have hBne : B ≠ 0 := ne_of_gt hB
      field_simp
    have hid3 : (B + ∑ j ∈ Finset.range k, r j) * (1 - τ / B) + τ + r k
        = B + (∑ j ∈ Finset.range k, r j) * (1 - τ / B) + r k := by
      rw [add_mul]
      linear_combination e1
    have hmul : S k * (1 - τ / B) ≤ (B + ∑ j ∈ Finset.range k, r j) * (1 - τ / B) :=
      mul_le_mul_of_nonneg_right hBk hcoef
    have hsum : ∑ j ∈ Finset.range (k + 1), r j = ∑ j ∈ Finset.range k, r j + r k := by
      rw [Finset.sum_range_succ]
    have hR : 0 ≤ ∑ j ∈ Finset.range k, r j := Finset.sum_nonneg (fun j _ => hr j)
    have hnext : S (k + 1) ≤ B + ∑ j ∈ Finset.range (k + 1), r j := by
      rw [hsum]; rw [← add_assoc]
      calc S (k + 1) = S k + h k := hstep k
        _ ≤ S k + (τ - S k * (τ / B) + r k) := by linarith
        _ = S k * (1 - τ / B) + τ + r k := hid
        _ ≤ (B + ∑ j ∈ Finset.range k, r j) * (1 - τ / B) + τ + r k := by linarith
        _ = B + (∑ j ∈ Finset.range k, r j) * (1 - τ / B) + r k := hid3
        _ ≤ B + ∑ j ∈ Finset.range k, r j + r k := by
            have h1 : 1 - τ / B ≤ 1 := by
              have : 0 ≤ τ / B := div_nonneg hτ hB.le
              linarith
            have hle1 : (∑ j ∈ Finset.range k, r j) * (1 - τ / B) ≤ ∑ j ∈ Finset.range k, r j :=
              (mul_le_mul_of_nonneg_left h1 hR).trans_eq (mul_one _)
            convert add_le_add_right (add_le_add (le_refl B) hle1) (r k) using 1 <;> ring
    exact ⟨by rw [hstep]; linarith, hnext⟩

/-- **Критерий обмена «новые против старых» (по доказанным границам).** Пусть смесь
данных имеет долю новых `w_n ≥ 0` и долю старых `w_o ≥ 0` (`w_n + w_o = 1`), средняя CE
на новых изменилась на `−g` (выигрыш `g`), на старых — на `+h` (вред `h`). Тогда CE смеси
изменилась на `w_o·h − w_n·g`. Если доказаны нижняя граница выигрыша `g ≥ g_lo` и верхняя
граница вреда `h ≤ h_hi` и `w_n·g_lo > w_o·h_hi`, то смесь улучшилась не меньше чем на
`w_n·g_lo − w_o·h_hi > 0`. Жёсткое вето якоря (`h ≤ tol`) — частный случай при
`w_o·h_hi ≥ w_n·g_lo`; правило заменяет его взвешенным критерием с теми же радиусами. -/
theorem accept_tradeoff_sound (w_n w_o g h g_lo h_hi : ℝ)
    (hwn : 0 ≤ w_n) (hwo : 0 ≤ w_o) (hg : g_lo ≤ g) (hh : h ≤ h_hi) (hpos : 0 < w_n * g_lo - w_o * h_hi) :
    0 < w_n * g - w_o * h := by
  have h1 : w_n * g_lo ≤ w_n * g := mul_le_mul_of_nonneg_left hg hwn
  have h2 : w_o * h ≤ w_o * h_hi := mul_le_mul_of_nonneg_left hh hwo
  linarith

/-- **Смешанный шаг ограничивает вред старым:** если шаг сертифицирован на смеси целей
`(1−w)·L_new + w·L_old` с убыванием не меньше `D` (по батчу смеси), то вред старым
`O₁ − O₀` не превышает `((1−w)/w)·(выигрыш новых) − D/w`. При `w = 1/2` вред не больше
выигрыша; при `w = 4/5` — не больше четверти выигрыша. Среднее по батчу: худший
старый домен этим не ограничен — его контролирует якорный гейт. -/
theorem mixed_step_bounds_harm (w n₀ n₁ o₀ o₁ D : ℝ) (hw0 : 0 < w) (_hw1 : w ≤ 1)
    (hstep : D ≤ (1 - w) * (n₀ - n₁) + w * (o₀ - o₁)) :
    o₁ - o₀ ≤ ((1 - w) / w) * (n₀ - n₁) - D / w := by
  have hw : w ≠ 0 := ne_of_gt hw0
  have h : w * (o₁ - o₀) ≤ (1 - w) * (n₀ - n₁) - D := by linarith
  have e1 : ((1 - w) / w) * (n₀ - n₁) * w = (1 - w) * (n₀ - n₁) := by field_simp
  have e2 : (D / w) * w = D := by field_simp
  have e : ((1 - w) / w) * (n₀ - n₁) - D / w = (((1 - w) * (n₀ - n₁)) - D) / w := by
    field_simp
    <;>
  rw [e, le_div_iff₀ hw0]
  nlinarith


/-- **Перенос с батча на якорную сетку.** Средний сдвиг CE по батчу старых окон
домена равен `m_b` и не выше `h_b` (сертификат по батчу); сдвиг CE на любом окне
`u` якорной сетки того же домена отличается от `m_b` не более чем на `ρ`
(равномерность блока по входу). Тогда средний сдвиг по всей сетке не выше
`h_b + ρ`. Без посылки о `ρ` перенос не следует. -/
theorem batch_to_grid_transfer {U : Type*} [Fintype U] [Nonempty U]
    (s : U → ℝ) (m_b h_b ρ : ℝ)
    (hb : m_b ≤ h_b) (hρ : ∀ u, |s u - m_b| ≤ ρ) :
    (∑ u, s u) / Fintype.card U ≤ h_b + ρ := by
  have hcard : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos_iff.2 inferInstance
  have key : (∑ u, s u) / Fintype.card U ≤ m_b + ρ := by
    have h1 : ∀ u ∈ (univ : Finset U), s u ≤ (fun _ : U => m_b + ρ) u := fun u _ => by
      have := (abs_le.1 (hρ u)).2; linarith
    have h2 : (∑ u ∈ (univ : Finset U), s u)
        ≤ ∑ u ∈ (univ : Finset U), (fun _ : U => m_b + ρ) u := Finset.sum_le_sum h1
    have h3 : (∑ u ∈ (univ : Finset U), (fun _ : U => m_b + ρ) u)
        = (Fintype.card U : ℝ) * (m_b + ρ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : (∑ u, s u) / (Fintype.card U : ℝ) ≤ m_b + ρ :=
      (div_le_iff₀ hcard).2 (by nlinarith [h2, h3])
    exact h4
  linarith

/-- **Смесь в прогреве + равномерность ⇒ вред по якорной сетке ограничен. -/
theorem mixed_step_grid_harm (U : Type*) [Fintype U] [Nonempty U]
    (w n₀ n₁ o₀ o₁ D : ℝ) (s : U → ℝ) (m_b ρ : ℝ)
    (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hstep : D ≤ (1 - w) * (n₀ - n₁) + w * (o₀ - o₁))
    (hb : o₁ - o₀ = m_b) (hρ : ∀ u, |s u - m_b| ≤ ρ) :
    (∑ u, s u) / Fintype.card U
      ≤ ((1 - w) / w) * (n₀ - n₁) - D / w + ρ := by
  have h := mixed_step_bounds_harm w n₀ n₁ o₀ o₁ D hw0 hw1 hstep
  have hb' : o₁ - o₀ ≤ ((1 - w) / w) * (n₀ - n₁) - D / w := h
  have hb2 : m_b ≤ ((1 - w) / w) * (n₀ - n₁) - D / w := hb ▸ hb'
  have hgrid := batch_to_grid_transfer s m_b _ ρ hb2 hρ
  exact hgrid



end Hagi.Cert.ForgetCore