/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore

/-!
# Динамика роутинга: odds-храповик softmax, свидетель дедлока

Точное алгебраическое ядро блокировки роутера и её режима отказа.

1. `softDef_odds` — ТОЧНОЕ обновление отношения шансов softmax при
   произвольном сдвиге скоров: a⁺j/a⁺k = (aj/ak)·exp(Δsj − Δsk).
2. `odds_ratchet` — локальная блокировка за один шаг: сдвиг скоров,
   пропорциональный самой строке внимания (Δs = c·a, c > 0), строго увеличивает
   шанс ключа с большим вниманием против ключа с меньшим. Один шаг, точно;
   НЕТ утверждения о глобальном или итерируемом росте.
3. `ratchet_advantage_step` / `ratchet_advantage_mono` — точное
   тождество V-шага на `Fin d → ℝ`: при обновлении значения на ключ
   v⁺j = vj − η·aj·δ преимущество Aj = −⟪δ, vj − y⟫ обновляется как
   A⁺j = Aj + η·aj·‖δ‖² ≥ Aj: каждый посещаемый ключ набирает преимущество.
4. `deadlock_witness` — ОТРИЦАТЕЛЬНЫЙ свидетель на 3 ключах в точных
   рациональных числах: полезный ключ несёт внимание ровно ε = 1/10,
   поэтому норма его вклада в градиент запроса ≤ ε·M — полезные, но
   игнорируемые ключи обучают запрос медленно (дедлок, от которого
   защищает оценка анти-блокировки в
   `Hagi.Autonomy.HedgeSurvivor.ewNorm_survivor_lower`).

Поиск ссылок: существующей формализации обновления шансов softmax или
храповика внимания ни в этом репозитории, ни в закреплённом снимке Mathlib
(56a005855ea17e0b0958f73ec801ae140b0a1679) нет; конструкции —
элементарная алгебра упорядоченного поля + `Real.exp`.
-/

set_option relaxedAutoImplicit false

open Hagi.Prelude

namespace Hagi.Model.Routing

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-! ## Точное обновление отношения шансов -/

/-- Обновление шансов softmax при произвольном сдвиге скоров `ds`:
ТОЧНО, без приближения первого порядка —
`a⁺j / a⁺k = (aj / ak) · exp (ds j - ds k)`. -/
theorem softDef_odds (s ds : κ → ℝ) (j k : κ) :
    softDef (fun x => s x + ds x) j / softDef (fun x => s x + ds x) k
      = (softDef s j / softDef s k) * Real.exp (ds j - ds k) := by
  have hZ : 0 < ∑ b, Real.exp (s b + ds b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ' : 0 < ∑ b, Real.exp (s b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold softDef
  show (Real.exp (s j + ds j) / ∑ b, Real.exp (s b + ds b))
      / (Real.exp (s k + ds k) / ∑ b, Real.exp (s b + ds b)) = _
  have hZne : (∑ b, Real.exp (s b + ds b)) ≠ 0 := hZ.ne'
  have hZne' : (∑ b, Real.exp (s b)) ≠ 0 := hZ'.ne'
  have e1 : (Real.exp (s j + ds j) / ∑ b, Real.exp (s b + ds b))
      / (Real.exp (s k + ds k) / ∑ b, Real.exp (s b + ds b))
      = Real.exp (s j + ds j) / Real.exp (s k + ds k) := by
    field_simp
  have e2 : (Real.exp (s j) / ∑ b, Real.exp (s b))
      / (Real.exp (s k) / ∑ b, Real.exp (s b))
      = Real.exp (s j) / Real.exp (s k) := by
    field_simp
  rw [e1, e2, ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add]
  congr 1
  ring

/-! ## Локальный храповик (в форме шансов) -/

/-- Локальный храповик ЗА ОДИН ШАГ, точно: если сдвиг скоров
пропорционален самой строке внимания (Δs = c·a, a = `softDef s`,
c > 0), то шанс ключа с большим вниманием против ключа
с меньшим вниманием строго возрастает (мультипликативный множитель
`exp (c * (a j - a k)) > 1`). Только один шаг — утверждение о глобальном
или итерируемом росте не делается. -/
theorem odds_ratchet (s : κ → ℝ) (c : ℝ) (hc : 0 < c) (j k : κ)
    (hjk : softDef s k < softDef s j) :
    softDef s j / softDef s k
      < softDef (fun x => s x + c * softDef s x) j
        / softDef (fun x => s x + c * softDef s x) k := by
  have hexp : (1:ℝ)
      < Real.exp (c * softDef s j - c * softDef s k) := by
    rw [Real.one_lt_exp_iff]
    nlinarith [mul_pos hc (show 0 < softDef s j - softDef s k by linarith)]
  have hpos : 0 < softDef s j / softDef s k :=
    div_pos (softDef_pos s j) (softDef_pos s k)
  conv_rhs => rw [softDef_odds s (fun x => c * softDef s x) j k]
  exact lt_mul_of_one_lt_right hpos hexp

/-! ## Точное тождество преимущества V-шага (ядро значения храповика) -/

variable {d : ℕ}

/-- Обновление значения на ключ: ключ `j` получает градиент `a j • δ`
(`grad_v = a·δ`, здесь берётся как определение
V-шага). -/
noncomputable def vstep (v : κ → Fin d → ℝ) (a : κ → ℝ) (eta : ℝ)
    (delta : Fin d → ℝ) (j : κ) : Fin d → ℝ :=
  fun i => v j i - eta * a j * delta i

/-- Преимущество ключа `j` для ошибки предсказания `δ` и цели `y`:
`A j = -∑ i, δ i * (v j i - y i)` (скалярное произведение в виде
явной суммы). -/
noncomputable def adv (v : κ → Fin d → ℝ) (delta y : Fin d → ℝ)
    (j : κ) : ℝ := -(∑ i, delta i * (v j i - y i))

omit [Fintype κ] [Nonempty κ] in
/-- ТОЧНОЕ тождество храповика: после V-шага с темпом η
преимущество каждого ключа обновляется как
`A⁺j = Aj + η * a j * ‖δ‖²` (`‖δ‖²` — как явная сумма
квадратов). -/
theorem ratchet_advantage_step (v : κ → Fin d → ℝ) (a : κ → ℝ)
    (eta : ℝ) (delta y : Fin d → ℝ) (j : κ) :
    adv (vstep v a eta delta) delta y j
      = adv v delta y j + eta * a j * (∑ i, delta i * delta i) := by
  have hexpand : ∑ i, delta i * ((v j i - eta * a j * delta i) - y i)
      = (∑ i, delta i * (v j i - y i))
        - eta * a j * (∑ i, delta i * delta i) := by
    have h : ∀ i, delta i * ((v j i - eta * a j * delta i) - y i)
        = delta i * (v j i - y i) - eta * a j * (delta i * delta i) :=
      fun i => by ring
    calc ∑ i, delta i * ((v j i - eta * a j * delta i) - y i)
        = ∑ i, (delta i * (v j i - y i)
            - eta * a j * (delta i * delta i)) :=
          Finset.sum_congr rfl (fun x _ => h x)
      _ = (∑ i, delta i * (v j i - y i))
          - eta * a j * (∑ i, delta i * delta i) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
  unfold adv vstep
  rw [hexpand]
  ring

omit [Fintype κ] [Nonempty κ] in
/-- Монотонная форма: при `η ≥ 0` и неотрицательном внимании
преимущество ключа никогда не убывает под V-шагом — половина
храповика на уровне значений (половина на уровне скоров —
`odds_ratchet`). -/
theorem ratchet_advantage_mono (v : κ → Fin d → ℝ) (a : κ → ℝ)
    (eta : ℝ) (delta y : Fin d → ℝ) (j : κ)
    (heta : 0 ≤ eta) (hnn : 0 ≤ a j) :
    adv v delta y j ≤ adv (vstep v a eta delta) delta y j := by
  rw [ratchet_advantage_step v a eta delta y j]
  have hsq : 0 ≤ ∑ i, delta i * delta i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (delta i)
  linarith [mul_nonneg (mul_nonneg heta hnn) hsq]

/-! ## Свидетель дедлока: точный рациональный softmax -/

/-- Скоры, реализующие строку внимания `[1/10, 9/20, 9/20]` на
`Fin 3`: `s = log a`, поэтому `softDef s = a` точно (`exp ∘ log`
сокращается). -/
noncomputable def dwScores : Fin 3 → ℝ :=
  ![Real.log (1/10), Real.log (9/20), Real.log (9/20)]

theorem dw_att0 : softDef dwScores 0 = 1 / 10 := by
  unfold softDef dwScores
  norm_num [Fin.sum_univ_three, Real.exp_log]

theorem dw_att1 : softDef dwScores 1 = 9 / 20 := by
  unfold softDef dwScores
  norm_num [Fin.sum_univ_three, Real.exp_log]

/-- DEADLOCK WITNESS (negative). Key 0 is the
useful key (advantage scale `M`), but its attention is exactly
ε = 1/10. The query-gradient contribution of key 0 — the
term `a j • (A j • k j)` — has norm at most ε·M whenever every key
coordinate is bounded by 1: however large the advantage, the query
learns from this key at speed at most ε·M. (A per-coordinate /√d
rescaling is absorbed by the coordinate bound `|k0 i| ≤ 1`.) -/
theorem deadlock_witness (M : ℝ) (hM : 0 ≤ M) (A0 : ℝ) (hA0 : |A0| ≤ M)
    (k0 : Fin d → ℝ) (hk0 : ∀ i, |k0 i| ≤ 1) :
    ‖(fun i => softDef dwScores 0 * (A0 * k0 i))‖ ≤ (1/10) * M := by
  have hnn : (0:ℝ) ≤ (1/10) * M := by positivity
  have hle : ∀ i, |softDef dwScores 0 * (A0 * k0 i)| ≤ (1/10) * M := by
    intro i
    rw [dw_att0, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10)]
    have h2 : |A0| * |k0 i| ≤ M * 1 :=
      mul_le_mul hA0 (hk0 i) (abs_nonneg _) hM
    nlinarith
  exact pi_norm_le_iff_of_nonneg hnn |>.2 fun i => by
    simpa [Real.norm_eq_abs] using hle i

end Hagi.Model.Routing
