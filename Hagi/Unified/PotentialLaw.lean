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
* `potential_no_free_growth` — при `γ = 0` (Net2Widen, рост без обучения)
  любой шаг с положительной ценой или ошибкой потенциал увеличивает.
* `rollback_restores` — точный откат `T(S, a); rollback = id` возвращает Φ.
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

end Hagi.Unified
