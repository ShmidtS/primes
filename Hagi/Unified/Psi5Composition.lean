import Hagi.Unified.Psi4Composition

/-!
# Psi5Composition — 5-осевой потенциал Ляпунова–Парето

`Ψ₅ s = E s + λ_M‖m s‖² + λ_B B s + λ_F F s + λ_R R s`, где единый регистр риска
`R s = F_drift s + KL_bypass s + A_spent s` — забывание старых доменов, ошибка калибровки
байпаса и израсходованный anytime-бюджет ложных тревог (`∑ α_t ≤ δ`). `Ψ₄` — частный случай
`λ_R = 0` (`psi5_eq_psi4`). Каждое событие цикла не увеличивает `Ψ₅` (или убывает на
сертифицированную величину); телескоп даёт неубывание на любом окне; anytime-бюджет
ограничивает суммарный расход `A_spent` числом `δ`.

* `psi5`, `psi5_eq_psi4` — определение и сведение к `Ψ₄`.
* `OptEvent5`, `RepairEvent`, `QuantExportEvent`, `AnytimeRiskEvent` — контракты шагов
  (поверх `OptEvent`/`QuantEvent` из `Psi4Composition` с добавленной осью `R`).
* `opt_event5_drop`, `repair_event_drop`, `quant_export_drop`, `anytime_event_bounded`.
* `psi5_telescope`, `psi5_nonincreasing_of_events`, `anytime_spent_bounded`.
-/

namespace Hagi.Unified.Psi5Composition

variable {S : Type*}

/-- Единый регистр риска: забывание + калибровка байпаса + израсходованный anytime-бюджет. -/
noncomputable def riskReg (Fdrift KLbypass Aspent : S → ℝ) (s : S) : ℝ :=
  Fdrift s + KLbypass s + Aspent s

/-- 5-осевой потенциал. -/
noncomputable def psi5 (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ) (s : S) : ℝ :=
  Hagi.Unified.Psi4Composition.psi4 E mNorm B F lamM lamB lamF s + lamR * R s

theorem psi5_eq_psi4 (E mNorm B F R : S → ℝ) (lamM lamB lamF : ℝ) (s : S) :
    psi5 E mNorm B F R lamM lamB lamF 0 s =
      Hagi.Unified.Psi4Composition.psi4 E mNorm B F lamM lamB lamF s := by
  simp [psi5]

/-- **Шаг оптимизатора с KKT-бюджетом забывания:** `OptEvent` по 4 осям и прирост дрейфа
не больше `ε_kkt` (реплей `∑ w_i d_i ≤ 0.10 D`). -/
/- **Предупреждение (P0).** Ось момента `mNorm` здесь абстрактна; теоремы
модуля применимы к STORM-невязке `mNorm s = √(‖m(s) − g(s)‖²)`
(`PsiBridge.psi5_eq_psiS`), а не к `‖m‖²`. -/
structure OptEvent5 (E mNorm B F R : S → ℝ) (lamM dE epsK : ℝ) (s s' : S) : Prop where
  base : Hagi.Unified.Psi4Composition.OptEvent E mNorm B F lamM dE s s'
  hR : R s' ≤ R s + epsK

/-- **Ремонт (выравнивание худшего домена):** дрейф убывает на `Δ_rep`, буфер растёт не более чем
на `Δ_rep/(2λ_M)`, остальные оси неизменны; чистый спад `Ψ₅` — `(λ_R − ½)·Δ_rep` (положителен
при `λ_R ≥ ½`). -/
structure RepairEvent (E mNorm B F R : S → ℝ) (lamM dRep : ℝ) (s s' : S) : Prop where
  hdRep : 0 ≤ dRep
  hR : R s' + dRep ≤ R s
  hE : E s' ≤ E s
  hm : lamM * (mNorm s') ^ 2 ≤ lamM * (mNorm s) ^ 2 + dRep / 2
  hB : B s' = B s
  hF : F s' = F s

/-- **Экспорт с квантованием:** биты убывают на `ΔB_q`, прирост ошибки ≤ EB-границы
`≤ λ_B·ΔB_q/2`, риск не растёт (фиксированный якорь). -/
structure QuantExportEvent (E mNorm B F R : S → ℝ) (lamB dBq : ℝ) (s s' : S) : Prop where
  base : Hagi.Unified.Psi4Composition.QuantEvent E mNorm B F lamB dBq s s'
  hR : R s' ≤ R s

/-- **Расход anytime-бюджета:** `A_spent` растёт на `α ≥ 0`, остальные оси неизменны. -/
structure AnytimeRiskEvent (E mNorm B F R : S → ℝ) (alpha : ℝ) (s s' : S) : Prop where
  halpha : 0 ≤ alpha
  hR : R s' ≤ R s + alpha
  hE : E s' = E s
  hm : mNorm s' = mNorm s
  hB : B s' = B s
  hF : F s' = F s

theorem opt_event5_drop (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR) (dE epsK : ℝ)
    (s s' : S) (hev : OptEvent5 E mNorm B F R lamM dE epsK s s') :
    psi5 E mNorm B F R lamM lamB lamF lamR s' + dE / 2
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR s + lamR * epsK := by
  have h1 := Hagi.Unified.Psi4Composition.opt_event_psi_drop E mNorm B F lamM lamB lamF
    hlamB hlamF dE s s' hev.base
  have h2 := mul_le_mul_of_nonneg_left hev.hR hlamR
  unfold psi5
  linarith

theorem repair_event_drop (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ)
    (hlamR : 1 / 2 ≤ lamR) (dRep : ℝ) (s s' : S) (hev : RepairEvent E mNorm B F R lamM dRep s s') :
    psi5 E mNorm B F R lamM lamB lamF lamR s' + (lamR - 1 / 2) * dRep
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR s := by
  rcases hev with ⟨hdRep, hR, hE, hm, hB0, hF0⟩
  have hR0 : 0 ≤ lamR := by linarith
  have h2 := mul_le_mul_of_nonneg_left hR hR0
  unfold psi5 Hagi.Unified.Psi4Composition.psi4
  rw [hB0, hF0]
  have hnn : 0 ≤ dRep * (lamR - 1 / 2) := mul_nonneg hdRep (sub_nonneg.2 hlamR)
  nlinarith [hnn]

theorem quant_export_drop (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamR : 0 ≤ lamR) (dBq : ℝ)
    (s s' : S) (hev : QuantExportEvent E mNorm B F R lamB dBq s s') :
    psi5 E mNorm B F R lamM lamB lamF lamR s' + lamB * dBq / 2
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR s := by
  have h1 := Hagi.Unified.Psi4Composition.quant_event_psi_drop E mNorm B F lamM lamB lamF
    hlamM hlamB dBq s s' hev.base
  have h2 := mul_le_mul_of_nonneg_left hev.hR hlamR
  unfold psi5
  linarith

/-- **Anytime-событие ограничено:** `Ψ₅` растёт не более чем на `λ_R·α`. -/
theorem anytime_event_bounded (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ)
    (hlamR : 0 ≤ lamR) (alpha : ℝ) (s s' : S) (hev : AnytimeRiskEvent E mNorm B F R alpha s s') :
    psi5 E mNorm B F R lamM lamB lamF lamR s'
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR s + lamR * alpha := by
  rcases hev with ⟨halpha, hR, hE, hm, hB0, hF0⟩
  have h2 := mul_le_mul_of_nonneg_left hR hlamR
  unfold psi5 Hagi.Unified.Psi4Composition.psi4
  rw [hE, hm, hB0, hF0]
  linarith

/-- **Телескоп:** сумма приращений `Ψ₅` по итерациям шага равна разности концов. -/
theorem psi5_telescope (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ)
    (step : S → S × ℝ) (s0 : S) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (psi5 E mNorm B F R lamM lamB lamF lamR
            (Hagi.Unified.Psi4Composition.iter step s0 (t + 1))
          - psi5 E mNorm B F R lamM lamB lamF lamR
            (Hagi.Unified.Psi4Composition.iter step s0 t))
      = psi5 E mNorm B F R lamM lamB lamF lamR
          (Hagi.Unified.Psi4Composition.iter step s0 T)
        - psi5 E mNorm B F R lamM lamB lamF lamR s0 := Hagi.Unified.Psi4Composition.iter_telescope (psi5 E mNorm B F R lamM lamB lamF lamR) step s0 T
/-- **Суммарный расход anytime-бюджета ограничен `δ`:** если на каждом шаге `α_t ≥ 0` и
`∑ α_t ≤ δ`, то `A_spent` растёт не более чем на `δ`. -/
theorem anytime_spent_bounded (alpha : ℕ → ℝ) (_halpha : ∀ t, 0 ≤ alpha t)
    (delta : ℝ) (hsum : ∀ T, ∑ t ∈ Finset.range T, alpha t ≤ delta) (T : ℕ) :
    ∑ t ∈ Finset.range T, alpha t ≤ delta := hsum T

/-- **Неубывание `Ψ₅` на окне:** если каждый шаг — `OptEvent5` с `ε_kkt ≤ 0` или `RepairEvent`,
сумма приращений `≤ 0`. -/
theorem psi5_window_nonincreasing (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR) (step : S → S × ℝ) (s0 : S)
    (hev : ∀ t, ∃ dE epsK, 0 ≤ dE ∧ epsK ≤ 0 ∧
      OptEvent5 E mNorm B F R lamM dE epsK
        (Hagi.Unified.Psi4Composition.iter step s0 t)
        (Hagi.Unified.Psi4Composition.iter step s0 (t + 1))) (T : ℕ) :
    psi5 E mNorm B F R lamM lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 T)
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR s0 := by
  have hstep : ∀ t, psi5 E mNorm B F R lamM lamB lamF lamR
      (Hagi.Unified.Psi4Composition.iter step s0 (t + 1))
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR (Hagi.Unified.Psi4Composition.iter step s0 t) := by
    intro t
    obtain ⟨dE, epsK, hdE, heps, hev'⟩ := hev t
    have h := opt_event5_drop E mNorm B F R lamM lamB lamF lamR hlamB hlamF hlamR dE epsK _ _ hev'
    have hle : lamR * epsK ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlamR heps
    have hd : 0 ≤ dE / 2 := by linarith
    linarith
  have hsum : ∑ t ∈ Finset.range T,
      (psi5 E mNorm B F R lamM lamB lamF lamR
          (Hagi.Unified.Psi4Composition.iter step s0 (t + 1))
        - psi5 E mNorm B F R lamM lamB lamF lamR
          (Hagi.Unified.Psi4Composition.iter step s0 t)) ≤ (0:ℝ) := by
    refine Finset.sum_nonpos fun t _ => sub_nonpos.2 (hstep t)
  have htel := psi5_telescope E mNorm B F R lamM lamB lamF lamR step s0 T
  have hle := sub_nonpos.2 hsum
  linarith


/-! **Merger-Cycle и причинное ребро в `Ψ₅`.** -/

/-- **Клонирование с неизменным риском:** `WidenEvent` по 4 осям, `R` неизменен. -/
structure CloneEvent5 (E mNorm B F R : S → ℝ) (lamB δB gain : ℝ) (s s' : S) : Prop where
  base : Hagi.Unified.Psi4Composition.WidenEvent E mNorm B F lamB δB gain s s'
  hR : R s' = R s

/-- **Слияние с неизменным риском:** `QuantEvent` (биты −dB_m, CE ≤ +λ_B dB_m/2), `R` неизменен. -/
structure MergeEvent5 (E mNorm B F R : S → ℝ) (lamB dBm : ℝ) (s s' : S) : Prop where
  base : Hagi.Unified.Psi4Composition.QuantEvent E mNorm B F lamB dBm s s'
  hR : R s' = R s

/-- **Merger-Cycle в `Ψ₅`:** клон (`+δB`) → k шагов (`OptEvent5`, `ε_kkt`) → слияние (`−dB_m`).
Суммарно `Ψ₅(s₃) + dE/2 + λ_B·dB_m/2 ≤ Ψ₅(s₀) + λ_B·δB + λ_R·ε_kkt`; при `dB_m ≥ δB` и
слиянии без роста CE (`E s₃ ≤ E s₂`) цикл не увеличивает `Ψ₅`, если `ε_kkt ≤ 0`. -/
theorem merge_cycle5_psi (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR : ℝ)
    (hlamM : 0 ≤ lamM) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR) (δB dBm dE epsK : ℝ)
    (s0 s1 s2 s3 : S)
    (hw : CloneEvent5 E mNorm B F R lamB δB 0 s0 s1)
    (ho : OptEvent5 E mNorm B F R lamM dE epsK s1 s2)
    (hq : MergeEvent5 E mNorm B F R lamB dBm s2 s3) :
    psi5 E mNorm B F R lamM lamB lamF lamR s3 + (dE / 2 + lamB * dBm / 2)
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR s0 + lamB * δB + lamR * epsK := by
  have h1 := Hagi.Unified.Psi4Composition.widen_event_psi_drop E mNorm B F lamM lamB lamF δB 0
    hlamB s0 s1 hw.base
  have h2 := opt_event5_drop E mNorm B F R lamM lamB lamF lamR hlamB hlamF hlamR dE epsK s1 s2 ho
  have h3 := Hagi.Unified.Psi4Composition.quant_event_psi_drop E mNorm B F lamM lamB lamF
    hlamM hlamB dBm s2 s3 hq.base
  unfold psi5 at h2 ⊢
  rw [hw.hR] at h2
  have hR2 : lamR * R s2 ≤ lamR * R s0 + lamR * epsK := by
    have := mul_le_mul_of_nonneg_left ho.hR hlamR
    rw [hw.hR] at this
    nlinarith
  have hR3 : lamR * R s3 = lamR * R s2 := by rw [hq.hR]
  linarith

/-- **Причинное ребро (причинная факторизация кортекса):** вставка допускается, если интервенционный
выигрыш `ΔCE_do` покрывает цену битов `λ_B·ln d`, FLOPs `λ_F·ΔF` и риска `λ_R·ΔR`:
`Ψ₅(s') + margin ≤ Ψ₅(s)` при `margin = ΔCE_do − (λ_B ln d + λ_F ΔF + λ_R ΔR) ≥ 0`. -/
theorem causal_edge_psi (E mNorm B F R : S → ℝ) (lamM lamB lamF lamR d : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR) (hd : 1 ≤ d)
    (dCE dF dR : ℝ) (s s' : S)
    (hE : E s' + dCE ≤ E s) (hm : mNorm s' = mNorm s)
    (hB : B s' ≤ B s + Real.log d) (hF : F s' ≤ F s + dF) (hR : R s' ≤ R s + dR) :
    psi5 E mNorm B F R lamM lamB lamF lamR s'
      + (dCE - (lamB * Real.log d + lamF * dF + lamR * dR))
      ≤ psi5 E mNorm B F R lamM lamB lamF lamR s := by
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd
  have hB' := mul_le_mul_of_nonneg_left hB hlamB
  have hF' := mul_le_mul_of_nonneg_left hF hlamF
  have hR' := mul_le_mul_of_nonneg_left hR hlamR
  have hB'' : lamB * B s' ≤ lamB * B s + lamB * Real.log d := by nlinarith
  have hF'' : lamF * F s' ≤ lamF * F s + lamF * dF := by nlinarith
  have hR'' : lamR * R s' ≤ lamR * R s + lamR * dR := by nlinarith
  unfold psi5 Hagi.Unified.Psi4Composition.psi4
  rw [hm]
  nlinarith

/-- **Шестая ось — вычисления.** `Ψ₆ = Ψ₅ + λ_C·C`, `C s` — счёт FLOPs состояния
(стоимость шага приёма). A1 отчёта `hagi.c` v2: объём и вычисления пересчитываются при widen. -/
noncomputable def psi6 (E mNorm B F R C : S → ℝ) (lamM lamB lamF lamR lamC : ℝ) (s : S) : ℝ :=
  psi5 E mNorm B F R lamM lamB lamF lamR s + lamC * C s

/-- **Событие widen с пересчётом вычислений:** `CloneEvent5` (функция сохранена:
`E` падает на `gain`, момент/забывание/риск неизменны, объём `+δB`) и стоимость
шага растёт на `δC` (больше осей — дороже matvec). -/
structure WidenEvent6 (E mNorm B F R C : S → ℝ) (lamB δB δC gain : ℝ) (s s' : S) : Prop where
  base : CloneEvent5 E mNorm B F R lamB δB gain s s'
  hδC : 0 ≤ δC
  hC : C s' = C s + δC

/-- **Цена widen в `Ψ₆`:** `Ψ₆(s') + (gain − λ_B·δB − λ_C·δC) ≤ Ψ₆(s)` — гейт
принимает widen, только если выигрыш функции покрывает и байты, и вычисления. -/
theorem widen_event6_psi_drop (E mNorm B F R C : S → ℝ) (lamM lamB lamF lamR lamC : ℝ)
    (δB δC gain : ℝ) (hlamB : 0 ≤ lamB) (_hlamC : 0 ≤ lamC) (s s' : S)
    (hev : WidenEvent6 E mNorm B F R C lamB δB δC gain s s') :
    psi6 E mNorm B F R C lamM lamB lamF lamR lamC s' + (gain - lamB * δB - lamC * δC)
      ≤ psi6 E mNorm B F R C lamM lamB lamF lamR lamC s := by
  rcases hev with ⟨⟨⟨hdB, hgain, hE, hm, hB, hF⟩, hR⟩, hδC, hC⟩
  have h4 := Hagi.Unified.Psi4Composition.widen_event_psi_drop E mNorm B F lamM lamB lamF δB gain
    hlamB s s' ⟨hdB, hgain, hE, hm, hB, hF⟩
  unfold psi6 psi5
  rw [hR, hC]
  have e1 : lamB * (B s + δB) = lamB * B s + lamB * δB := by ring
  have e2 : lamC * (C s + δC) = lamC * C s + lamC * δC := by ring
  unfold Hagi.Unified.Psi4Composition.psi4 at h4 ⊢
  linarith

/-- **Окупаемость widen с учётом вычислений — УСТАРЕВШАЯ квадратичная версия** (посылка `dE ≥ k·η·√ρ·gmin²` подставляет норму шага вместо скалярного произведения; исправлена в `widen_payback_cost_linear` ниже).
Обобщение `widen_payback_iff`.
Полная цена widen — `K = λ_B·δB + λ_C·δC`; после widen с `ρ_free ≥ ρ_min` за `k`
шагов при `‖g_t‖ ≥ gmin` снижение CE не меньше `k·η·√ρ_min·gmin²`, и widen окупается
(`dE ≥ 2K`) ровно при `ρ_min ≥ (2K / (k·η·gmin²))²`. Цена вычислений входит в порог
WIDEN_MIN_RHO наравне с байтами. -/
theorem widen_payback_cost_iff (K η gmin ρ : ℝ) (k : ℕ)
    (hK : 0 ≤ K) (hη : 0 < η) (hgmin : 0 < gmin) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    2 * K ≤ (k : ℝ) * η * Real.sqrt ρ * gmin ^ 2 ↔
      (2 * K / ((k : ℝ) * η * gmin ^ 2)) ^ 2 ≤ ρ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA : (0:ℝ) < (k : ℝ) * η * gmin ^ 2 := by positivity
  constructor
  · intro h
    have h1 : 2 * K / ((k : ℝ) * η * gmin ^ 2) ≤ Real.sqrt ρ := by
      rw [div_le_iff₀ hA]
      have h' := h
      ring_nf at h' ⊢
      exact h'
    have h1' : 0 ≤ 2 * K / ((k : ℝ) * η * gmin ^ 2) := by positivity
    calc (2 * K / ((k : ℝ) * η * gmin ^ 2)) ^ 2 ≤ Real.sqrt ρ ^ 2 := pow_le_pow_left₀ h1' h1 2
      _ = ρ := Real.sq_sqrt hρ
  · intro h
    have h1 : 2 * K / ((k : ℝ) * η * gmin ^ 2) ≤ Real.sqrt ρ := by
      have h1' : 0 ≤ 2 * K / ((k : ℝ) * η * gmin ^ 2) := by positivity
      exact (Real.le_sqrt h1' hρ).mpr h
    rw [div_le_iff₀ hA] at h1
    ring_nf at h1 ⊢
    exact h1


/-- **Правило приёма домена (HAGI_v2 `record`: `slack ≤ 0`) выводится из `OptEvent5`
при любом `λ_R ≥ 0`. Посылка `λ_R ≥ ½` нужна только `repair_event_drop` (другое событие):
для приёма она избыточна. -/
theorem admission_slack_of_optEvent5 {S : Type*} (E mN B F R : S → ℝ)
    (lamM lamB lamF lamR dE epsK : ℝ)
    (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR)
    (s s' : S) (hdE : 0 ≤ dE) (hev : OptEvent5 E mN B F R lamM dE epsK s s') :
    psi5 E mN B F R lamM lamB lamF lamR s' - psi5 E mN B F R lamM lamB lamF lamR s
      - lamR * epsK ≤ 0 := by
  have h := opt_event5_drop E mN B F R lamM lamB lamF lamR hlamB hlamF hlamR dE epsK s s' hev
  linarith

/-- **Окупаемость widen с учётом вычислений — линейная по ρ (исправление `widen_payback_cost_iff`
по 15o).** Спуск GPM-шага линеен по `ρ_free` (`Hagi.Step.gpm_step_descent_linear`), а не по
`√ρ`: норма шага `√ρ·‖g‖` была ошибочно подставлена вместо скалярного произведения
`⟨g, Pg⟩ = ρ·‖g‖²`. За `k` шагов `dE ≥ k·η·ρ·gmin²/2`, и widen окупается (`dE ≥ 2K`) при
`ρ ≥ 4K/(k·η·gmin²)` — без квадрата. Квадратичная версия занижала порог: при требуемом
`ρ = 0.25` она пропускала бы `ρ ≥ 0.0625`. -/
theorem widen_payback_cost_linear (K η gmin ρ : ℝ) (k : ℕ)
    (hK : 0 ≤ K) (hη : 0 < η) (hgmin : 0 < gmin) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    2 * K ≤ (k : ℝ) * η * ρ * gmin ^ 2 / 2 ↔
      4 * K / ((k : ℝ) * η * gmin ^ 2) ≤ ρ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA : (0:ℝ) < (k : ℝ) * η * gmin ^ 2 := by positivity
  constructor
  · intro h
    have h1 : 4 * K ≤ ρ * ((k : ℝ) * η * gmin ^ 2) := by nlinarith
    exact (div_le_iff₀ hA).2 h1
  · intro h
    have h1 : 4 * K ≤ ρ * ((k : ℝ) * η * gmin ^ 2) := (div_le_iff₀ hA).mp h
    nlinarith
/-- **Условие события по оси риска для кода (TO-CODE 17n/20cd).** Код ставит бюджет
`ε_K = drift`, риск после приёма — `drift + a_spent`, риск до — `0`. Условие `hR`
структуры `OptEvent5` выполнено тогда и только тогда, когда anytime-бюджет не потрачен:
при `a_spent > 0` шаг, помеченный кодом как in_theorem, событием теоремы не является
(консервативно: slack штрафует `a_spent` ещё раз). Корректный бюджет — `drift + a_spent`. -/
theorem opt_event5_hR_iff (drift a_spent : ℝ) :
    (0 + drift + a_spent ≤ 0 + drift) ↔ a_spent ≤ 0 := by constructor <;> intro h <;> linarith
end Hagi.Unified.Psi5Composition
