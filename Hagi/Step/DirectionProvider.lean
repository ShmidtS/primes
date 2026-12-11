/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Hagi.Step.Muon
import Hagi.Step.SafeQPStep
import Hagi.Step.SignSGD
/-!
# Контракт поставщика направления

Оптимизаторы этого слоя сертифицируют разные свойства НАПРАВЛЕНИЯ,
которое предлагают. Обзор слоя: по-настоящему общая форма — не решатель,
а три предиката сертификата над отображением состояние→направление —
согласованность со спуском, оценка нормы и допустимость, — и каждый
оптимизатор честно утверждает своё подмножество. `DirectionProvider` —
это паттерн CEModel, применённый к направлениям: ОДНО поле данных
(`dir`), никаких фальшиво-истинных полей-доказательств; доказательные
обязательства живут в определениях `DirectionCertificate.*` в форме
гипотез, а каждый мост ниже — теорема о том, что существующее
SSOT-определение удовлетворяет сертификатам, которые оно может честно
утверждать.

## Числовая спецификация SafeQP (невязки ККТ)

Замороженная `safeqp_trust_region` принимает зазор по доменам
`−ε ≤ ⟪g, d⟫` как АБСТРАКТНУЮ гипотезу. Этот модуль заменяет «положим
зазор» ПРОВЕРЯЕМЫМ числовым сертификатом выхода решателя: для QP с
доверительной областью (минимизировать `½‖d‖² + ⟪g,d⟫` при `‖d‖² ≤ Δ`,
множитель `λ ≥ 0`) три невязки ККТ

* `kktStationarity g d λ = ‖g + λ • d‖`,
* `kktComplementarity d λ Δ = |λ · (‖d‖² − Δ)|`,
* `kktPrimalResidual d Δ = max 0 (‖d‖² − Δ)|

суть явные ℝ-значные функции пары ВЫХОДА `(d, λ)`; любая процедура,
дающая малые невязки, проходит теоремы ниже. При `ε = 0` оценка спуска
вырождается в точное утверждение `⟪g, d⟫ ≤ −λΔ ≤ 0`, так что анализ
невязок не пуст.

Статус `Classical.choice`: здесь ничего не вводит и не удаляет оператор
выбора. Замороженные леммы SafeQP его никогда не использовали; вхождения
`Classical.choice` в других местах репозитория (выбор программы по
индексу в `Cert.StepGen`, индекс свидетеля в
`Contracts.TruncatedSVDTail`) остаются там, где существование
действительно нужно, — документировано, не тронуто.

## Честный реестр (что соединено мостом, а что нет)

Соединено мостом (теоремы делегирования, названы существующие леммы
SSOT):

1. антиградиент — `negGradient_isDescent` (точный спуск);
2. Muon (спектральный мост) — `muonProvider_hasNormBound`, делегирует
   `muon_step_bound` при гипотезе сжатия `∀ z, ‖P z‖ ≤ ‖z‖` (Muon
   сертифицирует оценку нормы, а НЕ спуск — честно только это);
3. SignSGD — `signProvider_isDescent`, делегирует `sign_inner_nonneg` на
   носителе `EuclideanSpace ℝ k`;
4. SafeQP/ККТ — `kkt_descent_bound` (⟹ `isEpsDescent`),
   `kkt_margin_bound` и `kkt_radius_bound` питают
   `safeqp_kkt_trust_region`, которая делегирует замороженной
   `safeqp_trust_region` с зазором, выведенным из невязок:
   `ΛΔ + ε(1 + ‖d‖)`.

Не соединено мостом (транши, с причинами):

- `Model.CEModel` / `Model.CEDescent` семейство: сертифицирует ШАГ
  (`safeStep_descent` по loss), а не отображение направления; его поле
  согласованности `A(θ)` — скалярный квадрат нормы без выставленного поля
  градиента. Мосту нужно новое определение остаточного градиента — новая
  математика, а не делегирование.
- MinNorm/MGDA: такого модуля в репозитории нет; роль
  многокритериальности уже несётся зазорами по доменам семейства SafeQP.
  Соединять нечего.
- Итерации Ньютона–Шульца: сертифицируют скалярную спектральную динамику,
  а не контракт состояние→направление.

Размеры шага (`safeqpEtaMax` `CEModel` безопасный шаг) — SSOT стороны
шага; этот контракт намеренно охватывает только сторону направления
(KISS: унифицировать форму сертификата, а не решатели).
-/

set_option relaxedAutoImplicit false

namespace Hagi.Step

open Real InnerProductSpace

variable {S : Type} {D : Type} [NormedAddCommGroup D]

/-! ## Контракт -/

/-- Контракт поставщика направления: отображение направления, индексированное состоянием. Только
данные — доказательные обязательства живут в предикатах `DirectionCertificate.*`, так что ни один
оптимизатор не вынужден иметь фальшиво-истинные поля. -/
structure DirectionProvider (S D : Type) [NormedAddCommGroup D] where
  /-- Направление, которое оптимизатор предлагает в состоянии. -/
  dir : S → D

/- Certificate predicates for a direction provider: each optimizer
claims the subset it can honestly prove. -/
namespace DirectionCertificate

variable [InnerProductSpace ℝ D]

/-- Сертификат точного спуска: направление никогда не выравнивается положительно с
полем градиента. -/
def isDescent (grad : S → D) (p : DirectionProvider S D) : Prop :=
  ∀ s, ⟪grad s, p.dir s⟫_ℝ ≤ 0

/-- Сертификат приближённого спуска: согласованность ограничена величиной
`tol s · (1 + ‖p.dir s‖)` — форма невязки
ККТ (точный спуск — экземпляр `tol = 0`). -/
def isEpsDescent (grad : S → D) (tol : S → ℝ)
    (p : DirectionProvider S D) : Prop :=
  ∀ s, ⟪grad s, p.dir s⟫_ℝ ≤ tol s * (1 + ‖p.dir s‖)

/-- Сертификат оценки нормы: норма направления ограничена оценкой, индексированной
состоянием. -/
def hasNormBound (bound : S → ℝ) (p : DirectionProvider S D) : Prop :=
  ∀ s, ‖p.dir s‖ ≤ bound s

/-- Сертификат допустимости: направление удовлетворяет предикату допустимости,
индексированному состоянием. -/
def isFeasible (feas : S → D → Prop) (p : DirectionProvider S D) :
    Prop := ∀ s, feas s (p.dir s)

end DirectionCertificate

open DirectionCertificate

/-! ## Мост 1: антиградиент -/

variable [InnerProductSpace ℝ D]

/-- Поставщик направления градиентного спуска: `dir s = −grad s`. -/
def negGradientProvider (grad : S → D) : DirectionProvider S D where
  dir s := -grad s

/-- Антиградиент — точное направление
спуска: `⟪g, −g⟫ = −‖g‖² ≤ 0`. -/
theorem negGradient_isDescent (grad : S → D) :
    isDescent grad (negGradientProvider (S := S) grad) := by
  intro s
  simp only [negGradientProvider, inner_neg_right,
    real_inner_self_eq_norm_sq]
  linarith [sq_nonneg (‖grad s‖)]

/-! ## Мост 2: Muon (спектральный мост) -/

variable {W : Type} [NormedAddCommGroup W]

/-- Поставщик направления Muon:
`dir g = muonDir P g = P g` (предобусловленный
градиент; состояние ЕСТЬ вектор градиента/параметров). -/
def muonProvider (P : W → W) : DirectionProvider W W where
  dir g := muonDir P g

/-- Muon сертифицирует ОЦЕНКУ НОРМЫ (не
спуск): при сжатии `∀ z, ‖P z‖ ≤ ‖z‖`
выполнено `‖muonDir P g‖ ≤ ‖g‖` — делегирует `muon_step_bound`. -/
theorem muonProvider_hasNormBound (P : W → W)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) :
    hasNormBound (fun g => ‖g‖) (muonProvider P) := fun _ =>
  muon_step_bound P _ hP

/-! ## Мост 3: SignSGD -/

variable {k : Type} [Fintype k]

/-- Поставщик знакового направления на `EuclideanSpace ℝ k`: `dir g = −sign g`
(знаковый шаг спуска; сжатый градиент берётся
с минусом, чтобы указывать под гору). -/
noncomputable def signProvider : DirectionProvider (EuclideanSpace ℝ k) (EuclideanSpace ℝ k) where
  dir g := -(WithLp.equiv 2 (k → ℝ)).symm
    (fun i => SignSGD.sgn1 ((WithLp.equiv 2 (k → ℝ)) g i))

/-- Знаковое направление — точное направление спуска: `⟪g, −sign g⟫ = −Σ |gᵢ| ≤ 0` —
делегирует `sign_inner_nonneg` (сжатие по знаку никогда не переворачивает сторону
спуска). -/
theorem signProvider_isDescent (g : EuclideanSpace ℝ k) :
    ⟪g, (signProvider (k := k)).dir g⟫_ℝ ≤ 0 := by
  have hsplit : ⟪g, (signProvider (k := k)).dir g⟫_ℝ
      = -∑ i, SignSGD.sgn1 ((WithLp.equiv 2 (k → ℝ)) g i)
          * ((WithLp.equiv 2 (k → ℝ)) g i) := by
    simp only [signProvider, inner_neg_right, PiLp.inner_apply]
    simp
  obtain ⟨_, hnn⟩ := SignSGD.sign_inner_nonneg
    (fun i => (WithLp.equiv 2 (k → ℝ)) g i)
  rw [hsplit]
  linarith

/-! ## Мост 4: SafeQP — числовая спецификация ККТ -/

section KKT

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Невязка стационарности ККТ для выхода решателя `(d, λ)` в QP с доверительной
областью: `‖g + λ • d‖`. -/
noncomputable def kktStationarity (g d : E) (lam : ℝ) : ℝ :=
  ‖g + lam • d‖

/-- Невязка дополнительности ККТ: `|λ · (‖d‖² − Δ)|`. -/
noncomputable def kktComplementarity (d : E) (lam delta : ℝ) : ℝ :=
  |lam * (‖d‖ ^ 2 - delta)|

/-- Нарушение прямой допустимости ККТ: `max 0 (‖d‖² − Δ)`. -/
noncomputable def kktPrimalResidual (d : E) (delta : ℝ) : ℝ :=
  max 0 (‖d‖ ^ 2 - delta)

/-- Числовая оценка спуска: малые невязки стационарности и дополнительности
сертифицируют антисогласованность `⟪g, d⟫ ≤ ε (1 + ‖d‖)`. При `ε = 0` это точное
утверждение `⟪g, d⟫ ≤ −λΔ ≤ 0`. -/
theorem kkt_descent_bound (g d : E) (lam delta eps : ℝ)
    (_hlam : 0 ≤ lam) (hdelta : 0 ≤ delta)
    (hstat : kktStationarity g d lam ≤ eps)
    (hcomp : kktComplementarity d lam delta ≤ eps) :
    ⟪g, d⟫_ℝ ≤ eps * (‖d‖ + 1) := by
  have hcs : |⟪g + lam • d, d⟫_ℝ| ≤ ‖g + lam • d‖ * ‖d‖ :=
    abs_real_inner_le_norm (g + lam • d) d
  have hsplit : ⟪g + lam • d, d⟫_ℝ = ⟪g, d⟫_ℝ + lam * ‖d‖ ^ 2 := by
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have h1 : ⟪g, d⟫_ℝ + lam * ‖d‖ ^ 2 ≤ ‖g + lam • d‖ * ‖d‖ := by
    rw [← hsplit]
    have hboth := abs_le.mp hcs
    linarith [hboth.2]
  have h4 : ‖g + lam • d‖ * ‖d‖ ≤ eps * ‖d‖ :=
    mul_le_mul_of_nonneg_right hstat (norm_nonneg _)
  have hneg : -eps ≤ lam * (‖d‖ ^ 2 - delta) := neg_le_of_abs_le hcomp
  have hlamdelta : 0 ≤ lam * delta := mul_nonneg _hlam hdelta
  have hsplit2 : lam * ‖d‖ ^ 2
      = lam * (‖d‖ ^ 2 - delta) + lam * delta := by ring
  calc ⟪g, d⟫_ℝ
      = ⟪g, d⟫_ℝ + lam * ‖d‖ ^ 2 - lam * ‖d‖ ^ 2 := by ring
    _ ≤ ‖g + lam • d‖ * ‖d‖ - lam * ‖d‖ ^ 2 := by linarith
    _ ≤ eps * ‖d‖ - lam * ‖d‖ ^ 2 := by linarith
    _ = eps * ‖d‖ - lam * (‖d‖ ^ 2 - delta) - lam * delta := by ring
    _ ≤ eps * ‖d‖ + eps - lam * delta := by linarith
    _ ≤ eps * ‖d‖ + eps := by linarith
    _ = eps * (‖d‖ + 1) := by ring

/-- Числовая оценка зазора: при дополнительном ограничении множителя `λ ≤ Λ` малые
невязки стационарности и дополнительности сертифицируют нижний зазор
`−(ε (1 + ‖d‖) + ΛΔ) ≤ ⟪g, d⟫` — в точности форма `hfeas` замороженной
`safeqp_trust_region`. -/
theorem kkt_margin_bound (g d : E) (lam Lam delta eps : ℝ)
    (_hlam : 0 ≤ lam) (hlamL : lam ≤ Lam) (hdelta : 0 ≤ delta)
    (hstat : kktStationarity g d lam ≤ eps)
    (hcomp : kktComplementarity d lam delta ≤ eps) :
    -(eps * (‖d‖ + 1) + Lam * delta) ≤ ⟪g, d⟫_ℝ := by
  have hcs : |⟪g + lam • d, d⟫_ℝ| ≤ ‖g + lam • d‖ * ‖d‖ :=
    abs_real_inner_le_norm (g + lam • d) d
  have hsplit : ⟪g + lam • d, d⟫_ℝ = ⟪g, d⟫_ℝ + lam * ‖d‖ ^ 2 := by
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have hboth := abs_le.mp hcs
  have h4 : ‖g + lam • d‖ * ‖d‖ ≤ eps * ‖d‖ :=
    mul_le_mul_of_nonneg_right hstat (norm_nonneg _)
  have hpos : lam * (‖d‖ ^ 2 - delta) ≤ eps :=
    le_trans (le_abs_self _) hcomp
  have hbnd : lam * ‖d‖ ^ 2 ≤ eps + Lam * delta := by
    have hmono : lam * delta ≤ Lam * delta :=
      mul_le_mul_of_nonneg_right hlamL hdelta
    have hsplit2 : lam * ‖d‖ ^ 2
        = lam * (‖d‖ ^ 2 - delta) + lam * delta := by ring
    linarith
  have hstep1 : ⟪g, d⟫_ℝ ≥ -(eps * ‖d‖) - lam * ‖d‖ ^ 2 := by
    have h5 : -(‖g + lam • d‖ * ‖d‖) ≥ -(eps * ‖d‖) := by
      have hn := neg_le_neg h4
      linarith
    linarith
  linarith

omit [InnerProductSpace ℝ E] in
/-- Числовая оценка радиуса: малое нарушение прямой допустимости сертифицирует радиус
доверия `‖d‖² ≤ Δ + ε` — вход `hrad` замороженной `safeqp_trust_region` с точностью до
арифметики бюджета. -/
theorem kkt_radius_bound (d : E) (delta eps : ℝ)
    (hprim : kktPrimalResidual d delta ≤ eps) :
    ‖d‖ ^ 2 ≤ delta + eps := by
  simp only [kktPrimalResidual] at hprim
  obtain ⟨_, h⟩ := max_le_iff.mp hprim
  linarith

/-- Мост SafeQP: выход решателя `(d, λ)` с невязками ККТ не более `ε`, множителем,
ограниченным `Λ`, и радиусом доверия `Δ`, выбранным так, чтобы сертифицированный
радиус влезал в бюджет зазора, удовлетворяет сертификату замороженной
`safeqp_trust_region` с зазором, выведенным из невязок: `ΛΔ + ε (1 + ‖d‖)`. Это
заменяет абстрактную гипотезу о зазоре
проверкой числового выхода — оператор выбора не
участвует. -/
theorem safeqp_kkt_trust_region (g d : E) (lam Lam delta eps L dL : ℝ)
    (hL : 0 < L)
    (hlam : 0 ≤ lam) (hlamL : lam ≤ Lam) (hdelta : 0 ≤ delta)
    (hstat : kktStationarity g d lam ≤ eps)
    (hcomp : kktComplementarity d lam delta ≤ eps)
    (hprim : kktPrimalResidual d delta ≤ eps)
    (h_emp_smooth : dL ≤ -⟪g, d⟫_ℝ + L * ‖d‖ ^ 2 / 2)
    (hradbudget : delta + eps
      ≤ 2 * (Lam * delta + eps + eps * ‖d‖) / L) :
    dL ≤ 2 * (Lam * delta + eps + eps * ‖d‖) := by
  have hfeas : -(Lam * delta + eps + eps * ‖d‖) ≤ ⟪g, d⟫_ℝ := by
    have := kkt_margin_bound g d lam Lam delta eps hlam hlamL hdelta
      hstat hcomp
    linarith
  have hrad : ‖d‖ ^ 2
      ≤ 2 * (Lam * delta + eps + eps * ‖d‖) / L := by
    have hr := kkt_radius_bound d delta eps hprim
    linarith
  exact safeqp_trust_region ⟪g, d⟫_ℝ
    (Lam * delta + eps + eps * ‖d‖) L ‖d‖ dL hfeas hL h_emp_smooth hrad

end KKT

end Hagi.Step
