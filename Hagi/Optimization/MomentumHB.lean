import Mathlib.Tactic
import Hagi.Math.Foundations.QuadEta
import Hagi.Math.Foundations.Jury
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MomentumHB — heavy-ball momentum на квадратике

Согласно литературе (Kidambi et al. 2018;
Bollapragada–Chen–Ward 2024), детерминированный heavy-ball на
сильно-выпуклой квадратике достигает линейной скорости с фактором
√κ-ускорения: ошибка вдоль координаты подчиняется двумерной
рекурренте с характеристическим многочленом
λ² − (1+β−µη)·λ + β = 0.

Формализуем ЧЕСТНО: определение шага, точное рекуррентное
тождество ошибки (координатно), и спектральное условие |λ|<1
обоих корней (условие устойчивости) — без claims о полном
ускорении (требует автокорреляционной структуры). Спектральные и
траекторные результаты ниже — на скалярной моде и её L²-сборке
по конечному ортонормированному базису.
-/

namespace Hagi.Optimization.MomentumHB

variable {k : Type*} [Fintype k]

/-- Heavy-ball состояние: ошибка e = w − a (координатно). -/
noncomputable def hbErr (_a e v : k → ℝ) (eta _beta : ℝ) : k → ℝ :=
  fun i => e i + v i - eta * e i

/-- Heavy-ball скорость наследует: v' = β·v − η·e. -/
def hbVel (v e : k → ℝ) (eta beta : ℝ) : k → ℝ :=
  fun i => beta * v i - eta * e i

/-- КЛЮЧЕВОЕ точное тождество пары (e', v') через линейный
оператор: e_{t+1} = (1−η)·e_t + v_t, v_{t+1} = β·v_t − η·e_t.
(На квадратичной цели градиент = e, шаг w ← w − η·e.) -/
theorem hb_pair_recurrence (a e v : k → ℝ) (eta beta : ℝ) :
    hbErr a e v eta beta = fun i => (1 - eta) * e i + v i := by
  funext i
  unfold hbErr
  ring

/-- Устойчивость heavy-ball (УПРОЩЁННАЯ модель): характеристический многочлен
λ² − (1+β−η)·λ + β. Для точной пары `hb_pair_recurrence` свободный член
равен `β + η(1−β)` (`hb_pair_second_order`). Оба корня по модулю < 1 ⇔ 0 ≤ β < 1 и
0 < η < (1−β)²... классическое условие 0 < η < (1+β)/µ·... для
µ=1: 0 < η < (1−β)²/(4β)·... Доказываем ДОСТАТОЧНОЕ условие
0 ≤ β < 1, 0 < η, η ≤ (1−β)²  ⇒  |λᵢ| < 1 через критерий
Юрьева (|trace| < 1 + det, det = β < 1, |1+β−η| < 1+β). -/
theorem hb_stability (eta beta : ℝ) (hβ0 : 0 ≤ beta) (hβ1 : beta < 1)
    (hη0 : 0 < eta) (hη : eta ≤ 1 - beta) :
    |1 + beta - eta| < 1 + beta ∧ beta < 1 := by
  constructor
  · -- 1+β−η < 1+β ⟺ η > 0; 1+β−η > −(1+β) ⟺ 2β+2 > η
    have h1 : 1 + beta - eta < 1 + beta := by linarith
    have h2 : -(1 + beta) < 1 + beta - eta := by linarith
    have := abs_lt.mpr ⟨h2, h1⟩
    exact this
  · exact hβ1

section Lyapunov

variable {k : Type*} [Fintype k]

/-- **Точные условия Жюри для пары heavy-ball** (свободный член `c = β + η(1−β)`,
след `t = 1 + β − η`): при `0 < η < 1`, `0 ≤ β < 1` выполнено `|c| < 1` и
`|t| < 1 + c` — критерий `jury_two` (Dynamics) даёт `|λᵢ| < 1` обоих корней
характеристического многочлена ТОЧНОЙ пары `hb_pair_second_order`, без
дополнительного ограничения `η ≤ 1 − β` из достаточного `hb_stability`. -/
theorem hb_pair_jury (eta beta : ℝ) (hη0 : 0 < eta) (hη1 : eta < 1)
    (hβ0 : 0 ≤ beta) (hβ1 : beta < 1) :
    |beta + eta * (1 - beta)| < 1 ∧ |1 + beta - eta| < 1 + (beta + eta * (1 - beta)) := by
  have hc0 : 0 < beta + eta * (1 - beta) := by nlinarith
  have hc1 : beta + eta * (1 - beta) < 1 := by nlinarith
  have ht1 : 1 + beta - eta < 1 + (beta + eta * (1 - beta)) := by nlinarith
  have ht2 : -(1 + (beta + eta * (1 - beta))) < 1 + beta - eta := by nlinarith
  exact ⟨abs_lt.mpr ⟨by linarith, hc1⟩, abs_lt.mpr ⟨ht2, ht1⟩⟩


/-- Квадратичная функция Ляпунова heavy-ball (Кройт-инвариант):
V_t = η·(η+1−β)/(2)·e_t² + ... канонический выбор
V(e,v) = e² − (1+β)·e·v... Используем честную квадратичную
форму V = a·e² + b·e·v + c·v² с матрицей, для которой
V_{t+1} = ρ·V_t ПОСТУЛАТ ЛИШЬ НА СТАЦИОНАРНОЙ паре... Не
постулируем: доказываем ТОЛЬКО частный случай v₀ = 0 и
одномерный носитель, где рекуррента точна. Одномерный случай:
e_{t+1} = (1−η)e_t + v_t; v_{t+1} = βv_t − ηe_t. Комбинируем:
e_{t+2} − (1+β−η)e_{t+1} + (β + η(1−β))e_t = 0 — характеристическое
тождество (`hb_pair_second_order`); свободный член `β + η(1−β)`, а НЕ `β`
(матрица пары имеет det = β(1−η) + η). Форма с `β` ниже — УСЛОВНАЯ по `hv`. -/
theorem hb_char_eq_1d (e0 e1 e2 : ℝ) (eta beta : ℝ)
    (hv : e2 = (1 + beta - eta) * e1 - beta * e0) :
    e2 - (1 + beta - eta) * e1 + beta * e0 = 0 := by
  rw [hv]
  ring


/-! ### Функция Ляпунова heavy-ball

V(e,v) = ‖e‖² + ‖v‖² на векторном носителе; один шаг пары
(e', v') = ((1−η)e + v, βv − ηe). Честная глобальная оценка
(без предположений об автокорреляции): перекрёстные члены
ограничиваются неравенством (a+b)² ≤ 2a² + 2b², что даёт
квадратичную форму-мажоранту с факторами 2((1−η)²+η²) по e
и 2(1+β²) по v. Это ЛЯПУНОВ-ИНВАРИАНТНОСТЬ МАЖОРАНТЫ:
V' ≤ c_max·V при c_max = max(2((1−η)²+η²), 2(1+β²)).
Сжатие V' ≤ ρV с ρ<1 требует спектральной структуры
(см. `hb_stability`, `hb_rate_critical`); корни точной пары по модулю < 1
ДОКАЗАНЫ (`hb_pair_jury`, `hb_pair_complex_root_normSq`, `hb_pair_real_root_abs_lt_one`
при `0 < η < 1`, `0 ≤ β < 1`), покоординатное тождество — `hb_pair_second_order_vec`;
сама метрика сжатия для векторного носителя
не построена. Численный факт (Map ≠ Territory): ОДНОШАГОВОГО сжатия
`Aᵀ P A ⪯ ρ P`, ρ < 1, в любой фиксированной метрике P не существует при
вещественных корнях (например, η = 0.6, β = 0.9: инфимум 1.014 при ρ = 0.96);
гарантировано лишь нестрогое убывание и сжатие за K шагов. Честность важнее
красоты claim'а. -/

/-- Поэлементная мажоранта Ляпунова: (a+b)² ≤ 2a² + 2b². -/
theorem hb_lyap_elementwise (a b : ℝ) :
    (a + b)^2 ≤ 2*a^2 + 2*b^2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Векторная функция Ляпунова heavy-ball. -/
def hbLyapunov (e v : k → ℝ) : ℝ := ∑ i, e i ^ 2 + ∑ i, v i ^ 2

/-- ЧЕСТНАЯ оценка Ляпунова после одного шага: V(e',v') ≤
2((1−η)²+η²)·‖e‖² + 2(1+β²)·‖v‖². Перекрёстные члены
убраны через hb_lyap_elementwise; следствие — рост V не
быстрее фактора c_max (инвариантность мажоранты, НЕ сжатие;
сжатие см. спектральный блок Canonical). -/
theorem hb_lyapunov_step_bound (e v : k → ℝ) (eta beta : ℝ) :
    hbLyapunov (fun i => (1-eta)*e i + v i) (fun i => beta*v i - eta*e i)
      ≤ (2*(1-eta)^2 + 2*eta^2) * (∑ i, e i ^ 2)
        + (2 + 2*beta^2) * (∑ i, v i ^ 2) := by
  unfold hbLyapunov
  have hsum : ∀ i : k, ((1-eta)*e i + v i)^2 + (beta*v i - eta*e i)^2
      ≤ (2*(1-eta)^2 + 2*eta^2) * e i ^ 2 + (2 + 2*beta^2) * v i ^ 2 := by
    intro i
    have h1 := hb_lyap_elementwise ((1-eta)*e i) (v i)
    have h2 := hb_lyap_elementwise (eta*e i) (-beta*v i)
    have hneg : (beta*v i - eta*e i)^2 = (-beta*v i + eta*e i)^2 := by ring
    rw [hneg]
    nlinarith [h1, h2]
  calc (∑ i, (fun i => (1-eta)*e i + v i) i ^ 2
        + ∑ i, (fun i => beta*v i - eta*e i) i ^ 2)
      = ∑ i, ((fun i => (1-eta)*e i + v i) i ^ 2
        + (fun i => beta*v i - eta*e i) i ^ 2) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ i, ((2*(1-eta)^2 + 2*eta^2) * e i ^ 2
        + (2 + 2*beta^2) * v i ^ 2) :=
        Finset.sum_le_sum (fun i _ => hsum i)
    _ = (2*(1-eta)^2 + 2*eta^2) * (∑ i, e i ^ 2)
        + (2 + 2*beta^2) * (∑ i, v i ^ 2) := by
        have hA : ∑ i, (2*(1-eta)^2 + 2*eta^2) * e i ^ 2
            = (2*(1-eta)^2 + 2*eta^2) * ∑ i, e i ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        have hB : ∑ i, (2 + 2*beta^2) * v i ^ 2
            = (2 + 2*beta^2) * ∑ i, v i ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_add_distrib, hA, hB]

end Lyapunov

section Canonical

/-! ### Канонический выбор параметров. При
η = (1−√β)² характеристическое уравнение
λ² − (1+β−η)λ + β = 0 имеет ДВОЙНОЙ корень λ = √β:
дискриминант (1+β−η)² − 4β = ((1−√β)²)² − 4β... проверка:
1+β−(1−2√β+β) = 2√β; D = (2√β)² − 4β = 0. Двойной корень
λ* = √β — критический (critical damping) режим. -/

/-- Критическое демпфирование: при η = (1−√β)² дискриминант
нули. -/
theorem hb_critical_discriminant (beta : ℝ) (h0 : 0 ≤ beta) :
    (1 + beta - (1 - Real.sqrt beta) ^ 2) ^ 2
      - 4 * beta = 0 := by
  have hsq : (1 - Real.sqrt beta) ^ 2
      = 1 - 2 * Real.sqrt beta + beta := by
    rw [pow_two]
    ring_nf
    rw [Real.sq_sqrt h0]
  rw [hsq]
  have h1 : 1 + beta - (1 - 2 * Real.sqrt beta + beta)
      = 2 * Real.sqrt beta := by ring
  rw [h1]
  have h2 : (2 * Real.sqrt beta) ^ 2 = 4 * beta := by
    norm_num [mul_pow, Real.sq_sqrt h0]
  rw [h2]
  ring

/-- Корень λ = √β удовлетворяет характеристическому
уравнению при критическом выборе η. -/
theorem hb_root_sqrt_beta (beta : ℝ) (h0 : 0 ≤ beta) :
    (Real.sqrt beta) ^ 2
      - (1 + beta - (1 - Real.sqrt beta) ^ 2)
        * (Real.sqrt beta) + beta = 0 := by
  have h1 : 1 + beta - (1 - Real.sqrt beta) ^ 2
      = 2 * Real.sqrt beta := by
    have hsq : (1 - Real.sqrt beta) ^ 2
        = 1 - 2 * Real.sqrt beta + beta := by
      rw [pow_two]; ring_nf; rw [Real.sq_sqrt h0]
    rw [hsq]; ring
  have hs := Real.sq_sqrt h0
  have hm := Real.mul_self_sqrt h0
  rw [h1]
  nlinarith [hs, hm]

/-- Скорость сходимости критического режима: |λ*| = √β < 1.
ВЫВОД для практики: чтобы получить фактор (1−ε), брать
β = (1−ε)² — квадратичное по ε число итераций... а против
plain GD (фактор 1−η, η ≤ 1) ускорение √-уровня на
плохо обусловленных задачах. -/
theorem hb_rate_critical (beta : ℝ) (h0 : 0 ≤ beta)
    (h1 : beta < 1) : |Real.sqrt beta| < 1 := by
  rw [abs_lt]
  constructor
  · have h := Real.sqrt_nonneg beta
    linarith
  · have h2 : Real.sqrt beta < Real.sqrt 1 :=
      (Real.sqrt_lt_sqrt_iff h0).mpr h1
    rw [Real.sqrt_one] at h2
    exact h2

end Canonical

set_option maxHeartbeats 400000

/-!
# HBRate — скорость heavy-ball на модах

Мода с кривизной μ подчиняется скалярной рекурренте
2-го порядка e_{t+2} = (1+β−ημ)·e_{t+1} − β·e_t с
характеристическим многочленом λ² − (1+β−ημ)λ + β.

- hb_discriminant_interval: при (1−√β)² ≤ ημ ≤ (1+√β)²
  (0 < β < 1) дискриминант D = t² − 4β ≤ 0 — корни
  комплексно-сопряжённые;
- hb_root_modulus: для комплексно-сопряжённой пары
  |λ|² = λ·λ̄ = β (произведение корней = свободному члену),
  следовательно |λ| = √β для ОБЕИХ мод неравномерно;
- hb_cfg_critical: выведенные в CandidateConfig
  параметры η = (1−ρ)², β = ρ² держат моду μ=1 в
  интервале [(1−ρ)², (1+ρ)²] ТОЧНО (ημ = (1−ρ)² — нижняя
  граница) — критический случай.

Следствие ограничим точно: если ВСЕ моды квадратики удовлетворяют
(1−√β)² ≤ ημᵢ ≤ (1+√β)², то доказанные здесь результаты фиксируют
модули характеристических корней. Сам по себе модуль корня ещё не
является оценкой траектории: при кратном корне возникает Jordan-
фактор n, поэтому чистая оценка |e_n| ≤ Cρ^n в общем случае неверна.

Траекторный результат для критической скалярной
моды. Каноническая скалярная рекуррента 2-го порядка рассматривается
отдельно от старой пары `(hbErr, hbVel)` Heavy Ball:
`hb_pair_second_order` даёт для этой пары свободный коэффициент
`β + η·(1−β)`, а не `β`. Поэтому спектральные результаты для
канонического многочлена нельзя неявно применять к указанной паре.
Для канонической рекурренты при двойном корне ρ получена точная форма
(C+D·n)·ρ^n и оценка |e_n| ≤ (|e_0|+|e_1/ρ−e_0|·n)·ρ^n.
Это критическая скалярная мода, а не утверждение о полном спектре.

Двухкорневая траектория `Aλ₁^n+Bλ₂^n`: явные
коэффициенты при λ₁≠λ₂ и мост корневых модулей к
оценке `(‖A‖+‖B‖)·(√β)^n`. Различные корни и комплексные
внутренние моды покрыты на scalar-носителе; вещественные корни
(D ≥ 0) — `hb_real_two_root_norm_bound`. Векторная L²-сборка
доказана при различных корнях с нижней границей root gap
(`hb_two_root_l2_*`, `hb_pair_l2_*`); открыт кратный корень
в векторном случае.
-/

end Hagi.Optimization.MomentumHB

namespace Hagi.Optimization.HBRate

open Complex

open Hagi.Optimization.MomentumHB

/-! ### Дискриминант -/

/-- ДИСКРИМИНАНТНАЯ ЛЕММА: при (1−√β)² ≤ ημ ≤ (1+√β)² и
0 < β < 1 дискриминант характеристического многочлена
D = (1+β−ημ)² − 4β НЕПОЛОЖИТЕЛЕН — корни либо комплексно-
сопряжённые (D < 0), либо двойные (D = 0, λ = ±√β). -/
theorem hb_discriminant_interval (beta eta mu : ℝ)
    (hβ : 0 < beta) (hβ1 : beta < 1)
    (h1 : (1 - Real.sqrt beta)^2 ≤ eta * mu)
    (h2 : eta * mu ≤ (1 + Real.sqrt beta)^2) :
    (1 + beta - eta * mu)^2 - 4 * beta ≤ 0 := by
  set s := Real.sqrt beta
  have hs2 : s ^ 2 = beta := Real.sq_sqrt hβ.le
  have hexpand : (1 + beta - eta * mu)^2 - 4 * beta
      = (eta * mu - (1 + s)^2) * (eta * mu - (1 - s)^2) := by
    nlinarith [sq_nonneg s, hs2]
  rw [hexpand]
  apply mul_nonpos_of_nonpos_of_nonneg
  · linarith [h2]
  · linarith [h1]

/-! ### Модуль корней -/

/-- МОДУЛЬ КОРНЕЙ: если λ — корень λ² − tλ + β (0 < β) с
дискриминантом ≤ 0, то |λ|² = β. Раскрытие по вещественной
(a) и мнимой (b) частям: b·(2a − t) = 0; при b = 0 —
вещественный корень, D ≤ 0 вынуждает λ² = β; при 2a = t —
b² = β − t²/4 и |λ|² = a² + b² = β. -/
theorem hb_root_modulus (beta t : ℝ) (hβ : 0 < beta)
    (hdiscr : t ^ 2 - 4 * beta ≤ 0) (lam : ℂ)
    (hroot : lam ^ 2 - ((t:ℂ)) * lam + ((beta:ℂ)) = 0) :
    lam.normSq = beta := by
  have hsq : lam ^ 2 = Complex.mk (lam.re * lam.re - lam.im * lam.im)
      (2 * lam.re * lam.im) := by
    apply Complex.ext
    all_goals simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sq, Complex.add_re, Complex.add_im, mul_comm]
    ring_nf
  have hre : lam.re * lam.re - lam.im * lam.im - t * lam.re + beta = 0 := by
    have h1 := congrArg Complex.re hroot
    rw [hsq] at h1
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, sub_zero] at h1
    linarith [h1]
  have him : 2 * lam.re * lam.im - t * lam.im = 0 := by
    have h1 := congrArg Complex.im hroot
    rw [hsq] at h1
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, sub_zero] at h1
    linarith [h1]
  -- разбор случаев по b·(2a−t) = 0
  rcases Classical.em (lam.im = 0) with hb0 | hb0
  · -- вещественный корень: D ≤ 0 ⇒ (2a − t)² ≤ 0
    rw [hb0] at hre him
    have h2a : (2 * lam.re - t) ^ 2 ≤ 0 := by
      have hexp : (2 * lam.re - t) ^ 2
          = 4 * (lam.re * lam.re - 0 * 0 - t * lam.re + beta)
            + (t ^ 2 - 4 * beta) := by ring
      rw [hre] at hexp
      linarith [hexp, hdiscr]
    have hz : 2 * lam.re - t = 0 := by
      have hn : 0 ≤ (2 * lam.re - t) ^ 2 := sq_nonneg _
      have h0 : (2 * lam.re - t) ^ 2 = 0 := le_antisymm h2a hn
      nlinarith [h0]
    -- λ² = β: a² − t·a + β = 0 и t = 2a
    have haeq : lam.re * lam.re = beta := by
      nlinarith [hre, hz]
    show lam.re * lam.re + lam.im * lam.im = beta
    rw [hb0, haeq]
    ring
  · -- 2a = t из b ≠ 0
    have hbt : 2 * lam.re - t = 0 := by
      by_contra hne
      have him' : lam.im * (2 * lam.re - t) = 0 := by
        linarith [him]
      have : lam.im = 0 := by
        rcases mul_eq_zero.mp him' with h | h
        · exact h
        · exact absurd h hne
      exact hb0 this
    -- b² = β − t²/4; |λ|² = a² + b² = β
    have hb2 : lam.im * lam.im = beta - t * t / 4 := by
      nlinarith [hre, hbt]
    show lam.re * lam.re + lam.im * lam.im = beta
    have : lam.re * lam.re = t * t / 4 := by
      have := hbt
      nlinarith [this]
    nlinarith [this, hb2, hβ]


/-! ### Связка с CandidateConfig -/

/-- **Комплексный корень точной пары heavy-ball**: при `0 < η < 1`, `0 ≤ β < 1` и
дискриминанте `t² − 4c ≤ 0` корень `λ² − tλ + c = 0` имеет `|λ|² = c < 1`. -/
theorem hb_pair_complex_root_normSq (eta beta : ℝ) (hη0 : 0 < eta) (hη1 : eta < 1)
    (hβ0 : 0 ≤ beta) (hβ1 : beta < 1)
    (hdiscr : (1 + beta - eta) ^ 2 - 4 * (beta + eta * (1 - beta)) ≤ 0) (lam : ℂ)
    (hroot : lam ^ 2 - ((1 + beta - eta : ℝ) : ℂ) * lam
      + ((beta + eta * (1 - beta) : ℝ) : ℂ) = 0) :
    lam.normSq < 1 := by
  have hc0 : 0 < beta + eta * (1 - beta) := by nlinarith
  have hc1 : beta + eta * (1 - beta) < 1 := by nlinarith
  have hm := hb_root_modulus (beta + eta * (1 - beta)) (1 + beta - eta) hc0 hdiscr lam hroot
  linarith [hm]
/-- **Вещественный корень точной пары heavy-ball**: при `0 < η < 1`, `0 ≤ β < 1`
любой вещественный корень `r² − (1+β−η)r + (β + η(1−β)) = 0` имеет `|r| < 1`
(критерий Жюри `jury_two` с `r₂ = t − r`, `r r₂ = c`). -/
theorem hb_pair_real_root_abs_lt_one (eta beta r : ℝ) (hη0 : 0 < eta) (hη1 : eta < 1)
    (hβ0 : 0 ≤ beta) (hβ1 : beta < 1)
    (hroot : r ^ 2 - (1 + beta - eta) * r + (beta + eta * (1 - beta)) = 0) :
    |r| < 1 := by
  have hj := hb_pair_jury eta beta hη0 hη1 hβ0 hβ1
  have hprod : r * ((1 + beta - eta) - r) = beta + eta * (1 - beta) := by nlinarith [hroot]
  have hsum : r + ((1 + beta - eta) - r) = 1 + beta - eta := by ring
  have h2 : |r + ((1 + beta - eta) - r)| < 1 + r * ((1 + beta - eta) - r) := by
    rw [hsum, hprod]; exact hj.2
  exact (Hagi.Math.Foundations.Jury.jury_two r ((1 + beta - eta) - r) |>.mpr
    ⟨by rw [hprod]; exact hj.1, h2⟩).1



/-- КРИТИЧЕСКИЙ РЕЖИМ CandidateConfig: выведенные параметры
β = ρ², η = (1−ρ)² держат моду μ = 1 на НИЖНЕЙ границе
интервала устойчивости: ημ = (1−√β)² РОВНО — двойной корень
λ = −√β... λ = √β·(знак) с модулем √β = ρ. Эта теорема
фиксирует только параметрическое окно и диапазон β; оценка
траектории доказывается отдельно с Jordan-фактором. -/
theorem hb_cfg_critical (rho : ℝ) (h0 : 0 < rho) (h1 : rho < 1) :
    (1 - rho) ^ 2 ≤ (1 - rho) ^ 2 * 1
      ∧ (1 - rho) ^ 2 * 1 ≤ (1 + rho) ^ 2
      ∧ (0:ℝ) < rho ^ 2 ∧ rho ^ 2 < 1 := by
  refine ⟨by rw [mul_one], ?_, by positivity, ?_⟩
  · nlinarith [sq_nonneg rho, h0, h1]
  · nlinarith [sq_nonneg rho, h0, h1]

/-- ГЛАВНОЕ СЛЕДСТВИЕ: параметры CandidateConfig (β=ρ², η=(1−ρ)²)
дают |корни|² = β = ρ² для моды μ=1. Это утверждение ТОЛЬКО о
модуле характеристического корня, а не о пошаговом умножении
ошибки на ρ: при кратном корне возникает Jordan-фактор `n`.
Оценка траектории критической скалярной моды доказана отдельно
в `hb_critical_trajectory_bound`; расширение корневого результата
на спектральный интервал — `hb_discriminant_interval` на каждой моде. -/
theorem hb_cfg_rate (rho : ℝ) (h0 : 0 < rho) (h1 : rho < 1)
    (lam : ℂ)
    (hroot : lam ^ 2 - ((1:ℝ) + rho ^ 2 - ((1:ℝ) - rho) ^ 2 : ℝ) * lam
      + ((rho:ℝ) ^ 2) = 0) :
    lam.normSq = rho ^ 2 := by
  have hbeta : (0:ℝ) < rho ^ 2 := by positivity
  have hbeta1 : rho ^ 2 < 1 := by nlinarith [h0, h1, sq_nonneg rho]
  have hlower : (1 - Real.sqrt (rho ^ 2)) ^ 2
      ≤ ((1 - rho) ^ 2) * 1 := by
    have hs : Real.sqrt (rho ^ 2) = rho := Real.sqrt_sq h0.le
    rw [hs, mul_one]
  have hupper : ((1 - rho) ^ 2) * 1
      ≤ (1 + Real.sqrt (rho ^ 2)) ^ 2 := by
    have hs : Real.sqrt (rho ^ 2) = rho := Real.sqrt_sq h0.le
    rw [hs, mul_one]
    nlinarith [sq_nonneg rho, h0, h1]
  have hpow : ((rho:ℝ)^2 : ℂ) = ((rho^2 : ℝ) : ℂ) := by
    exact (Complex.ofReal_pow rho 2).symm
  rw [hpow] at hroot
  have hcast : ((1:ℝ) + rho ^ 2 - ((1:ℝ) - rho) ^ 2 : ℝ)
      = 1 + rho ^ 2 - (1 - rho) ^ 2 := rfl
  rw [hcast] at hroot
  have hd : ((1:ℝ) + rho ^ 2 - (1 - rho) ^ 2) ^ 2 - 4 * rho ^ 2 ≤ 0 := by
    have h := hb_discriminant_interval (rho ^ 2) ((1 - rho) ^ 2) 1
      hbeta hbeta1 hlower hupper
    rwa [mul_one] at h
  exact hb_root_modulus (rho ^ 2)
    (1 + rho ^ 2 - (1 - rho) ^ 2) hbeta hd lam hroot


/-! ### Спектральное расширение -/

/-- СПЕКТРАЛЬНАЯ МОДА: если кривизна μ лежит в окне
[(1−√β)²/η, (1+√β)²/η] (т.е. (1−√β)² ≤ ημ ≤ (1+√β)²), то
ЛЮБОЙ корень характеристического многочлена моды имеет
|λ|² = β. Это результат только о модуле корня: сам по себе он не
утверждает затухание траектории как `(√β)^t`. Композиция
hb_discriminant_interval + hb_root_modulus. -/
theorem hb_spectral_mode (beta eta mu : ℝ) (hβ : 0 < beta)
    (hβ1 : beta < 1) (_hmu : 0 < mu)
    (h1 : (1 - Real.sqrt beta)^2 ≤ eta * mu)
    (h2 : eta * mu ≤ (1 + Real.sqrt beta)^2)
    (lam : ℂ)
    (hroot : lam ^ 2 - ((1 + beta - eta * mu : ℝ)) * lam
      + ((beta : ℝ)) = 0) :
    lam.normSq = beta :=
  hb_root_modulus beta (1 + beta - eta * mu) hβ
    (hb_discriminant_interval beta eta mu hβ hβ1 h1 h2) lam hroot

/-- КЛАССИЧЕСКИЙ ОПТИМАЛЬНЫЙ ТЕМП: для числа обусловленности
κ ≥ 1 выбор ρ = (√κ − 1)/(√κ + 1) даёт
(1−ρ)²/(1+ρ)² = 1/κ — окно кривизны HB с β = ρ² покрывает
масштаб [1/κ, 1] ровно. Это тождество, стоящее за
Chebyshev-оптимальностью heavy-ball (нижняя √κ-граница — отдельная теорема:
доказана в `Hagi/Optimization/HBLowerBound.lean`, `hb_lower_bound`). -/
theorem hb_rate_from_kappa (kappa : ℝ) (h : 1 ≤ kappa) :
    ((1 - (Real.sqrt kappa - 1) / (Real.sqrt kappa + 1))
        / (1 + (Real.sqrt kappa - 1) / (Real.sqrt kappa + 1))) ^ 2
      = 1 / kappa := by
  have hs : 0 < Real.sqrt kappa := by positivity
  have h1 : 1 - (Real.sqrt kappa - 1) / (Real.sqrt kappa + 1)
      = 2 / (Real.sqrt kappa + 1) := by
    field_simp
    ring
  have h2 : 1 + (Real.sqrt kappa - 1) / (Real.sqrt kappa + 1)
      = 2 * Real.sqrt kappa / (Real.sqrt kappa + 1) := by
    field_simp
    ring
  rw [h1, h2]
  have hk : Real.sqrt kappa ^ 2 = kappa := Real.sq_sqrt (by positivity)
  field_simp
  rw [hk]

/-- ρ из κ ∈ [1, ∞) корректно определён: 0 ≤ ρ < 1. -/
theorem hb_rho_range (kappa : ℝ) (h : 1 ≤ kappa) :
    0 ≤ (Real.sqrt kappa - 1) / (Real.sqrt kappa + 1)
      ∧ (Real.sqrt kappa - 1) / (Real.sqrt kappa + 1) < 1 := by
  have hs : 1 ≤ Real.sqrt kappa := by
    exact Real.one_le_sqrt.mpr h
  constructor
  · apply div_nonneg
    · linarith [hs]
    · positivity
  · rw [div_lt_iff₀ (by positivity : (0:ℝ) < Real.sqrt kappa + 1)]
    nlinarith [hs]


/-! ### Общие параметры (L, μ) — κ-оптимальность на спектре -/

/-- ОБЩИЕ ПАРАМЕТРЫ HB для спектра [μ, L], 0 < μ ≤ L:
β = ((√L−√μ)/(√L+√μ))², η = 4/(√L+√μ)². Критическая мода μ:
ημ = (1−√β)² ТОЧНО (критическое демпфирование нижней моды). -/
theorem hb_general_eta_mu (L mu : ℝ) (hμ : 0 < mu) (hL : mu ≤ L) :
    (4 / (Real.sqrt L + Real.sqrt mu)^2) * mu
      = (1 - Real.sqrt (((Real.sqrt L - Real.sqrt mu)
          / (Real.sqrt L + Real.sqrt mu))^2))^2 := by
  have hLpos : (0:ℝ) < L := lt_of_lt_of_le hμ hL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsm : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hμ
  have hsum : 0 < Real.sqrt L + Real.sqrt mu := by positivity
  have hsbeta : Real.sqrt (((Real.sqrt L - Real.sqrt mu)
      / (Real.sqrt L + Real.sqrt mu))^2)
      = (Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu) :=
    Real.sqrt_sq (div_nonneg
      (by
        have h := Real.sqrt_le_sqrt (show mu ≤ L by assumption)
        linarith [Real.sqrt_nonneg mu, Real.sqrt_nonneg L])
      (by positivity))
  rw [hsbeta]
  have hkey : (1 - (Real.sqrt L - Real.sqrt mu)
      / (Real.sqrt L + Real.sqrt mu))
      = 2 * Real.sqrt mu / (Real.sqrt L + Real.sqrt mu) := by
    field_simp
    ring
  rw [hkey]
  have hmusq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hμ.le
  rw [div_pow]
  field_simp
  linarith [hmusq]

/-- Верхняя мода L: ηL = (1+√β)² ТОЧНО — окно кривизны
[(1−√β)², (1+√β)²] покрывает спектр [μ, L] РОВНО по краям. -/
theorem hb_general_eta_L (L mu : ℝ) (hμ : 0 < mu) (hL : mu ≤ L) :
    (4 / (Real.sqrt L + Real.sqrt mu)^2) * L
      = (1 + Real.sqrt (((Real.sqrt L - Real.sqrt mu)
          / (Real.sqrt L + Real.sqrt mu))^2))^2 := by
  have hLpos : (0:ℝ) < L := lt_of_lt_of_le hμ hL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsm : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hμ
  have hsbeta : Real.sqrt (((Real.sqrt L - Real.sqrt mu)
      / (Real.sqrt L + Real.sqrt mu))^2)
      = (Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu) :=
    Real.sqrt_sq (div_nonneg
      (by
        have h := Real.sqrt_le_sqrt (show mu ≤ L by assumption)
        linarith [Real.sqrt_nonneg mu, Real.sqrt_nonneg L])
      (by positivity))
  rw [hsbeta]
  have hkey : (1 + (Real.sqrt L - Real.sqrt mu)
      / (Real.sqrt L + Real.sqrt mu))
      = 2 * Real.sqrt L / (Real.sqrt L + Real.sqrt mu) := by
    field_simp
    ring
  rw [hkey]
  have hLsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  rw [div_pow]
  field_simp
  linarith [hLsq]

/-- ГЛАВНАЯ ТЕОРЕМА ОКНА: при общих параметрах (β, η) из (L, μ)
ЛЮБАЯ мода λ ∈ [μ, L] попадает в окно устойчивости:
(1−√β)² ≤ ηλ ≤ (1+√β)² (монотонность между краями). Вместе с
hb_spectral_mode это фиксирует модули характеристических корней
всех мод спектра, но НЕ полный темп их траекторий; траектория при
кратном корне — только скалярная (`hb_critical_trajectory_bound`). -/
theorem hb_general_window (L mu lam : ℝ) (hμ : 0 < mu)
    (hL : mu ≤ L) (hlam : mu ≤ lam) (hlamL : lam ≤ L) :
    (1 - Real.sqrt (((Real.sqrt L - Real.sqrt mu)
          / (Real.sqrt L + Real.sqrt mu))^2))^2
      ≤ (4 / (Real.sqrt L + Real.sqrt mu)^2) * lam
      ∧ (4 / (Real.sqrt L + Real.sqrt mu)^2) * lam
        ≤ (1 + Real.sqrt (((Real.sqrt L - Real.sqrt mu)
          / (Real.sqrt L + Real.sqrt mu))^2))^2 := by
  have hlo := hb_general_eta_mu L mu hμ hL
  have hhi := hb_general_eta_L L mu hμ hL
  have hpos : (0:ℝ) < 4 / (Real.sqrt L + Real.sqrt mu)^2 := by
    have hd : (0:ℝ) < (Real.sqrt L + Real.sqrt mu)^2 := by positivity
    positivity
  constructor
  · have := mul_le_mul_of_nonneg_left hlam hpos.le
    rw [← hlo]
    linarith [mul_le_mul_of_nonneg_left hlam hpos.le, hlo]
  · have := mul_le_mul_of_nonneg_left hlamL hpos.le
    rw [← hhi]
    linarith [mul_le_mul_of_nonneg_left hlamL hpos.le, hhi]

/-! ### Траектория критической моды -/

/-- Вторая скалярная рекуррента реальной пары Heavy Ball: два шага
исключают скорость `v`. Для указанной дискретизации свободный
коэффициент равен `β + η·(1−β)` (а не просто `β`); это точное
динамическое тождество, без предположений о корнях или сходимости. -/
theorem hb_pair_second_order (e v : ℕ → ℝ) (eta beta : ℝ)
    (herr : ∀ n, e (n + 1) = (1 - eta) * e n + v n)
    (hvel : ∀ n, v (n + 1) = beta * v n - eta * e n) :
    ∀ n, e (n + 2) =
      (1 + beta - eta) * e (n + 1) - (beta + eta * (1 - beta)) * e n := by
  intro n
  calc
    e (n + 2) = (1 - eta) * e (n + 1) + v (n + 1) := by
      simpa only [Nat.add_assoc] using herr (n + 1)
    _ = (1 + beta - eta) * e (n + 1) - (beta + eta * (1 - beta)) * e n := by
      rw [hvel n]
      have hv : v n = e (n + 1) - (1 - eta) * e n := by
        rw [herr n]
        ring
      rw [hv]
      ring

/-- Обратный свидетель к `hb_repeated_root_closed_form`: каждая
последовательность `(C + D·n)·ρ^n` удовлетворяет рекурренте с
двойным корнем `ρ`. Тем самым предположение `hrec` непусто.
Переход от произвольного решения к этой форме доказан ниже
при совместимых начальных данных; явные `C = e₀` и
`D = e₁/ρ − e₀` корректны при `ρ ≠ 0`. -/
theorem hb_repeated_root_form_solves (rho C D : ℝ) :
    ∀ n : ℕ, (fun n : ℕ => (C + D * n) * rho ^ n) (n + 2) =
      2 * rho * (fun n : ℕ => (C + D * n) * rho ^ n) (n + 1)
        - rho ^ 2 * (fun n : ℕ => (C + D * n) * rho ^ n) n := by
  intro n
  simp only [pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Точная форма решения рекурренты с двойным корнем `ρ`:
`e_n = (C + D·n)·ρ^n`. Jordan-фактор `n` при кратном корне обязателен:
это не утверждение о чистой экспоненте `C·ρ^n`. Доказательство —
сильная индукция с двумя начальными значениями. -/
theorem hb_repeated_root_closed_form (e : ℕ → ℝ) (rho C D : ℝ)
    (hrec : ∀ n, e (n + 2) = 2 * rho * e (n + 1) - rho ^ 2 * e n)
    (h0 : e 0 = C) (h1 : e 1 = (C + D) * rho) :
    ∀ n, e n = (C + D * n) * rho ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | n + 2 =>
      rw [hrec n, ih (n + 1) (by omega), ih n (by omega)]
      simp only [pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring

/-- Оценка траектории критической скалярной моды Heavy Ball. Коэффициент
`1 + ρ² − (1−ρ)² = 2ρ` даёт двойной корень `ρ`; отсюда точная форма
`(C + D·n)·ρ^n` с `C = e_0`, `D = e_1/ρ − e_0`. Jordan-фактор `n`
нельзя в общем случае опускать при кратном корне, поэтому мы не заявляем
чистую оценку `C·ρ^n`. Это результат об одной критической скалярной
моде, а не о полном спектре или векторной динамике. -/
theorem hb_critical_trajectory_bound (e : ℕ → ℝ) (rho : ℝ)
    (h0 : 0 < rho)
    (hrec : ∀ n, e (n + 2) =
      (1 + rho ^ 2 - (1 - rho) ^ 2) * e (n + 1) - rho ^ 2 * e n) :
    ∀ n, |e n| ≤ (|e 0| + |e 1 / rho - e 0| * n) * rho ^ n := by
  have hrho : rho ≠ 0 := ne_of_gt h0
  have hcoeff : 1 + rho ^ 2 - (1 - rho) ^ 2 = 2 * rho := by ring
  have hrec' : ∀ n, e (n + 2) = 2 * rho * e (n + 1) - rho ^ 2 * e n := by
    intro n
    simpa only [hcoeff] using hrec n
  have hinit : e 1 = (e 0 + (e 1 / rho - e 0)) * rho := by
    calc
      e 1 = (e 1 / rho) * rho := (div_mul_cancel₀ (e 1) hrho).symm
      _ = (e 0 + (e 1 / rho - e 0)) * rho := by ring
  have hclosed : ∀ n, e n = (e 0 + (e 1 / rho - e 0) * n) * rho ^ n :=
    hb_repeated_root_closed_form e rho (e 0) (e 1 / rho - e 0)
      hrec' rfl hinit
  intro n
  rw [hclosed n, abs_mul, abs_of_nonneg (pow_nonneg h0.le n)]
  calc
    |e 0 + (e 1 / rho - e 0) * (n : ℝ)| * rho ^ n
      ≤ (|e 0| + |(e 1 / rho - e 0) * (n : ℝ)|) * rho ^ n :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg h0.le n)
    _ = (|e 0| + |e 1 / rho - e 0| * n) * rho ^ n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ### Различные корни внутренней моды -/

/-- Семейство двух экспонент удовлетворяет рекурренте, если
каждое основание — корень её характеристического многочлена.
Различность корней здесь не нужна: она понадобится только
для единственного восстановления коэффициентов по `e₀,e₁`. -/
theorem hb_two_root_form_solves (t beta lam1 lam2 A B : ℂ)
    (hroot1 : lam1 ^ 2 - t * lam1 + beta = 0)
    (hroot2 : lam2 ^ 2 - t * lam2 + beta = 0) :
    ∀ n : ℕ, A * lam1 ^ (n + 2) + B * lam2 ^ (n + 2) =
      t * (A * lam1 ^ (n + 1) + B * lam2 ^ (n + 1))
        - beta * (A * lam1 ^ n + B * lam2 ^ n) := by
  have hr1 : lam1 ^ 2 = t * lam1 - beta := by
    linear_combination hroot1
  have hr2 : lam2 ^ 2 = t * lam2 - beta := by
    linear_combination hroot2
  intro n
  calc
    A * lam1 ^ (n + 2) + B * lam2 ^ (n + 2) =
        A * (lam1 ^ n * lam1 ^ 2) + B * (lam2 ^ n * lam2 ^ 2) := by
      simp only [pow_succ]
      ring
    _ = A * (lam1 ^ n * (t * lam1 - beta))
        + B * (lam2 ^ n * (t * lam2 - beta)) := by rw [hr1, hr2]
    _ = t * (A * lam1 ^ (n + 1) + B * lam2 ^ (n + 1))
        - beta * (A * lam1 ^ n + B * lam2 ^ n) := by
      simp only [pow_succ]
      ring

/-- Решение с двумя характеристическими корнями: начальные
равенства фиксируют разложение в базисе двух экспонент,
после чего сильная индукция применяет `hb_two_root_form_solves`. -/
theorem hb_two_root_closed_form (e : ℕ → ℂ) (t beta lam1 lam2 A B : ℂ)
    (hrec : ∀ n, e (n + 2) = t * e (n + 1) - beta * e n)
    (hroot1 : lam1 ^ 2 - t * lam1 + beta = 0)
    (hroot2 : lam2 ^ 2 - t * lam2 + beta = 0)
    (h0 : e 0 = A + B) (h1 : e 1 = A * lam1 + B * lam2) :
    ∀ n, e n = A * lam1 ^ n + B * lam2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | n + 2 =>
      rw [hrec n, ih (n + 1) (by omega), ih n (by omega)]
      symm
      exact hb_two_root_form_solves t beta lam1 lam2 A B hroot1 hroot2 n

/-- При РАЗЛИЧНЫХ корнях коэффициенты разложения начальных
`e₀,e₁` вычисляются явно, без скрытого деления на нуль. -/
theorem hb_distinct_root_init (e0 e1 lam1 lam2 : ℂ)
    (hne : lam1 ≠ lam2) :
    let A := (e1 - lam2 * e0) / (lam1 - lam2)
    let B := (lam1 * e0 - e1) / (lam1 - lam2)
    e0 = A + B ∧ e1 = A * lam1 + B * lam2 := by
  dsimp only
  have hden : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr hne
  constructor <;> field_simp [hden] <;> ring

/-- Полная явная траектория для двух РАЗЛИЧНЫХ корней.
Формула вычислима по начальным значениям и не требует
ненулевых `lam1`, `lam2`: нулевой в знаменателе только их разность. -/
theorem hb_distinct_root_explicit (e : ℕ → ℂ) (t beta lam1 lam2 : ℂ)
    (hne : lam1 ≠ lam2)
    (hrec : ∀ n, e (n + 2) = t * e (n + 1) - beta * e n)
    (hroot1 : lam1 ^ 2 - t * lam1 + beta = 0)
    (hroot2 : lam2 ^ 2 - t * lam2 + beta = 0) :
    ∀ n, e n = ((e 1 - lam2 * e 0) / (lam1 - lam2)) * lam1 ^ n
      + ((lam1 * e 0 - e 1) / (lam1 - lam2)) * lam2 ^ n := by
  let A := (e 1 - lam2 * e 0) / (lam1 - lam2)
  let B := (lam1 * e 0 - e 1) / (lam1 - lam2)
  obtain ⟨h0, h1⟩ := hb_distinct_root_init (e 0) (e 1) lam1 lam2 hne
  exact hb_two_root_closed_form e t beta lam1 lam2 A B hrec
    hroot1 hroot2 h0 h1

/-- Норма двухкорневой траектории ограничена суммой модулей
составляющих экспонент. При `|lam1|,|lam2| ≤ ρ` это даст
единый темп без Jordan-фактора; здесь не добавляется лишняя
посылка о различности или ненулевости корней. -/
theorem hb_two_root_norm_bound (e : ℕ → ℂ) (t beta lam1 lam2 A B : ℂ)
    (hrec : ∀ n, e (n + 2) = t * e (n + 1) - beta * e n)
    (hroot1 : lam1 ^ 2 - t * lam1 + beta = 0)
    (hroot2 : lam2 ^ 2 - t * lam2 + beta = 0)
    (h0 : e 0 = A + B) (h1 : e 1 = A * lam1 + B * lam2) (n : ℕ) :
    ‖e n‖ ≤ ‖A‖ * ‖lam1‖ ^ n + ‖B‖ * ‖lam2‖ ^ n := by
  rw [hb_two_root_closed_form e t beta lam1 lam2 A B hrec
    hroot1 hroot2 h0 h1 n]
  calc
    ‖A * lam1 ^ n + B * lam2 ^ n‖
      ≤ ‖A * lam1 ^ n‖ + ‖B * lam2 ^ n‖ := norm_add_le _ _
    _ = ‖A‖ * ‖lam1‖ ^ n + ‖B‖ * ‖lam2‖ ^ n := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]

/-- Общий модуль обоих корней сворачивает двухкорневую
оценку в одну экспоненту. Коэффициент зависит только от
разложения начальных данных; Jordan-фактор не возникает. -/
theorem hb_two_root_common_norm_bound (e : ℕ → ℂ)
    (t beta lam1 lam2 A B : ℂ) (rho : ℝ)
    (hrec : ∀ n, e (n + 2) = t * e (n + 1) - beta * e n)
    (hroot1 : lam1 ^ 2 - t * lam1 + beta = 0)
    (hroot2 : lam2 ^ 2 - t * lam2 + beta = 0)
    (h0 : e 0 = A + B) (h1 : e 1 = A * lam1 + B * lam2)
    (hnorm1 : ‖lam1‖ = rho) (hnorm2 : ‖lam2‖ = rho) (n : ℕ) :
    ‖e n‖ ≤ (‖A‖ + ‖B‖) * rho ^ n := by
  have h := hb_two_root_norm_bound e t beta lam1 lam2 A B hrec
    hroot1 hroot2 h0 h1 n
  rw [hnorm1, hnorm2] at h
  calc
    ‖e n‖ ≤ ‖A‖ * rho ^ n + ‖B‖ * rho ^ n := h
    _ = (‖A‖ + ‖B‖) * rho ^ n := by ring

/-- СПЕКТРАЛЬНАЯ ДВУХКОРНЕВАЯ ТРАЕКТОРИЯ: при β>0 и
неположительном дискриминанте оба корня имеют модуль √β,
поэтому разложение по двум корням ограничено
`(‖A‖+‖B‖)·(√β)^n`. Это мост `hb_root_modulus` к реальной
траектории, а не утверждение о любом решении кратного корня. -/
theorem hb_two_root_spectral_norm_bound (e : ℕ → ℂ)
    (t : ℝ) (beta : ℝ) (lam1 lam2 A B : ℂ)
    (hβ : 0 < beta) (hdiscr : t ^ 2 - 4 * beta ≤ 0)
    (hrec : ∀ n, e (n + 2) = (t : ℂ) * e (n + 1) - (beta : ℂ) * e n)
    (hroot1 : lam1 ^ 2 - (t : ℂ) * lam1 + (beta : ℂ) = 0)
    (hroot2 : lam2 ^ 2 - (t : ℂ) * lam2 + (beta : ℂ) = 0)
    (h0 : e 0 = A + B) (h1 : e 1 = A * lam1 + B * lam2) (n : ℕ) :
    ‖e n‖ ≤ (‖A‖ + ‖B‖) * (Real.sqrt beta) ^ n := by
  have hsq1 : lam1.normSq = beta := hb_root_modulus beta t hβ hdiscr lam1 hroot1
  have hsq2 : lam2.normSq = beta := hb_root_modulus beta t hβ hdiscr lam2 hroot2
  have hnorm1 : ‖lam1‖ = Real.sqrt beta := by
    rw [Complex.normSq_eq_norm_sq] at hsq1
    rw [← hsq1]
    exact (Real.sqrt_sq (norm_nonneg lam1)).symm
  have hnorm2 : ‖lam2‖ = Real.sqrt beta := by
    rw [Complex.normSq_eq_norm_sq] at hsq2
    rw [← hsq2]
    exact (Real.sqrt_sq (norm_nonneg lam2)).symm
  exact hb_two_root_common_norm_bound e (t : ℂ) (beta : ℂ) lam1 lam2 A B
    (Real.sqrt beta) hrec hroot1 hroot2 h0 h1 hnorm1 hnorm2 n

/-- Общая верхняя граница модулей корней: при `|λᵢ| ≤ ρ`
двухкорневая траектория ограничена одной экспонентой.
Это НЕ требует равенства модулей и работает при любом дискриминанте. -/
theorem hb_two_root_norm_cap (e : ℕ → ℂ) (t beta lam1 lam2 A B : ℂ)
    (rho : ℝ)
    (hrec : ∀ n, e (n + 2) = t * e (n + 1) - beta * e n)
    (hroot1 : lam1 ^ 2 - t * lam1 + beta = 0)
    (hroot2 : lam2 ^ 2 - t * lam2 + beta = 0)
    (h0 : e 0 = A + B) (h1 : e 1 = A * lam1 + B * lam2)
    (hnorm1 : ‖lam1‖ ≤ rho) (hnorm2 : ‖lam2‖ ≤ rho) (n : ℕ) :
    ‖e n‖ ≤ (‖A‖ + ‖B‖) * rho ^ n := by
  have h := hb_two_root_norm_bound e t beta lam1 lam2 A B hrec
    hroot1 hroot2 h0 h1 n
  have hp1 : ‖lam1‖ ^ n ≤ rho ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm1 n
  have hp2 : ‖lam2‖ ^ n ≤ rho ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm2 n
  calc
    ‖e n‖ ≤ ‖A‖ * ‖lam1‖ ^ n + ‖B‖ * ‖lam2‖ ^ n := h
    _ ≤ ‖A‖ * rho ^ n + ‖B‖ * rho ^ n := by
      exact add_le_add (mul_le_mul_of_nonneg_left hp1 (norm_nonneg A))
        (mul_le_mul_of_nonneg_left hp2 (norm_nonneg B))
    _ = (‖A‖ + ‖B‖) * rho ^ n := by ring

/-- Явный вещественный корень квадратного характеристического
многочлена: λ = (t + s√(t²−4β))/2, s=±1.
Дискриминант неотрицателен по условию, поэтому корень вещественный. -/
theorem hb_real_root_pm (t beta s : ℝ) (hs : s = 1 ∨ s = -1)
    (hd : 0 ≤ t ^ 2 - 4 * beta) :
    ((t + s * Real.sqrt (t ^ 2 - 4 * beta)) / 2) ^ 2
      - t * ((t + s * Real.sqrt (t ^ 2 - 4 * beta)) / 2) + beta = 0 := by
  have hsq : Real.sqrt (t ^ 2 - 4 * beta) ^ 2 = t ^ 2 - 4 * beta :=
    Real.sq_sqrt hd
  rcases hs with rfl | rfl <;> field_simp <;> nlinarith [hsq]

/-- Оценка абсолютного значения квадратного корневого выражения
через `(|t| + √(t²−4β))/2`. При отрицательном D этот Lean-sqrt
равен нулю, и теорема НЕ объявляет выражение вещественным корнем. -/
theorem hb_real_root_pm_norm (t beta s : ℝ) (hs : s = 1 ∨ s = -1) :
    |(t + s * Real.sqrt (t ^ 2 - 4 * beta)) / 2|
      ≤ (|t| + Real.sqrt (t ^ 2 - 4 * beta)) / 2 := by
  have hsabs : |s| = 1 := by
    rcases hs with rfl | rfl <;> simp
  have hsqrt : 0 ≤ Real.sqrt (t ^ 2 - 4 * beta) := Real.sqrt_nonneg _
  have hstep : |(t + s * Real.sqrt (t ^ 2 - 4 * beta))|
      ≤ |t| + Real.sqrt (t ^ 2 - 4 * beta) := by
    calc
      |(t + s * Real.sqrt (t ^ 2 - 4 * beta))|
        ≤ |t| + |s * Real.sqrt (t ^ 2 - 4 * beta)| := abs_add_le _ _
      _ = |t| + Real.sqrt (t ^ 2 - 4 * beta) := by
        rw [abs_mul, hsabs, one_mul, abs_of_nonneg hsqrt]
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (div_le_div_of_nonneg_right hstep (by norm_num : (0:ℝ) ≤ 2))

/-- Двухэкспоненциальная траектория вещественных квадратных корней:
общая экспонента `((|t|+√D)/2)^n`, D=t²−4β.
Представление начальных данных задаётся отдельно: при D=0 эта
теорема НЕ покрывает Jordan-слагаемое с коэффициентом n. -/
theorem hb_real_two_root_norm_bound (e : ℕ → ℂ) (t beta : ℝ)
    (lam1 lam2 A B : ℂ)
    (hrec : ∀ n, e (n + 2) = (t : ℂ) * e (n + 1) - (beta : ℂ) * e n)
    (hroot1 : lam1 ^ 2 - (t : ℂ) * lam1 + (beta : ℂ) = 0)
    (hroot2 : lam2 ^ 2 - (t : ℂ) * lam2 + (beta : ℂ) = 0)
    (h0 : e 0 = A + B) (h1 : e 1 = A * lam1 + B * lam2)
    (hquad1 : lam1 = ((t + Real.sqrt (t ^ 2 - 4 * beta)) / 2 : ℝ))
    (hquad2 : lam2 = ((t - Real.sqrt (t ^ 2 - 4 * beta)) / 2 : ℝ))
    (n : ℕ) :
    ‖e n‖ ≤ (‖A‖ + ‖B‖) *
      ((|t| + Real.sqrt (t ^ 2 - 4 * beta)) / 2) ^ n := by
  have hnorm1 : ‖lam1‖ ≤ (|t| + Real.sqrt (t ^ 2 - 4 * beta)) / 2 := by
    rw [hquad1]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_mul] using hb_real_root_pm_norm t beta 1 (Or.inl rfl)
  have hnorm2 : ‖lam2‖ ≤ (|t| + Real.sqrt (t ^ 2 - 4 * beta)) / 2 := by
    have hroot : lam2 = ((t + (-1 : ℝ) * Real.sqrt (t ^ 2 - 4 * beta)) / 2 : ℝ) := by
      rw [hquad2]
      congr 1
      ring
    rw [hroot]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact hb_real_root_pm_norm t beta (-1) (Or.inr rfl)
  exact hb_two_root_norm_cap e (t : ℂ) (beta : ℂ) lam1 lam2 A B
    ((|t| + Real.sqrt (t ^ 2 - 4 * beta)) / 2)
    hrec hroot1 hroot2 h0 h1 hnorm1 hnorm2 n

/-- Конечномерная L²-сборка по Ортонормированным Координатам.
Для каждой моды переданы свои корни и стартовое представление.
Итоговый коэффициент — L²-норма вектора модальных коэффициентов,
а не сумма абсолютных значений по всем модам. Здесь НЕ доказывается
существование спектрального разложения: оно отдельный вход задачи. -/
theorem hb_two_root_l2_bound {ι : Type*} [Fintype ι]
    (e : ℕ → EuclideanSpace ℂ ι) (t beta lam1 lam2 A B : ι → ℂ)
    (rho : ℝ) (hrho : 0 ≤ rho)
    (hrec : ∀ n i, e (n + 2) i = t i * e (n + 1) i - beta i * e n i)
    (hroot1 : ∀ i, lam1 i ^ 2 - t i * lam1 i + beta i = 0)
    (hroot2 : ∀ i, lam2 i ^ 2 - t i * lam2 i + beta i = 0)
    (h0 : ∀ i, e 0 i = A i + B i)
    (h1 : ∀ i, e 1 i = A i * lam1 i + B i * lam2 i)
    (hnorm1 : ∀ i, ‖lam1 i‖ ≤ rho) (hnorm2 : ∀ i, ‖lam2 i‖ ≤ rho)
    (n : ℕ) :
    ‖e n‖ ≤ (Real.sqrt (∑ i, (‖A i‖ + ‖B i‖) ^ 2)) * rho ^ n := by
  have hcoord (i : ι) :
      ‖e n i‖ ≤ (‖A i‖ + ‖B i‖) * rho ^ n := by
    exact hb_two_root_norm_cap (fun k => e k i) (t i) (beta i)
      (lam1 i) (lam2 i) (A i) (B i) rho (fun k => hrec k i)
      (hroot1 i) (hroot2 i) (h0 i) (h1 i) (hnorm1 i) (hnorm2 i) n
  have hsquare (i : ι) : ‖e n i‖ ^ 2 ≤
      (‖A i‖ + ‖B i‖) ^ 2 * (rho ^ n) ^ 2 := by
    calc
      ‖e n i‖ ^ 2 ≤ ((‖A i‖ + ‖B i‖) * rho ^ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (‖A i‖ + ‖B i‖) ^ 2 * (rho ^ n) ^ 2 := by ring
  have hsq : ‖e n‖ ^ 2 ≤
      (∑ i, (‖A i‖ + ‖B i‖) ^ 2) * (rho ^ n) ^ 2 := by
    calc
      ‖e n‖ ^ 2 = ∑ i, ‖e n i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ i, (‖A i‖ + ‖B i‖) ^ 2 * (rho ^ n) ^ 2 := by
        exact Finset.sum_le_sum fun i _ => hsquare i
      _ = (∑ i, (‖A i‖ + ‖B i‖) ^ 2) * (rho ^ n) ^ 2 := by
        rw [Finset.sum_mul]
  calc
    ‖e n‖ = Real.sqrt (‖e n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑ i, (‖A i‖ + ‖B i‖) ^ 2) * (rho ^ n) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = (Real.sqrt (∑ i, (‖A i‖ + ‖B i‖) ^ 2)) * rho ^ n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hrho _)]

/-- Перенос L²-сборки на полный конечный ортонормированный базис.
Входные уравнения уже сформулированы в выбранном базисе;
изометрия переводит оценку в исходное векторное пространство без
потери коэффициента и без ложной универсальной self-adjoint теоремы. -/
theorem hb_two_root_orthonormal_bound
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (e : ℕ → E)
    (t beta lam1 lam2 A B : ι → ℂ) (rho : ℝ) (hrho : 0 ≤ rho)
    (hrec : ∀ n i, b.repr (e (n + 2)) i =
      t i * b.repr (e (n + 1)) i - beta i * b.repr (e n) i)
    (hroot1 : ∀ i, lam1 i ^ 2 - t i * lam1 i + beta i = 0)
    (hroot2 : ∀ i, lam2 i ^ 2 - t i * lam2 i + beta i = 0)
    (h0 : ∀ i, b.repr (e 0) i = A i + B i)
    (h1 : ∀ i, b.repr (e 1) i = A i * lam1 i + B i * lam2 i)
    (hnorm1 : ∀ i, ‖lam1 i‖ ≤ rho) (hnorm2 : ∀ i, ‖lam2 i‖ ≤ rho)
    (n : ℕ) :
    ‖e n‖ ≤ (Real.sqrt (∑ i, (‖A i‖ + ‖B i‖) ^ 2)) * rho ^ n := by
  rw [← b.repr.norm_map (e n)]
  exact hb_two_root_l2_bound (fun k => b.repr (e k)) t beta lam1 lam2 A B
    rho hrho hrec hroot1 hroot2 h0 h1 hnorm1 hnorm2 n

/-- Модально-зависимая L²-сборка: НЕ усредняем и НЕ заменяем
все темпы общим максимумом. Каждая мода вносит именно
`(‖A_i‖+‖B_i‖)·ρ_i^n` в квадратичную сумму. Произвольные
знаки корней и пустой набор мод не требуют гипотезы `0 ≤ ρ_i`. -/
theorem hb_two_root_l2_weighted_bound {ι : Type*} [Fintype ι]
    (e : ℕ → EuclideanSpace ℂ ι) (t beta lam1 lam2 A B : ι → ℂ)
    (rho : ι → ℝ)
    (hrec : ∀ n i, e (n + 2) i = t i * e (n + 1) i - beta i * e n i)
    (hroot1 : ∀ i, lam1 i ^ 2 - t i * lam1 i + beta i = 0)
    (hroot2 : ∀ i, lam2 i ^ 2 - t i * lam2 i + beta i = 0)
    (h0 : ∀ i, e 0 i = A i + B i)
    (h1 : ∀ i, e 1 i = A i * lam1 i + B i * lam2 i)
    (hnorm1 : ∀ i, ‖lam1 i‖ ≤ rho i) (hnorm2 : ∀ i, ‖lam2 i‖ ≤ rho i)
    (n : ℕ) :
    ‖e n‖ ≤ Real.sqrt (∑ i, ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2) := by
  have hcoord (i : ι) :
      ‖e n i‖ ≤ (‖A i‖ + ‖B i‖) * rho i ^ n := by
    exact hb_two_root_norm_cap (fun k => e k i) (t i) (beta i)
      (lam1 i) (lam2 i) (A i) (B i) (rho i) (fun k => hrec k i)
      (hroot1 i) (hroot2 i) (h0 i) (h1 i) (hnorm1 i) (hnorm2 i) n
  have hsquare (i : ι) : ‖e n i‖ ^ 2 ≤
      ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
  have hsq : ‖e n‖ ^ 2 ≤ ∑ i, ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2 := by
    calc
      ‖e n‖ ^ 2 = ∑ i, ‖e n i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ i, ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2 := by
        exact Finset.sum_le_sum fun i _ => hsquare i
  calc
    ‖e n‖ = Real.sqrt (‖e n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i, ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2) :=
      Real.sqrt_le_sqrt hsq

/-- Ортонормированный перенос точной модально-взвешенной L²-оценки.
Теорема не утверждает, что эта верхняя граница достигается:
равенство нормы гарантируется у базиса, а не у scalar triangle
и используемых cap-неравенств. -/
theorem hb_two_root_orthonormal_weighted_bound
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (e : ℕ → E)
    (t beta lam1 lam2 A B : ι → ℂ) (rho : ι → ℝ)
    (hrec : ∀ n i, b.repr (e (n + 2)) i =
      t i * b.repr (e (n + 1)) i - beta i * b.repr (e n) i)
    (hroot1 : ∀ i, lam1 i ^ 2 - t i * lam1 i + beta i = 0)
    (hroot2 : ∀ i, lam2 i ^ 2 - t i * lam2 i + beta i = 0)
    (h0 : ∀ i, b.repr (e 0) i = A i + B i)
    (h1 : ∀ i, b.repr (e 1) i = A i * lam1 i + B i * lam2 i)
    (hnorm1 : ∀ i, ‖lam1 i‖ ≤ rho i) (hnorm2 : ∀ i, ‖lam2 i‖ ≤ rho i)
    (n : ℕ) :
    ‖e n‖ ≤ Real.sqrt (∑ i, ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2) := by
  rw [← b.repr.norm_map (e n)]
  exact hb_two_root_l2_weighted_bound (fun k => b.repr (e k))
    t beta lam1 lam2 A B rho hrec hroot1 hroot2 h0 h1 hnorm1 hnorm2 n

/-- Начальные коэффициенты через root separation: если оба
корня ограничены ρ, а `0 < gap ≤ ‖λ₁−λ₂‖`, то сумма норм
A/B ограничена начальными ошибками и обратным gap. Отдельная
посылка λ₁≠λ₂ не требуется: она следует из положительности gap. -/
theorem hb_distinct_root_coefficient_sum_bound
    (e0 e1 lam1 lam2 A B : ℂ) (rho gap : ℝ)
    (hnorm1 : ‖lam1‖ ≤ rho) (hnorm2 : ‖lam2‖ ≤ rho)
    (hgap : 0 < gap) (hsep : gap ≤ ‖lam1 - lam2‖)
    (hA : A = (e1 - lam2 * e0) / (lam1 - lam2))
    (hB : B = (lam1 * e0 - e1) / (lam1 - lam2)) :
    ‖A‖ + ‖B‖ ≤ (2 * (‖e1‖ + rho * ‖e0‖)) / gap := by
  have hrho : 0 ≤ rho := (norm_nonneg lam1).trans hnorm1
  have hdenom : 0 < ‖lam1 - lam2‖ := hgap.trans_le hsep
  have hnumA : ‖e1 - lam2 * e0‖ ≤ ‖e1‖ + rho * ‖e0‖ := by
    calc
      ‖e1 - lam2 * e0‖ ≤ ‖e1‖ + ‖lam2 * e0‖ := norm_sub_le _ _
      _ = ‖e1‖ + ‖lam2‖ * ‖e0‖ := by rw [norm_mul]
      _ ≤ ‖e1‖ + rho * ‖e0‖ := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hnorm2 (norm_nonneg e0))
  have hnumB : ‖lam1 * e0 - e1‖ ≤ ‖e1‖ + rho * ‖e0‖ := by
    calc
      ‖lam1 * e0 - e1‖ ≤ ‖lam1 * e0‖ + ‖e1‖ := norm_sub_le _ _
      _ = ‖lam1‖ * ‖e0‖ + ‖e1‖ := by rw [norm_mul]
      _ ≤ rho * ‖e0‖ + ‖e1‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg e0)) (le_refl _)
      _ = ‖e1‖ + rho * ‖e0‖ := by ring
  have hnum (x N : ℝ) (hN : 0 ≤ N) (hx : x ≤ N) :
      x / ‖lam1 - lam2‖ ≤ N / gap := by
    calc
      x / ‖lam1 - lam2‖ ≤ N / ‖lam1 - lam2‖ :=
        div_le_div_of_nonneg_right hx hdenom.le
      _ ≤ N / gap := div_le_div_of_nonneg_left hN hgap hsep
  have hN : 0 ≤ ‖e1‖ + rho * ‖e0‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg hrho (norm_nonneg _))
  rw [hA, hB, norm_div, norm_div]
  calc
    ‖e1 - lam2 * e0‖ / ‖lam1 - lam2‖ + ‖lam1 * e0 - e1‖ / ‖lam1 - lam2‖
      ≤ (‖e1‖ + rho * ‖e0‖) / gap + (‖e1‖ + rho * ‖e0‖) / gap :=
        add_le_add (hnum _ _ hN hnumA) (hnum _ _ hN hnumB)
    _ = (2 * (‖e1‖ + rho * ‖e0‖)) / gap := by ring

/-- Полная finite-mode траектория без абстрактных A/B: явные
коэффициенты восстанавливаются из e₀,e₁, после чего каждый вносит
оценку через обратный root gap. Это консервативный алгебраический
префактор, НЕ сам численный κ оптимального обучающего алгоритма. -/
theorem hb_two_root_l2_initial_gap_bound {ι : Type*} [Fintype ι]
    (e : ℕ → EuclideanSpace ℂ ι) (t beta lam1 lam2 : ι → ℂ)
    (rho gap : ι → ℝ)
    (hrec : ∀ n i, e (n + 2) i = t i * e (n + 1) i - beta i * e n i)
    (hroot1 : ∀ i, lam1 i ^ 2 - t i * lam1 i + beta i = 0)
    (hroot2 : ∀ i, lam2 i ^ 2 - t i * lam2 i + beta i = 0)
    (hnorm1 : ∀ i, ‖lam1 i‖ ≤ rho i) (hnorm2 : ∀ i, ‖lam2 i‖ ≤ rho i)
    (hgap : ∀ i, 0 < gap i) (hsep : ∀ i, gap i ≤ ‖lam1 i - lam2 i‖)
    (n : ℕ) :
    ‖e n‖ ≤ Real.sqrt (∑ i,
      ((2 * (‖e 1 i‖ + rho i * ‖e 0 i‖) / gap i) * rho i ^ n) ^ 2) := by
  let A : ι → ℂ := fun i => (e 1 i - lam2 i * e 0 i) / (lam1 i - lam2 i)
  let B : ι → ℂ := fun i => (lam1 i * e 0 i - e 1 i) / (lam1 i - lam2 i)
  have hne (i : ι) : lam1 i ≠ lam2 i := by
    have hd : 0 < ‖lam1 i - lam2 i‖ := (hgap i).trans_le (hsep i)
    intro heq
    rw [heq, sub_self, norm_zero] at hd
    exact (lt_irrefl 0) hd
  have h0 (i : ι) : e 0 i = A i + B i := by
    simpa only [A, B] using (hb_distinct_root_init (e 0 i) (e 1 i)
      (lam1 i) (lam2 i) (hne i)).1
  have h1 (i : ι) : e 1 i = A i * lam1 i + B i * lam2 i := by
    simpa only [A, B] using (hb_distinct_root_init (e 0 i) (e 1 i)
      (lam1 i) (lam2 i) (hne i)).2
  have hbound : ‖e n‖ ≤ Real.sqrt (∑ i, ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2) :=
    hb_two_root_l2_weighted_bound e t beta lam1 lam2 A B rho
      hrec hroot1 hroot2 h0 h1 hnorm1 hnorm2 n
  have hcoef (i : ι) : ‖A i‖ + ‖B i‖ ≤
      (2 * (‖e 1 i‖ + rho i * ‖e 0 i‖) / gap i) := by
    exact hb_distinct_root_coefficient_sum_bound
      (e 0 i) (e 1 i) (lam1 i) (lam2 i) (A i) (B i)
      (rho i) (gap i) (hnorm1 i) (hnorm2 i) (hgap i) (hsep i) rfl rfl
  have hstep (i : ι) : ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2 ≤
      ((2 * (‖e 1 i‖ + rho i * ‖e 0 i‖) / gap i) * rho i ^ n) ^ 2 := by
    have hrho : 0 ≤ rho i := (norm_nonneg (lam1 i)).trans (hnorm1 i)
    have hp : 0 ≤ rho i ^ n := pow_nonneg hrho n
    have hmul : (‖A i‖ + ‖B i‖) * rho i ^ n ≤
        (2 * (‖e 1 i‖ + rho i * ‖e 0 i‖) / gap i) * rho i ^ n :=
      mul_le_mul_of_nonneg_right (hcoef i) hp
    exact pow_le_pow_left₀
      (mul_nonneg (add_nonneg (norm_nonneg (A i)) (norm_nonneg (B i))) hp) hmul 2
  have hsum : (∑ i, ((‖A i‖ + ‖B i‖) * rho i ^ n) ^ 2) ≤
      ∑ i, ((2 * (‖e 1 i‖ + rho i * ‖e 0 i‖) / gap i) * rho i ^ n) ^ 2 :=
    Finset.sum_le_sum fun i _ => hstep i
  exact hbound.trans (Real.sqrt_le_sqrt hsum)

/-- Комплексная вторая рекуррента исходной пары Heavy Ball.
Два шага исключают скорость `v`; свободный коэффициент равен
`β + η·(1−β)`, а не `β` из канонического многочлена
`λ²−(1+β−η)λ+β`. Это только точное алгебраическое тождество. -/
theorem hb_pair_second_order_complex (e v : ℕ → ℂ) (eta beta : ℝ)
    (herr : ∀ n, e (n + 1) = (1 - (eta : ℂ)) * e n + v n)
    (hvel : ∀ n, v (n + 1) = (beta : ℂ) * v n - (eta : ℂ) * e n) :
    ∀ n, e (n + 2) =
      (1 + (beta : ℂ) - eta) * e (n + 1)
        - ((beta : ℂ) + eta * (1 - (beta : ℂ))) * e n := by
  intro n
  calc
    e (n + 2) = (1 - (eta : ℂ)) * e (n + 1) + v (n + 1) := by
      simpa only [Nat.add_assoc] using herr (n + 1)
    _ = (1 + (beta : ℂ) - eta) * e (n + 1)
        - ((beta : ℂ) + eta * (1 - (beta : ℂ))) * e n := by
      rw [hvel n]
      have hv : v n = e (n + 1) - (1 - (eta : ℂ)) * e n := by
        rw [herr n]
        ring
      rw [hv]
      ring

/-- Модально-зависимая L²-оценка траектории исходной пары
Heavy Ball с различными корнями. Характеристический многочлен имеет
свободный коэффициент `β + η·(1−β)`, а не канонический `β`.
Префактор получен из начальных ошибок и root gap; теорема не
утверждает глобальную сходимость обучения или κ-оптимальность. -/
theorem hb_pair_l2_initial_gap_bound {ι : Type*} [Fintype ι]
    (e v : ℕ → EuclideanSpace ℂ ι) (eta beta : ι → ℝ)
    (lam1 lam2 : ι → ℂ) (rho gap : ι → ℝ)
    (herr : ∀ n i, e (n + 1) i =
      (1 - (eta i : ℂ)) * e n i + v n i)
    (hvel : ∀ n i, v (n + 1) i =
      (beta i : ℂ) * v n i - (eta i : ℂ) * e n i)
    (hroot1 : ∀ i, lam1 i ^ 2
      - (1 + (beta i : ℂ) - eta i) * lam1 i
      + ((beta i : ℂ) + eta i * (1 - (beta i : ℂ))) = 0)
    (hroot2 : ∀ i, lam2 i ^ 2
      - (1 + (beta i : ℂ) - eta i) * lam2 i
      + ((beta i : ℂ) + eta i * (1 - (beta i : ℂ))) = 0)
    (hnorm1 : ∀ i, ‖lam1 i‖ ≤ rho i) (hnorm2 : ∀ i, ‖lam2 i‖ ≤ rho i)
    (hgap : ∀ i, 0 < gap i) (hsep : ∀ i, gap i ≤ ‖lam1 i - lam2 i‖)
    (n : ℕ) :
    ‖e n‖ ≤ Real.sqrt (∑ i,
      ((2 * (‖e 1 i‖ + rho i * ‖e 0 i‖) / gap i) * rho i ^ n) ^ 2) := by
  have hsecond : ∀ n i, e (n + 2) i =
      (1 + (beta i : ℂ) - eta i) * e (n + 1) i
        - ((beta i : ℂ) + eta i * (1 - (beta i : ℂ))) * e n i := by
    intro n i
    exact hb_pair_second_order_complex (fun k => e k i) (fun k => v k i)
      (eta i) (beta i) (fun k => herr k i) (fun k => hvel k i) n
  exact hb_two_root_l2_initial_gap_bound e
    (fun i => 1 + (beta i : ℂ) - eta i)
    (fun i => (beta i : ℂ) + eta i * (1 - (beta i : ℂ)))
    lam1 lam2 rho gap hsecond hroot1 hroot2 hnorm1 hnorm2 hgap hsep n

/-- Перенос L²-оценки исходной пары Heavy Ball на полный
ортонормированный базис. Используется точный свободный коэффициент
`β + η·(1−β)`, а не коэффициент `β` канонической рекурренты.
Равенство нормы базиса сохраняет оценку без дополнительных потерь;
глобальная сходимость обучения и κ-оптимальность не утверждаются. -/
theorem hb_pair_orthonormal_initial_gap_bound
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (e v : ℕ → E)
    (eta beta : ι → ℝ) (lam1 lam2 : ι → ℂ) (rho gap : ι → ℝ)
    (herr : ∀ n i, b.repr (e (n + 1)) i =
      (1 - (eta i : ℂ)) * b.repr (e n) i + b.repr (v n) i)
    (hvel : ∀ n i, b.repr (v (n + 1)) i =
      (beta i : ℂ) * b.repr (v n) i - (eta i : ℂ) * b.repr (e n) i)
    (hroot1 : ∀ i, lam1 i ^ 2
      - (1 + (beta i : ℂ) - eta i) * lam1 i
      + ((beta i : ℂ) + eta i * (1 - (beta i : ℂ))) = 0)
    (hroot2 : ∀ i, lam2 i ^ 2
      - (1 + (beta i : ℂ) - eta i) * lam2 i
      + ((beta i : ℂ) + eta i * (1 - (beta i : ℂ))) = 0)
    (hnorm1 : ∀ i, ‖lam1 i‖ ≤ rho i) (hnorm2 : ∀ i, ‖lam2 i‖ ≤ rho i)
    (hgap : ∀ i, 0 < gap i) (hsep : ∀ i, gap i ≤ ‖lam1 i - lam2 i‖)
    (n : ℕ) :
    ‖e n‖ ≤ Real.sqrt (∑ i,
      ((2 * (‖b.repr (e 1) i‖ + rho i * ‖b.repr (e 0) i‖) / gap i)
        * rho i ^ n) ^ 2) := by
  rw [← b.repr.norm_map (e n)]
  exact hb_pair_l2_initial_gap_bound (fun k => b.repr (e k))
    (fun k => b.repr (v k)) eta beta lam1 lam2 rho gap
    herr hvel hroot1 hroot2 hnorm1 hnorm2 hgap hsep n

/-- Векторный аналог `hb_pair_second_order`: для координатных пар `(e i, v i)` та же
рекуррентная формула выполняется покоординатно. -/
theorem hb_pair_second_order_vec (e v : ℕ → k → ℝ) (eta beta : ℝ)
    (herr : ∀ n i, e (n + 1) i = (1 - eta) * e n i + v n i)
    (hvel : ∀ n i, v (n + 1) i = beta * v n i - eta * e n i) :
    ∀ n i, e (n + 2) i = (1 + beta - eta) * e (n + 1) i - (beta + eta * (1 - beta)) * e n i :=
  fun n i => Hagi.Optimization.HBRate.hb_pair_second_order (fun m => e m i) (fun m => v m i) eta beta
    (fun m => herr m i) (fun m => hvel m i) n


/-- **Оптимальные параметры дают точный темп ρ на всём спектре**:
при `(η, β) = (4/(√L+√μ)², ((√L−√μ)/(√L+√μ))²)` любой корень
характеристического полинома любой моды `λ ∈ [μ, L]` имеет
`normSq = β = ρ²`. -/
theorem hb_general_rate_root (L mu lam : ℝ) (hμ : 0 < mu) (hL : mu < L)
    (hlam : mu ≤ lam) (hlamL : lam ≤ L) (z : ℂ)
    (hroot : z ^ 2 - ((1 + ((Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu)) ^ 2
        - (4 / (Real.sqrt L + Real.sqrt mu) ^ 2) * lam : ℝ) : ℂ) * z
        + (((Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu)) ^ 2 : ℝ) = 0) :
    z.normSq = ((Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu)) ^ 2 := by
  set rho := (Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu) with hrho
  set eta := 4 / (Real.sqrt L + Real.sqrt mu) ^ 2 with heta
  set beta := rho ^ 2 with hbeta
  have hmuL : mu ≤ L := le_of_lt hL
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_trans hμ.le hmuL)
  have hsqm : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hμ.le
  have hsq_lt : Real.sqrt mu < Real.sqrt L := by
    by_contra h
    push Not at h
    have h1 := Real.sqrt_nonneg L
    have h2 := Real.sqrt_nonneg mu
    nlinarith [hsqL, hsqm, hL]
  have hpos_diff : 0 < Real.sqrt L - Real.sqrt mu := by linarith
  have hsum_pos : 0 < Real.sqrt L + Real.sqrt mu := by
    have := Real.sqrt_nonneg L
    have := Real.sqrt_pos.mpr hμ
    linarith
  have hrho_pos : 0 < rho := by rw [hrho]; positivity
  have hrho_lt : rho < 1 := by
    rw [hrho, div_lt_one hsum_pos]
    have hsp := Real.sqrt_pos.mpr hμ
    linarith
  have hβpos : 0 < beta := by rw [hbeta]; positivity
  have hβ1 : beta < 1 := by rw [hbeta]; nlinarith
  have hwin := hb_general_window L mu lam hμ hmuL hlam hlamL
  have hlampos : 0 < lam := lt_of_lt_of_le hμ hlam
  exact hb_spectral_mode beta eta lam hβpos hβ1 hlampos hwin.1 hwin.2 z hroot

/-- Темп `ρ` из `(L, μ)` равен классическому `(√κ−1)/(√κ+1)` при `κ = L/μ`. -/
theorem hb_rate_eq_kappa (L mu : ℝ) (hμ : 0 < mu) (hL : 0 < L) :
    (Real.sqrt L - Real.sqrt mu) / (Real.sqrt L + Real.sqrt mu)
      = (Real.sqrt (L / mu) - 1) / (Real.sqrt (L / mu) + 1) := by
  have hsq : Real.sqrt (L / mu) = Real.sqrt L / Real.sqrt mu :=
    Real.sqrt_div hL.le mu
  rw [hsq]
  have hpos : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hμ
  have hne : Real.sqrt mu ≠ 0 := hpos.ne'
  field_simp

end Hagi.Optimization.HBRate

namespace Hagi.Optimization.MomentumHB

/-! ## Сравнение границ устойчивости: NAG строже heavy-ball при `m > 0`

Характеристические полиномы шага с моментом `m` и скоростью `η` на моде кривизны `λ`:

* heavy-ball: `p = 1 + m − ηλ`, `q = m`; по критерию Джури (`Hagi.Math.Foundations.Jury`)
  `|m| < 1 ∧ 0 < ηλ < 2(1+m)`;
* Nesterov: `p = (1+m)(1−ηλ)`, `q = m(1−ηλ)`; по Джури
  `|m| < 1 ∧ 0 < ηλ < 2(1+m)/(1+2m)`.

**Содержание.** При `m > 0` верхняя граница NAG строго меньше границы HB, и полоса между ними
непуста (`nag_bound_lt_hb`, `gap_exists`); при `m = 0` границы совпадают (`bounds_agree_at_zero`).
Значит пара `(η*, m*)`, оптимальная для HB, **непереносима** в NAG: она может лежать в полосе.

Численно (`docs/THEORY-BOOK.md` P2-177): при `m = 0.9` граница HB `3.80`, NAG `1.36`; в полосе
(`ηλ = 2.0`) радиус HB `0.949` (устойчив), NAG `2.293` (неустойчив). Перенос `(η*, m*) = (3.874,
0.521)` от моды `λ = 0.02` на спектр `0.02…1.0` даёт худший радиус NAG `4.69` при HB `2.11`.
-/

/-- Верхняя граница шага heavy-ball `2(1+m)`. -/
def hbBound (m : ℝ) : ℝ := 2 * (1 + m)

/-- Верхняя граница шага Nesterov `2(1+m)/(1+2m)`. -/
noncomputable def nagBound (m : ℝ) : ℝ := 2 * (1 + m) / (1 + 2 * m)

/-- **При положительном моменте граница NAG строго уже.** -/
theorem nag_bound_lt_hb {m : ℝ} (hm : 0 < m) : nagBound m < hbBound m := by
  unfold nagBound hbBound
  have hpos : 0 < 1 + 2 * m := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- **Существует шаг, устойчивый для heavy-ball и неустойчивый для NAG.** -/
theorem gap_exists {m : ℝ} (hm : 0 < m) : ∃ s : ℝ, s < hbBound m ∧ nagBound m < s := by
  refine ⟨(nagBound m + hbBound m) / 2, ?_, ?_⟩
  · linarith [nag_bound_lt_hb hm]
  · linarith [nag_bound_lt_hb hm]

/-- **При нулевом моменте границы совпадают**: расхождение создаётся именно моментом. -/
theorem bounds_agree_at_zero : nagBound 0 = hbBound 0 := by
  unfold nagBound hbBound
  norm_num

/-! ## Момент: усиление батча против радиуса

`momentum` в модели — константа `0.9` (`optimal_lm.py:407`), но её
эффект
**производный**: эффективный батч растёт как `(1+μ)/(1−μ)`
(`beff_mom`),
а граница устойчивости NAG — `2(1+m)/(1+2m)` (`nagBound`, P2-177).
Отношение «усиление на единицу радиуса»:

`(1+m)/(1−m) ÷ (2(1+m)/(1+2m)) = (1+2m)/(2(1−m))`

Численно (`docs/THEORY-BOOK.md` P2-246): `m = 0` — усиление `1×`,
радиус `2.000`; `m = 0.9` — `19×`, радиус `1.357` (**`−32 %`**);
`m = 0.95` — `39×`, радиус `1.345` (**`−0.9 %`** от `0.9`).
**Радиус почти плоский, усиление экспоненциальное** —
момент почти
бесплатен по устойчивости.

`momentum_ratio_mono` — отношение строго растёт по `m` при `0 ≤ m <
1`,
то есть **больший момент всегда лучше по критерию
«усиление на
единицу радиуса»**. Это формальное обоснование для `m =
0.95`.

**Оговорка.** `nagBound` — достаточное условие для
**квадратичной**
модели; на реальном ландшафте перенос процента
радиуса не гарантирован,
поэтому теорема обосновывает **направление**, а не
величину.
-/

/-- **Усиление на единицу радиуса растёт по моменту.**
    Для `0 ≤ m₁ < m₂ < 1` отношение `(1+2m)/(2(1−m))`
    строго возрастает: больший момент всегда лучше. -/
theorem momentum_ratio_mono {m₁ m₂ : ℝ} (_h₁ : 0 ≤ m₁) (h₂ : m₁ < m₂)
    (h₃ : m₂ < 1) :
    (1 + 2 * m₁) / (2 * (1 - m₁)) < (1 + 2 * m₂) / (2 * (1 - m₂)) := by
  have e₁ : (0 : ℝ) < 2 * (1 - m₁) := by linarith
  have e₂ : (0 : ℝ) < 2 * (1 - m₂) := by linarith
  rw [div_lt_div_iff₀ e₁ e₂]
  nlinarith

/-- **Усиление батча**: `(1+μ)/(1−μ)` при `0 ≤ μ < 1` не меньше
    `1`. -/
theorem momentum_amplification_ge_one {m : ℝ} (h₁ : 0 ≤ m) (h₂ : m < 1) :
    1 ≤ (1 + m) / (1 - m) := by
  have d : (0 : ℝ) < 1 - m := by linarith
  rw [le_div_iff₀ d]
  linarith

end Hagi.Optimization.MomentumHB
