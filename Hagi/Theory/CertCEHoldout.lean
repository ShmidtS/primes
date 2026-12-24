/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Runtime.CertChecker
import Hagi.Theory.Statistics

/-!
# Сертифицированное обучение CE: мост к риску на отложенной выборке

Цикл обучения CE с сертификацией (scripts/bench_bridge.py `--mode
cert-ce`) feeds `Hagi.Runtime.CertChecker` траекториями суррогата
на рациональном softmax с перекрёстной энтропией: точный градиентный
спуск на `Fraction` с `η = 1/L` (`L` — оценка гладкости по Фробениусу
линейного блока, паттерн BlockSmooth), исполняемая проверка допуска
на каждом шаге и телеметрия риска на отложенной выборке.
Этот модуль — мост на уровне смысла:

* `RiskChannel` — контракт точности для полей риска: показания
  `risk`/`risk'` шага равны `holdoutMean` таблицы потерь модели
  на отложенной выборке до и после обновления
  (оговорка: это телеметрия на конечной выборке, честная в том
  смысле, что её убывание НЕ требуется);
* `cert_ce_interpretation` — если исполняемая проверка траектории
  проходит, её данные описывают реальные переходы, а поля риска
  идут по каналу риска, то получаем ОБА вывода: (a) сертифицированную
  телескопическую оценку обучающей цели (через
  `Hagi.Runtime.checkTrajectory_sound` — обучающая CE убывает на
  объявленные величины) И (b) итоговое показание риска равно среднему
  на отложенной выборке для конечной модели — сквозное прочтение
  сертифицированного прогона обучения.

## Честные границы

1. `L` у Python-тренера — это ОЦЕНКА по Фробениусу (эмпирическая
   посылка гладкости из `BlockSmooth`), а не сертифицированная
   оценка гессиана суррогата; сертифицируется точный допуск каждого
   шага (`checkStep`), а не априорное утверждение о гладкости.
2. Отложенная выборка здесь — фиксированная выборка из `k` точек;
   канал риска — это точное равенство показаний, а результаты о
   смещении отбора остаются за рамками: здесь нигде не утверждается,
   что оценка на отложенной выборке убывает или несмещена при
   выборе модели, зависящем от данных.
-/


namespace Hagi.Theory.CertCEHoldout

open Hagi.Runtime Hagi.Theory.HoldoutRisk
open Hagi.Cert (SystemMetrics StepObligations FloorsKept)

variable {Ω Θ : Type}

/-! ## Канал телеметрии риска -/

/-- Контракт точности для полей риска: показания `risk`/`risk'`
одного шага сертификата равны среднему на отложенной выборке
таблицы потерь модели на отложенной выборке `ωs` —
для модели `θ` до шага и модели `θ'` после шага соответственно. -/
def RiskChannel (ℓ : Θ → Ω → ℝ) (θ θ' : Θ) {k : ℕ} (ωs : Fin k → Ω)
    (d : CertStepData) : Prop :=
  (d.risk : ℝ) = holdoutMean (ℓ θ) ωs
    ∧ (d.risk' : ℝ) = holdoutMean (ℓ θ') ωs

/-! ## Теорема интерпретации -/

/-- **Интерпретация сертифицированного CE**: если исполняемая проверка
траектории проходит, каждый шаг описывает реальные переходы системы,
а поля риска идут по каналу риска на отложенной выборке, то
(a) применима сертифицированная телескопическая оценка — цель обучения
в конечном состоянии не превосходит начальную цель минус сумма
объявленных снижений (обучающая CE убывает), и (b) итоговое показание
риска в точности равно среднему на отложенной выборке для конечной
модели. -/
theorem cert_ce_interpretation {S TaskId : Type}
    {M : SystemMetrics S TaskId} {obl : StepObligations TaskId}
    (t : ℕ → S) (θ : ℕ → Θ) (ℓ : Θ → Ω → ℝ) {k : ℕ} (ωs : Fin k → Ω)
    (start : ℚ) (ds : List CertStepData)
    (hacc : ∀ j, Describes M (t j) (t (j + 1)) (ds.getD j default))
    (hfl : ∀ j : ℕ, FloorsKept M obl (t (j + 1)))
    (hrisk : ∀ j, j < ds.length → RiskChannel ℓ (θ j) (θ (j + 1)) ωs
      (ds.getD j default))
    (hne : ds ≠ [])
    (h : checkTrajectory start ds = true) :
    M.objective (t ds.length) ≤ M.objective (t 0)
        - ∑ j : Fin ds.length, ((ds.getD ↑j default).drop : ℝ)
      ∧ ((ds.getD (ds.length - 1) default).risk' : ℝ)
          = holdoutMean (ℓ (θ ds.length)) ωs := by
  refine ⟨checkTrajectory_sound t start ds hacc hfl h, ?_⟩
  have hlen : 0 < ds.length := List.length_pos_iff.mpr hne
  have h1 := hrisk (ds.length - 1) (by omega)
  rw [Nat.sub_add_cancel hlen] at h1
  exact h1.2

end Hagi.Theory.CertCEHoldout
