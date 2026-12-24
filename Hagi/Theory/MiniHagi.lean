/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Runtime.CertChecker
import Hagi.Theory.Continual
import Mathlib.Tactic

/-!
# Мост к бенчу Mini-HAGI

Бит потребления, связывающий пять сертифицированных компонент бенча
в ОДИН запуск на реальном корпусе
(`scripts/bench_bridge.py`, `--mode mini-hagi`): обучение ствола
(форма допуска), рост волокон (запас), непрерывный GPM
(проекция на оболочку), тернарное квантование (гейт)
и остановка Ville по отложенной выборке.

## Правило канонической цели

Неоднородные фазы связаны ОДНИМ показателем — канонической целью
`miniHagiCanonical a b = (a + b) / 2`, средним MSE по всем живым
задачам. Каждый шаг траектории записывает obj = каноническую цель
ТЕКУЩЕГО состояния модели, допускается только по измеренному
каноническому падению > 0, а исполняемая проверка
`Hagi.Runtime.CertChecker.checkTrajectory` перепроверяет всю цепочку.

## Мосты

`mini_hagi_canonical_drop`: невозрастание по каждой задаче хотя бы
с одним строгим убыванием влечёт строгое каноническое падение —
поэтому допуск каждой фазы (измеренный на её собственной задаче)
законен на канонической цепочке, если потери по остальным задачам
не растут.

`mini_hagi_gpm_canonical_descent`: мост фазы C —
`Hagi.Theory.ContinualBench.gpm_bench_bridge` делает потери на задаче A
РОВНО инвариантными при шаге GPM, поэтому измеренное убывание на
задаче B есть каноническое убывание: непрерывное обучение убывает
каноническую цель с нулевым забыванием, сертифицированно.

## Ограничения

1. Модель — линейная голова над ФИКСИРОВАННЫМ стволом байтовых
   признаков (семейство): нулевое забывание GPM и механика роста
   — утверждения о линейном выходном слое; нелинейный ствол (режим)
   остаётся своим отдельным сертифицированным бенчем.
2. η = 1/10 фиксировано с кандидатами, привязанными к сетке; допуск —
   охраняемое измеренное падение (доказуемый минимум).
3. Корпус ЖИВОЙ и отсекается между сессиями (185 → ~31
   пригодных); бенч требует N > 0 и сообщает N во время выполнения.
4. Отвергнутые рост/квантование и ни разу не сработавшая остановка —
   честные ИСХОДЫ (телеметрия), а не сбои.
-/

namespace Hagi.Theory.MiniHagi

/-- Каноническая цель: среднее MSE по живым задачам. -/
noncomputable def miniHagiCanonical (a b : ℝ) : ℝ := (a + b) / 2

/-- **mini_hagi_canonical_drop**: если потери ни по одной задаче не
растут и хотя бы по одной строго убывают, каноническая цель
строго убывает — контракт допуска, который каждая фаза mini-HAGI
выполняет на общей цепочке. -/
theorem mini_hagi_canonical_drop {a a' b b' : ℝ}
    (ha : a' ≤ a) (hb : b' ≤ b)
    (h : a' < a ∨ b' < b) :
    miniHagiCanonical a' b' < miniHagiCanonical a b := by
  unfold miniHagiCanonical
  rcases h with h | h <;> linarith

/-- **mini_hagi_gpm_canonical_descent**: мост фазы C.
Шаг GPM (каждая строка `ΔW` ортогональна каждому входу задачи A)
оставляет потери бенча на задаче A РОВНО инвариантными
(`Hagi.Theory.ContinualBench.gpm_bench_bridge`); тогда измеренное убывание
потерь на задаче B влечёт строгое убывание канонической цели —
непрерывное обучение убывает вдоль цепочки с сертифицированным
нулевым забыванием. -/
theorem mini_hagi_gpm_canonical_descent
    {n KA KB : ℕ} (W ΔW : Matrix (Fin 1) (Fin n) ℝ)
    (xsA : Fin KA → (Fin n → ℝ)) (ysA : Fin KA → ℝ)
    (xsB : Fin KB → (Fin n → ℝ)) (ysB : Fin KB → ℝ)
    (horth : Hagi.Step.gpmOrth ΔW xsA)
    (hB : Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xsB ysB < Hagi.Theory.ContinualBench.gpmBenchLoss W xsB ysB) :
    miniHagiCanonical (Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xsA ysA)
        (Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xsB ysB)
      < miniHagiCanonical (Hagi.Theory.ContinualBench.gpmBenchLoss W xsA ysA)
        (Hagi.Theory.ContinualBench.gpmBenchLoss W xsB ysB) := by
  have hA : Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xsA ysA
      = Hagi.Theory.ContinualBench.gpmBenchLoss W xsA ysA :=
    Hagi.Theory.ContinualBench.gpm_bench_bridge W ΔW xsA ysA horth
  exact mini_hagi_canonical_drop (le_of_eq hA)
      (le_of_lt hB) (Or.inr hB)
end Hagi.Theory.MiniHagi
