/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Runtime.CertChecker
import Hagi.Theory.MiniHagi
import Mathlib.Tactic

/-!
# Мост bench для Mini-HAGI 2 (масштабированный мини-bench)

МАСШТАБИРОВАННЫЙ мини-bench
(`scripts/bench_bridge.py`, `--mode mini-hagi2`) — более глубокий
ствол (2 последовательных блока L1-rms → W1 → ReLU → W2, совместное
обучение конечными разностями через ОБА блока в фазе A), 3
continual-задачи (семейство split), 2 события роста волокон
(каждое с гейтом), накопленные continual-фазы GPM, троичное
квантование (гейт) и критерий остановки Ville holdout, всё
на ОДНОЙ цепочке канонической цели `CertStepData`.

## Правило канонической цели (T = 3)

`miniHagi2Canonical a b c = (a + b + c) / 3` — та же канон-правка
MiniHagi (mean MSE живых задач; шаг допускается только измеренным
канон-ским drop > 0; `Hagi.Runtime.CertChecker.checkTrajectory`
проверяет цепь), инстанцированная на T = 3.

## Мосты

`mini_hagi2_canonical_drop`: невозрастание по каждой задаче хотя бы
с одним строгим убыванием влечёт строгое каноническое падение — контракт
допуска для 3 задач.

`mini_hagi2_gpm_descent`: мост с накопленным GPM — шаг,
ортогональный входным оболочкам ОБЕИХ прошлых задач, оставляет их
bench loss РОВНО инвариантными
(`Hagi.Theory.ContinualBench.gpm_bench_bridge`), поэтому
измеренное убывание на текущей задаче есть каноническое убывание: третья
continual-фаза убывает каноническую цель с
сертифицированным нулевым забыванием обеих прошлых задач.

## Ограничения

1. Ствол из 2 блоков обучается ТОЛЬКО в фазе A (совместные fd-
   градиенты через оба блока, form) и ЗАМОРАЖИВАЕТСЯ
   после: нулевое забывание GPM и механика роста
   — утверждения о линейном выходном слое, поэтому фазы B–E работают
   с линейной головой над признаками замороженного ствола.
2. η = 1/10 с кандидатами, привязанными к сетке (1/10000 для головы /
   сетка кандидатов; рост волокон и признаков входа ствола на
   сетке 1/1000; шаг fd h = 1/1000) — указано в docstring в
   скрипте моста.
3. Корпус ЖИВОЙ и прореживается между сессиями; bench
   утверждает N > 0 и сообщает N во время выполнения.
4. Отклонённые рост/квантование и ни разу не сработавшая остановка — честные
   ИСХОДЫ (телеметрия), а не сбои.
-/

namespace Hagi.Theory.MiniHagi2

/-- The canonical objective: mean MSE over the 3 live tasks. -/
noncomputable def miniHagi2Canonical (a b c : ℝ) : ℝ :=
  (a + b + c) / 3

/-- **mini_hagi2_canonical_drop**: if no task loss grows
and at least one strictly decreases, the 3-task canonical
objective strictly decreases — the admission contract every
mini-hagi2 phase satisfies on the shared chain. -/
theorem mini_hagi2_canonical_drop {a a' b b' c c' : ℝ}
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c)
    (h : a' < a ∨ b' < b ∨ c' < c) :
    miniHagi2Canonical a' b' c' < miniHagi2Canonical a b c := by
  unfold miniHagi2Canonical
  rcases h with h | h | h <;> linarith

/-- **mini_hagi2_gpm_descent**: the accumulated-GPM
bridge for the third continual phase. A step (each row of `ΔW`
orthogonal to every past-task input) leaves the bench losses of
BOTH past tasks EXACTLY invariant
(`Hagi.Theory.ContinualBench.gpm_bench_bridge`); a
measured current-task loss decrease then forces a strict
3-task canonical-objective decrease — continual training
descends the chain with certified zero forgetting on tasks 1
and 2. -/
theorem mini_hagi2_gpm_descent
    {n K1 K2 K3 : ℕ} (W ΔW : Matrix (Fin 1) (Fin n) ℝ)
    (xs1 : Fin K1 → (Fin n → ℝ)) (ys1 : Fin K1 → ℝ)
    (xs2 : Fin K2 → (Fin n → ℝ)) (ys2 : Fin K2 → ℝ)
    (xs3 : Fin K3 → (Fin n → ℝ)) (ys3 : Fin K3 → ℝ)
    (horth1 : Hagi.Step.gpmOrth ΔW xs1)
    (horth2 : Hagi.Step.gpmOrth ΔW xs2)
    (h3 : Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xs3 ys3 <
      Hagi.Theory.ContinualBench.gpmBenchLoss W xs3 ys3) :
    miniHagi2Canonical
        (Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xs1 ys1)
        (Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xs2 ys2)
        (Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xs3 ys3)
      < miniHagi2Canonical
        (Hagi.Theory.ContinualBench.gpmBenchLoss W xs1 ys1)
        (Hagi.Theory.ContinualBench.gpmBenchLoss W xs2 ys2)
        (Hagi.Theory.ContinualBench.gpmBenchLoss W xs3 ys3) := by
  have h1 : Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xs1 ys1
      = Hagi.Theory.ContinualBench.gpmBenchLoss W xs1 ys1 :=
    Hagi.Theory.ContinualBench.gpm_bench_bridge W ΔW xs1 ys1 horth1
  have h2 : Hagi.Theory.ContinualBench.gpmBenchLoss (W + ΔW) xs2 ys2
      = Hagi.Theory.ContinualBench.gpmBenchLoss W xs2 ys2 :=
    Hagi.Theory.ContinualBench.gpm_bench_bridge W ΔW xs2 ys2 horth2
  exact mini_hagi2_canonical_drop (le_of_eq h1)
      (le_of_eq h2) (le_of_lt h3) (Or.inr (Or.inr h3))

end Hagi.Theory.MiniHagi2
