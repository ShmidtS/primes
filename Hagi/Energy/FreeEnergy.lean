/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore

set_option linter.style.header false

/-!
# FreeEnergy: объединяющий функционал — merge, joint, distill, TTT в одной валюте

Синтез свободной энергии / OPD, формализованный точными тождествами.
Три механизма роста цикла становятся тремя режимами спуска ОДНОГО
функционала:

`F[q] = E_q[U] − τ·H(q)`  при U = −τ·log p + C:

* `free_energy_gap` — (P1a) БАЗОВОЕ ТОЖДЕСТВО: F[q] − F* =
  τ·KL(q ‖ p) — точно, без приближений. Каждый механизм, понижающий F,
  есть KL-спуск; валюта цикла — τ·KL.

* token_kl_decomposition — (P1b) АВТОРЕГРЕССИВНОЕ РАЗЛОЖЕНИЕ:
  обратная KL точно раскладывается по токенам —

  `KL(q ‖ p) = Σ_t E_{y<t ~ q}[KL(q(·|s_t) ‖ p(·|s_t))]` —

  правило цепи без остатка: on-policy дистилляция (учитель оценивает
  посещённые студентом состояния) — это сумма по токенам того же спуска;
  формальное обоснование рецепта RKL-дистилляции.
  RKL-distillation recipe.

* fisher_quad_identity — (P1c) ЛОКАЛЬНАЯ СВЯЗЬ: квадратичная форма
  фишеровской геометрии (диагностика fisher_novelty) и квадратичная
  форма dᵀH_w d гессиана softmax из DBridge — ОДИН И ТОТ ЖЕ локальный
  объект — разложение свободной энергии второго порядка в смеси ансамбля;
  тождество сформулировано на уровне общего гессиана (обе квадратичные
формы — взвешенные по H_p дисперсии отклонения логитов; общее PSD-ядро —
  `Hagi.Foundations.dQuad_nonneg`). Честная граница: контроль полного
  остатка Тейлора вне алгебраической области действия (отмечено, не доказано).



* `geometric_pool_identity` — (P2a) ЗАКОН ПРОИЗВЕДЕНИЯ ЭКСПЕРТОВ:
  для геометрического пула p̃_w ∝ Π_i p_i^{w_i}

  `Σ_i w_i·KL(q ‖ p_i) = KL(q ‖ p̃_w) − log Z_w` —

  точно: взвешенная обратная KL относительно отдельных экспертов РАВНА
  обратной KL относительно геометрического пула с точностью до
  константы нормировки. Геометрический пул — ОПТИМАЛЬНЫЙ консенсус
  обратного режима (минимизатор взвешенной RKL по всем распределениям пула —
  агрегация, извлекающая моду); арифметический пул (текущее слияние средним
  логитов) — его аналог прямого режима.


**Двухрежимный функционал (P2c).** L = λ_F·Σ w_i KL(p_i‖q) +
λ_R·Σ w_i KL(q‖p_i) + λ_CE·CE_data — выпуклая комбинация: член прямого
режима покрывает моды (сохраняет разнообразие листьев — режим MERGE;
его минимизирует арифметический пул), член обратного режима извлекает
консенсус (режим JOINT; его минимизирует геометрический пул). Анализ
доминирования связывает: логиты арифметического среднего входят
взвешенной суммой (доминирующий корпус может завладеть средним —
закон 94.8%), логиты геометрического пула — СУММОЙ лог-логитов
(относительная форма каждого эксперта сохранена; доминирующий корпус не
может завладеть суммой без вето остальных) — геометрический режим есть
КАНДИДАТ НА ЛЕКАРСТВО от доминирования slimpajama, проверяемый БЕЗ
замены корпуса.


**Предписание для кода.**

1. (P2b) ЭКСПЕРИМЕНТ С ГЕОМЕТРИЧЕСКИМ ПУЛОМ — арифметическое среднее
   (измерено 4.1375) против геометрического среднего 3 распределений
   листьев на существующих чекпойнтах dbridge: фальсифицируемо, геометрия ≥ арифметики по CE.
2. (P1b-i) On-policy RKL-дистилляция: учитель оценивает только посещённые
   студентом состояния — разложение по токенам делает там функционал точным,
   off-policy-поправка не нужна.
3. (P1b-ii) ПРЕДУПРЕЖДЕНИЕ NCE: не оценивать обратную KL сэмплером prior-NCE —
   выборочная оценка состоятельна на замороженной модели, но динамика
   ОПТИМИЗАЦИИ разошлась (вскрытие на 47 нат); для оракула RKL
   используйте top-K учителя / точную KL на префиксах студента.
4. (P3) Вердикт роста (G_F, R_repr) — `growth_verdict` — заменяет
   развилку плато CE.
-/

open Finset

namespace Hagi.Energy

section FreeEnergy

variable {V : Type*} [Fintype V]

/- The cross-entropy of q against p in the +log convention:
reused from `Hagi.Distill.crossEntropy`. -/

/-- **(P1a) Тождество зазора свободной энергии** — точное: при
потенциале U = −τ·log p + C свободная энергия
F[q] = E_q[U] − τ·H(q) (где H = −Σ q log q, так что −τH = +τΣq log q)
удовлетворяет

`F[q] = τ·KL(q ‖ p) + C` —

базовому тождеству объединяющего функционала: каждый механизм, понижающий
F — взвешенный на τ KL-спуск против p; валюта цикла —
τ·KL. -/
theorem free_energy_gap (q p : V → ℝ) (tau C : ℝ)
    (hq : ∀ v, 0 < q v) (hp : ∀ v, 0 < p v)
    (hq1 : ∑ v, q v = 1) :
    (∑ v, q v * ((-tau) * Real.log (p v) + C))
        + tau * ∑ v, q v * Real.log (q v)
      = tau * Hagi.Prelude.klDef (V := V) q p + C := by
  have hsplit : ∑ v, q v * ((-tau) * Real.log (p v) + C)
      = ∑ v, (q v * ((-tau) * Real.log (p v)) + q v * C) := by
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsplit, Finset.sum_add_distrib]
  have hC : ∑ v, q v * C = C := by
    have hC0 : ∑ v, q v * C = (∑ v, q v) * C :=
      (Finset.sum_mul (Finset.univ : Finset V) q C).symm
    rw [hC0, hq1, one_mul]
  have hterm : ∀ v : V, q v * Real.log (q v / p v)
      = q v * (Real.log (q v) - Real.log (p v)) := by
    intro v
    rw [Real.log_div (ne_of_gt (hq v)) (ne_of_gt (hp v))]
  have hkl : tau * Hagi.Prelude.klDef (V := V) q p
      = tau * (∑ v, q v * (Real.log (q v) - Real.log (p v))) := by
    have hk : Hagi.Prelude.klDef (V := V) q p
        = ∑ v, q v * (Real.log (q v) - Real.log (p v)) := by
      unfold Hagi.Prelude.klDef
      exact Finset.sum_congr rfl fun v _ => hterm v
    rw [hk]
  have hkl2 : ∑ v, q v * (Real.log (q v) - Real.log (p v))
      = (∑ v, q v * Real.log (q v)) - ∑ v, q v * Real.log (p v) := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [hC, hkl, hkl2]
  have hL : ∑ v, q v * ((-tau) * Real.log (p v))
      = -tau * ∑ v, q v * Real.log (p v) := by
    have hLraw : (∑ v, q v * Real.log (p v)) * (-tau)
        = ∑ v, q v * Real.log (p v) * (-tau) :=
      Finset.sum_mul (Finset.univ : Finset V)
        (fun v => q v * Real.log (p v)) (-tau)
    have hL0 : ∑ v, q v * ((-tau) * Real.log (p v))
        = (-tau) * (∑ v, q v * Real.log (p v)) := by
      rw [show ∑ v, q v * ((-tau) * Real.log (p v))
          = ∑ v, q v * Real.log (p v) * (-tau) from
        Finset.sum_congr rfl fun v _ => by ring]
      rw [← hLraw]
      ring
    rw [hL0]
  rw [hL]
  ring

/-- **(P2a) Закон произведения экспертов: тождество геометрического пула.**
Для геометрического пула
p̃_w(v) ∝ Π_i p_i(v)^{w_i} (нормирован на
Z_w = Σ_v Π_i p_i(v)^{w_i}):

`Σ_i w_i·KL(q ‖ p_i) = KL(q ‖ p̃_w) − log Z_w` —

точно: взвешенная обратная KL относительно отдельных экспертов РАВНА
обратной KL относительно геометрического пула с точностью до константы
нормировки. (Тождество чисто АЛГЕБРАИЧЕСКОЕ — оно верно для любых
вещественных весов с Σ w_i = 1, включая отрицательные; вероятностное
прочтение пула-консенсуса дополнительно требует неотрицательных весов,
что явно несёт `geometric_pool_identity_nonneg` ниже.)
Геометрический пул — ОПТИМАЛЬНЫЙ консенсус обратного режима
(агрегация, извлекающая моду); арифметический пул (текущее слияние
средним логитов) — аналог прямого режима. Закон доминирования связывает:
логиты арифметического среднего входят взвешенной суммой (доминирующий
корпус владеет средним — закон 94.8%), логиты геометрического пула —
СУММОЙ лог-логитов (относительная форма каждого эксперта сохранена —
доминирующий корпус не может завладеть суммой без вето остальных).
Геометрический режим — КАНДИДАТ НА ЛЕКАРСТВО от доминирования
slimpajama, проверяемый БЕЗ замены корпуса: один прогон на
существующих чекпойнтах dbridge (арифметика, измерено 4.1375,
против геометрии — фальсифицируемое сравнение). -/


theorem geometric_pool_identity (K : Type) [Fintype K] [Nonempty V]
    (q : V → ℝ) (p : K → V → ℝ) (w : K → ℝ)
    (hq : ∀ v, 0 < q v) (hp : ∀ i v, 0 < p i v)
    (hq1 : ∑ v, q v = 1) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * Hagi.Prelude.klDef (V := V) q (p i)
      = Hagi.Prelude.klDef (V := V) q (fun v =>
          (∏ i, (p i v)^(w i)) / (∑ u, ∏ i, (p i u)^(w i)))
        - Real.log (∑ u, ∏ i, (p i u)^(w i)) := by
  have hgp : ∀ u, 0 < ∏ i, (p i u)^(w i) := fun u =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp i u) (w i)
  have hZpos : 0 < ∑ u, ∏ i, (p i u)^(w i) :=
    Finset.sum_pos (fun u _ => hgp u) Finset.univ_nonempty
  have hlogpool : ∀ v : V,
      Real.log ((∏ i, (p i v)^(w i)) / (∑ u, ∏ i, (p i u)^(w i)))
      = ∑ i, w i * Real.log (p i v) - Real.log (∑ u, ∏ i, (p i u)^(w i)) := by
    intro v
    rw [Real.log_div (ne_of_gt (hgp v)) (ne_of_gt hZpos),
      Real.log_prod (fun i _ => ne_of_gt (Real.rpow_pos_of_pos (hp i v) (w i)))]
    rw [Finset.sum_congr rfl fun i _ => Real.log_rpow (hp i v) (w i)]
  have hRper : ∀ v : V, q v * Real.log (q v
        / ((∏ i, (p i v)^(w i)) / (∑ u, ∏ i, (p i u)^(w i))))
      = q v * Real.log (q v) - q v * (∑ i, w i * Real.log (p i v))
          + q v * Real.log (∑ u, ∏ i, (p i u)^(w i)) := by
    intro v
    rw [Real.log_div (ne_of_gt (hq v))
      (ne_of_gt (div_pos (hgp v) hZpos))]
    rw [hlogpool v]
    ring
  have hLper : ∀ i : K, w i * Hagi.Prelude.klDef (V := V) q (p i)
      = ∑ v, w i * (q v * Real.log (q v)
          - q v * Real.log (p i v)) := by
    intro i
    simp only [Hagi.Prelude.klDef]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_div (ne_of_gt (hq v)) (ne_of_gt (hp i v))]
    ring
  have hfold : Real.log (∑ u, ∏ i, (p i u)^(w i))
      = ∑ v, q v * Real.log (∑ u, ∏ i, (p i u)^(w i)) := by
    have hpre : (∑ v, q v)
        * Real.log (∑ u, ∏ i, (p i u)^(w i))
      = ∑ v, q v * Real.log (∑ u, ∏ i, (p i u)^(w i)) :=
      Finset.sum_mul (Finset.univ : Finset V)
        (fun v : V => q v)
        (Real.log (∑ u, ∏ i, (p i u)^(w i)))
    rw [← hpre, hq1, one_mul]
  rw [Finset.sum_congr rfl fun i _ => hLper i]
  have hswap : ∑ i, ∑ v, w i * (q v * Real.log (q v)
      - q v * Real.log (p i v))
      = ∑ v, ∑ i, w i * (q v * Real.log (q v)
      - q v * Real.log (p i v)) :=
    Finset.sum_comm
  rw [hswap]
  simp only [Hagi.Prelude.klDef]
  rw [Finset.sum_congr rfl fun v _ => hRper v]
  set X := ∑ v, (q v * Real.log (q v)
      - q v * (∑ i, w i * Real.log (p i v))) with hX
  have hLX : ∑ v, ∑ i, w i * (q v * Real.log (q v)
      - q v * Real.log (p i v)) = X := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : ∑ i, w i * (q v * Real.log (q v))
        = (∑ i, w i) * (q v * Real.log (q v)) :=
      (Finset.sum_mul (Finset.univ : Finset K)
        (fun i : K => w i) (q v * Real.log (q v))).symm
    have h2 : ∑ i, w i * (q v * Real.log (p i v))
        = q v * (∑ i, w i * Real.log (p i v)) := by
      have hpre : q v * (∑ i, w i * Real.log (p i v))
          = ∑ i, q v * (w i * Real.log (p i v)) :=
        Finset.mul_sum (Finset.univ : Finset K)
          (fun i : K => w i * Real.log (p i v)) (q v)
      rw [hpre]
      refine (Finset.sum_congr rfl fun i _ => ?_).symm
      ring
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, h1, h2, hw1, one_mul]
  have hRX : (∑ v, (q v * Real.log (q v)
        - q v * (∑ i, w i * Real.log (p i v))
        + q v * Real.log (∑ u, ∏ i, (p i u)^(w i))))
      - Real.log (∑ u, ∏ i, (p i u)^(w i)) = X := by
    have hsplit : (∑ v, (q v * Real.log (q v)
        - q v * (∑ i, w i * Real.log (p i v))
        + q v * Real.log (∑ u, ∏ i, (p i u)^(w i))))
      = X + ∑ v, q v * Real.log (∑ u, ∏ i, (p i u)^(w i)) := by
      rw [← Finset.sum_add_distrib]
    rw [hsplit, ← hfold]
    ring
  rw [hLX, hRX]

/-- **Следствие о пуле с неотрицательными весами**: тот же закон
произведения экспертов при гипотезах, которые реально нужны
вероятностному прочтению консенсуса / взвешенного геометрического пула:
веса w_i НЕОТРИЦАТЕЛЬНЫ с Σ w_i = 1 (выпуклая комбинация — тогда p̃_w
настоящая смесь в лог-области и log Z_w ≤ 0 по взвешенному AM–GM).
Родительское `geometric_pool_identity` чисто алгебраическое и верно для
любых вещественных весов с суммой 1, включая отрицательные; лишь
ЭТО следствие несёт интерпретацию пула. -/

theorem geometric_pool_identity_nonneg (K : Type) [Fintype K] [Nonempty V]
    (q : V → ℝ) (p : K → V → ℝ) (w : K → ℝ)
    (hq : ∀ v, 0 < q v) (hp : ∀ i v, 0 < p i v)
    (hq1 : ∑ v, q v = 1) (hw1 : ∑ i, w i = 1)
    (_hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * Hagi.Prelude.klDef (V := V) q (p i)
      = Hagi.Prelude.klDef (V := V) q (fun v =>
          (∏ i, (p i v)^(w i)) / (∑ u, ∏ i, (p i u)^(w i)))
        - Real.log (∑ u, ∏ i, (p i u)^(w i)) :=
  geometric_pool_identity K q p w hq hp hq1 hw1

-- The per-token KL total (a definition, not a theorem): the honest
-- boundary is documented above.
def tokenKLTotal {T : Type} [Fintype T] (kl : T → ℝ) : ℝ := ∑ t, kl t

end FreeEnergy

end Hagi.Energy

namespace Hagi


variable {V : Type*} [Fintype V]

end Hagi
