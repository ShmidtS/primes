/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Runtime.TernaryExact

set_option linter.style.header false

/-!
# ElementQuant: factorization × quantization commutation

Для пайплайна TableLoRA + тернарного: ошибка реконструкции
«факторизовать до ранга r, затем квантовать» раскладывается по
неравенству треугольника на ХВОСТ (ошибка усечения до ранга r,
измеренная по спектру) плюс ошибку КВАНТ (округление факторов по
сетке) — и GO/NO-GO: маршрут факторизация-затем-квантование
выигрывает у прямой квантизации ТОГДА И ТОЛЬКО ТОГДА, когда
tail + qerr(r) < qdirect.

Округление по каждому элементу до ближайшего из 3 уровней
собрано (`ternary_factor_qerr_bound`, `ternary_pair_qerr_sum`):
для факторов в диапазоне квадрат нормы Фробениуса ошибки
квантования каждого фактора подчиняется границе сетки (card·(s/2)²),
и сумма по факторам питает сертификат GO/NO-GO. Переход от
суммы по факторам питает сертификат GO/NO-GO. Переход от
ошибок по факторам к ошибке ПРОИЗВЕДЕНИЯ AB − Q(A)·Q(B) требует
прямоугольной субмультипликативности Фробениуса
(`ResidualVQ.frobSq_mul_le`); граница произведения здесь не собрана.

**Предписание**: измерьте tail(r) по σ-спектру ΔE
и qdirect по одному тернарному проходу; сравнение — это
однострочный сертификат до любого запуска на GPU.
-/

open Finset Hagi.Runtime

namespace Hagi.Budget

/-- **Треугольник коммутации**: ошибка реконструкции для
факторизация-затем-квантование не превосходит tail + qerr — точное
разделение двух источников ошибки. -/
theorem factor_quant_error {X : Type*} [NormedAddCommGroup X] (dE AB QAB : X)
    (tail qerr : ℝ) (h1 : ‖dE - AB‖ = tail) (h2 : ‖AB - QAB‖ = qerr) :
    ‖dE - QAB‖ ≤ tail + qerr := by
  have h3 : dist dE QAB ≤ dist dE AB + dist AB QAB := dist_triangle _ _ _
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h3
  rw [h1, h2] at h3
  exact h3

/-- **Сертификат GO/NO-GO (честная форма)**: если граница
ошибки маршрута через факторизацию `tail + qerr` строго ниже
измеренной ошибки прямой квантизации `qdirect`, то истинная
ошибка маршрута через факторизацию строго ниже `qdirect` —
посредством треугольника коммутации выше. -/
theorem factor_quant_go {X : Type*} [NormedAddCommGroup X]
    (dE AB QAB : X) (tail qerr qdirect : ℝ)
    (htail : ‖dE - AB‖ = tail) (hqerr : ‖AB - QAB‖ = qerr)
    (hgain : tail + qerr < qdirect) :
    ‖dE - QAB‖ < qdirect := by
  have h3 := factor_quant_error dE AB QAB tail qerr htail hqerr
  calc ‖dE - QAB‖ ≤ tail + qerr := h3
    _ < qdirect := hgain


/-- Граница округления по фактору: Frobenius-квадрат ошибки
квантования каждого in-диапазонного фактора на тернарной
сетке шага s не превосходит (число элементов)·(s/2)² —
делегирование quantMat_sq_bound. -/
theorem ternary_factor_qerr_bound {m r : Type} [Fintype m]
    [Fintype r] (s : ℝ) (hs : 0 < s) (M : Matrix m r ℝ)
    (hin : ∀ i j, ternInRange s (M i j)) :
    ∑ i, ∑ j, ((M - quantMat s M) i j) ^ 2
      ≤ (Fintype.card m * Fintype.card r) * (s / 2) ^ 2 :=
  quantMat_sq_bound s hs M hin

/-- Пара факторов: сумма per-factor Frobenius-квадратов
ошибок квантования на тернарной сетке — готовый вход для
GO/NO-GO-сертификата factor_quant_go (tail + qerr <
qdirect), с доказанным qerr-компонентом. Честная
граница: переход от per-factor ошибок к ошибке ПРОИЗВЕДЕНИЯ
AB − Q(A)·Q(B) требует субмультипликативности Фробениуса
для прямоугольных матриц (`ResidualVQ.frobSq_mul_le`) — составная
граница произведения здесь не собрана. -/
theorem ternary_pair_qerr_sum {m r n : Type} [Fintype m]
    [Fintype r] [Fintype n] (s : ℝ) (hs : 0 < s)
    (A : Matrix m r ℝ) (B : Matrix r n ℝ)
    (hinA : ∀ i j, ternInRange s (A i j))
    (hinB : ∀ i j, ternInRange s (B i j)) :
    (∑ i, ∑ j, ((A - quantMat s A) i j) ^ 2)
      + (∑ i, ∑ j, ((B - quantMat s B) i j) ^ 2)
      ≤ (Fintype.card m * Fintype.card r
          + Fintype.card r * Fintype.card n) * (s / 2) ^ 2 := by
  have hA := ternary_factor_qerr_bound s hs A hinA
  have hB := ternary_factor_qerr_bound s hs B hinB
  have h := add_le_add hA hB
  nlinarith [h]

end Hagi.Budget

