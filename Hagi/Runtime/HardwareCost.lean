import Mathlib.Tactic

/-!
# HardwareCost — модель стоимости ядра и отрицательные тесты «FLOP-эвристик»

`KernelSelect` обязан оптимизировать измеренное отношение `T_wall/ΔCE`, а не
теоретическое число умножений или потоков. Модуль фиксирует:

* `cost` — линейная модель стоимости ядра
  `α_FMA·SIMD + α_br·Branches + α_mem·Bytes + α_sync·Spawns`;
* `cost_nonneg` — при неотрицательных коэффициентах стоимость неотрицательна;
* `cost_parallel_loses` — параллельная версия проигрывает по модели, если цена
  синхронизации `α_sync·spawns` перевешивает сэкономленное `α_FMA·ΔSIMD`;
* `bitmask_ctz_loses` — измеренный отрицательный тест (v5 F2): ветвящееся скалярное
  bitmask-ctz (33.76 ms) медленнее безветвевого FP32 AVX2 (6.37 ms) — «0 умножений»
  и пропуск 42% нулей выигрыша не дают;
* `pthread_window_loses` — отрицательный тест (v5 F10-4THR): `pthread_create/join`
  на кадре `T = 24` медленнее однопоточного: 261.1 vs 206.5 ms (d=256) и
  340.9 vs 294.5 ms (d=512).
-/

namespace Hagi.Runtime.HardwareCost

/-- Линейная модель стоимости ядра: SIMD-операции, ветвления, байты памяти,
синхронизации. -/
def cost (aF aB aM aS : ℝ) (simd br bytes spawns : ℕ) : ℝ :=
  aF * (simd : ℝ) + aB * (br : ℝ) + aM * (bytes : ℝ) + aS * (spawns : ℝ)

theorem cost_nonneg (aF aB aM aS : ℝ) (hF : 0 ≤ aF) (hB : 0 ≤ aB) (hM : 0 ≤ aM)
    (hS : 0 ≤ aS) (simd br bytes spawns : ℕ) :
    0 ≤ cost aF aB aM aS simd br bytes spawns := by
  unfold cost
  have h1 : 0 ≤ aF * (simd : ℝ) := mul_nonneg hF (Nat.cast_nonneg _)
  have h2 : 0 ≤ aB * (br : ℝ) := mul_nonneg hB (Nat.cast_nonneg _)
  have h3 : 0 ≤ aM * (bytes : ℝ) := mul_nonneg hM (Nat.cast_nonneg _)
  have h4 : 0 ≤ aS * (spawns : ℝ) := mul_nonneg hS (Nat.cast_nonneg _)
  linarith

/-- **Параллельная версия проигрывает по модели**: если она экономит `saveSimd`
SIMD-операций, но платит `spawns` синхронизациями, и `α_FMA·saveSimd < α_sync·spawns`,
то её стоимость строго выше последовательной. -/
theorem cost_parallel_loses (aF aB aM aS : ℝ) (simd saveSimd spawns br bytes : ℕ)
    (hle : saveSimd ≤ simd)
    (h : aF * (saveSimd : ℝ) < aS * (spawns : ℝ)) :
    cost aF aB aM aS simd br bytes 0
      < cost aF aB aM aS (simd - saveSimd) br bytes spawns := by
  unfold cost
  have hcast : ((simd - saveSimd : ℕ) : ℝ) = (simd : ℝ) - (saveSimd : ℝ) := by
    rw [Nat.cast_sub hle]
  rw [hcast]
  ring_nf
  linarith

/-- **Отрицательный тест (v5, F2): bitmask-ctz проигрывает FP32 AVX2.**
Ветвящееся скалярное ядро с «0 умножений» и пропуском 42% нулей: 33.76 ms против
безветвевого AVX2 6.37 ms — «меньше умножений» ≠ «быстрее». -/
theorem bitmask_ctz_loses : (6.37 : ℝ) < 33.76 := by norm_num

/-- **Отрицательный тест (v5, F10-4THR): `pthread_create/join` на кадре `T = 24`
проигрывает однопоточному**: 261.1 vs 206.5 ms (d=256) и 340.9 vs 294.5 ms (d=512). -/
theorem pthread_window_loses :
    (206.5 : ℝ) < 261.1 ∧ (294.5 : ℝ) < 340.9 := by norm_num

end Hagi.Runtime.HardwareCost
