import Mathlib.Tactic
import Hagi.Contracts.KVCacheCert

/-!
# CausalKVCacheCert — авторегрессионный причинный KV-кэш (исправление модели `KVCacheCert`)

`KVCacheCert.tokKV q toks` строит кэш при **фиксированном** `q` — сертификат редукции
тайлов FlashAttention для одного запроса, а не авторегрессия с меняющимся `q_t`.
Ниже честная модель: последовательность запросов `qs`, на шаге `t` кэш хранит
`K_{≤t}, V_{≤t}` (префикс `kvs.take (t+1)`), вывод — `attn(q_t, kvs.take (t+1))`.

* `kv_run_prefix`: выводы до шага `T` не зависят от `kvs.drop T` (строгая причинность).
* `kv_storage`: после `t` шагов хранится `t + 1` пар — объём `O(t·d_k)`.
* `kv_step_work`: суммарная работа кэша за `T` шагов `Σ (t+1) = T(T+1)/2`; полный
  пересчёт с нуля на каждом шаге — в `T` раз больше (`O(T³)`).
-/

namespace Hagi.Contracts.CausalKVCache

open Hagi.Contracts

/-- Вывод шага `t` по запросу `q` и сохранённому префиксу. -/
noncomputable def causalAttn (q : ℝ) (kv : List (ℝ × ℝ)) : ℝ :=
  KVCacheCert.cachedAttn (KVCacheCert.tokKV q kv) 0 0

/-- Авторегрессионный прогон: на шаге `t` читается `q_t` и префикс `kvs.take (t+1)`. -/
noncomputable def kvRun (kvs : List (ℝ × ℝ)) (qs : List ℝ) : List ℝ :=
  (List.range qs.length).map fun t => causalAttn ((qs[t]?).getD 0) (kvs.take (t + 1))

/-- **Причинность**: прогоны совпадают для любых `kvs`, `kvs2` с общим префиксом
длины `T ≥ length qs`. -/
theorem kv_run_prefix (kvs kvs2 : List (ℝ × ℝ)) (qs : List ℝ) (T : ℕ) (hT : qs.length ≤ T)
    (hprefix : kvs.take T = kvs2.take T) :
    kvRun kvs qs = kvRun kvs2 qs := by
  unfold kvRun
  refine List.map_congr_left fun t ht => ?_
  have ht1 : t + 1 ≤ T := by
    have : t < qs.length := List.mem_range.1 ht
    omega
  have h1 : List.take (t + 1) kvs = List.take (t + 1) (List.take T kvs) := by
    rw [List.take_take, Nat.min_eq_left ht1]
  have h2 : List.take (t + 1) kvs2 = List.take (t + 1) (List.take T kvs2) := by
    rw [List.take_take, Nat.min_eq_left ht1]
  rw [h1, h2, hprefix]

/-- **Объём**: после `t` шагов хранится `t + 1` пар `(k, v)` — `O(t·d_k)`. -/
theorem kv_storage (kvs : List (ℝ × ℝ)) (t : ℕ) (ht : t + 1 ≤ kvs.length) :
    (kvs.take (t + 1)).length = t + 1 := List.length_take_of_le ht

/-- **Работа**: суммарное число чтений кэша за `T` шагов — `T(T+1)/2`. -/
theorem kv_step_work (T : ℕ) :
    ∑ t ∈ Finset.range T, (t + 1 : ℕ) = T * (T + 1) / 2 := by
  have h2 : 2 * ∑ t ∈ Finset.range T, (t + 1 : ℕ) = T * (T + 1) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hm := Nat.mod_two_eq_zero_or_one (T * (T + 1))
  have hdm := Nat.div_add_mod (T * (T + 1)) 2
  omega

end Hagi.Contracts.CausalKVCache
