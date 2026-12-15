/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
/-!
# Кэш меток: запоминание вместо обобщения

Аудит исходника внешнего прототипа «cycle 3» (`hagi_cycle3_fly.c`, функция
`brain_train_domain` / `brain_eval_from_logits`): при недоборе по квантованной модели
в `SemCache` для каждого ошибочного `t` кладётся ключ, содержащий позицию
(`key8[7] = (t − 15.5)/15.5`, `key8[6]` — чётность `ctz(t+1)`), а значением — сама
метка `sq[t+1] % 4`; при оценке `use_sc = true` вероятности заменяются на `0.98` для
значения кэша при `sim ≥ τ`. «256/256 (100%)» — следствие двух фактов ниже:
кэш меток даёт попадание независимо от модели (`label_cache_hits_all`), а ключ,
не различающий последовательности, не может обслужить две последовательности с
разными метками (`same_keys_cannot_serve_both`). Это хранение тестовых меток в
геноме, а не обучение и не перенос знаний.
-/

namespace Hagi.Information.LabelCache

open scoped BigOperators

/-- **Кэш меток запоминает.** Если для каждого запроса `t` в кэше есть запись с
достаточным сходством и значением `y t`, то «попадание» обеспечено независимо от
модели: предсказатель по кэшу возвращает `y t`. -/
theorem label_cache_hits_all {X Y ι : Type} (sim : X → X → ℝ) (τ : ℝ)
    (key : ι → X) (val : ι → Y) {n : ℕ} (q : Fin n → X) (y : Fin n → Y) (pick : Fin n → ι)
    (_hsim : ∀ t, τ ≤ sim (q t) (key (pick t))) (hval : ∀ t, val (pick t) = y t)
    (predict : X → Y) (hpred : ∀ t, predict (q t) = val (pick t)) :
    ∀ t, predict (q t) = y t := fun t => (hpred t).trans (hval t)

/-- **Ключ, не различающий последовательности, не обобщает.** Если ключи двух
последовательностей совпадают (например, ключ зависит только от позиции), а метки
в позиции `t₀` различны, то ни один предсказатель `predict : X → Y` не прав на обеих. -/
theorem same_keys_cannot_serve_both {X Y : Type} {n : ℕ} (q q' : Fin n → X) (y y' : Fin n → Y)
    (t₀ : Fin n) (hkey : q t₀ = q' t₀) (hne : y t₀ ≠ y' t₀) (predict : X → Y) :
    ¬ (predict (q t₀) = y t₀ ∧ predict (q' t₀) = y' t₀) := by
  rintro ⟨h1, h2⟩
  apply hne
  rw [← h1, ← h2, hkey]

end Hagi.Information.LabelCache
