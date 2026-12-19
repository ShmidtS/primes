import Hagi.Probability.Concentration

/-!
# Доля повреждённых доменов: нижняя доверительная граница

A/B на девятке trunk-доменов не видит хвостовой вред (см. `TailSampleSize`): на живом
приёме (HAGI_v2, 1784 старых доменов) вред `> 0.3 nat` у 117 доменов (доля 0.066),
`> 0.5` — у 46. Чтобы сравнивать ветки A/B на хвосте, нужна доверительная граница
**доли** harmed-доменов, а не медианы.

Для индикаторов `X i v ∈ {0, 1}` («домен `i` harmed в исходе `v`») с вероятностной
системой `p`: с вероятностью не ниже `1 − exp(−2nε²)` наблюдаемая доля harmed не ниже
`p̄ − ε`, где `p̄ = (Σ_i coordMean p X i) / n`. Это односторонний Хёфдинг (`cert_lower`)
в форме потребителя. Числа (не формализованы): при `n = 1784`, `ε = 0.033` доверие
`0.98`; значит доля 0.066 значимо выше нуля, но девятка (n = 9, `ε = 0.5`) — нет.
-/

namespace Hagi.Probability.HarmShareCert

open Hagi.Probability

/-- **Доля harmed-доменов: нижняя граница.** С вероятностью `≥ 1 − exp(−2nε²)`
выполнено `Σ_i coordMean p X i − nε ≤ Σ_i X i (ω i)`: наблюдаемое число damaged
доменов не ниже среднего минус `nε`. -/
theorem harm_share_lower {V : Type} [Fintype V] [Nonempty V] {n : ℕ} (p : Fin n → V → ℝ)
    (hp : IsProbSys p) (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - Real.exp (-2 * (n : ℝ) * eps ^ 2)
      ≤ prodPq p (fun ω : Fin n → V => ∑ i, coordMean p X i - (n : ℝ) * eps
        ≤ ∑ i, X i (ω i)) := by
  have h := cert_lower p hp X hX hn eps heps
  unfold centeredSum at h
  convert h using 1
  congr 1
  funext ω
  apply propext
  constructor <;> intro hh <;> linarith

end Hagi.Probability.HarmShareCert
