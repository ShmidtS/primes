import Mathlib.Tactic

/-!
# Полюс преобразования Кэли: почему одиночный Кэли не накрывает `SU(3)`

HAGI v14/v15: для слова-проблемы `PSL(2, F₇)` (порядок 168, минимальное точное
представление — комплексное 3-мерное, Клейн 1879) преобразование Кэли
`U = (I − K)(I + K)⁻¹` на `U(3)` давало `tr(U_S) = +1.03` вместо `−1`: элемент `S`
порядка 2 с собственными значениями `(−1, −1, +1)` (он лежит в `SU(3)`, `det = 1`)
**недостижим** одним Кэли.

Алгебраическая причина — полюс в `λ = −1`: `U + I = 2(I + K)⁻¹` обратимо, значит `−1` не
является собственным значением `U`. Лечение в модели — двойной Кэли `C(K₁)·C(K₂)` и точная
проекция `det ≡ 1` (устраняет также осцилляцию центра `U(1)`); это и численные результаты
(`100%` до `L = 4096`, `tr(U_T) = (−1 + i√7)/2`) здесь не формализуются.
-/

namespace Hagi.Model.PoleFreeSU3Cayley

open scoped Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {𝕜 : Type} [Field 𝕜]

/-- Преобразование Кэли `U = (I − K)(I + K)⁻¹`. -/
noncomputable def cayley (K : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 - K) * (1 + K)⁻¹

/-- **Полюс Кэли**: `U + I = 2(I + K)⁻¹`, когда `I + K` обратимо — значит `−1` не является
собственным значением `U`. -/
theorem cayley_plus_one (K : Matrix n n 𝕜) (hK : IsUnit (1 + K)) :
    cayley K + (1 : Matrix n n 𝕜) = 2 • (1 + K)⁻¹ := by
  have h1 : (1 : Matrix n n 𝕜) = (1 + K) * (1 + K)⁻¹ :=
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (1 + K)).1 hK)).symm
  unfold cayley
  have step1 : (1 - K) * (1 + K)⁻¹ + (1 : Matrix n n 𝕜)
      = (1 - K) * (1 + K)⁻¹ + (1 + K) * (1 + K)⁻¹ :=
    congrArg (fun X => (1 - K) * (1 + K)⁻¹ + X) h1
  calc (1 - K) * (1 + K)⁻¹ + 1
      = (1 - K) * (1 + K)⁻¹ + (1 + K) * (1 + K)⁻¹ := step1
    _ = ((1 - K) + (1 + K)) * (1 + K)⁻¹ := (add_mul _ _ _).symm
    _ = 2 • (1 + K)⁻¹ := by
        have : ((1 - K) + (1 + K) : Matrix n n 𝕜) = 2 := by
          abel_nf
          simp
        rw [this]
        simp

end Hagi.Model.PoleFreeSU3Cayley
