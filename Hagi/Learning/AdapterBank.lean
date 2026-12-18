/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Architecture.GpmBasisMerge
import Hagi.Step.GPMFreeRatio
import Hagi.Training.NewNeuronInit
open Matrix

/-!
# AdapterBank — адаптеры низкого ранга: тождество при рождении и цена параметров

`trunk_ops.py`: `LowRankAdapter(d, r)`: `A = N(0,1)/√d` формы `r×d`, `B = 0`
формы `d×r`, выход `f + B·(A·f)`; `AdapterBank(d, r = 2)` — по адаптеру на
домен, приём через `paired_margin_eb` (HAGI_v2 414ede5, PROPOSAL 13).

* `adapterOut A B f = f + B·(A·f)`;
* `adapter_init_identity` — при `B = 0` адаптер тождественен: новый адаптер не
  меняет выход ствола (влияние растёт только обучением `B`);
* `rank_one_cheap_iff` — ранг 1 не дороже полной `m×n` (`m, n ≥ 1`) ⇔ `m, n ≥ 2`;
* `rank_two_cheap` — ранг 2 (default банка) при `d ≥ 4`: `2·2d ≤ d²`.

`AdapterBank.transfer(src, dst)` = `adapter_warm_start(src, get(dst))`: тёплый
старт — инициализация `dst` копией `src`; «о близости решает вызывающий код».

* `warmStart src = src`, `warmStart_eq`;
* `warm_start_not_certified` — выигрыш источника ничего не сертификатует на
  приёмнике: `A = B = [1]` даёт `2f` (выигрыш или проигрыш по знаку `f`);
  перенос законен только через EB-гейт после обучения `dst`;
* `warm_start_zero_harmless` — перенос с `B = 0` — тождество.
-/

namespace Hagi.Learning.AdapterBank

/-- Адаптер низкого ранга: `f ↦ f + B·(A·f)`, `A : r×d`, `B : d×r`, `B = 0` при
инициализации. -/
noncomputable def adapterOut {d r : ℕ} (A : Matrix (Fin r) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (f : Fin d → ℝ) : Fin d → ℝ :=
  f + B *ᵥ (A *ᵥ f)
/-- При `B = 0` адаптер — тождество: новый адаптер не меняет выход ствола. -/
theorem adapter_init_identity {d r : ℕ} (A : Matrix (Fin r) (Fin d) ℝ)
    (f : Fin d → ℝ) : adapterOut A (0 : Matrix (Fin d) (Fin r) ℝ) f = f := by
  unfold adapterOut
  simp [Matrix.mulVec]
/-- Ранг 1 не дороже полной матрицы `m×n` (`m, n ≥ 1`) ⇔ обе стороны `≥ 2`
(при `m = n = 1` полная матрица дешевле). -/
theorem rank_one_cheap_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 * (m + n) ≤ m * n ↔ 2 ≤ m ∧ 2 ≤ n := by
  have hcast : ((1 * (m + n) : ℕ) : ℤ) = (m:ℤ) + n ∧ ((m * n : ℕ) : ℤ) = (m:ℤ) * n := by
    constructor <;> push_cast <;> ring
  constructor
  · intro h
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m ; simp only [Nat.zero_add, Nat.mul_zero, Nat.zero_mul, Nat.one_mul, Nat.add_comm,
        Nat.mul_one, le_refl] at h ⊢ ; omega
    · rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · interval_cases n ; simp only [Nat.zero_add, Nat.mul_zero, Nat.zero_mul, Nat.one_mul, Nat.add_comm,
          Nat.mul_one, le_refl] at h ⊢ ; omega
      · exact ⟨hm2, hn2⟩
  · rintro ⟨h2m, h2n⟩
    have e1 : (0:ℤ) < (m:ℤ) - 1 := by exact_mod_cast (show 0 < m - 1 by omega)
    have e2 : (0:ℤ) < (n:ℤ) - 1 := by exact_mod_cast (show 0 < n - 1 by omega)
    have : (m:ℤ) + n ≤ (m:ℤ) * n := by nlinarith [mul_pos e1 e2]
    have h2 : ((1 * (m + n) : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by
      rw [hcast.1, hcast.2]; exact this
    exact_mod_cast h2
/-- Число параметров адаптера ранга 2 при `d ≥ 4` не больше `d²`: `2·2d ≤ d²`. -/
theorem rank_two_cheap (d : ℕ) (hd : 4 ≤ d) : 2 * (d + d) ≤ d * d := by
  have e : (2:ℤ) < d := by exact_mod_cast (show 2 < d by omega)
  have : ((2:ℤ)) * ((d:ℤ) + d) ≤ (d:ℤ) * d := by nlinarith
  exact_mod_cast this

/-- Тёплый старт: копия адаптера источника (`adapter_warm_start`); инициализация
`dst` — адаптер `src`. -/
noncomputable def warmStart {d r : ℕ} (src : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ) :
    Matrix (Fin d) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ := src
theorem warmStart_eq {d r : ℕ} (src : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ) :
    warmStart src = src := rfl
/-- Перенос не сертифицирован выигрышем источника: адаптер с `B ≠ 0` на
входе `f` сдвигает выход на `B·(A·f)` — знак сдвига зависит от `f`, а не от
истории `src`. Контрпример: `d = r = 1`, `A = [1]`, `B = [1]`: выход `2f`
(выигрыш при `f < 0`-CE, проигрыш при `f > 0`-CE — направление решает гейт). -/
theorem warm_start_not_certified :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    adapterOut A B (fun _ => (1:ℝ)) 0 = 2 ∧ adapterOut A B (fun _ => (-1:ℝ)) 0 = -2 := by
  intro A B
  unfold adapterOut
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_one, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.head_cons]
  have hA : A 0 0 = 1 := rfl
  have hB : B 0 0 = 1 := rfl
  rw [hA, hB]
  norm_num
/-- Тёплый старт с нетронутым `B = 0` — тождество (`adapter_init_identity`):
перенос ещё не обученного адаптера безвреден. -/
theorem warm_start_zero_harmless {d r : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (f : Fin d → ℝ) :
    adapterOut (warmStart (A, 0)).1 (warmStart (A, 0)).2 f = f :=
  adapter_init_identity A f

section UnifiedGrowth

/-! ### Единая лемма: рост без забывания при заполнении остаточного подпространства -/

variable {d r k : ℕ} [DecidableEq (Fin d)] [DecidableEq (Fin k)]

/-- **Единая лемма роста (SubspaceConsolidation + AdapterBank + GPMFreeRatio).** Старый
домен защищён базисом `U` (`U·Uᵀ = I_k`), его входы лежат в `span(U)`. Тогда одновременно:
(1) **ствол защищён**: GPM-шаг `ΔW = D·(I − UᵀU)` не меняет выход на старом домене
    (`gpm_step_invariant_on_span`);
(2) **новый адаптер не меняет выход ствола на старте**: `adapterOut A 0 (W·h) = W·h`
    (`adapter_init_identity`) — старые домены его не видят;
(3) **свободное подпространство целиком доступно**: если градиент `g` нового домена
    ортогонален защищённому базису, сигнал шага после GPM-проекции равен `‖g‖²` —
    заполнение остаточного подпространства до порога `θ` означает `ρ_free = θ`.
(4) **рост антиномической парой сохраняет выход FFN точно** (`new_pair_identity_two_input`)
    — SwiGLU и билинейная доли, выходные веса ненулевые. -/
theorem unified_growth_no_forget (W D : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin k) (Fin d) ℝ)
    (hU : U * Uᵀ = 1) (a : Fin k → ℝ) (A : Matrix (Fin r) (Fin d) ℝ) (h : Fin d → ℝ)
    {n : ℕ} (Uf : Fin k → (Fin n → ℝ)) (hUf : Hagi.Step.GPM.Orthonormal Uf) (g : Fin n → ℝ)
    (hfree : ∀ j, Hagi.Step.GPM.dot (Uf j) g = 0)
    {ι o : Type} [Fintype ι] [Fintype o] {d0 : ℕ}
    (Wg Wu : Fin (d0 + 2) → ι → ℝ) (Wout : o → Fin (d0 + 2) → ℝ) (φ : ℝ → ℝ → ℝ)
    (x : ι → ℝ) (v : o)
    (hing : Wg (Fin.natAdd d0 0) = Wg (Fin.natAdd d0 1))
    (hinu : Wu (Fin.natAdd d0 0) = Wu (Fin.natAdd d0 1))
    (hout : Wout v (Fin.natAdd d0 1) = -Wout v (Fin.natAdd d0 0)) :
    ((W + D * ((1 : Matrix (Fin d) (Fin d) ℝ) - Uᵀ * U)) *ᵥ (Uᵀ *ᵥ a) = W *ᵥ (Uᵀ *ᵥ a)
      ∧ adapterOut A 0 (W *ᵥ h) = W *ᵥ h
      ∧ Hagi.Step.GPM.dot g (Hagi.Step.GPM.projOut Uf g) = Hagi.Step.GPM.dot g g
      ∧ Hagi.Training.NewNeuronInit.mlp2Out Wg Wu Wout φ x v
        = Hagi.Training.NewNeuronInit.mlp2Out (fun j => Wg (Fin.castAdd 2 j))
          (fun j => Wu (Fin.castAdd 2 j)) (fun v j => Wout v (Fin.castAdd 2 j)) φ x v) := by
  refine ⟨?_, adapter_init_identity A _, ?_, ?_⟩
  · rw [Matrix.add_mulVec, Hagi.Architecture.GpmBasisMerge.gpm_step_invariant_on_span D U hU a,
      add_zero]
  · rw [Hagi.Step.GPM.dot_projOut_self Uf hUf g, Hagi.Step.GPM.projOut_of_orth Uf g hfree]
  · exact Hagi.Training.NewNeuronInit.new_pair_identity_two_input Wg Wu Wout φ x v hing hinu hout

end UnifiedGrowth


end Hagi.Learning.AdapterBank
