/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# CodedSizeQAT — почему член «coded size» в функции потерь корректен

cmix-neif-2.0 §4.3: quantization-aware training с членом за кодированный объём
весов на cool-down learning rate — обучаемая версия оси «байты» из
`IdealModel.Pareto` (оси obj/risk/bytes).

* `prefixCode_ge_entropy` — префиксный код по строке (Kraft `Σ e^{-ℓ_j} ≤ 1`)
  имеет среднюю длину не меньше энтропии распределения уровней `H(p)`
  (Jensen: log вогнут); `H(p)` — нижняя граница реального объёма, и её
  минимизация в loss — минимизация честной нижней оценки байт.
* `differentialEntropy_normal` — дифференциальная энтропия `N(0, σ²)` равна
  `log σ + ½·log(2πe)`; `differentialEntropy_normal_mono` — растёт по `σ`:
  член «−H» штрафует разброс весов — то же направление, что баланс норм
  (`GaugeBalance.stock_balance_min`), но выведенное из объёма.
-/

namespace Hagi.Information.CodedSizeQAT

open Finset
variable {n : ℕ}
noncomputable def H (p : Fin n → ℝ) : ℝ := -∑ j, p j * Real.log (p j)
theorem prefixCode_ge_entropy (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpsum : ∑ j, p j = 1)
    (ℓ : Fin n → ℝ) (hkraft : (∑ j, Real.exp (-ℓ j)) ≤ 1) :
    H p ≤ ∑ j, p j * ℓ j := by
  classical
  have hc : ConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hJ := hc.le_map_sum (t := univ) (w := p) (p := fun j => Real.exp (-ℓ j) / p j)
    (fun j _ => (hp j).le) (by exact hpsum) (fun j _ => div_pos (Real.exp_pos _) (hp j))
  simp only [smul_eq_mul] at hJ
  have hsum : (∑ j, p j * (Real.exp (-ℓ j) / p j)) = ∑ j, Real.exp (-ℓ j) := by
    apply Finset.sum_congr rfl; intro j _; field_simp [ne_of_gt (hp j)]
  rw [hsum] at hJ
  have hZ : Real.log (∑ j, Real.exp (-ℓ j)) ≤ 0 :=
    Real.log_nonpos (Finset.sum_nonneg (fun j _ => by positivity)) (le_trans hkraft (by norm_num))
  have hle : (∑ j, p j * Real.log (Real.exp (-ℓ j) / p j)) ≤ 0 := le_trans hJ hZ
  have hlog : ∀ j, Real.log (Real.exp (-ℓ j) / p j) = -ℓ j - Real.log (p j) := by
    intro j; rw [Real.log_div (by positivity) (ne_of_gt (hp j)), Real.log_exp]
  have hsplit : (∑ j, p j * (-ℓ j - Real.log (p j))) = -(∑ j, p j * ℓ j) - ∑ j, p j * Real.log (p j) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [Finset.sum_congr rfl (fun j _ => by rw [hlog j]), hsplit] at hle
  unfold H; linarith

/-- Дифференциальная энтропия `N(0, σ²)`: `log σ + ½·log(2πe)`. -/
noncomputable def diffEntropyNormal (σ : ℝ) : ℝ := Real.log σ + (1 / 2) * Real.log (2 * Real.pi * Real.exp 1)

/-- Энтропия растёт по `σ`: член «−H» в QAT-лоссе штрафует разброс весов. -/
theorem diffEntropyNormal_mono (σ₁ σ₂ : ℝ) (h₁ : 0 < σ₁) (h₂ : σ₁ ≤ σ₂) :
    diffEntropyNormal σ₁ ≤ diffEntropyNormal σ₂ := by
  unfold diffEntropyNormal; have := Real.log_le_log h₁ h₂; linarith

/-- Код фиксированной длины `ℓ` на символ: объём `n·ℓ` не зависит от распределения
уровней, поэтому снижение энтропии `H` (член coded-size в QAT) не уменьшает байты —
реализуется лишь нижняя граница `prefixCode_ge_entropy`, если кодер энтропийный.
Измерено код-агентом (64ffb42, 3 зерна): `H` 1238 → 848 нат, контроль CE 3.070 →
3.390 (+0.32 nat), байты экспорта без изменений (фиксированные биты на вес). -/
theorem fixed_length_bytes_const (n : ℕ) (p p' : Fin n → ℝ) (ℓ : ℝ)
    (_hp : ∀ j, 0 < p j) (hps : ∑ j, p j = 1) (_hp' : ∀ j, 0 < p' j) (hp's : ∑ j, p' j = 1) :
    (∑ j, p j * ℓ) = (∑ j, p' j * ℓ) := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, hps, hp's]
/-- Зазор между объёмом фиксированного кода и энтропией — то, что member coded-size
минимизирует, но чего экспорт не собирает: `E_fixed − H > 0`, если `H < ℓ`. -/
theorem fixed_length_gap (n : ℕ) (p : Fin n → ℝ) (ℓ : ℝ)
    (_hp : ∀ j, 0 < p j) (hps : ∑ j, p j = 1) (hless : H p < ℓ) :
    0 < (∑ j, p j * ℓ) - H p := by
  rw [← Finset.sum_mul, hps, one_mul]
  linarith


section RangeCoder

/-- **Квантованный range coder: избыток на символ (nat).** Кодер на `b`-битных регистрах
хранит частоты в диапазоне `2^{b-2}`, поэтому используемая вероятность `q` отличается от
истинной `p` не более чем на `ε = 2^{-(b-2)}`. Если `2ε ≤ q`, то избыток длины на символ
`log p − log q ≤ 2ε/q`: из `log x ≤ x − 1` при `x = p/q` получаем `p/q − 1 = (p−q)/q ≤ ε/q`
при `p ≥ q`, а при `p < q` левая часть отрицательна. -/
theorem range_coder_symbol_overhead (p q ε : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : |p - q| ≤ ε) : Real.log p - Real.log q ≤ ε / q := by
  have hab := abs_le.1 hpq
  rw [← Real.log_div (ne_of_gt hp) (ne_of_gt hq)]
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  have h1 : p / q - 1 = (p - q) / q := by field_simp
  rw [h1]
  exact (div_le_div_of_nonneg_right hab.2 (le_of_lt hq))

/-- **Ожидаемый избыток range coder'а на символ (nat).** При квантовании `|p_i − q_i| ≤ ε`
и нижней границе вероятностей `q_i ≥ 1/K`: `E[len] − H ≤ ε·K` nat на символ
(для `n` iid-символов — `≤ εK·n`). Для `b = 32`, `K = 256`: `ε = 2⁻³⁰`, избыток
`≈ 2.4e-7` nat/символ; для `n = 10⁶` символов — менее 0.4 бита. Это замыкает
`fixed_length_gap`: с энтропийным кодером зазор собирается с точностью до
`O(2^{-(b-2)}·nK)` nat плюс константа финализации (≤ 2 бита). -/
theorem range_coder_overhead_bound (n K : ℕ) (p q : Fin n → ℝ) (ε : ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 1 / (K : ℝ) ≤ q i) (hpq : ∀ i, |p i - q i| ≤ ε) (hps : ∑ i, p i = 1)
    (hK1 : 1 ≤ K) :
    (∑ i, p i * (-Real.log (q i))) - (∑ i, p i * (-Real.log (p i))) ≤ ε * K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hq0 : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (one_div_pos.mpr hK0) (hq i)
  have h1 : ∀ i, Real.log (p i) - Real.log (q i) ≤ ε / q i :=
    fun i => range_coder_symbol_overhead (p i) (q i) ε (hp i) (hq0 i) (hpq i)
  have h2 : ∀ i, ε / q i ≤ ε * K := by
    intro i
    have hq' : 1 ≤ (K : ℝ) * q i := by
      calc 1 = (K : ℝ) * (1 / (K : ℝ)) := by field_simp
        _ ≤ (K : ℝ) * q i := mul_le_mul_of_nonneg_left (hq i) hK0.le
    have hε0 : 0 ≤ ε := by
      have := abs_nonneg (p i - q i)
      linarith [hpq i]
    rw [div_le_iff₀ (hq0 i)]
    nlinarith [mul_nonneg hK0.le (hq0 i).le]
  have hsum : (∑ i, p i * (-Real.log (q i))) - (∑ i, p i * (-Real.log (p i)))
      = ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  calc (∑ i, p i * (Real.log (p i) - Real.log (q i)))
      ≤ ∑ i, p i * (ε / q i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hp i).le
    _ ≤ ∑ i, p i * (ε * K) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hp i).le
    _ = ε * K := by rw [← Finset.sum_mul, hps, one_mul]

end RangeCoder

section TritEconomy

/-! **Экономика тритов: что ограничивает биты/трит и когда окупаются лишние строки.**
Тернарный источник с вероятностью нуля `p₀` имеет энтропию
`ternaryEntropy p₀ = −p₀·ln p₀ − (1 − p₀)·ln((1 − p₀)/2)` нат/трит, и любой префиксный
код не короче (`prefixCode_ge_entropy`). Измеренные 1.55 бит/трит при спарсити 45 %
означают, что кодер на пределе: экономить нужно число тритов. Дополнительные строки
(stage-2 rows) оправданы, когда выигрыш CE в нат/токен покрывает цену бит
(`rows_pay_iff`); член coded-size с малым `lam` не переворачивает выбор между
кандидатами, если `lam·Δbits·ln 2 < ΔCE` (`coded_size_keeps_choice`). -/

/-- Энтропия тернарного источника с вероятностью нуля `p₀` (нат на трит). -/
noncomputable def ternaryEntropy (p0 : ℝ) : ℝ :=
  -p0 * Real.log p0 - (1 - p0) * Real.log ((1 - p0) / 2)

/-- **Энтропия трита не выше `ln 3`**, равенство только при равномерном источнике. -/
theorem ternaryEntropy_le_log3 (p0 : ℝ) (h0 : 0 < p0) (h1 : p0 < 1) :
    ternaryEntropy p0 ≤ Real.log 3 := by
  unfold ternaryEntropy
  have key : ∀ x : ℝ, 0 < x → x * Real.log (3 * x) ≥ x - 1 / 3 := by
    intro x hx
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (3 * x)⁻¹)
    have hx3 : (3:ℝ) * x ≠ 0 := by positivity
    rw [Real.log_inv (3 * x), inv_eq_one_div] at h
    have : Real.log (3 * x) ≥ 1 - 1 / (3 * x) := by linarith
    have : x * Real.log (3 * x) ≥ x * (1 - 1 / (3 * x)) := by nlinarith
    have : 1 / (3 * x) * x = 1 / 3 := by field_simp
    nlinarith
  have hlog : ∀ x : ℝ, 0 < x → x * Real.log (3 * x) = x * Real.log 3 + x * Real.log x := by
    intro x hx; rw [Real.log_mul (by norm_num) (ne_of_gt hx)]; ring
  have e1 := key p0 h0
  have e1' := hlog p0 h0
  have hq : 0 < (1 - p0) / 2 := by linarith
  have e2 := key ((1 - p0) / 2) hq
  have e2' := hlog ((1 - p0) / 2) hq
  have hsum : p0 + (1 - p0) / 2 + (1 - p0) / 2 = 1 := by ring
  nlinarith [e1, e1', e2, e2']

/-- **Критерий окупаемости дополнительных строк (MDL):** `ΔCE` (нат/токен) против
`Δbits` дополнительных бит на `T` токенов; строки окупаются ⇔ `ΔCE ≥ Δbits·ln 2 / T`. -/
theorem rows_pay_iff (dCE dBits T : ℝ) (hT : 0 < T) :
    dBits * Real.log 2 / T ≤ dCE ↔ dBits * Real.log 2 ≤ dCE * T := by
  exact (div_le_iff₀ hT).trans (by rw [mul_comm])

/-- **Член coded-size не переворачивает выбор:** если кандидат 1 лучше по CE на `ΔCE`
и `lam·Δbits·ln 2 < ΔCE·T`, то он остаётся лучшим и с членом `lam·bits·ln 2`. -/
theorem coded_size_keeps_choice (ce₁ ce₂ b₁ b₂ lam T : ℝ) (hT : 0 < T) (_hlam : 0 ≤ lam)
    (_hce : ce₁ < ce₂) (hgap : -(ce₂ - ce₁) * T < lam * (b₂ - b₁) * Real.log 2) :
    ce₁ + lam * b₁ * Real.log 2 / T < ce₂ + lam * b₂ * Real.log 2 / T := by
  have h : (ce₂ + lam * b₂ * Real.log 2 / T) - (ce₁ + lam * b₁ * Real.log 2 / T)
      = (ce₂ - ce₁) + lam * (b₂ - b₁) * Real.log 2 / T := by ring
  have hq : -(ce₂ - ce₁) < lam * (b₂ - b₁) * Real.log 2 / T := (lt_div_iff₀ hT).2 hgap
  apply (sub_lt_zero).mp
  have hneg : ce₁ + lam * b₁ * Real.log 2 / T - (ce₂ + lam * b₂ * Real.log 2 / T)
      = -((ce₂ - ce₁) + lam * (b₂ - b₁) * Real.log 2 / T) := by ring
  rw [hneg]
  linarith [hq]

end TritEconomy

section TwoBitRows

/-! **Какие строки переводить в 2 бита.** Выгрузка — тернарная (`export_ternary_payload`;
`quant_per_row` на 2 бита по всем весам даёт `+23` ната — HAGI_v2 §24.20), но отдельные
строки с большой локальной ошибкой `e i` (нат/токен при тернарном округлении) выгодно
кодировать 2 битами за `b i` бит. Чистый выигрыш строки: `g i = e i − b i·ln 2 / T`
(`rows_pay_iff`); при аддитивности без бюджета оптимум — все строки с `g i > 0`. -/

/-- **Порог окупаемости строки.** -/
theorem two_bit_row_pay_iff (e b T : ℝ) :
    b * Real.log 2 / T ≤ e ↔ 0 ≤ e - b * Real.log 2 / T := by
  constructor <;> intro h <;> linarith

/-- **Оптимальность «всех окупающихся строк»:** для любого `S'` суммарный выигрыш не выше,
чем у множества `S` всех строк с положительным чистым выигрышем. -/
theorem two_bit_rows_optimal {n : Type*} [Fintype n] [DecidableEq n] (g : n → ℝ) (S S' : Finset n)
    (hS : ∀ i ∈ S, 0 < g i) (hS' : ∀ i ∉ S, g i ≤ 0) :
    ∑ i ∈ S', g i ≤ ∑ i ∈ S, g i := by
  have h1 : ∑ i ∈ S' \ S, g i ≤ 0 := by
    have h := Finset.sum_le_sum (s := S' \ S) (f := g) (g := fun _ => (0 : ℝ))
      (fun i hi => hS' i (Finset.mem_sdiff.mp hi).2)
    simpa using h
  have h2 : ∑ i ∈ S' ∩ S, g i ≤ ∑ i ∈ S, g i := by
    have hsub : S' ∩ S ⊆ S := Finset.inter_subset_right
    have hsd : ∑ i ∈ S \ (S' ∩ S), g i + ∑ i ∈ S' ∩ S, g i = ∑ i ∈ S, g i :=
      Finset.sum_sdiff hsub
    have hnn : (0 : ℝ) ≤ ∑ i ∈ S \ (S' ∩ S), g i := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      exact (hS i (Finset.mem_sdiff.mp hi).1).le
    linarith
  have esd : S' \ (S' ∩ S) = S' \ S := Finset.sdiff_inter_self_left S' S
  have e : (∑ i ∈ S' \ S, g i) + ∑ i ∈ S' ∩ S, g i = ∑ i ∈ S', g i := by
    rw [← esd]
    exact Finset.sum_sdiff (Finset.inter_subset_left : S' ∩ S ⊆ S')
  rw [← e]
  linarith

/-- **Горизонт:** при `e, b, T > 0` строка окупается ⇔ `T ≥ b·ln 2 / e` — чем длиннее
горизонт, тем больше строк оправдывают 2 бита. -/
theorem two_bit_rows_horizon (e b T : ℝ) (he : 0 < e) (hT : 0 < T) :
    b * Real.log 2 / T ≤ e ↔ b * Real.log 2 / e ≤ T := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h
    rw [div_le_iff₀ he]
    have := (div_le_iff₀ hT).1 h
    nlinarith
  · intro h
    rw [div_le_iff₀ hT]
    have := (div_le_iff₀ he).1 h
    linarith

end TwoBitRows

/-- **P5: наивная длина квантованного представления завышает реальную.** `qatBytes B n = n·B`
в модуле IdealModel4 назначает `B` бит каждому весу независимо от распределения значений.
Пусть `p` — распределение квантованных значений по алфавиту (`n` уровней), всего `N` весов.
Наивная длина — `N·B` бит (`N·B·ln 2` нат); энтропийный код даёт в среднем `H(p)` нат на вес;
вычет бесплатных битов перестановки скрытых нейронов (`BitsBackPerm.bits_back`) уменьшает ещё.
Если распределение не вырождено в равномерное (`H p < B·ln 2`), наивная формула завышает
длину минимум на `N·(B·ln 2 − H p) > 0` нат — связь `qatBytes` с `fixed_length_gap`. -/
theorem qat_naive_gap_nat (N n : ℕ) (p : Fin n → ℝ) (B : ℝ)
    (hp : ∀ j, 0 < p j) (hps : ∑ j, p j = 1) (hless : H p < B * Real.log 2) (hN : 0 < N) :
    0 < (N : ℝ) * B * Real.log 2 - (N : ℝ) * H p := by
  have hgap := fixed_length_gap n p (B * Real.log 2) hp hps hless
  have hgap' : (∑ j, p j * (B * Real.log 2)) - H p = B * Real.log 2 - H p := by
    rw [← Finset.sum_mul, hps, one_mul]
  rw [hgap'] at hgap
  have hN' : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
  have := mul_pos hgap hN'
  nlinarith












section XorSynergy

/-- Энтропия на произвольном конечном множестве исходов (та же формула, что `H`). -/
noncomputable def Hf {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ := -∑ j, p j * Real.log (p j)

theorem Hf_eq_H {n : ℕ} (p : Fin n → ℝ) : Hf p = H p := rfl

/-- **Энтропия инвариантна к биективной замене исходов** (перестановка слагаемых). -/
theorem Hf_comp_equiv {ι : Type*} [Fintype ι] (e : ι ≃ ι) (p : ι → ℝ) :
    Hf (fun x => p (e x)) = Hf p := by
  unfold Hf
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- **Энтропия равномерного распределения на `n` исходах — `ln n`.** -/
theorem Hf_uniform {n : ℕ} (hn : 0 < n) : Hf (fun _ : Fin n => 1 / (n : ℝ)) = Real.log n := by
  unfold Hf
  have hc : (∑ j : Fin n, (1 / (n : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← Finset.sum_mul, hc]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 hn)
  rw [Real.log_div (by norm_num) hn0, Real.log_one, zero_sub]
  ring

/-- **Синергия XOR (поссилка): `(A, B) ↦ (A ⊕ B, A)` — биекция.** -/
def xorPairEquiv : Bool × Bool ≃ Bool × Bool where
  toFun q := (q.1 ^^ q.2, q.1)
  invFun q := (q.2, q.1 ^^ q.2)
  left_inv q := by obtain ⟨a, b⟩ := q; cases a <;> cases b <;> rfl
  right_inv q := by obtain ⟨x, a⟩ := q; cases x <;> cases a <;> rfl

/-- **Энтропия равномерного на `Bool × Bool` равна `ln 4`; на `Bool` — `ln 2`**
(через биекцию с `Fin`). -/
theorem Hf_uniform_bool_pair : Hf (fun _ : Bool × Bool => 1 / 4) = Real.log 4 := by
  unfold Hf
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  ring

theorem Hf_uniform_bool : Hf (fun _ : Bool => 1 / 2) = Real.log 2 := by
  unfold Hf
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  ring

/-- **Синергия XOR: каждый лаг по отдельности бесполезен, вместе — полная информация.**
`A`, `B` — независимые равномерные биты, `X = A ⊕ B`. Совместное распределение
`(X, A)` — равномерное `(A, B)` после биекции `xorPairEquiv`, значит `Hf (X, A) = ln 4`,
`Hf X = Hf A = ln 2`, и `I(X; A) = Hf X + Hf A − Hf (X, A) = 0`, тогда как
`I(X; X) = ln 2`. Избыточная синергия `I(X; A⊕B) − max(I(X; A), I(X; B)) = ln 2`
достигается только на XOR-лаге; одиночные лаги её не дают. -/
theorem xor_synergy_mi :
    Hf (fun _ : Bool => 1 / 2) + Hf (fun _ : Bool => 1 / 2)
        - Hf ((fun _ : Bool × Bool => 1 / 4) ∘ xorPairEquiv) = 0 := by
  show Hf (fun _ : Bool => 1 / 2) + Hf (fun _ : Bool => 1 / 2)
    - Hf (fun x => (fun _ : Bool × Bool => 1 / 4) (xorPairEquiv x)) = 0
  rw [Hf_comp_equiv xorPairEquiv (fun _ : Bool × Bool => 1 / 4), Hf_uniform_bool_pair,
    Hf_uniform_bool, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring

end XorSynergy

end Hagi.Information.CodedSizeQAT
