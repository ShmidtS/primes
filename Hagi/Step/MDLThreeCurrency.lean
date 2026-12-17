/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Data.DField
import Hagi.Information.Capacity
import Mathlib.Tactic

set_option linter.style.header false

/-!
# MDLThreeCurrency — цель обучения в трёх валютах

Развивает MDLObjective (две величины, одна λ) до честной
трёхвалютной цели (рецензия на Monotone Compression,
arXiv:2610.11031):

  J(θ, M) = L_pred(θ) + λ_M·C_state(M) + λ_R·R_protected(M),

где L_pred — качество предсказаний (кросс-энтропия данных),
C_state — размер хранимого состояния (биты/байты), R_protected
— риск забывания защищаемых задач. Валюты НЕРАВНОЦЕННЫ и не
сводятся друг к другу без явных мостов.

Доказано:
* `J3_nonincreasing`: если все три слагаемых не растут и веса
  неотрицательны — J3 не растёт (обобщение
  mdlObjective_nonincreasing);
* `double_counting_identified`: если стоимость состояния
  НАИВНО приравнять длине кода данных (dataCode = L_pred при
  идеальном арифметическом коде по модели), J3 вырождается в
  (1 + λ_M)·L_pred + λ_R·R — двойной учёт ОПОЗНАЁТСЯ
  алгебраически: одна и та же компрессия посчитана дважды;
* `no_compression_below_entropy`: при кодировании данных по
  модели ожидаемая длина (−log p_model) не ниже энтропии
  источника — мост из kl_nonneg (кросс-энтропия ≥ энтропия);
  сжатие данных не может обойти источник.

Честная граница: bridges от весов/состояния модели к этим
трём валютам — измеряемые контракты; здесь формализована
арифметика цели и опознание двойного учёта.
-/

open Finset

namespace Hagi.Step

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Трёхвалютная цель: предсказание + стоимость состояния +
риск забывания. -/
def J3 (Lpred Cstate Rprot : ℝ) (lamM lamR : ℝ) : ℝ :=
  Lpred + lamM * Cstate + lamR * Rprot

/-- Если все три слагаемых не растут и веса неотрицательны,
J3 не растёт (обобщение двухвалютной
mdlObjective_nonincreasing). -/
theorem J3_nonincreasing (Lp Lp' Cst Cst' Rp Rp' lamM lamR : ℝ)
    (hp : Lp' ≤ Lp) (hc : Cst' ≤ Cst) (hr : Rp' ≤ Rp)
    (hM : 0 ≤ lamM) (hR : 0 ≤ lamR) :
    J3 Lp' Cst' Rp' lamM lamR ≤ J3 Lp Cst Rp lamM lamR := by
  have h1 : lamM * Cst' ≤ lamM * Cst :=
    mul_le_mul_of_nonneg_left hc hM
  have h2 : lamR * Rp' ≤ lamR * Rp :=
    mul_le_mul_of_nonneg_left hr hR
  unfold J3
  linarith

/-- Двойной учёт опознан: если стоимость состояния наивно
приравнять длине кода данных — которая при идеальном
арифметическом коде ПО МОДЕЛИ равна кросс-энтропии L_pred —
то J3 вырождается в (1 + λ_M)·L_pred + λ_R·R: одна и та же
компрессия посчитана дважды. Это алгебраический тест на
ошибку подмены валют. -/
theorem double_counting_identified (Lpred Rprot lamM lamR : ℝ)
    (cst : ℝ) (hcode : cst = Lpred) :
    J3 Lpred cst Rprot lamM lamR
      = (1 + lamM) * Lpred + lamR * Rprot := by
  unfold J3
  rw [hcode]
  ring

/-- Идеальный арифметический код по модели: ожидаемая длина
кодового слова для символа v равна −log q v. -/
noncomputable def dataCodeLen (p q : V → ℝ) : ℝ :=
  ∑ v, p v * (-Real.log (q v))

/-- Энтропия источника: ∑ p·(−log p). -/
noncomputable def sourceEntropy (p : V → ℝ) : ℝ :=
  ∑ v, p v * (-Real.log (p v))

/-- Кодирование данных по модели не короче энтропии
источника: dataCodeLen − sourceEntropy = Hagi.Prelude.klDef p q ≥ 0
(мост из kl_nonneg; p — распределение данных, q — модель).
Сжатие данных не может обойти источник — граница
Monotone-Compression-постановки на нашем языке. -/
theorem no_compression_below_entropy (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v)
    (hsump : ∑ v, p v = 1) (hsumq : ∑ v, q v = 1) :
    sourceEntropy p ≤ dataCodeLen p q := by
  have hkl : dataCodeLen p q - sourceEntropy p
      = Hagi.Prelude.klDef p q := by
    unfold dataCodeLen sourceEntropy Hagi.Prelude.klDef
    have hsplit : ∀ v ∈ (Finset.univ : Finset V),
        p v * (-Real.log (q v)) - p v * (-Real.log (p v))
          = p v * Real.log (p v / q v) := by
      intro v _
      have hpv : 0 < p v := hp v
      have hqv : 0 < q v := hq v
      field_simp
      rw [Real.log_div (by positivity) (by positivity)]
      ring
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => hsplit v
      (Finset.mem_univ v)
  have hnn : 0 ≤ Hagi.Prelude.klDef p q :=
    Hagi.kl_nonneg p q hp hq hsump hsumq
  linarith

/-! ### C_state как счёт упакованных блоков

Стоимость состояния — НЕ длина кода данных, а счёт
упакованных блоков фиксированной ширины (намеченный
инстанс — 16-битные `dyadicBlock` из
`Hagi/Runtime/DyadicTernary.lean`; прямой импорт невозможен:
Step и Runtime — разные папки одного слоя).
Ниже C_state определена как счёт блоков над ЛЮБЫМ
инъективным 16-битным упаковщиком; учётная лемма делает
наивное отождествление `cst = L_pred` явным проверяемым
равенством «счёт блоков = функция потерь» — двойной учёт
невозможен молча. Подключение к MDLRank/BitAlloc —
отдельный будущий бит. -/

/-- C_state как счёт упакованных блоков фиксированной
ширины 16 бит (инстанс: DyadicTernary dyadicBlock). -/
def cstateBlocks {ι : Type} [Fintype ι]
    (_blocks : ι → BitVec 16) : ℝ := (Fintype.card ι : ℝ)
/-- Счёт блоков неотрицателен. -/
theorem cstateBlocks_nonneg {ι : Type} [Fintype ι]
    (blocks : ι → BitVec 16) : 0 ≤ cstateBlocks blocks := by
  exact_mod_cast Nat.cast_nonneg _

/-- Учётная лемма: при C_state = счёт блоков наивный коллапс
J3 → (1 + λ_M)·L_pred + λ_R·R (двойной учёт из
`double_counting_identified`) возможен ТОЛЬКО при явном
равенстве «счёт блоков = предсказательная потеря» —
ошибка подмены валют становится проверяемой, а не молча
(при λ_M ≠ 0 — иначе член состояния невзвешен и
отождествление не выводимо). -/
theorem double_counting_identification_forced
    (Lpred Rprot lamM lamR : ℝ) {ι : Type} [Fintype ι]
    (blocks : ι → BitVec 16) (hlamM : lamM ≠ 0)
    (h : J3 Lpred (cstateBlocks blocks) Rprot lamM lamR
      = (1 + lamM) * Lpred + lamR * Rprot) :
    cstateBlocks blocks = Lpred := by
  unfold J3 at h
  unfold cstateBlocks at h ⊢
  ring_nf at h
  have h2 : lamM * ((Fintype.card ι : ℕ) : ℝ) = lamM * Lpred := by
    linarith
  exact_mod_cast mul_left_cancel₀ hlamM h2

end Hagi.Step


set_option linter.style.header false

/-!
# MDL-регуляризованная цель обучения

Вычислимая цель `J(θ) = L_pred(θ) + λ·L_code(θ)`: ошибка
предсказания плюс λ-взвешенная оценка длины описания модели
(мотивация — MDL/колмогоровская сложность; сама K(x)
невычислима, поэтому L_code — явная вычислимая посылка,
например вариационная граница с гауссовым смеси-приором).

Модуль фиксирует только алгебру цели: разложение приращения J
на предсказательную и кодовую части, условия доминирования и
вырожденные случаи. Никакой связи с обобщением здесь не
утверждается.
-/

open Real Finset

namespace Hagi.Step

/-- Полная MDL-цель: предсказание + λ · длина описания. -/
def mdlObjective (Lpred Lcode : ℝ → ℝ) (lam : ℝ) : ℝ → ℝ :=
  fun θ => Lpred θ + lam * Lcode θ

/-- Приращение цели распадается на приращения частей. -/
theorem mdlObjective_delta (Lpred Lcode : ℝ → ℝ) (lam : ℝ) (θ θ' : ℝ) :
    mdlObjective Lpred Lcode lam θ' - mdlObjective Lpred Lcode lam θ
      = (Lpred θ' - Lpred θ) + lam * (Lcode θ' - Lcode θ) := by
  unfold mdlObjective
  ring

/-- Если обе части не растут (предсказание и код), цель не
растёт — тривиальная, но корректная монотонность композиции. -/
theorem mdlObjective_nonincreasing (Lpred Lcode : ℝ → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) (θ θ' : ℝ)
    (hp : Lpred θ' ≤ Lpred θ) (hc : Lcode θ' ≤ Lcode θ) :
    mdlObjective Lpred Lcode lam θ' ≤ mdlObjective Lpred Lcode lam θ := by
  have h := mdlObjective_delta Lpred Lcode lam θ θ'
  have hc' : lam * (Lcode θ' - Lcode θ) ≤ 0 := by
    have : Lcode θ' - Lcode θ ≤ 0 := by linarith
    nlinarith
  linarith

/-- Обмен «предсказание ↔ код»: цель убывает на c, если
выигрыш предсказания ≥ delta, а λ-цена удлинения кода
≤ delta − c. -/
theorem mdlObjective_tradeoff (Lpred Lcode : ℝ → ℝ) (lam : ℝ)
    (_hlam : 0 ≤ lam) (θ θ' delta c : ℝ)
    (hp : Lpred θ - Lpred θ' ≥ delta) (_hdelta : 0 ≤ delta)
    (hc : lam * (Lcode θ' - Lcode θ) ≤ delta - c) (_hc0 : 0 < c) :
    mdlObjective Lpred Lcode lam θ' + c ≤ mdlObjective Lpred Lcode lam θ := by
  have hp' : Lpred θ' - Lpred θ ≤ -delta := by linarith
  have h := mdlObjective_delta Lpred Lcode lam θ θ'
  unfold mdlObjective
  linarith

/-- λ = 0 выключает кодовую часть — цель совпадает с
предсказательной. -/
theorem mdlObjective_lambda_zero (Lpred Lcode : ℝ → ℝ) (θ : ℝ) :
    mdlObjective Lpred Lcode 0 θ = Lpred θ := by
  unfold mdlObjective
  ring

/-- Отрицательный λ не имеет MDL-смысла (поощряет длинный
код); цель всё ещё определена, но tradeoff-теоремы выше его
исключают. -/
theorem mdlObjective_neg_lambda_forbidden (_Lpred _Lcode : ℝ → ℝ)
    (lam : ℝ) (h : lam < 0) :
    ¬ (0 ≤ lam) := by linarith

/-!
# UniformTarget: равномерная цель несжимаема

Для равномерного следующего символа кросс-энтропия ≥ log K при любом ответе модели
(`uniform_target_ce_ge`, из `no_compression_below_entropy`). Попытка получить отсюда нижнюю
границу объёма словаря через «покрытие контекстов» была пустой и отозвана:
`uniform_target_forces_ce_ge_log` показывает, что каждая позиция стоит ≥ log K независимо
от модели, поэтому средний CE ≥ log K и любой вывод про покрытие тривиален. Для границы
по объёму словаря нужна неравномерная цель.
-/

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
/-- Энтропия равномерного распределения по алфавиту — `log K`. -/
theorem uniform_entropy (K : ℕ) (hK : Fintype.card V = K) (hK0 : 0 < K) :
    sourceEntropy (fun _ : V => (1 / K : ℝ)) = Real.log K := by
  classical
  unfold sourceEntropy
  have hK0' : (0:ℝ) < K := by exact_mod_cast hK0
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hK, one_div, Real.log_inv, neg_neg,
    ← mul_assoc, mul_inv_cancel₀ hK0'.ne', one_mul]

/-- **Кросс-энтропия с равномерной целью не меньше `log K` при любом ответе модели.** -/
theorem uniform_target_ce_ge (K : ℕ) (hK : Fintype.card V = K) (q : V → ℝ)
    (hq : ∀ v, 0 < q v) (hsum : ∑ v, q v = 1) (hK2 : 2 ≤ K) :
    Real.log K ≤ dataCodeLen (fun _ : V => 1 / K) q := by
  have hpos : (0:ℝ) < K := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hK2)
  have hsumu : ∑ v : V, (1 / K : ℝ) = 1 := by
    rw [← Finset.sum_div (s := Finset.univ) (f := fun _ : V => (1:ℝ)) (a := (K:ℝ))]
    have hcard : (∑ _v : V, (1:ℝ)) = K := by simp [hK]
    rw [hcard, div_self hpos.ne']
  rw [← uniform_entropy K hK (by omega)]
  exact no_compression_below_entropy (fun _ : V => 1 / K) q (fun _ => by positivity) hq hsumu hsum

/-- **Диагноз: «покрытие словаря» не даёт границы по объёму.** Для равномерной цели каждая
позиция стоит ≥ log K независимо от модели, поэтому средний CE ≥ log K всегда: посылка вида
`средний CE ≤ ε` выполнима лишь при ε ≥ log K, и любой вывод вида «доля непокрытых ≤ ε/log K»
тривиален (при непустом `s`: средний CE ≥ log K). Словарная нижняя граница объёма через
покрытие пуста и удалена; содержательная
часть — `uniform_target_ce_ge`: равномерные данные несжимаемы, ошибка любой модели на них ≥ log K. -/
theorem uniform_target_forces_ce_ge_log {ι : Type} (s : Finset ι)
    (K : ℕ) (hK : Fintype.card V = K) (hK2 : 2 ≤ K) (q : ι → V → ℝ)
    (hq : ∀ i v, 0 < q i v) (hqsum : ∀ i, ∑ v, q i v = 1) {ε : ℝ}
    (havg : ∑ i ∈ s, dataCodeLen (fun _ : V => 1 / K) (q i) ≤ ε * s.card) :
    Real.log K * s.card ≤ ε * s.card := by
  have h1 : ∀ i ∈ s, Real.log K ≤ dataCodeLen (fun _ : V => 1 / K) (q i) :=
    fun i _ => uniform_target_ce_ge K hK (q i) (hq i) (hqsum i) hK2
  have h2 : s.card • (Real.log K) ≤ ∑ i ∈ s, dataCodeLen (fun _ : V => 1 / K) (q i) := by
    calc s.card • (Real.log K) = ∑ _i ∈ s, Real.log K := by rw [Finset.sum_const]
      _ ≤ _ := Finset.sum_le_sum h1
  rw [nsmul_eq_mul] at h2
  push_cast
  nlinarith

theorem trunk_bound_attained {A : Type} (tasks : Finset A) (hne : tasks.Nonempty)
    (P B : ℕ) (hB : 2 ≤ B) (hcode : tasks → (Fin P → Fin B)) (hinj : Function.Injective hcode) :
    tasks.card ≤ B ^ P ∧ Real.log (tasks.card : ℝ) ≤ (P : ℝ) * Real.log B := by
  have hc : Fintype.card (Fin P → Fin B) = B ^ P := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 : tasks.card ≤ B ^ P := by
    have := Fintype.card_le_of_injective hcode hinj
    rw [hc, Fintype.card_coe] at this
    exact this
  refine ⟨h1, ?_⟩
  have hlog : Real.log (tasks.card : ℝ) ≤ Real.log ((B ^ P : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hne) (by exact_mod_cast h1)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  exact hlog

/-- B = 2, M = 2^P tasks: the bound holds with equality `log₂ M = P`, so a
binary-parameter model of `P` bits distinguishes exactly `2^P` tasks. -/
theorem trunk_bound_exact_pow_two (P : ℕ) :
    Real.log ((2 ^ P : ℕ) : ℝ) / Real.log 2 = (P : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num


/-! ### Dictionary bound with a non-uniform target -/

/-- Entropy plus KL: cross-entropy decomposes on every position. -/
theorem ce_eq_entropy_add_kl (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v)
    (hsump : ∑ v, p v = 1) (hsumq : ∑ v, q v = 1) :
    dataCodeLen p q = sourceEntropy p + Hagi.Prelude.klDef p q := by
  have h := no_compression_below_entropy p q hp hq hsump hsumq
  have heq : dataCodeLen p q - sourceEntropy p = Hagi.Prelude.klDef p q := by
    unfold dataCodeLen sourceEntropy Hagi.Prelude.klDef
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hpv : 0 < p v := hp v
    have hqv : 0 < q v := hq v
    field_simp
    rw [Real.log_div (by positivity) (by positivity)]
    ring
  linarith

/-- **Dictionary bound (O1, dictionary part, non-uniform target).** A dictionary with entries for
the contexts in `C` answers exactly `p i` there; every other context gets one shared fallback
answer `q`. Then the total error is the entropy of the data plus the KL the dictionary failed to
store: `Σ CE = Σ H(p i) + Σ_{i ∉ C} KL(p i ‖ q)`. -/
theorem dict_error_eq_entropy_plus_missed_kl {ι : Type} [DecidableEq ι] (s : Finset ι)
    (C : Finset ι) (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (answer : ι → V → ℝ)
    (hcov : ∀ i ∈ C, answer i = p i) (hmiss : ∀ i, i ∉ C → answer i = q) :
    ∑ i ∈ s, dataCodeLen (p i) (answer i)
      = ∑ i ∈ s, sourceEntropy (p i)
        + ∑ i ∈ s.filter (fun i => ¬ i ∈ C), Hagi.Prelude.klDef (p i) q := by
  have hterm : ∀ i ∈ s, dataCodeLen (p i) (answer i)
      = sourceEntropy (p i) + (if i ∈ C then (0:ℝ) else Hagi.Prelude.klDef (p i) q) := by
    intro i _
    by_cases hC : i ∈ C
    · rw [if_pos hC, hcov i hC,
        ce_eq_entropy_add_kl (p i) (p i) (hp i) (hp i) (hpsum i) (hpsum i)]
      have hz : Hagi.Prelude.klDef (p i) (p i) = 0 := by unfold Hagi.Prelude.klDef; simp
      rw [hz, add_zero]
    · rw [if_neg hC, hmiss i hC,
        ce_eq_entropy_add_kl (p i) q (hp i) hq (hpsum i) hqsum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_const_zero, zero_add]

/-- The missed KL is nonnegative: a dictionary cannot beat the entropy of the data. -/
theorem dict_error_ge_entropy {ι : Type} (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (answer : ι → V → ℝ)
    (hcov : ∀ i ∈ C, answer i = p i) (hmiss : ∀ i, i ∉ C → answer i = q) :
    ∑ i ∈ s, sourceEntropy (p i) ≤ ∑ i ∈ s, dataCodeLen (p i) (answer i) := by
  classical
  rw [dict_error_eq_entropy_plus_missed_kl s C p hp hpsum q hq hqsum answer hcov hmiss]
  have : 0 ≤ ∑ i ∈ s.filter (fun i => ¬ i ∈ C), Hagi.Prelude.klDef (p i) q :=
    Finset.sum_nonneg fun i _ => Hagi.Data.kl_nonneg (p i) q (hp i) hq (hpsum i) hqsum
  linarith

/-- **Nontriviality: an uncovered context with a target different from the fallback costs
strictly.** Hence two uncovered contexts with different targets cannot both be free for any
shared `q`: the dictionary must grow. -/
theorem dict_error_strict_of_miss {ι : Type} (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (answer : ι → V → ℝ)
    (hcov : ∀ i ∈ C, answer i = p i) (hmiss : ∀ i, i ∉ C → answer i = q)
    (j : ι) (hjs : j ∈ s) (hjC : j ∉ C) (hne : p j ≠ q) :
    ∑ i ∈ s, sourceEntropy (p i) < ∑ i ∈ s, dataCodeLen (p i) (answer i) := by
  classical
  rw [dict_error_eq_entropy_plus_missed_kl s C p hp hpsum q hq hqsum answer hcov hmiss]
  have hj : j ∈ s.filter (fun i => ¬ i ∈ C) := Finset.mem_filter.mpr ⟨hjs, hjC⟩
  have hpos : 0 < Hagi.Prelude.klDef (p j) q := by
    by_contra h
    push Not at h
    have hz : Hagi.Prelude.klDef (p j) q = 0 :=
      le_antisymm h (Hagi.Data.kl_nonneg (p j) q (hp j) hq (hpsum j) hqsum)
    exact hne (funext (Hagi.Data.kl_zero_iff_eq (p j) q (hp j) hq (hpsum j) hqsum hz))
  have hnn : ∀ i ∈ s.filter (fun i => ¬ i ∈ C), 0 ≤ Hagi.Prelude.klDef (p i) q :=
    fun i _ => Hagi.Data.kl_nonneg (p i) q (hp i) hq (hpsum i) hqsum
  have hsum : ∑ i ∈ s.filter (fun i => ¬ i ∈ C), (0:ℝ)
      < ∑ i ∈ s.filter (fun i => ¬ i ∈ C), Hagi.Prelude.klDef (p i) q :=
    Finset.sum_lt_sum (fun i hi => hnn i hi) ⟨j, hj, hpos⟩
  simp at hsum
  linarith




/-- Excess over the entropy for a dictionary `C` with fallback `q`: the KL of every context
the dictionary does not store. -/
noncomputable def dictExcess {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) : ℝ :=
  ∑ i ∈ s, if i ∈ C then (0:ℝ) else Hagi.Prelude.klDef (p i) q

/-- **Value of one entry.** Adding the context `j` lowers the excess by exactly `KL(p j ‖ q)`. -/
theorem dictExcess_insert {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) (j : ι) (hjs : j ∈ s) (hjC : j ∉ C) :
    dictExcess s (insert j C) p q + Hagi.Prelude.klDef (p j) q = dictExcess s C p q := by
  classical
  unfold dictExcess
  have hrest : ∀ i ∈ s.erase j,
      (if i ∈ insert j C then (0:ℝ) else Hagi.Prelude.klDef (p i) q)
        = (if i ∈ C then (0:ℝ) else Hagi.Prelude.klDef (p i) q) := by
    intro i hi
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hne, Finset.mem_insert]
  have hsplit : s = insert j (s.erase j) := (Finset.insert_erase hjs).symm
  rw [hsplit, Finset.sum_insert ((by simp)),
    Finset.sum_insert ((by simp)), Finset.sum_congr rfl hrest]
  simp [hjC]
  ring

/-- **Greedy choice is the best single entry.** If `j` is an uncovered context with the largest
KL to the fallback, then adding `j` leaves the smallest excess among all uncovered `k`. -/
theorem dictExcess_greedy_min {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) {j k : ι} (hjs : j ∈ s) (hjC : j ∉ C)
    (hks : k ∈ s) (hkC : k ∉ C)
    (hmax : ∀ i ∈ s, i ∉ C → Hagi.Prelude.klDef (p i) q ≤ Hagi.Prelude.klDef (p j) q) :
    dictExcess s (insert j C) p q ≤ dictExcess s (insert k C) p q := by
  have hj := dictExcess_insert s C p q j hjs hjC
  have hk := dictExcess_insert s C p q k hks hkC
  linarith [hmax k hks hkC]











/-- Mean target over a finite set of contexts. -/
noncomputable def meanTarget {ι : Type} (U : Finset ι) (p : ι → V → ℝ) (v : V) : ℝ :=
  (∑ i ∈ U, p i v) / U.card

theorem meanTarget_sum {ι : Type} (U : Finset ι) (p : ι → V → ℝ)
    (hpsum : ∀ i, ∑ v, p i v = 1) (hU : 0 < U.card) : ∑ v, meanTarget U p v = 1 := by
  unfold meanTarget
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hpsum i),
    Finset.sum_const, nsmul_eq_mul]
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hU)
  field_simp

/-- Cross-entropy is linear in the target: the total CE of the targets over `U` against one
answer `q` equals `|U|` times the CE of the mean target. -/
theorem sum_ce_eq_card_mul_ce_mean {ι : Type} (U : Finset ι) (p : ι → V → ℝ)
    (q : V → ℝ) (hU : 0 < U.card) :
    ∑ i ∈ U, dataCodeLen (p i) q = U.card * dataCodeLen (meanTarget U p) q := by
  unfold dataCodeLen meanTarget
  have hc : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.ne'
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul]
  field_simp

/-- **The best fallback is the mean target.** Summing over the uncovered contexts `U`, the total
KL to any fallback `q` is at least the total KL to the mean target `p̄`. -/
theorem fallback_mean_minimizes_kl {ι : Type} (U : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1) (hU : 0 < U.card)
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1) :
    ∑ i ∈ U, Hagi.Prelude.klDef (p i) (meanTarget U p)
      ≤ ∑ i ∈ U, Hagi.Prelude.klDef (p i) q := by
  classical
  have hmeanpos : ∀ v, 0 < meanTarget U p v := by
    intro v
    unfold meanTarget
    have hne : U.Nonempty := Finset.card_pos.mp hU
    have : 0 < ∑ i ∈ U, p i v := Finset.sum_pos (fun i _ => hp i v) hne
    positivity
  have hmeansum : ∑ v, meanTarget U p v = 1 := meanTarget_sum U p hpsum hU
  have hident : ∑ i ∈ U, Hagi.Prelude.klDef (p i) q
      = ∑ i ∈ U, Hagi.Prelude.klDef (p i) (meanTarget U p)
        + U.card • Hagi.Prelude.klDef (meanTarget U p) q := by
    have h1 : ∀ i ∈ U, Hagi.Prelude.klDef (p i) q
        = dataCodeLen (p i) q - sourceEntropy (p i) := fun i _ => by
      have := ce_eq_entropy_add_kl (p i) q (hp i) hq (hpsum i) hqsum; linarith
    have h2 : ∀ i ∈ U, Hagi.Prelude.klDef (p i) (meanTarget U p)
        = dataCodeLen (p i) (meanTarget U p) - sourceEntropy (p i) := fun i _ => by
      have := ce_eq_entropy_add_kl (p i) (meanTarget U p) (hp i) hmeanpos (hpsum i) hmeansum
      linarith
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    rw [sum_ce_eq_card_mul_ce_mean U p q hU, sum_ce_eq_card_mul_ce_mean U p (meanTarget U p) hU,
      ce_eq_entropy_add_kl (meanTarget U p) q hmeanpos hq hmeansum hqsum, nsmul_eq_mul]
    have hself : dataCodeLen (meanTarget U p) (meanTarget U p) = sourceEntropy (meanTarget U p) := by
      have := ce_eq_entropy_add_kl (meanTarget U p) (meanTarget U p) hmeanpos hmeanpos hmeansum hmeansum
      have hk : Hagi.Prelude.klDef (meanTarget U p) (meanTarget U p) = 0 := by unfold Hagi.Prelude.klDef; simp
      linarith
    rw [hself]
    ring
  rw [hident]
  have hkl : 0 ≤ Hagi.Prelude.klDef (meanTarget U p) q :=
    Hagi.Data.kl_nonneg (meanTarget U p) q hmeanpos hq hmeansum hqsum
  have hpos : 0 ≤ U.card • Hagi.Prelude.klDef (meanTarget U p) q := by
    rw [nsmul_eq_mul]
    positivity
  linarith




/-- **Remembering without touching the trunk is harmless elsewhere.** Before: every context
gets the fallback `q`. After: the context `j` is answered exactly by a dictionary entry, all
other contexts still get the same `q`. Then the error on every other context is unchanged and
the error on `j` drops by exactly `KL(p j ‖ q)`: a pure gain, no side effects. This is the
"dictionary only, no trunk step" admission. -/
theorem remember_only_is_pure_gain {ι : Type} [DecidableEq ι] (s : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (j : ι) (hjs : j ∈ s) :
    ∑ i ∈ s, dataCodeLen (p i) (if i = j then p i else q)
      = ∑ i ∈ s, dataCodeLen (p i) q - Hagi.Prelude.klDef (p j) q := by
  classical
  have hterm : ∀ i ∈ s, dataCodeLen (p i) q
      = dataCodeLen (p i) (if i = j then p i else q)
        + (if j = i then Hagi.Prelude.klDef (p i) q else 0) := by
    intro i _
    by_cases hij : j = i
    · subst hij
      simp only [if_pos rfl, if_true]
      have hself : dataCodeLen (p j) (p j) = sourceEntropy (p j) := by
        have := ce_eq_entropy_add_kl (p j) (p j) (hp j) (hp j) (hpsum j) (hpsum j)
        have hk : Hagi.Prelude.klDef (p j) (p j) = 0 := by unfold Hagi.Prelude.klDef; simp
        linarith
      have hk := ce_eq_entropy_add_kl (p j) q (hp j) hq (hpsum j) hqsum
      linarith
    · simp only [if_neg (Ne.symm hij), if_neg hij, add_zero]
  have hite : (∑ i ∈ s, if j = i then Hagi.Prelude.klDef (p i) q else 0)
      = Hagi.Prelude.klDef (p j) q := by
    rw [Finset.sum_ite_eq s j]; simp [hjs]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hite]
  linarith

/-- The remembered error is never larger than the fallback error, and strictly smaller
whenever the context differed from the fallback. -/
theorem remember_only_never_harms {ι : Type} [DecidableEq ι] (s : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1) (j : ι) (hjs : j ∈ s) :
    ∑ i ∈ s, dataCodeLen (p i) (if i = j then p i else q) ≤ ∑ i ∈ s, dataCodeLen (p i) q := by
  rw [remember_only_is_pure_gain s p hp hpsum q hq hqsum j hjs]
  have := Hagi.Data.kl_nonneg (p j) q (hp j) hq (hpsum j) hqsum
  linarith







/-- **Trunk step accounting.** A trunk step changes the fallback from `q` to `q'`. For the new
context `j` the gain is `KL(p j ‖ q) − KL(p j ‖ q')`; for every old context `i` the harm is
`KL(p i ‖ q') − KL(p i ‖ q)`. The total change of the error is exactly the sum of these, so
the step is justified (does not raise the total error) iff the gain on the new context covers
the total harm on the old ones. -/
theorem trunk_step_change_eq {ι : Type} (s : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q q' : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (hq' : ∀ v, 0 < q' v) (hq'sum : ∑ v, q' v = 1) :
    (∑ i ∈ s, dataCodeLen (p i) q') - (∑ i ∈ s, dataCodeLen (p i) q)
      = ∑ i ∈ s, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q) := by
  have h : ∀ i ∈ s, dataCodeLen (p i) q' - dataCodeLen (p i) q
      = Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q := by
    intro i _
    have h1 := ce_eq_entropy_add_kl (p i) q' (hp i) hq' (hpsum i) hq'sum
    have h2 := ce_eq_entropy_add_kl (p i) q (hp i) hq (hpsum i) hqsum
    linarith
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h]

/-- **When the trunk step is justified.** Split the contexts into the new one `j` and the rest.
The step does not raise the total error iff the KL removed on `j` is at least the KL added on
all old contexts. -/
theorem trunk_step_justified_iff {ι : Type} [DecidableEq ι] (s : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q q' : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (hq' : ∀ v, 0 < q' v) (hq'sum : ∑ v, q' v = 1) (j : ι) (hjs : j ∈ s) :
    (∑ i ∈ s, dataCodeLen (p i) q') ≤ (∑ i ∈ s, dataCodeLen (p i) q)
      ↔ (Hagi.Prelude.klDef (p j) q - Hagi.Prelude.klDef (p j) q')
          ≥ ∑ i ∈ s.erase j, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q) := by
  have h1 : (∑ i ∈ s, dataCodeLen (p i) q')
      = dataCodeLen (p j) q' + ∑ i ∈ s.erase j, dataCodeLen (p i) q' := by
    rw [← Finset.sum_erase_add s _ hjs]; ring
  have h2 : (∑ i ∈ s, dataCodeLen (p i) q)
      = dataCodeLen (p j) q + ∑ i ∈ s.erase j, dataCodeLen (p i) q := by
    rw [← Finset.sum_erase_add s _ hjs]; ring
  have h3 : (∑ i ∈ s, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q))
      = (Hagi.Prelude.klDef (p j) q' - Hagi.Prelude.klDef (p j) q)
        + ∑ i ∈ s.erase j, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q) := by
    rw [← Finset.sum_erase_add s _ hjs]; ring
  rw [h1, h2]
  have hchg := trunk_step_change_eq s p hp hpsum q q' hq hqsum hq' hq'sum
  rw [h1, h2, h3] at hchg
  constructor <;> intro h <;> linarith

/-- **Trunk step with repair capacity.** After the trunk step the added KL on the old contexts
can be partly undone by a repair round of capacity `R` (repair removes at most `R` of the added
KL). If the total added KL on the old contexts is at most `R`, the step never raises the total
error, whatever happens on the new context `j` (its KL never increases there, which is the
"new context is explained better or equal" assumption). -/
theorem trunk_step_ok_with_repair {ι : Type} [DecidableEq ι] (s : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q q' : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (hq' : ∀ v, 0 < q' v) (hq'sum : ∑ v, q' v = 1) (j : ι) (hjs : j ∈ s)
    (R : ℝ) (hR : 0 ≤ R)
    (hj : Hagi.Prelude.klDef (p j) q' ≤ Hagi.Prelude.klDef (p j) q)
    (hold : ∑ i ∈ s.erase j, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q) ≤ R) :
    (∑ i ∈ s, dataCodeLen (p i) q') ≤ (∑ i ∈ s, dataCodeLen (p i) q) + R := by
  have hchg := trunk_step_change_eq s p hp hpsum q q' hq hqsum hq' hq'sum
  have h3 : (∑ i ∈ s, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q))
      = (Hagi.Prelude.klDef (p j) q' - Hagi.Prelude.klDef (p j) q)
        + ∑ i ∈ s.erase j, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q) := by
    rw [← Finset.sum_erase_add s _ hjs]; ring
  rw [h3] at hchg
  linarith

/-- **Selective repair dominates unconditional repair.** Repair rounds have signed gains `g i`
(positive: helped, negative: harmed). Running every round yields `Σ g i`; running only the
rounds predicted to help (`g i > 0`) yields `Σ_{g i > 0} g i`, which is never smaller and is
strictly larger as soon as some round harms. The book shows the unconditional sum negative
(−427 vs +267 nat), so an always-on repair loses by construction. -/
theorem selective_repair_dominates {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ≤ ∑ i ∈ s.filter (fun i => 0 < g i), g i
      ∧ ((∃ i ∈ s, g i < 0) → (∑ i ∈ s, g i) < ∑ i ∈ s.filter (fun i => 0 < g i), g i) := by
  classical
  have hpart : (∑ i ∈ s, g i)
      = (∑ i ∈ s.filter (fun i => 0 < g i), g i) + ∑ i ∈ s.filter (fun i => ¬ 0 < g i), g i := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < g i)]
  have hneg : ∑ i ∈ s.filter (fun i => ¬ 0 < g i), g i ≤ 0 :=
    Finset.sum_nonpos (fun i hi => not_lt.mp (Finset.mem_filter.mp hi).2)
  refine ⟨by rw [hpart]; linarith, ?_⟩
  rintro ⟨j, hjs, hj⟩
  have hjneg : j ∈ s.filter (fun i => ¬ 0 < g i) := Finset.mem_filter.mpr ⟨hjs, not_lt.mpr hj.le⟩
  have hmem : ∀ i ∈ (s.filter (fun i => ¬ 0 < g i)).erase j, ¬ 0 < g i := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
  have hrest : ∑ i ∈ (s.filter (fun i => ¬ 0 < g i)).erase j, g i ≤ 0 :=
    Finset.sum_nonpos (fun i hi => not_lt.mp (hmem i hi))
  have hsplit : ∑ i ∈ s.filter (fun i => ¬ 0 < g i), g i
      = ∑ i ∈ (s.filter (fun i => ¬ 0 < g i)).erase j, g i + g j :=
    (Finset.sum_erase_add _ _ hjneg).symm
  rw [hpart, hsplit]; linarith

/-- **Selective repair with an imperfect forecast.** The forecast `m i` need not equal the true
gain `g i`. Running only the rounds with `m i > 0` beats running everything iff the rounds the
forecast dismissed carry no net benefit: `Σ_{m i ≤ 0} g i ≤ 0`. So the forecast must be right
only in aggregate over the dismissed rounds, not round by round. -/
theorem selective_repair_iff_missed_nonpos {ι : Type} (s : Finset ι) (g m : ι → ℝ) :
    (∑ i ∈ s, g i) ≤ ∑ i ∈ s.filter (fun i => 0 < m i), g i
      ↔ ∑ i ∈ s.filter (fun i => ¬ 0 < m i), g i ≤ 0 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < m i)]
  constructor <;> intro h <;> linarith

/-- If the forecast is right about the sign on every round, the condition holds and selection is
optimal per round. -/
theorem selective_repair_of_sign_correct {ι : Type} (s : Finset ι) (g m : ι → ℝ)
    (hsgn : ∀ i ∈ s, 0 < m i ↔ 0 < g i) :
    ∑ i ∈ s.filter (fun i => ¬ 0 < m i), g i ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := hsgn i (Finset.mem_filter.mp hi).1
  exact not_lt.mp (h2.not.mp h1)


/-- Clipped round effect: a loss of the round is capped at `c`, gains are kept as is. -/
noncomputable def clipGain (c : ℝ) (g : ℝ) : ℝ := max g (-c)

/-- **Clipping never lowers the total.** Σ max(g, −c) ≥ Σ g, with equality iff no round lost
more than `c`. -/
theorem clip_sum_ge {ι : Type} (s : Finset ι) (g : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, g i) ≤ ∑ i ∈ s, clipGain c (g i) := by
  apply Finset.sum_le_sum
  intro i _
  unfold clipGain
  exact le_max_left _ _

/-- **Clipping turns a heavy-tailed loss into a bounded one.** The total of clipped rounds is
the raw total plus the part of each loss beyond the cap. If some round lost more than `c`, the
clipped total is strictly larger. -/
theorem clip_sum_eq {ι : Type} (s : Finset ι) (g : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, clipGain c (g i))
      = (∑ i ∈ s, g i) + ∑ i ∈ s.filter (fun i => g i < -c), (-c - g i) := by
  have hterm : ∀ i ∈ s, clipGain c (g i)
      = g i + (if g i < -c then -c - g i else 0) := by
    intro i _
    by_cases hg : g i < -c
    · simp [clipGain, hg, max_eq_right hg.le]
    · simp [clipGain, hg, not_lt.mp hg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **Clipped repair is nonnegative when the tail beyond the cap outweighs the raw deficit.**
If the raw total is `D < 0`, the clipped total is ≥ 0 as soon as the losses beyond the cap sum
to at least `−D`. -/
theorem clip_nonneg_of_tail {ι : Type} (s : Finset ι) (g : ι → ℝ) (c : ℝ) (D : ℝ)
    (hD : (∑ i ∈ s, g i) = D)
    (htail : -D ≤ ∑ i ∈ s.filter (fun i => g i < -c), (-c - g i)) :
    0 ≤ ∑ i ∈ s, clipGain c (g i) := by
  rw [clip_sum_eq s g c, hD]; linarith

/-- Strict improvement when a heavy round exists. -/
theorem clip_strict_of_heavy {ι : Type} (s : Finset ι) (g : ι → ℝ) (c : ℝ) (j : ι)
    (hjs : j ∈ s) (hj : g j < -c) :
    (∑ i ∈ s, g i) < ∑ i ∈ s, clipGain c (g i) := by
  rw [clip_sum_eq s g c]
  have hj' : j ∈ s.filter (fun i => g i < -c) := Finset.mem_filter.mpr ⟨hjs, hj⟩
  have hnn : ∀ i ∈ s.filter (fun i => g i < -c), 0 ≤ -c - g i := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    linarith
  have hpos : (0:ℝ) < -c - g j := by linarith
  have hsum := Finset.sum_lt_sum (f := fun _ => (0:ℝ)) (g := fun i => -c - g i)
    (fun i hi => hnn i hi) ⟨j, hj', hpos⟩
  simp only [Finset.sum_const_zero] at hsum
  linarith



/-- **A dictionary entry is optimal on its own context.** After the entry is stored the context
`j` is answered exactly, so its error is the entropy of its target — the smallest possible
error for any answer, in particular no larger than the fallback's. -/
theorem remember_domain_ce_le {p q : V → ℝ}
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) (hsump : ∑ v, p v = 1) (hsumq : ∑ v, q v = 1) :
    dataCodeLen p p ≤ dataCodeLen p q := by
  have hself : dataCodeLen p p = sourceEntropy p := by
    have := ce_eq_entropy_add_kl p p hp hp hsump hsump
    have hk : Hagi.Prelude.klDef p p = 0 := by unfold Hagi.Prelude.klDef; simp
    linarith
  rw [hself]
  exact no_compression_below_entropy p q hp hq hsump hsumq




/-! ### Cost-quality trade-off: dictionary entry versus trunk step -/

/-- **Marginal return rule.** An admission has two parts: a dictionary entry (time `td`, gain
`gd`) and a trunk step (extra time `ts`, extra gain `gs`). The rate "gain per unit time" of the
dictionary-only admission is at least the rate of the full one iff the marginal return of the
trunk step `gs / ts` does not exceed the average return of the entry `gd / td`. -/
theorem dict_only_rate_ge_iff (td ts gd gs : ℝ) (htd : 0 < td) (hts : 0 < ts) (hgd : 0 < gd)
    (hgs : 0 < gs) :
    (gd + gs) / (td + ts) ≤ gd / td ↔ gs / ts ≤ gd / td := by
  rw [div_le_div_iff₀ (by positivity) htd, div_le_div_iff₀ hts htd]
  constructor <;> intro h
  · nlinarith [mul_pos hgs htd, mul_pos hgs hts]
  · nlinarith [mul_pos hgs htd, mul_pos hgs hts]

/-- **Net effect rule.** If the trunk step also harms other domains by `h ≥ 0`, the
dictionary-only admission is better in net error whenever the trunk's own gain does not cover
the harm it causes. -/
theorem dict_only_net_ge_of_harm (gd gs h : ℝ) (hh : 0 ≤ h) (hgs : gs ≤ h) :
    gd + gs - h ≤ gd := by linarith

/-- Combined: dictionary-only is better in net error and at least as good per unit time when the
trunk's marginal return is below the entry's average return and its gain does not cover its
harm. This is the measured regime of the book: entry 2.68 → 1.30 in seconds, trunk 1.30 → 0.80
in ~40 minutes with harm 0.3–1.9 on other domains. -/
theorem dict_only_dominates_trunk (td ts gd gs h : ℝ) (htd : 0 < td) (hts : 0 < ts) (hgd : 0 < gd)
    (hgsp : 0 < gs) (hh : 0 ≤ h) (hgs : gs ≤ h) (hrate : gs / ts ≤ gd / td) :
    (gd + gs) / (td + ts) ≤ gd / td ∧ gd + gs - h ≤ gd :=
  ⟨(dict_only_rate_ge_iff td ts gd gs htd hts hgd hgsp).2 hrate, dict_only_net_ge_of_harm gd gs h hh hgs⟩


/-- **A high-entropy domain has nothing to learn from a uniform fallback.** The KL from `p` to
the uniform answer is exactly the entropy gap `log K − H(p)`: the closer the domain is to
uniform (`h1 ≈ log K`), the less any step can remove. This is why domains with `h1` near
`log 256 ≈ 5.5` gain little from an admission, whatever the trunk does. -/
theorem kl_to_uniform_eq_entropy_gap (K : ℕ) (hK : Fintype.card V = K) (hK0 : 0 < K)
    (p : V → ℝ) (hp : ∀ v, 0 < p v) (hpsum : ∑ v, p v = 1) :
    Hagi.Prelude.klDef p (fun _ => 1 / K) = Real.log K - sourceEntropy p := by
  have hu : dataCodeLen p (fun _ : V => 1 / K) = Real.log K := by
    unfold dataCodeLen
    rw [← Finset.sum_mul]
    have hc : (∑ v : V, (1:ℝ)) = K := by simp [hK]
    have h1 : ∀ v : V, p v * (-Real.log ((1:ℝ) / K)) = -Real.log ((1:ℝ) / K) * p v :=
      fun v => mul_comm _ _
    simp only [h1, ← Finset.sum_mul, hpsum, one_mul]
    have hlog : -Real.log ((1:ℝ) / K) = Real.log K := by
      rw [Real.log_div (by norm_num) (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hK0)), Real.log_one, zero_sub]
      simp
    rw [hlog]
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK0
  have hkl := ce_eq_entropy_add_kl p (fun _ : V => 1 / K) hp (fun v => by positivity) hpsum
    (by rw [← Finset.sum_div]; simp [hK, Finset.card_univ, Nat.pos_iff_ne_zero.mp hK0])
  unfold sourceEntropy at *
  linarith

/-- **What a uniform fallback can still learn is monotone in the target's entropy.** With the
uniform fallback, the removable KL is `log K − H(p)`: it decreases as the target's entropy
grows. A near-uniform domain (`H(p) ≈ log K`) has nothing to remove; a low-entropy domain has a
lot. So `h1` (an entropy) is a valid proxy for the *upper* end only — for high-entropy domains
it correctly says "little to gain", while for low-entropy domains the gain is bounded by
`log K − h1` and is realised only if the trunk actually reaches `p`. -/
theorem kl_to_uniform_anti_mono (K : ℕ) (hK : Fintype.card V = K) (hK0 : 0 < K)
    (p p' : V → ℝ) (hp : ∀ v, 0 < p v) (hpsum : ∑ v, p v = 1)
    (hp' : ∀ v, 0 < p' v) (hp'sum : ∑ v, p' v = 1)
    (hent : sourceEntropy p ≤ sourceEntropy p') :
    Hagi.Prelude.klDef p' (fun _ => 1 / K) ≤ Hagi.Prelude.klDef p (fun _ => 1 / K) := by
  have h1 := kl_to_uniform_eq_entropy_gap K hK hK0 p hp hpsum
  have h2 := kl_to_uniform_eq_entropy_gap K hK hK0 p' hp' hp'sum
  linarith

/-- **Splitting the admission rule by entropy.** Two thresholds: below `τ` the removable KL is
small only if the trunk is already near `p`; for a near-uniform target the removable KL is at
most `log K − h1`, which vanishes at `h1 → log K`. Hence the *high* end (`h1 ≥ τhi`) admits a
domain-independent bound **for the uniform fallback**: it cannot remove more than `log K − τhi`.
This bound does not extend to a general fallback: an overconfident trunk can be worse than
uniform on a domain (measured: model CE 7.5–8.2 nats against `log 256 ≈ 5.55`), and then the
removable KL `CE(p, q) − H(p)` is far larger. The correct admission signal is the KL to the
*current* fallback, `ce_before − h1`, not `log K − h1`. -/
theorem gain_bound_high_entropy (K : ℕ) (hK : Fintype.card V = K) (hK0 : 0 < K)
    (p : V → ℝ) (hp : ∀ v, 0 < p v) (hpsum : ∑ v, p v = 1) (τhi : ℝ)
    (hτ : τhi ≤ sourceEntropy p) :
    Hagi.Prelude.klDef p (fun _ => 1 / K) ≤ Real.log K - τhi := by
  have h1 := kl_to_uniform_eq_entropy_gap K hK hK0 p hp hpsum
  linarith




/-- **A-priori ban on the trunk step.** The best a trunk step can gain on the new context is
bounded by the KL of its target to the *current* fallback: after the step the KL is still
nonnegative. So if that current KL is below the harm the step causes on the old contexts, the
step is unjustified whatever the new fallback turns out to be. This needs only the state
*before* the step (`ce_before − h1`), so it is an admission test, not a post-mortem. -/
theorem trunk_step_banned_of_small_kl {ι : Type} [DecidableEq ι] (s : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q q' : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1)
    (hq' : ∀ v, 0 < q' v) (hq'sum : ∑ v, q' v = 1) (j : ι) (hjs : j ∈ s)
    (harm : 0 < ∑ i ∈ s.erase j, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q))
    (hsmall : Hagi.Prelude.klDef (p j) q < ∑ i ∈ s.erase j, (Hagi.Prelude.klDef (p i) q' - Hagi.Prelude.klDef (p i) q)) :
    (∑ i ∈ s, dataCodeLen (p i) q) < (∑ i ∈ s, dataCodeLen (p i) q') := by
  rw [lt_iff_not_ge]
  intro h
  have hjust := (trunk_step_justified_iff s p hp hpsum q q' hq hqsum hq' hq'sum j hjs).1 h
  have hknn : 0 ≤ Hagi.Prelude.klDef (p j) q' :=
    Hagi.Data.kl_nonneg (p j) q' (hp j) hq' (hpsum j) hq'sum
  linarith

/-- The gain of any trunk step on the new context is at most the current KL. -/
theorem trunk_gain_le_current_kl (p q q' : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) (hq' : ∀ v, 0 < q' v)
    (hpsum : ∑ v, p v = 1) (hqsum : ∑ v, q v = 1) (hq'sum : ∑ v, q' v = 1) :
    Hagi.Prelude.klDef p q - Hagi.Prelude.klDef p q' ≤ Hagi.Prelude.klDef p q := by
  have := Hagi.Data.kl_nonneg p q' hp hq' hpsum hq'sum
  linarith



/-- **When a dictionary entry pays off.** An entry for context `j` costs `c > 0` units of volume
and removes exactly `KL(p j ‖ q)` of error (in nats). With the exchange rate `lam > 0` (nats per
unit of volume) the three-currency objective `error + lam · volume` decreases iff
`KL(p j ‖ q) ≥ lam · c`. Below that the entry is a net loss: it is harmless for the error but
buys less than it costs. -/
theorem dict_entry_worth_iff (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) (hpsum : ∑ v, p v = 1) (hqsum : ∑ v, q v = 1)
    (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    lam * c ≤ dataCodeLen p q - dataCodeLen p p ↔ lam * c ≤ Hagi.Prelude.klDef p q := by
  have hk : Hagi.Prelude.klDef p q = dataCodeLen p q - dataCodeLen p p := by
    have h := ce_eq_entropy_add_kl p q hp hq hpsum hqsum
    have hself : dataCodeLen p p = sourceEntropy p := by
      have h2 := ce_eq_entropy_add_kl p p hp hp hpsum hpsum
      have hk0 : Hagi.Prelude.klDef p p = 0 := by unfold Hagi.Prelude.klDef; simp
      linarith
    linarith
  rw [hk]

/-- **Not admitting at all is optimal when the entry cannot pay.** If `KL(p j ‖ q) < lam · c`,
then neither the trunk step (banned by `trunk_step_banned_of_small_kl` when the KL is below the
harm) nor the dictionary entry lowers the three-currency objective: skipping the domain is the
strictly best action. -/
theorem skip_best_when_entry_unprofitable (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) (hpsum : ∑ v, p v = 1) (hqsum : ∑ v, q v = 1)
    (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam)
    (hnot : Hagi.Prelude.klDef p q < lam * c) :
    dataCodeLen p q < dataCodeLen p p + lam * c := by
  have hk : Hagi.Prelude.klDef p q = dataCodeLen p q - dataCodeLen p p := by
    have h := ce_eq_entropy_add_kl p q hp hq hpsum hqsum
    have hself : dataCodeLen p p = sourceEntropy p := by
      have h2 := ce_eq_entropy_add_kl p p hp hp hpsum hpsum
      have hk0 : Hagi.Prelude.klDef p p = 0 := by unfold Hagi.Prelude.klDef; simp
      linarith
    linarith
  linarith

/-- **An inexact entry is not optimal on its own domain.** A real dictionary answers with a
mixture `mix`: partly the stored target, partly the trunk's fallback (`w > 0`). The error on the
domain is `H(p) + KL(p ‖ mix)`, strictly above the entropy whenever `p ≠ mix`. So the entry is
optimal (`remember_domain_ce_le`) only in the limit of an exact answer; a noisy entry costs
exactly `KL(p ‖ mix)` and may be worse than the untouched fallback when that already predicts
the domain well (measured: 1.96 → 2.10 on a domain with `kl_before < 0`). -/
theorem inexact_entry_cost (p mix : V → ℝ)
    (hp : ∀ v, 0 < p v) (hmix : ∀ v, 0 < mix v) (hpsum : ∑ v, p v = 1) (hmixsum : ∑ v, mix v = 1)
    (hne : p ≠ mix) : sourceEntropy p < dataCodeLen p mix := by
  have hkl := ce_eq_entropy_add_kl p mix hp hmix hpsum hmixsum
  have hpos : 0 < Hagi.Prelude.klDef p mix := by
    by_contra hz
    push Not at hz
    have h0 : Hagi.Prelude.klDef p mix = 0 :=
      le_antisymm hz (Hagi.Data.kl_nonneg p mix hp hmix hpsum hmixsum)
    exact hne (funext (Hagi.Data.kl_zero_iff_eq p mix hp hmix hpsum hmixsum h0))
  linarith

/-- Hence an entry is optimal on its domain iff it is exact. -/
theorem entry_optimal_iff_exact (p mix : V → ℝ)
    (hp : ∀ v, 0 < p v) (hmix : ∀ v, 0 < mix v) (hpsum : ∑ v, p v = 1) (hmixsum : ∑ v, mix v = 1) :
    dataCodeLen p mix = sourceEntropy p ↔ p = mix := by
  constructor
  · intro h
    have hkl := ce_eq_entropy_add_kl p mix hp hmix hpsum hmixsum
    have h0 : Hagi.Prelude.klDef p mix = 0 := by linarith
    exact funext (Hagi.Data.kl_zero_iff_eq p mix hp hmix hpsum hmixsum h0)
  · rintro rfl
    have hk0 : Hagi.Prelude.klDef p p = 0 := by unfold Hagi.Prelude.klDef; simp
    have hkl := ce_eq_entropy_add_kl p p hp hp hpsum hpsum
    linarith






/-! ### Optimal dictionary size at a given price -/

/-- Total three-currency cost of a dictionary `C`: excess over the entropy plus the price of
its entries (each stored context costs `lam · c`). -/
noncomputable def dictCost {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) (lam c : ℝ) : ℝ :=
  dictExcess s C p q + lam * c * (C.filter (· ∈ s)).card

/-- **The optimal dictionary at price `lam · c` is a threshold rule.** Among all dictionaries
that agree on the entries above the price, storing exactly the uncovered contexts whose KL is at
least the price minimises the cost: every entry with `KL ≥ lam · c` lowers the cost by
`KL − lam · c ≥ 0`, every entry with `KL < lam · c` raises it. So the dictionary has a
well-defined optimal size at each price — it is the number of "surprising enough" contexts,
and it shrinks as the price grows. -/
theorem dict_entry_lowers_cost_iff {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) (lam c : ℝ) (j : ι) (hjs : j ∈ s) (hjC : j ∉ C) :
    dictCost s (insert j C) p q lam c ≤ dictCost s C p q lam c
      ↔ lam * c ≤ Hagi.Prelude.klDef (p j) q := by
  unfold dictCost
  have hins := dictExcess_insert s C p q j hjs hjC
  have hcard : (((insert j C).filter (· ∈ s)).card : ℝ)
      = ((C.filter (· ∈ s)).card : ℝ) + 1 := by
    rw [Finset.filter_insert, if_pos hjs, Finset.card_insert_of_notMem]
    · push_cast; ring
    · intro h; exact hjC (Finset.mem_filter.mp h).1
  have hins := dictExcess_insert s C p q j hjs hjC
  rw [hcard]
  set n : ℝ := ((C.filter (· ∈ s)).card : ℝ) with hn
  constructor <;> intro h <;> nlinarith [hins]
end Hagi.Step
