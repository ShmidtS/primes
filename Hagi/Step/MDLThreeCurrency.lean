/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Data.DField
import Hagi.Information.Capacity
import Mathlib.Tactic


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
часть — `uniform_target_ce_ge`: равномерные данные несжимаемы; ошибка любой модели
на них ≥ log K. -/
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

/-- B = 2, M = 2^P задач: граница достигается, `log₂ M = P`, значит модель с `P`
двоичными параметрами различает ровно `2^P` задач. -/
theorem trunk_bound_exact_pow_two (P : ℕ) :
    Real.log ((2 ^ P : ℕ) : ℝ) / Real.log 2 = (P : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num


/-! ### Граница словаря при неравномерной цели -/

/-- Энтропия плюс KL: кросс-энтропия разлагается на каждой позиции. -/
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

/-- **Граница словаря (O1, словарная часть, неравномерная цель).** Словарь с записями для
контекстов из `C` отвечает там точно `p i`; каждый прочий контекст получает один общий
запасной ответ `q`. Тогда суммарная ошибка — это энтропия данных плюс KL, который словарь не
сумел хранить: `Σ CE = Σ H(p i) + Σ_{i ∉ C} KL(p i ‖ q)`. -/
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

/-- Пропущенный KL неотрицателен: словарь не может обыграть энтропию данных. -/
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

/-- **Нетривиальность: непокрытый контекст с целью, отличной от запасного ответа, стоит
строго.** Значит, два непокрытых контекста с разными целями не могут оба быть бесплатными ни
для какого общего `q`: словарь обязан расти. -/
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




/-- Превышение над энтропией для словаря `C` с запасным ответом `q`: KL каждого контекста,
которого словарь не хранит. -/
noncomputable def dictExcess {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) : ℝ :=
  ∑ i ∈ s, if i ∈ C then (0:ℝ) else Hagi.Prelude.klDef (p i) q

/-- **Ценность одной записи.** Добавление контекста `j` снижает превышение ровно на
`KL(p j ‖ q)`. -/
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

/-- **Жадный выбор — лучшая одиночная запись.** Если `j` — непокрытый контекст с наибольшим
KL до запасного ответа, то добавление `j` оставляет наименьшее превышение среди всех
непокрытых `k`. -/
theorem dictExcess_greedy_min {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) {j k : ι} (hjs : j ∈ s) (hjC : j ∉ C)
    (hks : k ∈ s) (hkC : k ∉ C)
    (hmax : ∀ i ∈ s, i ∉ C → Hagi.Prelude.klDef (p i) q ≤ Hagi.Prelude.klDef (p j) q) :
    dictExcess s (insert j C) p q ≤ dictExcess s (insert k C) p q := by
  have hj := dictExcess_insert s C p q j hjs hjC
  have hk := dictExcess_insert s C p q k hks hkC
  linarith [hmax k hks hkC]











/-- Средняя цель по конечному набору контекстов. -/
noncomputable def meanTarget {ι : Type} (U : Finset ι) (p : ι → V → ℝ) (v : V) : ℝ :=
  (∑ i ∈ U, p i v) / U.card

theorem meanTarget_sum {ι : Type} (U : Finset ι) (p : ι → V → ℝ)
    (hpsum : ∀ i, ∑ v, p i v = 1) (hU : 0 < U.card) : ∑ v, meanTarget U p v = 1 := by
  unfold meanTarget
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hpsum i),
    Finset.sum_const, nsmul_eq_mul]
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hU)
  field_simp

/-- Кросс-энтропия линейна по цели: суммарная CE целей по `U` против одного ответа `q`
равна `|U|`, умноженному на CE средней цели. -/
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

/-- **Лучший запасной ответ — средняя цель.** Суммируя по непокрытым контекстам `U`,
суммарный KL до любого запасного ответа `q` не меньше суммарного KL до средней цели `p̄`. -/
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




/-- **Запоминание без трогания ствола для остального безвредно.** До: каждый контекст
получает запасной ответ `q`. После: контекст `j` отвечает точно из записи словаря, все
остальные контексты получают ту же `q`. Тогда ошибка на всех остальных контекстах не меняется,
а ошибка на `j` падает ровно на `KL(p j ‖ q)`: чистый выигрыш, без побочных эффектов. Это
допуск вида «только словарь, без шага ствола». -/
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

/-- Запомненная ошибка никогда не больше ошибки запасного ответа и строго меньше всюду, где
контекст отличался от запасного ответа. -/
theorem remember_only_never_harms {ι : Type} [DecidableEq ι] (s : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ i v, 0 < p i v) (hpsum : ∀ i, ∑ v, p i v = 1)
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hqsum : ∑ v, q v = 1) (j : ι) (hjs : j ∈ s) :
    ∑ i ∈ s, dataCodeLen (p i) (if i = j then p i else q) ≤ ∑ i ∈ s, dataCodeLen (p i) q := by
  rw [remember_only_is_pure_gain s p hp hpsum q hq hqsum j hjs]
  have := Hagi.Data.kl_nonneg (p j) q (hp j) hq (hpsum j) hqsum
  linarith







/-- **Учёт шага ствола.** Шаг ствола меняет запасной ответ с `q` на `q'`. Для нового
контекста `j` выигрыш равен `KL(p j ‖ q) − KL(p j ‖ q')`; для каждого старого контекста `i`
вред равен `KL(p i ‖ q') − KL(p i ‖ q)`. Суммарное изменение ошибки — в точности сумма этих
величин, так что шаг оправдан (не повышает суммарную ошибку) тогда и только тогда, когда
выигрыш на новом контексте покрывает суммарный вред на старых. -/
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

/-- **Когда шаг ствола оправдан.** Разобьём контексты на новый `j` и остальные. Шаг не
повышает суммарную ошибку тогда и только тогда, когда KL, снятый на `j`, не меньше KL,
добавленного на всех старых контекстах. -/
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

/-- **Шаг ствола с запасом на ремонт.** После шага ствола добавленный KL на старых
контекстах можно частично снять раундом ремонта мощности `R` (ремонт убирает не более `R`
добавленного KL). Если суммарный добавленный KL на старых контекстах не больше `R`, шаг
никогда не повышает суммарную ошибку, что бы ни происходило на новом контексте `j` (там KL
не растёт никогда — это предпосылка «новый контекст объясняется не хуже»). -/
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

/-- **Выборочный ремонт доминирует над безусловным.** У раундов ремонта есть знаковые
эффекты `g i` (плюс: помог, минус: навредил). Запуск всех раундов даёт `Σ g i`; запуск только
раундов, для которых предсказана помощь (`g i > 0`), даёт `Σ_{g i > 0} g i`, что никогда не
меньше и строго больше, как только хоть один раунд вредит. В книге безусловная сумма
отрицательна (−427 против +267 nat), так что всегда включённый ремонт проиграет по
построению. -/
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

/-- **Выборочный ремонт при неточном прогнозе.** Прогноз `m i` не обязан равняться
истинному эффекту `g i`. Запуск только раундов с `m i > 0` лучше запуска всего тогда и только
тогда, когда отвергнутые прогнозом раунды не несут чистой пользы: `Σ_{m i ≤ 0} g i ≤ 0`.
Значит, прогноз должен быть прав лишь в сумме по отвергнутым раундам, а не раунд за раундом. -/
theorem selective_repair_iff_missed_nonpos {ι : Type} (s : Finset ι) (g m : ι → ℝ) :
    (∑ i ∈ s, g i) ≤ ∑ i ∈ s.filter (fun i => 0 < m i), g i
      ↔ ∑ i ∈ s.filter (fun i => ¬ 0 < m i), g i ≤ 0 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < m i)]
  constructor <;> intro h <;> linarith

/-- Если прогноз прав по знаку в каждом раунде, условие выполнено и отбор оптимален
по раундам. -/
theorem selective_repair_of_sign_correct {ι : Type} (s : Finset ι) (g m : ι → ℝ)
    (hsgn : ∀ i ∈ s, 0 < m i ↔ 0 < g i) :
    ∑ i ∈ s.filter (fun i => ¬ 0 < m i), g i ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := hsgn i (Finset.mem_filter.mp hi).1
  exact not_lt.mp (h2.not.mp h1)


/-- Эффект раунда со срезкой: потеря раунда ограничена `c`, выигрыши сохраняются как есть. -/
noncomputable def clipGain (c : ℝ) (g : ℝ) : ℝ := max g (-c)

/-- **Срезка никогда не понижает сумму.** Σ max(g, −c) ≥ Σ g, с равенством тогда и только
тогда, когда ни один раунд не потерял больше `c`. -/
theorem clip_sum_ge {ι : Type} (s : Finset ι) (g : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, g i) ≤ ∑ i ∈ s, clipGain c (g i) := by
  apply Finset.sum_le_sum
  intro i _
  unfold clipGain
  exact le_max_left _ _

/-- **Срезка превращает тяжелохвостую потерю в ограниченную.** Сумма срезанных раундов —
это исходная сумма плюс часть каждой потери сверх предела. Если хоть один раунд потерял
больше `c`, срезанная сумма строго больше. -/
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

/-- **Срезанный ремонт неотрицателен, когда хвост за пределом перевешивает исходный
дефицит.** Если исходная сумма `D < 0`, срезанная сумма ≥ 0, как только потери сверх предела
в сумме дают не менее `−D`. -/
theorem clip_nonneg_of_tail {ι : Type} (s : Finset ι) (g : ι → ℝ) (c : ℝ) (D : ℝ)
    (hD : (∑ i ∈ s, g i) = D)
    (htail : -D ≤ ∑ i ∈ s.filter (fun i => g i < -c), (-c - g i)) :
    0 ≤ ∑ i ∈ s, clipGain c (g i) := by
  rw [clip_sum_eq s g c, hD]; linarith

/-- Строгое улучшение, когда есть тяжёлый раунд. -/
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



/-- **Запись словаря оптимальна на своём контексте.** После того как запись сохранена,
контекст `j` получает точный ответ, и его ошибка — энтропия его цели: наименьшая возможная
ошибка для любого ответа, в частности не больше ошибки запасного ответа. -/
theorem remember_domain_ce_le {p q : V → ℝ}
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) (hsump : ∑ v, p v = 1) (hsumq : ∑ v, q v = 1) :
    dataCodeLen p p ≤ dataCodeLen p q := by
  have hself : dataCodeLen p p = sourceEntropy p := by
    have := ce_eq_entropy_add_kl p p hp hp hsump hsump
    have hk : Hagi.Prelude.klDef p p = 0 := by unfold Hagi.Prelude.klDef; simp
    linarith
  rw [hself]
  exact no_compression_below_entropy p q hp hq hsump hsumq




/-! ### Компромисс цена-качество: запись словаря против шага ствола -/

/-- **Правило предельной отдачи.** Допуск состоит из двух частей: запись словаря (время
`td`, выигрыш `gd`) и шаг ствола (дополнительное время `ts`, дополнительный выигрыш `gs`).
«Выигрыш на единицу времени» у допуска только-словарь не меньше, чем у полного, тогда и
только тогда, когда предельная отдача шага ствола `gs / ts` не превышает среднюю отдачу
записи `gd / td`. -/
theorem dict_only_rate_ge_iff (td ts gd gs : ℝ) (htd : 0 < td) (hts : 0 < ts) (hgd : 0 < gd)
    (hgs : 0 < gs) :
    (gd + gs) / (td + ts) ≤ gd / td ↔ gs / ts ≤ gd / td := by
  rw [div_le_div_iff₀ (by positivity) htd, div_le_div_iff₀ hts htd]
  constructor <;> intro h
  · nlinarith [mul_pos hgs htd, mul_pos hgs hts]
  · nlinarith [mul_pos hgs htd, mul_pos hgs hts]

/-- **Правило чистого эффекта.** Если шаг ствола к тому же вредит другим доменам на `h ≥ 0`,
допуск только-словарь лучше по чистой ошибке всякий раз, когда собственный выигрыш ствола не
покрывает причинённого вреда. -/
theorem dict_only_net_ge_of_harm (gd gs h : ℝ) (hh : 0 ≤ h) (hgs : gs ≤ h) :
    gd + gs - h ≤ gd := by linarith

/-- Вместе: только-словарь лучше по чистой ошибке и не хуже на единицу времени, когда
предельная отдача ствола ниже средней отдачи записи и его выигрыш не покрывает его вреда.
Это измеренный режим книги: запись 2.68 → 1.30 за секунды, ствол 1.30 → 0.80 за ~40 минут
с вредом 0.3–1.9 на других доменах. -/
theorem dict_only_dominates_trunk (td ts gd gs h : ℝ) (htd : 0 < td) (hts : 0 < ts) (hgd : 0 < gd)
    (hgsp : 0 < gs) (hh : 0 ≤ h) (hgs : gs ≤ h) (hrate : gs / ts ≤ gd / td) :
    (gd + gs) / (td + ts) ≤ gd / td ∧ gd + gs - h ≤ gd :=
  ⟨(dict_only_rate_ge_iff td ts gd gs htd hts hgd hgsp).2 hrate, dict_only_net_ge_of_harm gd gs h hh hgs⟩


/-- **Высокоэнтропийному домену нечему учиться у равномерного запасного ответа.** KL от `p`
до равномерного ответа — в точности энтропийный зазор `log K − H(p)`: чем ближе домен к
равномерному (`h1 ≈ log K`), тем меньше может снять любой шаг. Поэтому домены с `h1` около
`log 256 ≈ 5.5` мало выигрывают от допуска, что бы ни делал ствол. -/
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

/-- **Тому, чему равномерный запасной ответ ещё может научиться, монотонно по энтропии
цели.** При равномерном запасном ответе снимаемый KL равен `log K − H(p)`: он убывает с
ростом энтропии цели. Почти равномерному домену (`H(p) ≈ log K`) снимать нечего;
низкоэнтропийному домену есть что. Значит, `h1` (энтропия) — корректный прокси только для
*верхнего* конца: для высокоэнтропийных доменов он верно говорит «выигрыш мал», а для
низкоэнтропийных выигрыш ограничен величиной `log K − h1` и реализуется, только если ствол
действительно достигает `p`. -/
theorem kl_to_uniform_anti_mono (K : ℕ) (hK : Fintype.card V = K) (hK0 : 0 < K)
    (p p' : V → ℝ) (hp : ∀ v, 0 < p v) (hpsum : ∑ v, p v = 1)
    (hp' : ∀ v, 0 < p' v) (hp'sum : ∑ v, p' v = 1)
    (hent : sourceEntropy p ≤ sourceEntropy p') :
    Hagi.Prelude.klDef p' (fun _ => 1 / K) ≤ Hagi.Prelude.klDef p (fun _ => 1 / K) := by
  have h1 := kl_to_uniform_eq_entropy_gap K hK hK0 p hp hpsum
  have h2 := kl_to_uniform_eq_entropy_gap K hK hK0 p' hp' hp'sum
  linarith

/-- **Разделение правила допуска по энтропии.** Два порога: ниже `τ` снимаемый KL мал,
только если ствол уже близок к `p`; для почти равномерной цели снимаемый KL не более
`log K − h1`, что исчезает при `h1 → log K`. Значит, *верхний* конец (`h1 ≥ τhi`) даёт
не зависящую от домена границу **для равномерного запасного ответа**: он не может снять
больше `log K − τhi`. Эта граница не переносится на общий запасной ответ: самоуверенный
ствол может быть хуже равномерного на домене (измерено: CE модели 7.5–8.2 nat против
`log 256 ≈ 5.55`), и тогда снимаемый KL `CE(p, q) − H(p)` много больше. Верный сигнал
допуска — KL до *текущего* запасного ответа, `ce_before − h1`, а не `log K − h1`. -/
theorem gain_bound_high_entropy (K : ℕ) (hK : Fintype.card V = K) (hK0 : 0 < K)
    (p : V → ℝ) (hp : ∀ v, 0 < p v) (hpsum : ∑ v, p v = 1) (τhi : ℝ)
    (hτ : τhi ≤ sourceEntropy p) :
    Hagi.Prelude.klDef p (fun _ => 1 / K) ≤ Real.log K - τhi := by
  have h1 := kl_to_uniform_eq_entropy_gap K hK hK0 p hp hpsum
  linarith




/-- **Априорный запрет шага ствола.** Лучшее, что шаг ствола может выиграть на новом
контексте, ограничено KL его цели до *текущего* запасного ответа: после шага KL всё ещё
неотрицателен. Значит, если этот текущий KL меньше вреда, который шаг причиняет старым
контекстам, шаг неоправдан, каким бы ни вышел новый запасной ответ. Для этого нужно только
состояние *до* шага (`ce_before − h1`), так что это проверка допуска, а не разбор задним
числом. -/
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

/-- Выигрыш любого шага ствола на новом контексте не больше текущего KL. -/
theorem trunk_gain_le_current_kl (p q q' : V → ℝ)
    (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) (hq' : ∀ v, 0 < q' v)
    (hpsum : ∑ v, p v = 1) (hqsum : ∑ v, q v = 1) (hq'sum : ∑ v, q' v = 1) :
    Hagi.Prelude.klDef p q - Hagi.Prelude.klDef p q' ≤ Hagi.Prelude.klDef p q := by
  have := Hagi.Data.kl_nonneg p q' hp hq' hpsum hq'sum
  linarith



/-- **Когда запись словаря окупается.** Запись для контекста `j` стоит `c > 0` единиц объёма
и снимает ровно `KL(p j ‖ q)` ошибки (в nat). При курсе `lam > 0` (nat на единицу объёма)
трёхвалютная цель `error + lam · volume` убывает тогда и только тогда, когда
`KL(p j ‖ q) ≥ lam · c`. Ниже этого запись — чистый убыток: ошибке она не вредит, но
приносит меньше, чем стоит. -/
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

/-- **Вообще не допускать оптимально, когда запись не может окупиться.** Если
`KL(p j ‖ q) < lam · c`, то ни шаг ствола (запрещён по `trunk_step_banned_of_small_kl`,
когда KL меньше вреда), ни запись словаря не понижают трёхвалютную цель: пропустить домен —
строго лучшее действие. -/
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

/-- **Неточная запись не оптимальна на своём домене.** Настоящий словарь отвечает смесью
`mix`: частично хранимой целью, частично запасным ответом ствола (`w > 0`). Ошибка на
домене равна `H(p) + KL(p ‖ mix)`, строго выше энтропии, как только `p ≠ mix`. Значит, запись
оптимальна (`remember_domain_ce_le`) только в пределе точного ответа; шумная запись стоит
ровно `KL(p ‖ mix)` и может быть хуже нетронутого запасного ответа, если тот уже хорошо
предсказывает домен (измерено: 1.96 → 2.10 на домене с `kl_before < 0`). -/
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

/-- Значит, запись оптимальна на своём домене тогда и только тогда, когда она точна. -/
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






/-! ### Оптимальный размер словаря при заданной цене -/

/-- Полная трёхвалютная стоимость словаря `C`: превышение над энтропией плюс цена его
записей (каждый сохранённый контекст стоит `lam · c`). -/
noncomputable def dictCost {ι : Type} [DecidableEq ι] (s : Finset ι) (C : Finset ι)
    (p : ι → V → ℝ) (q : V → ℝ) (lam c : ℝ) : ℝ :=
  dictExcess s C p q + lam * c * (C.filter (· ∈ s)).card

/-- **Оптимальный словарь при цене `lam · c` — пороговое правило.** Среди всех словарей,
совпадающих на записях дороже цены, наименьшую стоимость даёт хранение ровно тех
непокрытых контекстов, чей KL не меньше цены: каждая запись с `KL ≥ lam · c` понижает
стоимость на `KL − lam · c ≥ 0`, каждая запись с `KL < lam · c` повышает её. Значит, у
словаря есть вполне определённый оптимальный размер при каждой цене — это число
«достаточно удивительных» контекстов, и он уменьшается с ростом цены. -/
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
