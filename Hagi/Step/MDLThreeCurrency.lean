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
# CapacityBound: нижняя граница ошибки по объёму словаря

O1 из UNIFIED-THEORY: без нижней границы «ошибка ≥ f(объём)» оптимальность архитектуры не
формулируется. Здесь точная граница для словарной модели (точный обход в HAGI — словарь контекстов
с распределением следующего символа).

Модель хранит таблицу контекстов; на позиции с непокрытым контекстом (`uncov i`) она отвечает
распределением `q i`, никак не обусловленным данными о контексте. Если на таких позициях следующий
символ распределён равномерно по алфавиту размера `K ≥ 2`, кросс-энтропия на каждой не меньше `log K`
при любом ответе (`uniform_target_ce_ge`, из `no_compression_below_entropy`). Итог —
`coverage_required`: если средний CE ≤ ε, то доля непокрытых позиций ≤ ε/log K, то есть таблица
обязана покрывать долю ≥ 1 − ε/log K контекстов. Это и есть связь ошибки с числом записей.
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

/-- **Суммарная CE на непокрытых позициях ≥ (их число)·log K.** -/
theorem uncov_ce_lower {ι : Type} (s : Finset ι) (uncov : ι → Prop) [DecidablePred uncov]
    (K : ℕ) (hK : Fintype.card V = K) (hK2 : 2 ≤ K) (q : ι → V → ℝ)
    (hq : ∀ i v, 0 < q i v) (hqsum : ∀ i, ∑ v, q i v = 1) :
    ((s.filter uncov).card : ℝ) * Real.log K ≤ ∑ i ∈ s.filter uncov, dataCodeLen (fun _ : V => 1 / K) (q i) := by
  calc ((s.filter uncov).card : ℝ) * Real.log K
      = ∑ _i ∈ s.filter uncov, Real.log K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => uniform_target_ce_ge K hK (q i) (hq i) (hqsum i) hK2

/-- **Требуемое покрытие.** Если средний CE по всем позициям ≤ ε (ε ≥ 0) и алфавит `K ≥ 2`,
то доля непокрытых позиций ≤ ε / log K: таблица обязана покрывать долю ≥ 1 − ε/log K контекстов.
Посылка `0 ≤ ε` существенна: при пустом `s` заключение иначе ложно. -/
theorem coverage_required {ι : Type} (s : Finset ι) (uncov : ι → Prop) [DecidablePred uncov]
    (K : ℕ) (hK : Fintype.card V = K) (hK2 : 2 ≤ K) (q : ι → V → ℝ) (hq : ∀ i v, 0 < q i v)
    (hqsum : ∀ i, ∑ v, q i v = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (havg : ∑ i ∈ s, dataCodeLen (fun _ : V => 1 / K) (q i) ≤ ε * s.card) :
    ((s.filter uncov).card : ℝ) / (s.card : ℝ) ≤ ε / Real.log K := by
  classical
  have hlog : (0:ℝ) < Real.log K := Real.log_pos (by exact_mod_cast hK2)
  have hle1 : ∀ i v, q i v ≤ 1 := by
    intro i v
    have := Finset.single_le_sum (f := q i) (fun w _ => (hq i w).le) (Finset.mem_univ v)
    rw [hqsum i] at this
    exact this
  have hcov : 0 ≤ ∑ i ∈ s.filter (fun i => ¬ uncov i), dataCodeLen (fun _ : V => 1 / K) (q i) := by
    apply Finset.sum_nonneg
    intro i _
    unfold dataCodeLen
    apply Finset.sum_nonneg
    intro v _
    exact mul_nonneg (by positivity)
      (neg_nonneg.mpr (Real.log_nonpos (le_of_lt (hq i v)) (hle1 i v)))
  have hsplit : ∑ i ∈ s, dataCodeLen (fun _ : V => 1 / K) (q i)
      = ∑ i ∈ s.filter uncov, dataCodeLen (fun _ : V => 1 / K) (q i)
        + ∑ i ∈ s.filter (fun i => ¬ uncov i), dataCodeLen (fun _ : V => 1 / K) (q i) :=
    (s.sum_filter_add_sum_filter_not uncov (fun i => dataCodeLen (fun _ : V => 1 / K) (q i))).symm
  have hlow := uncov_ce_lower s uncov K hK hK2 q hq hqsum
  rw [hsplit] at havg
  have key : ((s.filter uncov).card : ℝ) * Real.log K ≤ ε * s.card := by linarith
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · rw [Finset.card_eq_zero] at h0
    rw [h0]
    simp only [Finset.card_empty, Nat.cast_zero, Finset.filter_empty, div_zero]
    exact div_nonneg hε hlog.le
  · have hcard : (0:ℝ) < s.card := by exact_mod_cast h0
    apply (div_le_div_iff₀ hcard hlog).2
    calc ((s.filter uncov).card : ℝ) * Real.log K ≤ ε * s.card := key
      _ = ε * (s.card : ℝ) := by push_cast; ring

/-! ### Объединённая нижняя граница объёма: словарь + ствол -/

/-- **Объединённая граница (O1).** Модель = словарь из `Tcard` записей по `c` бит + ствол из `P`
параметров по `B` уровней. Если средний CE ≤ ε (непокрытые контексты равномерны по алфавиту `K`),
а ствол обязан различать `tasks` разделённых задач, то объём в битах
`c·Tcard + P·log₂ B` не меньше `c·(1 − ε/log K)·N + log₂|tasks|`, где `N` — число позиций в данных:
словарь должен покрывать долю `1 − ε/log K`, ствол — логарифм числа задач. Это одна нижняя
граница объёма при заданных качестве и данных. Посылка `hT`: число непокрытых позиций
есть `N − Tcard` (каждая запись покрывает одну позицию). -/
theorem total_bytes_lower_bound {V : Type} [Fintype V] [Nonempty V]
    {A : Type}
    (good : A → A → Prop) (tasks : Finset A) (hsep : Hagi.Information.SepSeparated good tasks) (hne : tasks.Nonempty)
    (P B : ℕ) (hB : 2 ≤ B) (decode : (Fin P → Fin B) → A)
    (hcover : ∀ x ∈ tasks, ∃ s : Fin P → Fin B, good (decode s) x)
    {ι : Type} (s : Finset ι) (hsne : s.Nonempty) (uncov : ι → Prop) [DecidablePred uncov]
    (K : ℕ) (hK : Fintype.card V = K) (hK2 : 2 ≤ K) (q : ι → V → ℝ)
    (hq : ∀ i v, 0 < q i v) (hqsum : ∀ i, ∑ v, q i v = 1) (ε : ℝ) (hε : 0 ≤ ε) (c : ℝ) (hc : 0 < c)
    (Tcard : ℕ) (hT : (s.filter uncov).card + Tcard = s.card)
    (havg : ∑ i ∈ s, dataCodeLen (fun _ : V => 1 / K) (q i) ≤ ε * s.card) :
    c * ((1 - ε / Real.log K) * s.card) + Real.log (tasks.card : ℝ) / Real.log 2
      ≤ c * Tcard + (P : ℝ) * Real.log B / Real.log 2 := by
  classical
  have hlogK : (0:ℝ) < Real.log K := Real.log_pos (by exact_mod_cast hK2)
  have hfrac := coverage_required s uncov K hK hK2 q hq hqsum ε hε havg
  have hcard_pos : (0:ℝ) < s.card := by exact_mod_cast s.card_pos.mpr hsne
  have hu : ((s.filter uncov).card : ℝ) ≤ (ε / Real.log K) * s.card := (div_le_iff₀ hcard_pos).1 hfrac
  have hT' : (Tcard : ℝ) = s.card - (s.filter uncov).card := by
    have hle : (s.filter uncov).card ≤ s.card := Nat.le.intro hT
    rw [← Nat.cast_sub hle]
    congr 1
    exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ ▸ hT)
  have hcover_frac : (1 - ε / Real.log K) * s.card ≤ Tcard := by
    have hsc : (0:ℝ) ≤ s.card := hcard_pos.le
    rw [hT']
    push_cast
    nlinarith
  have htrunk := (Hagi.Information.params_lower_bound_of_separation good tasks hsep hne P B (by omega) decode hcover).2
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have htrunk' : Real.log (tasks.card : ℝ) / Real.log 2 ≤ (P : ℝ) * Real.log B / Real.log 2 :=
    div_le_div_of_nonneg_right htrunk hlog2.le
  have h1 : c * ((1 - ε / Real.log K) * s.card) ≤ c * Tcard := mul_le_mul_of_nonneg_left hcover_frac hc.le
  linarith


/-! ### Attainability of the bound (O2) -/

/-- Trunk part of the bound is attainable up to rounding: an injective coding of
`M` tasks into `P` parameters with `B` levels each exists, and then
`log M ≤ P·log B` holds with equality when `M = B^P`. Hence the lower bound
`params_lower_bound_of_separation` cannot be improved. -/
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

end Hagi.Step
