/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.EnergyReasoning.Pseudolikelihood.Mixing
import Mathlib.Tactic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Roots

set_option linter.unusedSectionVars false

/-!
# LawSpace: пространство законов, семантическая эквивалентность и различимость

Пространство законов `L` (конечное), данные — предсказания `obs L i` закона `L`
на входе `i`. Закон — не описание (программа), а отображение: два описания
эквивалентны, когда совпадают на всём домене. Постerior `w : L → ℝ` над
описаниями; после схлопывания классов — над законами.

* `lawEquiv` — семантическая эквивалентность (`∀ i, obs · i` равны); отношение
  эквивалентности; классов (законов) не больше, чем описаний.
* `lawClass` — класс описания; классы либо совпадают, либо не пересекаются.
* `law_distinct_on_input` — если законы различаются на `i`, то ответ на `i`
  исключает хотя бы одного из них.
* `collapsed_posterior_unique` — если весь носитель posterior семантически
  эквивалентен, то posterior над классами — точечная масса.
* `active_query_zero_info` — тогда любой запрос не даёт информации о законе.
* `affine_linear_eq_sub`, `linear_law_basis_check`, `affine_law_basis_check` — для
  линейных/аффинных операторов совпадение на базисе (и в нуле) доказывает
  совпадение на всём пространстве: проверка на базисе достаточна.
* `poly_law_check_points` — полиномиальный закон: `N` различных точек достаточно
  при степени `< N`.
-/

open Finset Set

namespace Hagi.Model

variable {L ι α : Type} [Fintype L] [Fintype ι] [DecidableEq L] [DecidableEq α]


/-- Семантическая эквивалентность законов: одинаковые предсказания на всём домене. -/
def lawEquiv (obs : L → ι → α) : L → L → Prop :=
  fun L₁ L₂ => ∀ i, obs L₁ i = obs L₂ i

/-- Семантическая эквивалентность — отношение эквивалентности. -/
instance lawEquiv_decidableRel (obs : L → ι → α) : DecidableRel (lawEquiv obs) :=
  fun _ _ => Fintype.decidableForallFintype

theorem lawEquiv_equivalence (obs : L → ι → α) : Equivalence (lawEquiv obs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ i; rfl
  · intro L₁ L₂ h i; exact (h i).symm
  · intro L₁ L₂ L₃ h₁ h₂ i; exact (h₁ i).trans (h₂ i)

/-- Закон = класс эквивалентности описаний. -/
def lawSetoid (obs : L → ι → α) : Setoid L := ⟨lawEquiv obs, lawEquiv_equivalence obs⟩

instance lawSetoid_fintype (obs : L → ι → α) : Fintype (Quotient (lawSetoid obs)) :=
  @Quotient.fintype L _ (lawSetoid obs) (fun a b => lawEquiv_decidableRel obs a b)

/-- Законов (классов) не больше, чем описаний. -/
theorem law_quotient_card_le (obs : L → ι → α) :
    Fintype.card (Quotient (lawSetoid obs)) ≤ Fintype.card L :=
  Fintype.card_le_of_surjective (Quotient.mk (lawSetoid obs)) Quotient.mk_surjective

/-- Сигнатура закона — его предсказания; постоянна на классе. -/
def lawSignature (obs : L → ι → α) (L₁ : L) : ι → α := obs L₁

theorem lawSignature_const_on_class (obs : L → ι → α) {L₁ L₂ : L}
    (h : lawEquiv obs L₁ L₂) : lawSignature obs L₁ = lawSignature obs L₂ := funext h

/-- Класс описания `L₁` — множество описаний того же закона. -/
def lawClass (obs : L → ι → α) (L₁ : L) : Set L :=
  { L₂ | lawEquiv obs L₁ L₂ }

theorem mem_lawClass_iff (obs : L → ι → α) (L₁ L₂ : L) :
    L₂ ∈ lawClass obs L₁ ↔ lawEquiv obs L₁ L₂ := Iff.rfl

/-- Классы — разбиение: классы либо совпадают, либо не пересекаются. -/
theorem lawClass_eq_or_disjoint (obs : L → ι → α) (L₁ L₂ : L) :
    lawClass obs L₁ = lawClass obs L₂ ∨ Disjoint (lawClass obs L₁) (lawClass obs L₂) := by
  by_cases h : lawEquiv obs L₁ L₂
  · left
    ext L₃
    exact ⟨fun h₃ i => ((h i).symm.trans (h₃ i)), fun h₃ i => ((h i).trans (h₃ i))⟩
  · right
    exact Set.disjoint_left.2 fun a ha hb =>
    h (fun i => ((mem_lawClass_iff obs L₁ a).1 ha i).trans
      (((mem_lawClass_iff obs L₂ a).1 hb i).symm))

/-- **Различимость.** Если законы различаются на входе `i`, то наблюдение ответа
`obs L₁ i` на `i` исключает `L₂` (и наоборот). Формально: множества описаний,
дающих тот же ответ, что `L₁`, не содержат `L₂`. -/
theorem law_distinct_on_input (obs : L → ι → α) (L₁ L₂ : L) (i : ι)
    (h : obs L₁ i ≠ obs L₂ i) : L₂ ∉ lawClass obs L₁ := by
  intro hc
  exact h (((mem_lawClass_iff obs L₁ L₂).1 hc) i)

/-- **Схлопывание.** Posterior `w` по описаниям; если весь его носитель лежит
в одном классе, то posterior по классам — точечная масса на этом классе. -/
theorem collapsed_posterior_unique (obs : L → ι → α) (w : L → ℝ)
    (hsupp : ∀ L₁ L₂, 0 < w L₁ → 0 < w L₂ → lawEquiv obs L₁ L₂) (L₀ : L) (h₀ : 0 < w L₀) :
    ∀ L₁, 0 < w L₁ → L₁ = L₀ ∨ Quotient.mk (lawSetoid obs) L₁ = Quotient.mk (lawSetoid obs) L₀ := by
  intro L₁ h₁
  right
  exact Quotient.eq.2 (hsupp L₁ L₀ h₁ h₀)

/-- **Активный запрос после схлопывания бесполезен.** Если весь носитель — один
закон, то любой вход `i` даёт один и тот же ответ на всём носителе: запрос не
различает гипотез, информация о законе нулевая. -/
theorem active_query_zero_info (obs : L → ι → α) (w : L → ℝ)
    (hsupp : ∀ L₁ L₂, 0 < w L₁ → 0 < w L₂ → lawEquiv obs L₁ L₂) (i : ι)
    (L₁ L₂ : L) (h₁ : 0 < w L₁) (h₂ : 0 < w L₂) : obs L₁ i = obs L₂ i :=
  hsupp L₁ L₂ h₁ h₂ i

/-- **Запрос различает.** Пока в носителе есть закон, расходящийся с `L₂` на `i`,
ответ `obs L₂ i` на `i` обнуляет (правдоподобие) всякое описание с иным ответом. -/
theorem query_eliminating (obs : L → ι → α) (L₁ L₂ : L) (i : ι) (h : obs L₁ i ≠ obs L₂ i) :
    ¬ lawEquiv obs L₁ L₂ := fun hE => h (hE i)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*}

/-- Линейная часть аффинного отображения `V → V`: `f.linear x = f x − f 0`. -/
theorem affine_linear_eq_sub (f : M →ᵃ[R] M) (x : M) :
    f.linear x = f x - f 0 := by
  simpa using f.linear_apply_vsub x 0

/-- **Проверка линейного закона на базисе достаточна.** -/
theorem linear_law_basis_check {b : Module.Basis ι R M} {f g : M →ₗ[R] M}
    (h : ∀ i, f (b i) = g (b i)) : ∀ x, f x = g x := fun _ => (b.ext h) ▸ rfl

/-- **Проверка аффинного закона на базисе и в нуле достаточна.** Это точное
доказательство совпадения отображений на всём пространстве (для GF(2)-линейных
операторов DSL — на всём `2^d`-пространстве), а не статистическая уверенность. -/
theorem affine_law_basis_check {b : Module.Basis ι R M} {f g : M →ᵃ[R] M}
    (h0 : f 0 = g 0) (h : ∀ i, f (b i) = g (b i)) : ∀ x, f x = g x := by
  have hlin : f.linear = g.linear := b.ext fun i => by
    rw [affine_linear_eq_sub, affine_linear_eq_sub, h i, h0]
  intro x
  have e1 : f x = f.linear x + f 0 := by rw [affine_linear_eq_sub f x]; abel
  have e2 : g x = g.linear x + g 0 := by rw [affine_linear_eq_sub g x]; abel
  have e3 : f.linear x = g.linear x := by rw [hlin]
  rw [e1, e2, e3, h0]

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Полиномиальный закон: проверка на `N` различных точках достаточна.** Если
степени `p, q` меньше `N` и они совпадают на `N` различных точках — они
совпадают всюду (разность имеет степень `< N` и `N` корней). -/
theorem poly_law_check_points {N : ℕ} {pts : Fin N → R} (hinj : Function.Injective pts)
    {p q : Polynomial R} (hp : p.natDegree < N) (hq : q.natDegree < N)
    (h : ∀ i, (p - q).eval (pts i) = 0) : ∀ x, p.eval x = q.eval x := by
  have hdeg : (p - q).natDegree < N := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hp hq)
  have hz : p - q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj h (by simpa using hdeg)
  intro x
  have h' : Polynomial.eval x (p - q) = 0 := by
    rw [hz]; exact Polynomial.eval_zero
  rw [Polynomial.eval_sub] at h'
  simp only [sub_eq_zero] at h'
  exact h'

/-! ## Нижняя оценка ресурса различения

`LawSpace` даёт достаточность: различие на входе ⇒ различение. Здесь — необходимость.
Наблюдение по набору входов `S` даёт каждому закону сигнатуру `ι → α`; если
`|α| = m`, то различных сигнатур не более `m ^ |S|`. Потому различить `N` попарно
различных законов нельзя, если `m ^ |S| < N`. Для аффинных законов над `GF(2)^n`
(`N = 2 ^ (n+1)`, `m = 2`) это даёт `|S| ≥ n + 1` — и эта граница достигается
(`affine_law_basis_check`), то есть точна. Численно: n = 2,3,4 → нужно 3,4,5 входов. -/

variable {L ι α : Type} [Fintype L] [Fintype ι] [Fintype α] [DecidableEq α]

/-- Сигнатура закона на подмножестве входов `S`. -/
def sigOn (obs : L → ι → α) (S : Finset ι) : L → (S → α) :=
  fun L₁ i => obs L₁ (i : ι)

/-- **Наблюдение с `m` значениями на `s` входах различает не более `m ^ s` законов.**
Число различных сигнатур по `S` не превосходит `m ^ |S|`. -/
theorem sigOn_card_image_le (obs : L → ι → α) (S : Finset ι) :
    Fintype.card (Set.range (sigOn (S := S) obs)) ≤ (Fintype.card α) ^ S.card := by
  classical
  calc Fintype.card (Set.range (sigOn (S := S) obs))
      ≤ Fintype.card (Set.univ : Set (S → α)) :=
        Set.card_le_card (fun x _ => Set.mem_univ _)
    _ = Fintype.card (S → α) := Fintype.card_setUniv
    _ = (Fintype.card α) ^ S.card := by rw [Fintype.card_fun, Fintype.card_coe]

/-- **Нижняя оценка числа входов.** Если `N` законов попарно различимы по набору
входов `S` и у наблюдения не менее двух значений, то `N ≤ m ^ |S|`. -/
theorem inputs_lower_bound (obs : L → ι → α) (S : Finset ι) (N : ℕ)
    (hN : N ≤ Fintype.card (Set.range (sigOn (S := S) obs))) :
    N ≤ (Fintype.card α) ^ S.card :=
  le_trans hN (sigOn_card_image_le obs S)

/-- **Аффинные законы над `GF(2)^n`: нужно не менее `n+1` входов.**
Если по `S` различимы `2 ^ (n+1)` законов и у наблюдения два значения, то `|S| ≥ n+1`. -/
theorem affine_inputs_lower (obs : L → ι → α) (S : Finset ι) (n : ℕ)
    (hα : Fintype.card α = 2)
    (hcard : Fintype.card (Set.range (sigOn (S := S) obs)) = 2 ^ (n + 1)) :
    n + 1 ≤ S.card := by
  have h : (2 : ℕ) ^ (n + 1) ≤ (Fintype.card α) ^ S.card := by
    rw [← hcard]; exact inputs_lower_bound obs S _ (le_refl _)
  rw [hα] at h
  by_contra hc
  have hlt : S.card < n + 1 := by omega
  have := Nat.pow_lt_pow_right (a := 2) (by decide) hlt
  omega

omit [Fintype L] in
/-! ## Пропуск пары законов случайным окном — точная постановка в ℕ

Дефект v11: «окно = 2 не видит `xorshift(13,5)`». Механизм: два закона совпадают на
`a` входах из `n`; окно из `d` независимых равномерных входов целиком попадает в зону
совпадения с вероятностью `(a/n) ^ d = a ^ d / n ^ d`. Численно для `id` против `<<13`
на байтах: `a = 32`, `n = 256`, пропуск при `d = 1,2,3,4` равен `0.125, 0.0156,
0.0020, 0.0002` (моделирование: `0.119, 0.0155, 0.0015, 0.0000`). Всё в ℕ, без делений. -/

variable {L ι : Type} [Fintype L] [Fintype ι] {α : Type} [DecidableEq α]

/-- Входы, на которых два закона совпадают. -/
def agreeSet (obs : L → ι → α) (L₁ L₂ : L) : Finset ι :=
  Finset.univ.filter fun i => obs L₁ i = obs L₂ i

/-- Численный вес пропуска окна из `d` входов: `a ^ d` при полном весе `n ^ d`. -/
def missNum (obs : L → ι → α) (L₁ L₂ : L) (d : ℕ) : ℕ := (agreeSet obs L₁ L₂).card ^ d
def missDen (ι : Type) [Fintype ι] (d : ℕ) : ℕ := (Fintype.card ι) ^ d

/-- **Различные законы совпадают не всюду.** Если `obs L₁ ≠ obs L₂` как функции,
то число совпадающих входов строго меньше общего числа входов. -/
theorem agreeCard_lt (obs : L → ι → α) (L₁ L₂ : L) (h : obs L₁ ≠ obs L₂) :
    (agreeSet obs L₁ L₂).card < Fintype.card ι := by
  by_contra hge
  apply h
  funext i
  have heq : agreeSet obs L₁ L₂ = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (not_lt.mp hge))
  have hi : i ∈ agreeSet obs L₁ L₂ := by rw [heq]; exact Finset.mem_univ i
  simpa [agreeSet] using hi

/-- **Пропуск строго убывает с окном.** Для различных законов, совпадающих хотя бы
на одном входе (`0 < a < n`): вес пропуска при окне `d+1` меньше, чем при `d`.
Увеличение окна строго уменьшает пропуск — но по `miss_pos_of_agree` он остаётся
положительным при любом `d`. -/
theorem miss_strict_decrease (obs : L → ι → α) (L₁ L₂ : L) (d : ℕ)
    (h : obs L₁ ≠ obs L₂) (hpos : 0 < (agreeSet obs L₁ L₂).card) :
    missNum obs L₁ L₂ (d + 1) * missDen ι d < missNum obs L₁ L₂ d * missDen ι (d + 1) := by
  have ha := agreeCard_lt obs L₁ L₂ h
  have hnpos : 0 < Fintype.card ι := by omega
  have hppow : 0 < (Fintype.card ι) ^ d := Nat.pow_pos hnpos
  have hapow : 0 < (agreeSet obs L₁ L₂).card ^ d := Nat.pow_pos hpos
  have key : (agreeSet obs L₁ L₂).card ^ d * (Fintype.card ι) ^ d > 0 := mul_pos hapow hppow
  unfold missNum missDen
  rw [pow_succ, pow_succ]
  calc (agreeSet obs L₁ L₂).card ^ d * (agreeSet obs L₁ L₂).card * (Fintype.card ι) ^ d
      = ((agreeSet obs L₁ L₂).card ^ d * (Fintype.card ι) ^ d) * (agreeSet obs L₁ L₂).card := by ac_rfl
    _ < ((agreeSet obs L₁ L₂).card ^ d * (Fintype.card ι) ^ d) * Fintype.card ι :=
      mul_lt_mul_of_pos_left ha key
    _ = (agreeSet obs L₁ L₂).card ^ d * (Fintype.card ι ^ d * Fintype.card ι) := by ac_rfl

/-- **Пропуск не исчезает при конечном окне.** Если законы совпадают хотя бы на одном
входе (`a > 0`), то при любом `d` числитель пропуска положителен: окно конечного
размера не гарантирует различения. Это точная формулировка дефекта v11. -/
theorem miss_pos_of_agree (obs : L → ι → α) (L₁ L₂ : L) (d : ℕ)
    (h : 0 < (agreeSet obs L₁ L₂).card) : 0 < missNum obs L₁ L₂ d :=
  Nat.pow_pos h

/-! ## Порог приёма закона: сколько примеров нужно

В коде (`law_critique.py`) закон проверяется по `n = 256` примерам
(`_DEFAULT_MAX_EVIDENCE`) и принимается по статусу. Ложный закон, совпадающий с
истиной на доле `q` входов, проходит все `n` независимых примеров с вероятностью
`q ^ n`. Численно при `n = 256`: `q = 0.99 → 0.076`, `q = 0.995 → 0.277`,
`q = 0.999 → 0.774`. Ниже — точная граница: пропуск ниже `δ` при
`n ≥ log δ / log q` (оба логарифма отрицательны, частное положительно). -/

open Real

/-- **Достаточное число примеров.** Для ложного закона с долей совпадения `q ∈ (0, 1)`
и допустимого пропуска `δ ∈ (0, 1)`: если `n ≥ log δ / log q`, то `q ^ n ≤ δ`. -/
theorem miss_below_of_len (q δ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ)
    (n : ℕ) (hn : log δ / log q ≤ n) : q ^ (n : ℝ) ≤ δ := by
  have hlogq : log q < 0 := Real.log_neg hq0 hq1
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- делим на отрицательный log q: знак переворачивается, получаем n * log q <= log δ
  have h1 : (n : ℝ) * log q ≤ log δ := by
    have hpos : 0 < -log q := by linarith
    have hn' : -log δ / -log q ≤ n := by rw [neg_div_neg_eq]; exact hn
    have := (div_le_iff₀ hpos).mp hn'
    -- this : -log δ ≤ n * -log q
    linarith [this]

  -- log монотонен на положительных: q^n <= δ  <=>  log(q^n) <= log δ
  have hqpow : 0 < q ^ (n : ℝ) := Real.rpow_pos_of_pos hq0 _
  rw [← Real.log_le_log_iff hqpow hδ0, Real.log_rpow hq0]
  exact h1

/-- **Необходимое число примеров (обращение).** Если `n < log δ / log q`, то
`q ^ n > δ`: такое число примеров пропуск **не** удерживает. Вместе с
`miss_below_of_len` это даёт точный порог: `q ^ n ≤ δ ↔ n ≥ log δ / log q`. -/
theorem miss_above_of_len (q δ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ)
    (n : ℕ) (hn : n < log δ / log q) : δ < q ^ (n : ℝ) := by
  have hlogq : log q < 0 := Real.log_neg hq0 hq1
  have hpos : 0 < -log q := by linarith
  have hn' : n < -log δ / -log q := by rw [neg_div_neg_eq]; exact hn
  have h1 : n * -log q < -log δ := (lt_div_iff₀ hpos).mp hn'
  have hqpow : 0 < q ^ (n : ℝ) := Real.rpow_pos_of_pos hq0 _
  rw [← Real.log_lt_log_iff hδ0 hqpow, Real.log_rpow hq0]
  linarith [h1]

/-- **Точный порог приёма.** Для ложного закона с долей совпадения `q ∈ (0, 1)`:
пропуск не выше `δ` тогда и только тогда, когда `n ≥ log δ / log q`. -/
theorem miss_iff_len (q δ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ)
    (n : ℕ) : q ^ (n : ℝ) ≤ δ ↔ log δ / log q ≤ n :=
  ⟨fun h => by
    by_contra hc
    have := miss_above_of_len q δ hq0 hq1 hδ0 n (lt_of_not_ge hc)
    linarith,
   miss_below_of_len q δ hq0 hq1 hδ0 n⟩

/-! ## Поправка к P2-41: 256 — потолок хранения, а не число проверок

В `invention_multi._dict_candidate` закон проверяется на **отложенных парах слоя**
(`oos = idx[cut:]`, 40% пар потока), порог `acc ≥ 0.6` для словаря и `≥ 0.9` для
детерминированных. `_DEFAULT_MAX_EVIDENCE = 256` в `law_critique` ограничивает лишь
число **хранимых** свидетельств. Ниже — точные пороги при `δ = 10⁻³` (считает ядро):
для `q = 0.9` нужно `n = 66` (`65` уже не хватает), для `q = 0.6` — `n = 14`.
Любой слой длины ≥ 165 даёт ≥ 66 проверочных пар. -/

/-- **Порог для `q = 0.9`, `δ = 10⁻³` — ровно 66.** `(9/10)⁶⁵ > 10⁻³`, `(9/10)⁶⁶ ≤ 10⁻³`. -/
theorem threshold_nine_tenths :
    (9 / 10 : ℚ) ^ 65 > 1 / 1000 ∧ (9 / 10 : ℚ) ^ 66 ≤ 1 / 1000 := by
  constructor <;> norm_num

/-- **Порог для `q = 0.6`, `δ = 10⁻³` — ровно 14.** `(3/5)¹³ > 10⁻³`, `(3/5)¹⁴ ≤ 10⁻³`. -/
theorem threshold_three_fifths :
    (3 / 5 : ℚ) ^ 13 > 1 / 1000 ∧ (3 / 5 : ℚ) ^ 14 ≤ 1 / 1000 := by
  constructor <;> norm_num

/-- **Степень числа из `[0,1]` не превышает единицы** (доказано индукцией: для ℚ
не выводится `MulLeftMono`). -/
theorem pow_le_one_of_le_one {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) : q ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ j ih => calc q ^ (j+1) = q ^ j * q := pow_succ q j
    _ ≤ 1 * q := mul_le_mul_of_nonneg_right ih h0
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 1 := mul_one _

/-- **Монотонность по числу пар:** при `q ∈ [0,1]` и `m ≤ n` пропуск не выше, чем при `m`. -/
theorem miss_mono_of_le_one {q : ℚ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    q ^ n ≤ q ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc q ^ m * q ^ k ≤ q ^ m * 1 := mul_le_mul_of_nonneg_left (pow_le_one_of_le_one hq hq1 k) (pow_nonneg hq m)
    _ = q ^ m := mul_one _

end Hagi.Model
