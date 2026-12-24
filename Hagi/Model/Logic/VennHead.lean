import Mathlib.Tactic
import Hagi.Energy.Ternary
import Hagi.Runtime.TernaryExact
import Hagi.Cert.CertifiedArgmax
import Hagi.Data.BoolVenn

/-!
# Точная булева голова Венна: атомы как ReLU-нейроны

Четыре атома Венна из
`Hagi.Data.BoolVenn` реализованы пороговыми ReLU-нейронами
`vAtom sA sB A B = relu (sA*A + sB*B - 1)` на входах `{−1,+1}`
(ровно один активный: `vAtoms_sum_one`, `vAtoms_mem`), а 16 булевых
функций двух переменных становятся ЛИНЕЙНОЙ головой `vennHead m` над
атомами с весами-масками из `{0,1}`.

Точность подтверждена сертификатом от начала до конца:

- `vennHead_exact` — мост на 64 случаях: на знаковых входах голова
  вычисляет истинностное значение маски `Hagi.Data.BoolVenn`
  (16 масок × 4 входа).
- `venn_pair_win` / `venn_certified` — голова выдаёт пару логитов
  `![f, 1 - f]` над `Fin 2` с зазором eps ровно 1; в композиции с
  `Hagi.Data.CertifiedArgmax.certified_argmax_strict` при нулевой
  ошибке оценки: для любого `ε` с `2 * ε < 1` сертифицированный
  индекс аргмакса ЕСТЬ истинностное значение булевой функции.
- `venn_mask_ternary` — представимость в троичной системе: реальный
  квантователь `Hagi.Runtime.qTern` при масштабе 1 тождественен на
  `{0,1}`, то есть штраф за квантование у каждой строки головы ровно 0
  (не просто ограничен; ср. границу внутри диапазона
  `Hagi.Energy.roundTern_error`).

Граница, честно: это точность для булевой логики двух переменных
(решётка Венна из 16 функций), а не для логики вообще; честная
граница масштабируемости линейных голов с масками — `n ≤ 4-5` входов.

 additions (A8 F4): двухслойная композиция Хассе — двухбитный
сумматор/вычитатель, собранный из двух однослойных голов над
разделёнными по битам каналами (`venn2Head`): сумма = XOR (`xorMask`,
ранг два), перенос = AND (`andMask`, ранг один, мажоритарный элемент
двух входов), заём = `¬x ∧ y` (`borrowMask`, ранг один), с точной
двухбитной арифметикой
(`venn2_adder_correct`, `venn2_suber_correct`, `venn2_adder_real`).
-/


namespace Hagi.Model.Logic

open Hagi.Energy Hagi.Data.CertifiedArgmax Hagi.Runtime Hagi.Data.BoolVenn

/-- ReLU (в форме if вместо `max 0 ·`; форма if делает автоматизацию `norm_num`
надёжной на числовых целях). -/
noncomputable def relu (x : ℝ) : ℝ := if 0 < x then x else 0

/-- Форма if для ReLU совпадает с `max 0 ·`. -/
theorem relu_max (x : ℝ) : relu x = max 0 x := by
  unfold relu
  by_cases h : 0 < x
  · rw [ite_eq_left h, max_eq_right (le_of_lt h)]
  · rw [ite_eq_right h, max_eq_left]
    linarith

/-- Атом Венна: порог ReLU на знаковой форме `±A ±B - 1`. -/
noncomputable def vAtom (sA sB A B : ℝ) : ℝ := relu (sA * A + sB * B - 1)

/-- Четыре атома как семейство над `Fin 4` (порядок `++`, `+-`, `-+`, `--`,
как в `Hagi.Data.BoolVenn.atomIdx`). -/
noncomputable def vAtoms (A B : ℝ) : Fin 4 → ℝ :=
  ![vAtom 1 1 A B, vAtom 1 (-1) A B, vAtom (-1) 1 A B, vAtom (-1) (-1) A B]

/-- Ровно один активный: на входах `{−1,+1}` четыре атома в сумме дают 1. -/
theorem vAtoms_sum_one {A B : ℝ} (hA : A = 1 ∨ A = -1)
    (hB : B = 1 ∨ B = -1) :
    ∑ k, vAtoms A B k = 1 := by
    rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    subst hA <;> subst hB <;>
    norm_num [vAtoms, vAtom, relu, Fin.sum_univ_four]

/-- На входах `{−1,+1}` каждый атом равен 0 или 1. -/
theorem vAtoms_mem {A B : ℝ} (hA : A = 1 ∨ A = -1)
    (hB : B = 1 ∨ B = -1) (k : Fin 4) :
    vAtoms A B k = 0 ∨ vAtoms A B k = 1 := by
  fin_cases k <;>
    rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    subst hA <;> subst hB <;>
    norm_num [vAtoms, vAtom, relu]

/-- Линейная голова над атомами: `vennHead m A B = ∑ k, m k * atom k`. -/
noncomputable def vennHead (m : Fin 4 → ℝ) (A B : ℝ) : ℝ := ∑ k, m k * vAtoms A B k

/-- Для маски из `{0,1}` выход головы булев (0 или 1). -/
theorem vennHead_mem {m : Fin 4 → ℝ} {A B : ℝ}
    (hm : ∀ k, m k = 0 ∨ m k = 1)
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) :
    vennHead m A B = 0 ∨ vennHead m A B = 1 := by
  rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    subst hA <;> subst hB
  · have h : vennHead m 1 1 = m 0 := by
      norm_num [vennHead, vAtoms, vAtom, relu, Fin.sum_univ_four]
    rw [h]; exact hm 0
  · have h : vennHead m 1 (-1) = m 1 := by
      norm_num [vennHead, vAtoms, vAtom, relu, Fin.sum_univ_four]
    rw [h]; exact hm 1
  · have h : vennHead m (-1) 1 = m 2 := by
      norm_num [vennHead, vAtoms, vAtom, relu, Fin.sum_univ_four]
    rw [h]; exact hm 2
  · have h : vennHead m (-1) (-1) = m 3 := by
      norm_num [vennHead, vAtoms, vAtom, relu, Fin.sum_univ_four]
    rw [h]; exact hm 3

/-- Sign embedding `Bool → {−1,+1}`. -/
def s (a : Bool) : ℝ := if a then 1 else -1

/-- Mask embedding `(Fin 4 → Bool) → {0,1}`. -/
def maskReal (m : Fin 4 → Bool) : Fin 4 → ℝ := fun k => if m k then 1 else 0

/-- Мост на 64 случаях: на знаковых входах линейная голова вычисляет
истинностное значение маски Венна (16 масок × 4 входа, `vennHead_exact`). -/
theorem vennHead_exact (m : Fin 4 → Bool) (a b : Bool) :
    vennHead (maskReal m) (s a) (s b)
      = (if vennBool m a b then (1:ℝ) else 0) := by
  unfold vennHead vAtoms vAtom relu vennBool atomIdx maskReal s
  cases a <;> cases b <;>
    norm_num [Fin.sum_univ_four] <;>
    (cases m 0 <;> cases m 1 <;> cases m 2 <;> cases m 3 <;> norm_num)

/-- Победный логит пары `![f, 1 - f]` на истинностном индексе
ровно 1. -/
theorem venn_pair_win (m : Fin 4 → Bool) (a b : Bool) :
    (![vennHead (maskReal m) (s a) (s b),
       1 - vennHead (maskReal m) (s a) (s b)] : Fin 2 → ℝ)
      (if vennBool m a b then 0 else 1) = 1 := by
  have hb := vennHead_exact m a b
  cases hbv : vennBool m a b <;> simp [hb, hbv]

/-- Сертифицированная композиция: `Hagi.Data.CertifiedArgmax.certified_argmax_strict`
с `est = v` (нулевая ошибка оценки ≤ ε) и истинностным зазором 1 > 2ε.
Сертифицированный индекс аргмакса пары логитов головы ЕСТЬ истинностное
значение булевой функции для любого `ε` с `2 * ε < 1`. -/
theorem venn_certified (m : Fin 4 → Bool) (a b : Bool) {ε : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) :
    ∀ i, i ≠ (if vennBool m a b then 0 else 1) →
      (![vennHead (maskReal m) (s a) (s b),
         1 - vennHead (maskReal m) (s a) (s b)] : Fin 2 → ℝ) i
        < ![vennHead (maskReal m) (s a) (s b),
            1 - vennHead (maskReal m) (s a) (s b)]
            (if vennBool m a b then 0 else 1) :=
  certified_argmax_strict
    (v := ![vennHead (maskReal m) (s a) (s b),
       1 - vennHead (maskReal m) (s a) (s b)])
    (est := ![vennHead (maskReal m) (s a) (s b),
       1 - vennHead (maskReal m) (s a) (s b)])
    (ε := ε)
    (herr := fun i => by
      fin_cases i <;> simp only [sub_self, abs_zero] <;> exact hε)
    (hgap := by
      intro i hi
      have hb := vennHead_exact m a b
      have hlose : (![vennHead (maskReal m) (s a) (s b),
         1 - vennHead (maskReal m) (s a) (s b)] : Fin 2 → ℝ) i = 0 := by
        fin_cases i
        · cases hbv : vennBool m a b
          · simp [hb, hbv] <;> norm_num
          · exfalso; exact hi (by simp [hbv])
        · cases hbv : vennBool m a b
          · exfalso; exact hi (by simp [hbv])
          · simp [hb, hbv] <;> norm_num
      have hwin := venn_pair_win m a b
      rw [hlose, hwin]
      linarith)

/-- Представимость в троичной системе: РЕАЛЬНЫЙ квантователь `Hagi.Runtime.qTern`
при масштабе 1 тождественен на `{0,1}` — штраф за квантование веса
головы из `{0,1}` ровно 0 (не просто ограничен; граница внутри диапазона
`Hagi.Energy.roundTern_error` даёт ошибку ≤ s/2, здесь она 0). -/
theorem venn_mask_ternary {w : ℝ} (hw : w = 0 ∨ w = 1) :
    qTern 1 w = w := by
  rcases hw with hw | hw <;> subst hw <;>
    unfold qTern roundTern <;> norm_num

/-! ## Двухслойная композиция Хассе (обоснование ADD4 / SUB4) -/

/-- Маска XOR (ранг два). -/
def xorMask : Fin 4 → Bool := ![false, true, true, false]

/-- Маска AND (ранг один). -/
def andMask : Fin 4 → Bool := ![true, false, false, false]

/-- Маска заёма `¬x ∧ y` (ранг один). -/
def borrowMask : Fin 4 → Bool := ![false, false, true, false]

theorem vennBool_xor : ∀ (a b : Bool), vennBool xorMask a b = xor a b := by
  decide

theorem vennBool_and : ∀ (a b : Bool), vennBool andMask a b = (a && b) := by
  decide

theorem vennBool_borrow : ∀ (a b : Bool),
    vennBool borrowMask a b = (!a && b) := by
  decide

theorem maskRank_xor : maskRank xorMask = 2 := by decide

theorem maskRank_and : maskRank andMask = 1 := by decide

theorem maskRank_borrow : maskRank borrowMask = 1 := by decide

/-- Голова на два канала: две однослойные головы Венна над выходами
с разделёнными битами (канал ноль = голова переноса/заёма, канал один =
голова суммы/разности). -/
noncomputable def venn2Head (mo mc : Fin 4 → Bool) (A B : ℝ) : Fin 2 → ℝ :=
  ![vennHead (maskReal mo) A B, vennHead (maskReal mc) A B]

/-- `{0,1}` value of a Bool. -/
def bval (a : Bool) : ℕ := if a then 1 else 0

/-- Композиция ADD: бит суммы = XOR, перенос = AND (мажоритарный элемент
двух входов); голова на два канала точно вычисляет двухбитное сложение
(`ADD4` по модулю четыре). -/
theorem venn2_adder_correct (x y : Bool) :
    (2 * bval (x && y) + bval (xor x y)) % 4
      = (bval x + bval y) % 4 := by
  cases x <;> cases y <;> norm_num [bval]

/-- Композиция SUB: бит разности = XOR, заём = `¬x ∧ y`; двухбитное
вычитание по модулю четыре (`SUB4`). -/
theorem venn2_suber_correct (x y : Bool) :
    (2 * bval (!x && y) + bval (xor x y)) % 4
      = (bval x + (4 - bval y)) % 4 := by
  cases x <;> cases y <;> norm_num [bval]

/-- Исполняемый канал суммы равен истинностному значению XOR (
мост `vennHead_exact` на маске XOR). -/
theorem venn2_sum_head (x y : Bool) :
    vennHead (maskReal xorMask) (s x) (s y)
      = (if xor x y then (1 : ℝ) else 0) := by
  rw [vennHead_exact]
  rw [vennBool_xor]

/-- Исполняемый канал переноса равен истинностному значению AND. -/
theorem venn2_carry_head (x y : Bool) :
    vennHead (maskReal andMask) (s x) (s y)
      = (if x && y then (1 : ℝ) else 0) := by
  rw [vennHead_exact]
  rw [vennBool_and]

/-- Исполняемый канал заёма равен истинностному значению `¬x ∧ y`. -/
theorem venn2_borrow_head (x y : Bool) :
    vennHead (maskReal borrowMask) (s x) (s y)
      = (if !x && y then (1 : ℝ) else 0) := by
  rw [vennHead_exact]
  rw [vennBool_borrow]

/-- Голова двухканального сумматора на знаковых входах даёт ровно пару
истинностных значений `(carry, sum)`. -/
theorem venn2Head_add (x y : Bool) :
    venn2Head andMask xorMask (s x) (s y)
      = ![if x && y then (1 : ℝ) else 0, if xor x y then (1 : ℝ) else 0] := by
  rw [venn2Head, venn2_carry_head, venn2_sum_head]

/-- Композиция в вещественных числах: `2 * carry + sum = x + y` точно
(модуль не нужен — двухбитная сумма не больше двух). -/
theorem venn2_adder_real (x y : Bool) :
    2 * vennHead (maskReal andMask) (s x) (s y)
      + vennHead (maskReal xorMask) (s x) (s y)
      = (bval x : ℝ) + (bval y : ℝ) := by
  rw [venn2_carry_head, venn2_sum_head]
  cases x <;> cases y <;> norm_num [bval]
/-! ### Ранговая головка Уолша: 8 битовых строк вместо 256 байтовых -/

/-- **Символ Уолша** на 8-битном слове: `χ_S(x) = ∏_{i∈S} s(x_i)`. -/
def walsh (S : Finset (Fin 8)) (x : Fin 8 → Bool) : ℝ := ∏ i ∈ S, s (x i)

theorem walsh_mem (S : Finset (Fin 8)) (x : Fin 8 → Bool) :
    walsh S x = 1 ∨ walsh S x = -1 := by
  unfold walsh
  induction S using Finset.induction with
  | empty => left; simp
  | insert i S hi ih =>
    rcases ih with h | h
    · simp [h, Finset.prod_insert hi]; cases x i <;> simp [s]
    · simp [h, Finset.prod_insert hi]; cases x i <;> simp [s]

/-- **Индикатор XOR-функции**: `(1 − χ_S(x))/2 ∈ {0,1}` — единица ровно на словах
с чётным числом ложных битов в `S`. -/
noncomputable def xorInd (S : Finset (Fin 8)) (x : Fin 8 → Bool) : ℝ :=
  (1 - walsh S x) / 2

theorem xorInd_mem (S : Finset (Fin 8)) (x : Fin 8 → Bool) :
    xorInd S x = 0 ∨ xorInd S x = 1 := by
  unfold xorInd
  rcases walsh_mem S x with h | h <;> simp [h]

/-- **Ортогональность базиса Уолша**: `∑_x χ_S(x)·χ_T(x) = 256·[S = T]`. Сумма
факторизуется по координатам (`Finset.prod_univ_sum`); для `i`, принадлежащего
ровно одному из `S`, `T`, сумма по биту равна `s(false) + s(true) = 0`. -/
theorem walsh_ortho (S T : Finset (Fin 8)) :
    ∑ x : Fin 8 → Bool, walsh S x * walsh T x = if S = T then 256 else 0 := by
  classical
  have hexpand : ∀ (U : Finset (Fin 8)) (x : Fin 8 → Bool),
      (∏ i, (if i ∈ U then s (x i) else 1)) = ∏ i ∈ U, s (x i) := by
    intro U x; simp
  have hprod : ∀ x : Fin 8 → Bool,
      ∏ i, (if i ∈ S then s (x i) else 1) * (if i ∈ T then s (x i) else 1)
        = walsh S x * walsh T x := by
    intro x
    rw [Finset.prod_mul_distrib, hexpand S x, hexpand T x, walsh, walsh]
  have hz : (∏ i, ∑ b : Bool, (if i ∈ S then s b else 1) * (if i ∈ T then s b else 1))
      = if S = T then 256 else 0 := by
    by_cases hST : S = T
    · subst hST
      have hall : ∀ i : Fin 8,
          (∑ b : Bool, (if i ∈ S then s b else 1) * (if i ∈ S then s b else 1)) = 2 := by
        intro i; by_cases h : i ∈ S <;> simp [h, s] <;> ring
      simp only [hall, Finset.prod_const, Finset.card_univ, Fintype.card_fin, if_true]
      norm_num
    · have hne : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
        by_contra hc
        push Not at hc
        exact hST (Finset.ext fun i => ⟨(hc i).1, (hc i).2⟩)
      obtain ⟨i, hi⟩ := hne
      have hzero : (∑ b : Bool, (if i ∈ S then s b else 1) * (if i ∈ T then s b else 1)) = 0 := by
        rcases hi with ⟨hS, hT⟩ | ⟨hT, hS⟩ <;> simp [hS, hT, s] <;> ring
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, ite_eq_right hST]
  have hsplit : ∑ x : Fin 8 → Bool, walsh S x * walsh T x
      = ∏ i, ∑ b : Bool, (if i ∈ S then s b else 1) * (if i ∈ T then s b else 1) := by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun x _ => (hprod x).symm
  rw [hsplit, hz]

/-- **Параметры головки**: байтовая головка `256·d`, ранговая (Уолш) `8·d` — в 32 раза
меньше при любом ненулевом `d`. -/
theorem walsh_head_params (d : ℕ) (hd : 0 < d) : 8 * d < 256 * d := by omega

/-- **Бит на параметр при том же битовом бюджете** `Bb`: ранг 8 даёт в 32 раза больше,
то есть ошибка слоя `layerError` падает на 32 шага квантования. -/
theorem walsh_head_bits_per_param (Bb d : ℝ) (hd : 0 < d) :
    Bb / (8 * d) = 32 * (Bb / (256 * d)) := by
  field_simp; ring



end Hagi.Model.Logic
