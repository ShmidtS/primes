/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false

/-!
# Преобразование ANF/Мёбиуса (Жегалкина): ядро корректности компилятора

Сторона компилятора Python V3
синтезирует булевы функции в ANF (алгебраическая нормальная форма)
через бабочку Мёбиуса/Жегалкина и вычисляет обратно; этот модуль
закрепляет ЯДРО моста ANF на стороне Lean над ambient-пространством функций
точных булевых носителей Venn `(Fin n → Bool) → Bool`
(таблицы истинности над конечным типом — маски `Hagi.Data.BoolVenn`
— это экземпляр `n = 2` этого носителя).

Содержание:

- `anfTransform`: преобразование Жегалкина как рекурсивная бабочка
   по последней координате — `T f = (T f₀, T f₀ ⊕ T f₁)`, где `f₀`
  (`f₁`) — половина таблицы истинности с `last = false` (`true`).
   Вычислимое определение; `anf_snoc_false`/`anf_snoc_true` — его
   правила вычисления в точке `Fin.snoc`.
- `anf_add`: преобразование линейно относительно поточечного xor (GF(2)).
- `anf_inversion`: ядро корректности — преобразование есть
   ИНВОЛЮЦИЯ (`T (T f) = f` для каждого `n`): обращение Мёбиуса на
  булевой решётке, доказано индукцией по бабочке (половина false:
   IH; половина true: линейность + сокращение в GF(2)
   `a ⊕ (a ⊕ b) = b`).
- `anf_subcube`: характеризация через таблицу истинности — коэффициент ANF
   при `S` есть чётность `f` по подкубу
   `{x | x ⊆ S}` (`c_S = ⊕_{x ⊆ S} f(x)`), сформулированная в арифметике
   чётности `ZMod 2` (`anfBit`), через разбиение образа подкба
  по последней координате (`Finset.sum_image`/`sum_union`).
- `anfEval` + `anf_eval_eq`: вычисление ANF (xor
   мономов-коэффициентов — само преобразование, так как моном
  `∧_{i ∈ S} xᵢ` в точке `x` выживает ровно при `S ⊆ x`) воспроизводит
  `f`: круговой проход компиляции `eval ∘ transform = id`, зародыш
  истории корректности ANF-компилятора (таблица истинности ↔ синтез ANF).
- `anfFin2_xor`, `anfFin2_and`, `anfFin2_xor_coeffs`: числовые
   якоря на таблицах истинности XOR/AND для `Fin 2` (decide): преобразование →
   вычисление → оригинал и выборочная проверка коэффициентов XOR (константный
   член false, член с одной переменной true — каноническая линейная ANF).

Честная область действия (последующая работа): `compose3`, контекстные
сигнатуры, диапазоны аргументов и воздержание при коллизии ЗДЕСЬ
НЕ утверждаются — только ядро: преобразование/инволюция/круговой проход. Уолша–Адамара
`vennWalsh` (`Hagi.Data.BoolVenn`) — другое преобразование (спектр характеров ±1 над ℤ); ANF-преобразование —
бабочка GF(2).
transform is the GF(2) butterfly.
-/

namespace Hagi.Data.AnfTransform

/-! ## The butterfly definition and its computation rules -/

/-- Преобразование Жегалкина (Мёбиуса/ANF) как рекурсивная бабочка:
разделить таблицу истинности на половину `last = false` `f₀` и
половину `last = true` `f₁`; преобразование есть `(T f₀, T f₀ ⊕ T f₁)`.
Вычислимо; при `n = 0` это тождество. -/
def anfTransform : {n : ℕ} → ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool)
  | 0, f => f
  | n + 1, f => fun S =>
      if S (Fin.last n) then
        anfTransform (fun t => f (Fin.snoc t false)) (Fin.init S) ^^
          anfTransform (fun t => f (Fin.snoc t true)) (Fin.init S)
      else anfTransform (fun t => f (Fin.snoc t false)) (Fin.init S)

/-- Правило вычисления бабочки в точке `Fin.snoc`
(дефинициально: `Fin.snoc_last` + `Fin.init_snoc`). -/
theorem anf_snoc {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (t : Fin n → Bool) (b : Bool) :
    anfTransform f (Fin.snoc t b) =
      (if b = true then
        (anfTransform (fun t => f (Fin.snoc t false)) t ^^
          anfTransform (fun t => f (Fin.snoc t true)) t)
      else anfTransform (fun t => f (Fin.snoc t false)) t) := by
  simp only [anfTransform, Fin.snoc_last, Fin.init_snoc]

/-- Правило вычисления для половины false: коэффициент в `snoc t false`
равен преобразованию половины false. -/
theorem anf_snoc_false {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (t : Fin n → Bool) :
    anfTransform f (Fin.snoc t false)
      = anfTransform (fun t => f (Fin.snoc t false)) t := by
  rw [anf_snoc]
  split
  · next h => exact absurd h (by simp)
  · rfl

/-- Правило вычисления для половины true: коэффициент в `snoc t true`
равен преобразованию половины `false` ⊕ преобразованию половины `true`. -/
theorem anf_snoc_true {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (t : Fin n → Bool) :
    anfTransform f (Fin.snoc t true)
      = (anfTransform (fun t => f (Fin.snoc t false)) t ^^
          anfTransform (fun t => f (Fin.snoc t true)) t) := by
  rw [anf_snoc]
  split
  · rfl
  · next h => exact absurd h (by simp)

/-- Перетасовка четырёх членов GF(2) (на уровне decide; в Mathlib нет
экземпляров `Std.Commutative Bool.xor`, к которым можно было бы прибегнуть). -/
theorem anf_xor4 (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-! ## Linearity and the involution -/

/-- Линейность: преобразование аддитивно относительно поточечного xor —
GF(2)-линейность бабочки. -/
theorem anf_add {n : ℕ} (g h : (Fin n → Bool) → Bool) :
    ∀ S, anfTransform (fun S => g S ^^ h S) S
      = (anfTransform g S ^^ anfTransform h S) := by
  induction n with
  | zero => intro S; rfl
  | succ n ih =>
    intro S
    obtain ⟨t, b, rfl⟩ : ∃ t b, S = Fin.snoc t b :=
      ⟨Fin.init S, S (Fin.last n), (Fin.snoc_init_self S).symm⟩
    cases b with
    | false =>
      rw [anf_snoc_false, anf_snoc_false, anf_snoc_false]
      exact ih (fun s => g (Fin.snoc s false))
        (fun s => h (Fin.snoc s false)) t
    | true =>
      rw [anf_snoc_true, anf_snoc_true, anf_snoc_true,
        ih (fun s => g (Fin.snoc s false)) (fun s => h (Fin.snoc s false)) t,
        ih (fun s => g (Fin.snoc s true)) (fun s => h (Fin.snoc s true)) t,
        anf_xor4]

/-- ЯДРО корректности: преобразование Жегалкина — инволюция:
применённое дважды, оно возвращает исходную таблицу истинности. Это
обращение Мёбиуса на булевой решётке (учебный аргумент
`Σ_{T⊆S} Σ_{U⊆T} ≡ 1 mod 2`, реализованный структурно: половина
false — прямо IH, половина true — линейность
`anf_add` плюс сокращение в GF(2) `a ⊕ (a ⊕ b) = b`). -/
theorem anf_inversion {n : ℕ} (f : (Fin n → Bool) → Bool) :
    anfTransform (anfTransform f) = f := by
  induction n with
  | zero => funext S; rfl
  | succ n ih =>
    have ih0 := congrFun (ih (fun t => f (Fin.snoc t false)))
    have ih1 := congrFun (ih (fun t => f (Fin.snoc t true)))
    have h0f : (fun t => anfTransform f (Fin.snoc t false))
        = anfTransform (fun t => f (Fin.snoc t false)) :=
      funext (anf_snoc_false f)
    have h1f : (fun t => anfTransform f (Fin.snoc t true))
        = (fun t => (anfTransform (fun t => f (Fin.snoc t false)) t ^^
            anfTransform (fun t => f (Fin.snoc t true)) t)) :=
      funext fun t => anf_snoc_true f t
    funext S
    obtain ⟨t, b, rfl⟩ : ∃ t b, S = Fin.snoc t b :=
      ⟨Fin.init S, S (Fin.last n), (Fin.snoc_init_self S).symm⟩
    cases b with
    | false =>
      rw [anf_snoc_false, h0f]
      exact ih0 t
    | true =>
      rw [anf_snoc_true, h0f, h1f, anf_add, ih0, ih1, ← Bool.xor_assoc,
        Bool.xor_self]
      simp

/-! ## The subcube parity characterization -/

/-- Подкуб под `S`: точки таблицы истинности `x ⊆ S`
(поточечная импликация). -/
def subcube {n : ℕ} (S : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i, x i → S i)

/-- Половина false подкуба есть образ snoc-false
меньшего подкба. -/
theorem subcube_snoc_false {n : ℕ} (t : Fin n → Bool) :
    subcube (Fin.snoc t false)
      = (subcube t).image
        (fun x => (Fin.snoc x false : Fin (n + 1) → Bool)) := by
  ext x
  simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · intro h
    have hlast : x (Fin.last n) = false := by
      cases hb : x (Fin.last n) with
      | false => rfl
      | true => exact absurd (h (Fin.last n) hb) (by simp)
    refine ⟨Fin.init x, ?_, ?_⟩
    · intro i hi; simpa [Fin.snoc_castSucc] using h (Fin.castSucc i) hi
    · rw [← hlast, Fin.snoc_init_self]
  · rintro ⟨x', hx', rfl⟩ i hi
    induction i using Fin.lastCases with
    | cast j =>
      have hj : x' j = true := by simpa [Fin.snoc_castSucc] using hi
      simpa [Fin.snoc_castSucc] using hx' j hj
    | last => exact absurd hi (by simp [Fin.snoc_last])

/-- Полный подкуб расщепляется по последней координате на два
образа snoc (непересекающиеся: половины различаются в последнем бите). -/
theorem subcube_snoc_true {n : ℕ} (t : Fin n → Bool) :
    subcube (Fin.snoc t true)
      = ((subcube t).image
          (fun x => (Fin.snoc x false : Fin (n + 1) → Bool)) ∪
        (subcube t).image
          (fun x => (Fin.snoc x true : Fin (n + 1) → Bool))) := by
  ext x
  simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · intro h
    cases hb : x (Fin.last n) with
    | false =>
      refine Or.inl ⟨Fin.init x, ?_, ?_⟩
      · intro i hi; simpa [Fin.snoc_castSucc] using h (Fin.castSucc i) hi
      · rw [← hb, Fin.snoc_init_self]
    | true =>
      refine Or.inr ⟨Fin.init x, ?_, ?_⟩
      · intro i hi; simpa [Fin.snoc_castSucc] using h (Fin.castSucc i) hi
      · rw [← hb, Fin.snoc_init_self]
  · rintro (⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩) i hi
    · induction i using Fin.lastCases with
      | cast j =>
        have hj : x' j = true := by simpa [Fin.snoc_castSucc] using hi
        simpa [Fin.snoc_castSucc] using hx' j hj
      | last => exact absurd hi (by simp [Fin.snoc_last])
    · induction i using Fin.lastCases with
      | cast j =>
        have hj : x' j = true := by simpa [Fin.snoc_castSucc] using hi
        simpa [Fin.snoc_castSucc] using hx' j hj
      | last => simp [Fin.snoc_last]

/-- The two snoc maps are injective (for `Finset.sum_image`). -/
theorem anfSnocInjOn {n : ℕ} (c : Bool) (s : Finset (Fin n → Bool)) :
    Set.InjOn (fun x : Fin n → Bool => (Fin.snoc x c : Fin (n + 1) → Bool))
      (s : Set _) := by
  intro a _ b _ h
  simpa [Fin.init_snoc] using congrArg Fin.init h

/-- Два образа snoc не пересекаются (половины различаются в последнем
бите). -/
theorem anfDisjointSnocImages {n : ℕ} (t : Fin n → Bool) :
    Disjoint ((subcube t).image
        (fun x => (Fin.snoc x false : Fin (n + 1) → Bool)))
      ((subcube t).image
        (fun x => (Fin.snoc x true : Fin (n + 1) → Bool))) := by
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy hcon
  rcases Finset.mem_image.1 hx with ⟨a, _, rfl⟩
  rcases Finset.mem_image.1 hy with ⟨b, _, rfl⟩
  exact absurd (congrFun hcon (Fin.last n)) (by simp)

/-- The Bool → GF(2) coercion for parity sums. -/
def anfBit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- XOR is addition in GF(2). -/
theorem anfBit_xor (a b : Bool) :
    anfBit (a ^^ b) = (anfBit a + anfBit b) := by
  unfold anfBit; cases a <;> cases b <;> decide

/-- Характеризация через таблицу истинности: коэффициент ANF
при `S` есть чётность `f` по подкубу `x ⊆ S` — учебная формула
`c_S = ⊕_{x ⊆ S} f(x)`. Определение через бабочку и сумма по подкубу
— одно и то же преобразование. -/
theorem anf_subcube : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Fin n → Bool), anfBit (anfTransform f S)
      = (∑ x ∈ subcube S, anfBit (f x)) := by
  intro n
  induction n with
  | zero =>
    intro f S
    have hsingle : ∀ x : Fin 0 → Bool, x = Fin.elim0 :=
      fun x => funext fun i => Fin.elim0 i
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)]
    · rw [hsingle S]; rfl
    · intro x _ hx; exact absurd (hsingle x) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    intro f S
    obtain ⟨t, b, rfl⟩ : ∃ t b, S = Fin.snoc t b :=
      ⟨Fin.init S, S (Fin.last n), (Fin.snoc_init_self S).symm⟩
    cases b with
    | false =>
      rw [subcube_snoc_false, Finset.sum_image
        (anfSnocInjOn false (subcube t)), anf_snoc_false f t]
      exact ih (fun s => f (Fin.snoc s false)) t
    | true =>
      rw [subcube_snoc_true, Finset.sum_union
        (anfDisjointSnocImages t),
        Finset.sum_image (anfSnocInjOn false (subcube t)),
        Finset.sum_image (anfSnocInjOn true (subcube t)),
        ← ih (fun s => f (Fin.snoc s false)) t,
        ← ih (fun s => f (Fin.snoc s true)) t,
        ← anfBit_xor, anf_snoc_true f t]

/-! ## Evaluation and the compile roundtrip -/

/-- Вычисление ANF: полином `⊕_S c_S · ∧_{i ∈ S} xᵢ`. Моном
в `x` выживает ровно при `S ⊆ x`, поэтому сумма вычисления
ЕСТЬ преобразование таблицы коэффициентов в `x`. -/
def anfEval {n : ℕ} (c : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    Bool := anfTransform c x

/-- Зародыш корректности компилятора: синтез коэффициентов ANF
из таблицы истинности (`anfTransform`) и вычисление ANF обратно
(`anfEval`) возвращают исходную функцию — круговой проход
таблица истинности ↔ ANF для каждого `n`. -/
theorem anf_eval_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∀ x, anfEval (anfTransform f) x = f x := by
  intro x
  rw [anfEval, anf_inversion f]

/-! ## Numeric anchors on the two-variable (Fin 2) truth tables -/

/-- Якорь (XOR): преобразование → вычисление → оригинал на таблице истинности XOR `Fin 2`
— канонический носитель линейной ANF. -/
theorem anfFin2_xor :
    anfEval (anfTransform (fun x : Fin 2 → Bool => x 0 ^^ x 1))
      = (fun x : Fin 2 → Bool => x 0 ^^ x 1) := by
  funext x
  rw [anf_eval_eq]

/-- Якорь (AND): преобразование → вычисление → оригинал на таблице истинности AND `Fin 2`
— канонический носитель ANF степени 2. -/
theorem anfFin2_and :
    anfEval (anfTransform (fun x : Fin 2 → Bool => x 0 && x 1))
      = (fun x : Fin 2 → Bool => x 0 && x 1) := by
  funext x
  rw [anf_eval_eq]

/-- Выборочная проверка коэффициентов (XOR): константный коэффициент
равен `false`, а коэффициент при одной переменной `{0}` равен `true` —
преобразование XOR есть линейная ANF `x₀ ⊕ x₁` (decide). -/
theorem anfFin2_xor_coeffs :
    anfTransform (fun x : Fin 2 → Bool => x 0 ^^ x 1) (fun _ => false)
      = false ∧
    anfTransform (fun x : Fin 2 → Bool => x 0 ^^ x 1)
      (fun i => i = 0) = true := by
  decide

end Hagi.Data.AnfTransform

set_option linter.style.header false

/-!
# Композиция ANF (зародыш compose3) с защищённым носителем

Ступень 2 лестницы E5 (ступень 1: `compose3`). Компилятор
Python V3 компонует булевы функции-стенсилы через
гнёзда `compose3(f, g, h) = f(g(x), h(x))` над таблицами истинности, скомпилированными в ANF.
Этот модуль честно закрепляет случай ЗАРОДЫША на носителях
`Hagi.Data.AnfTransform`:

- `anfCompose`: композиция на уровне таблиц истинности — внешняя
   `f : Bool → Bool → Bool`, внутренние `g, h : (Fin n → Bool) → Bool`
   на общем множестве переменных — `anfCompose f g h x
   = f (g x) (h x)`.
- `anfCompose_coeff`: коэффициенты ANF композиции есть
   преобразование составной таблицы истинности в форме чётности по подкубу
  (`c_S = ⊕_{x ⊆ S} f(g(x), h(x))` — ЭКЗЕМПЛЯР
   `anf_subcube`, упакованный как API compose3).
- `anfCompose_eval`: круговой проход компиляции для композиции —
   вычисление синтезированной ANF воспроизводит составную функцию
  (ЭКЗЕМПЛЯР `anf_eval_eq`, упаковка compose3). Композиция
   на уровне вычисления дефинициальна; теорема закрепляет
  конвейер синтеза за ней.
- `anfAgreeOn` / `anfSupportedOn` / `stencil_guard_sound`:
   зародыш корректности контекстного гейта — зависимость от носителя (`g x = g y`,
   когда `x`, `y` согласованы на множестве индексов `S`) компонуется: если `g`
   и `h` имеют носитель в S, то и `anfCompose f g h` для ЛЮБОЙ
   внешней `f`. Это направление КОРРЕКТНОСТИ воздержания
   по контекстной сигнатуре Python: защищённая композиция никогда не утверждает
   покрытия сверх носителя компонент (нет ложного покрытия).
   Обратное неверно (постоянная внешняя `f` убивает зависимость) и
   не утверждается.
- `anfFin2_compose`, `anfFin2_compose_spot`: якорь Fin 2 —
   внешняя OR, внутренние AND и XOR — круговой проход преобразование → вычисление плюс
   числовая выборка уровня decide через весь конвейер.

Замечание о степени (только документация, не утверждается как теорема): над
GF(2) ANF `deg (f ∘ (g, h)) ≤ deg f · max (deg g, deg h)`; носитель в виде
таблицы истинности здесь пока не имеет API мономов/степени — для доказательства
сначала нужно полиномиальное представление (более поздняя ступень).

Честная область действия: воздержание при коллизии и диспетчеризация по диапазонам
аргументов ЗДЕСЬ НЕ утверждаются — только зародыш композиции, его экземпляры синтеза и
корректность носителя.
-/

namespace Hagi.Data.AnfCompose

open Hagi.Data.AnfTransform

/-! ## The compose3 seed at the truth-table level -/

/-- Гнездо Python `compose3(f, g, h) = f(g(x), h(x))` на носителях
AnfTransform: внешняя `f` на `Bool × Bool`, внутренние `g`, `h`
на общем конечном множестве переменных `Fin n`. -/
def anfCompose {n : ℕ} (f : Bool → Bool → Bool)
    (g h : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (g x) (h x)

/-- Коэффициенты ANF композиции в форме чётности по подкубу:
коэффициент при `S` есть чётность составной таблицы
`x ↦ f (g x) (h x)` по `{x ⊆ S}` — экземпляр `anf_subcube`,
упакованный как API compose3. -/
theorem anfCompose_coeff {n : ℕ} (f : Bool → Bool → Bool)
    (g h : (Fin n → Bool) → Bool) (S : Fin n → Bool) :
    anfBit (anfTransform (anfCompose f g h) S)
      = (∑ x ∈ subcube S, anfBit (f (g x) (h x))) :=
  anf_subcube _ _

/-- Круговой проход компиляции для композиции: ANF, синтезированная
из составной таблицы истинности, при вычислении возвращает составную
функцию — экземпляр `anf_eval_eq`, упакованный как API
compose3, который использует компилятор Python. -/
theorem anfCompose_eval {n : ℕ} (f : Bool → Bool → Bool)
    (g h : (Fin n → Bool) → Bool) :
    ∀ x, anfEval (anfTransform (anfCompose f g h)) x
      = f (g x) (h x) :=
  fun x => anf_eval_eq _ x

/-! ## Context-guard (support) soundness -/

/-- Agreement of two truth-table points on an index support `S`. -/
def anfAgreeOn {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    Prop := ∀ i ∈ S, x i = y i

/-- Зависимость от носителя: `g` зависит только от индексов в `S` —
`g` постоянна на слоях среза по `S`. -/
def anfSupportedOn {n : ℕ} (S : Finset (Fin n))
    (g : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, anfAgreeOn S x y → g x = g y

/-- Контекстные гейты компонуются (направление корректности воздержания
по контекстной сигнатуре Python — нет ложного покрытия): если
внутренние функции `g`, `h` каждая зависят только от множества индексов `S`,
то составная функция `anfCompose f g h` зависит только от
`S` для ЛЮБОЙ внешней `f` — гейт на композиции оправдан
гейтами на компонентах. -/
theorem stencil_guard_sound {n : ℕ} (S : Finset (Fin n))
    (f : Bool → Bool → Bool)
    (g h : (Fin n → Bool) → Bool)
    (hg : anfSupportedOn S g) (hh : anfSupportedOn S h) :
    anfSupportedOn S (anfCompose f g h) := by
  intro x y hxy
  show f (g x) (h x) = f (g y) (h y)
  rw [hg x y hxy, hh x y hxy]

/-! ## Fin 2 anchor: f = OR, g = AND, h = XOR -/

/-- Якорь: круговой проход композиция → преобразование → вычисление на гнезде
OR∘(AND, XOR) для Fin 2 — двухпеременная постановка по аналогии с Python. -/
theorem anfFin2_compose :
    anfEval (anfTransform (anfCompose (fun a b => a || b)
      (fun x : Fin 2 → Bool => x 0 && x 1)
      (fun x : Fin 2 → Bool => x 0 ^^ x 1)))
      = (fun x : Fin 2 → Bool => (x 0 && x 1) || (x 0 ^^ x 1)) := by
  funext x
  rw [anfCompose_eval]

/-- Числовая выборка (decide): составная функция-якорь в точке
`[true, false]` равна `true` (AND = false, XOR = true, OR =
true), вычислено через весь конвейер преобразование → вычисление. -/
theorem anfFin2_compose_spot :
    anfEval (anfTransform (anfCompose (fun a b => a || b)
      (fun x : Fin 2 → Bool => x 0 && x 1)
      (fun x : Fin 2 → Bool => x 0 ^^ x 1)))
      (fun i => i = 0) = true := by
  decide

end Hagi.Data.AnfCompose

set_option linter.style.header false

/-!
# Диспетчеризация ANF с воздержанием при коллизии

Ступень 3 лестницы E5 (ступени 3+4: диапазоны аргументов + воздержание
при коллизии). Компилятор Python V3
диспетчирует между кандидатами-стенсилами по их диапазонам аргументов; когда
диапазоны двух кандидатов НЕОДНОЗНАЧНО перекрываются и кандидаты
расходятся, компилятор ВОЗДЕРЖИВАЕТСЯ, а не угадывает. Этот модуль
закрепляет эту политику как сертифицированную диспетчеризацию на носителях
AnfTransform:

- `AnfCand`: кандидат — булев стенсил
   `(Fin n → Bool) → Bool` плюс его `argRanges` — данные диапазонов
   контекстной сигнатуры (`Finset (Fin n)` позиций
   аргументов).
- `inRange`: кандидат применим в контексте `x` тогда и только тогда, когда контекст
   поставляет РОВНО позиции аргументов кандидата — множество истинных позиций
   контекста `{i | x i}` равно `argRanges`
  (`∀ i, x i = decide (i ∈ R)`). Разрешимо, поэтому диспетчеризация
  вычислима. Модельное замечание: более слабое чтение через подмножество
  («все из R поставляются») НЕКОРРЕКТНО для композиции
  через непересекающиеся носители — два кандидата с пустыми диапазонами
  оба тривиально применимы и могут расходиться — поэтому точное совпадение есть
  честная модель диапазона.
- `collides`: два кандидата сталкиваются в `x` тогда и только тогда, когда оба в диапазоне
   в `x` И их выходы расходятся.
- `dispatchOrAbstain`: ровно один кандидат в диапазоне → его
   значение; ни одного → значение по умолчанию; оба → проверка согласия —
   согласованные значения возвращаются, расходящиеся значения ВОЗДЕРЖИВАЮТСЯ (`none`).
- `dispatch_sound`: корректность приёма — если диспетчер возвращает
   `some v`, то `v` равно значению каждого кандидата, который
   в диапазоне в `x` (единственный применимый; когда применимы оба,
   сам приём сертифицировал согласие).
- `dispatch_sound_default`: `some v` при отсутствии кандидатов в
  диапазоне — это в точности значение по умолчанию.
- `abstain_sound`: нет ложного покрытия — когда два кандидата
  сталкиваются в `x`, диспетчер возвращает `none` (никогда не значение).
- `guard_disjoint_no_collision`: композиция с историей защищённого
  носителя — кандидаты с НЕПЕРЕСЕКАЮЩИМИСЯ
  (непустыми) `argRanges` НИКОГДА не сталкиваются (оба в диапазоне в `x`
  вынудило бы диапазоны быть равными, что противоречит непересечению), поэтому
  воздержание никогда не срабатывает ложно для кандидатов с непересекающимися носителями.
  Лемме не нужна гипотеза о носителе — она
  верна для произвольных стенсилов, что усиливает композицию
  гейтов.
- `anfFin2_dispatch_abstain`, `anfFin2_dispatch_ok`: якорь Fin 2 —
   сталкивающаяся пара (оба диапазона `{0}`, стенсилы `x₀` и
   `x₁`, контекст `[true, false]` → воздержаться) и непересекающаяся пара
  (`{0}` против `{1}` → диспетчер возвращает значение применимого
  кандидата), обе через `decide`.

## Приоритетная диспетчеризация (финальная ступень E5)

Модуль ТАКЖЕ несёт вторую политику диспетчеризации — приоритетное
упорядочение по диапазонам аргументов Python V3 для > 2 кандидатов-стенсилов:

- `dispatchPriority`: обходить кандидатов в порядке списка (приоритет);
   значение ПЕРВОГО кандидата в диапазоне побеждает; более поздние кандидаты в диапазоне
  затеняются; `none` тогда и только тогда, когда ничего не применимо. В отличие от
  `dispatchOrAbstain` (воздержание при столкновении), приоритет РАЗРЕШАЕТ
  перекрытие ПОРЯДКОМ — ОБЕ семантики являются намеренными частями
  дизайна; `dispatch_two_eq_priority` доказывает, что они совпадают на
  несталкивающемся перекрытии (при наличии хотя бы одного кандидата в диапазоне;
  вне его они расходятся по замыслу: приоритет возвращает `none`,
  воздерживающийся диспетчер — значение по умолчанию).
- `dispatchPriority_sound`: корректность приёма — `some v`
  расщепляет список как `cs₁ ++ c :: cs₂`, где `c` — ПЕРВЫЙ
  кандидат в диапазоне (все из `cs₁` вне диапазона), а `v` — его
  значение.
- `dispatchPriority_shadow`: честное утверждение о затенении — кандидат
   после кандидата в диапазоне никогда не определяет результат:
   возвращённое значение есть значение некоторого ПРЕДШЕСТВУЮЩЕГО кандидата в диапазоне
  (расходящееся более позднее значение доказуемо не возвращается, по
  инъективности `some`).
- `dispatchPriority_agree_sound`: при попарном согласии всех
   кандидатов в диапазоне приоритетная диспетчеризация возвращает в точности
  общее значение — парирование по безопасности с затенением (приоритет
  по диапазонам аргументов должен быть задан так, чтобы затенение происходило только на
  согласующихся диапазонах).
- Якоря Fin 2 с ТРЕМЯ кандидатами (decide): затенение (первые
   два разделяют `{0}` и расходятся — побеждает первый) и согласие
  (кандидаты в диапазоне согласны — возвращается общее значение).

Честная область действия: СТАТИЧЕСКИЕ списки приоритета — динамическое переранжирование
НЕ утверждается; сквозная эквивалентность компилятору Python V3 НЕ утверждается.
-/

namespace Hagi.Data.AnfDispatch

/-! ## Candidates, ranges, collisions -/

/-- Кандидат на диспетчеризацию: булев стенсил на конечном множестве
переменных плюс его `argRanges` — данные диапазонов контекстной сигнатуры,
`Finset` позиций аргументов, для которых кандидат объявлен. -/
structure AnfCand (n : ℕ) where
  /-- The stencil function (truth table over `Fin n → Bool`). -/
  stencil : (Fin n → Bool) → Bool
  /-- Позиции аргументов кандидата (данные диапазонов
   контекстной сигнатуры). -/
  argRanges : Finset (Fin n)

/-- Кандидат применим в контексте `x` тогда и только тогда, когда множество
позиций аргументов контекста — В ТОЧНОСТИ диапазон кандидата: `x i`
есть бит принадлежности `i` к `argRanges`. Разрешимо. -/
def inRange {n : ℕ} (R : Finset (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ i, x i = decide (i ∈ R)

instance {n : ℕ} (R : Finset (Fin n)) (x : Fin n → Bool) :
    Decidable (inRange R x) :=
  Fintype.decidableForallFintype

/-- Два кандидата сталкиваются в `x`: оба в диапазоне в `x` и
их выходы расходятся — ситуация неоднозначного перекрытия, в которой
компилятор Python V3 воздерживается. -/
def collides {n : ℕ} (a b : AnfCand n) (x : Fin n → Bool) : Prop :=
  inRange a.argRanges x ∧ inRange b.argRanges x ∧ a.stencil x ≠ b.stencil x

/-! ## The dispatch-or-abstain policy -/

/-- Политика диспетчеризации Python V3, сертифицированная форма: ровно один
кандидат в диапазоне → его значение; ни одного в диапазоне → значение по умолчанию;
оба в диапазоне → проверка согласия — равные выходы возвращаются,
расходящиеся выходы ВОЗДЕРЖИВАЮТСЯ (`none` — сигнал ошибки
компилятора). -/
def dispatchOrAbstain {n : ℕ} (dflt : Bool) (a b : AnfCand n)
    (x : Fin n → Bool) : Option Bool :=
  if inRange a.argRanges x then
    if inRange b.argRanges x then
      if a.stencil x = b.stencil x then some (a.stencil x) else none
    else some (a.stencil x)
  else
    if inRange b.argRanges x then some (b.stencil x) else some dflt

/-! ## Soundness -/

/-- Корректность приёма: если диспетчер возвращает `some v`, то
`v` есть значение каждого кандидата, который в диапазоне в `x` —
значение единственного применимого кандидата (когда применимы оба,
возвращённое `some` само сертифицирует их согласие). -/
theorem dispatch_sound {n : ℕ} (dflt : Bool) (a b : AnfCand n)
    (x : Fin n → Bool) (v : Bool)
    (h : dispatchOrAbstain dflt a b x = some v) :
    (inRange a.argRanges x → v = a.stencil x) ∧
      (inRange b.argRanges x → v = b.stencil x) := by
  constructor
  · intro ha
    by_cases hb : inRange b.argRanges x
    · by_cases heq : a.stencil x = b.stencil x
      · have hd : dispatchOrAbstain dflt a b x = some (a.stencil x) := by
          rw [dispatchOrAbstain]; simp [ha, hb, heq]
        rw [hd] at h; injection h with h; exact h.symm
      · have hd : dispatchOrAbstain dflt a b x = none := by
          rw [dispatchOrAbstain]; simp [ha, hb, heq]
        rw [hd] at h; exact absurd h (by simp)
    · have hd : dispatchOrAbstain dflt a b x = some (a.stencil x) := by
        rw [dispatchOrAbstain]; simp [ha, hb]
      rw [hd] at h; injection h with h; exact h.symm
  · intro hb
    by_cases ha : inRange a.argRanges x
    · by_cases heq : a.stencil x = b.stencil x
      · have hd : dispatchOrAbstain dflt a b x = some (b.stencil x) := by
          rw [dispatchOrAbstain]; simp [ha, hb, heq]
        rw [hd] at h; injection h with h; exact h.symm
      · have hd : dispatchOrAbstain dflt a b x = none := by
          rw [dispatchOrAbstain]; simp [ha, hb, heq]
        rw [hd] at h; exact absurd h (by simp)
    · have hd : dispatchOrAbstain dflt a b x = some (b.stencil x) := by
        rw [dispatchOrAbstain]; simp [ha, hb]
      rw [hd] at h; injection h with h; exact h.symm

/-- Корректность значения по умолчанию: единственное значение, которое диспетчер может вернуть, когда
NO candidate is in range at `x` is the default. -/
theorem dispatch_sound_default {n : ℕ} (dflt : Bool) (a b : AnfCand n)
    (x : Fin n → Bool) (v : Bool)
    (ha : ¬ inRange a.argRanges x) (hb : ¬ inRange b.argRanges x)
    (h : dispatchOrAbstain dflt a b x = some v) : v = dflt := by
  have hd : dispatchOrAbstain dflt a b x = some dflt := by
    rw [dispatchOrAbstain]; simp [ha, hb]
  rw [hd] at h; injection h with h; exact h.symm

/-- Корректность воздержания (нет ложного покрытия): когда два кандидата
сталкиваются в `x` (оба в диапазоне, выходы расходятся), диспетчер
ВОЗДЕРЖИВАЕТСЯ — возвращает `none`, никогда возможно неверное значение. -/
theorem abstain_sound {n : ℕ} (dflt : Bool) (a b : AnfCand n)
    (x : Fin n → Bool) (hcol : collides a b x) :
    dispatchOrAbstain dflt a b x = none := by
  obtain ⟨ha, hb, hne⟩ := hcol
  rw [dispatchOrAbstain]
  simp [ha, hb, hne]

/-- Композиция с непересечением и историей защищённого
носителя: кандидаты с НЕПЕРЕСЕКАЮЩИМИСЯ непустыми `argRanges` никогда
не сталкиваются — оба в диапазоне в контексте `x` вынудили бы
диапазоны быть равными (множество позиций контекста определяет
диапазон), что противоречит непересечению. Верно для произвольных стенсилов
(носитель не нужен), поэтому кандидаты с непересекающимися носителями под защитой
(`stencil_guard_sound`) никогда не воздерживаются ложно. -/
theorem guard_disjoint_no_collision {n : ℕ} (a b : AnfCand n)
    (hdisj : Disjoint a.argRanges b.argRanges)
    (hne : a.argRanges.Nonempty ∨ b.argRanges.Nonempty) :
    ∀ x, ¬ collides a b x := by
  intro x hcol
  obtain ⟨ha, hb, _⟩ := hcol
  have hrw : a.argRanges = b.argRanges := by
    ext i
    cases hx : x i with
    | true =>
      have h1 := ha i; rw [hx] at h1; simp at h1
      have h2 := hb i; rw [hx] at h2; simp at h2
      simp [h1, h2]
    | false =>
      have h1 := ha i; rw [hx] at h1; simp at h1
      have h2 := hb i; rw [hx] at h2; simp at h2
      simp [h1, h2]
  rw [hrw] at hdisj
  have hbe : b.argRanges = ∅ := by
    have hint := Finset.disjoint_iff_inter_eq_empty.1 hdisj
    rw [Finset.inter_self] at hint
    exact hint
  rcases hne with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hrw, hbe] at hi; exact absurd hi (by simp)
  · rw [hbe] at hi; exact absurd hi (by simp)

/-! ## Fin 2 anchors -/

/-- Якорь (воздержание срабатывает): два кандидата Fin 2, оба объявлены
для диапазона аргументов `{0}` со стенсилами `x₀` и `x₁`; в контексте
`[true, false]` (характеристическая точка `{0}`) оба
в диапазоне и расходятся (`x₀ = true ≠ false = x₁`), поэтому диспетчер
воздерживается (decide). -/
theorem anfFin2_dispatch_abstain :
    dispatchOrAbstain false
      ⟨fun x : Fin 2 → Bool => x 0, {0}⟩
      ⟨fun x : Fin 2 → Bool => x 1, {0}⟩
      (fun i => i = 0) = none := by
  decide

/-- Якорь (диспетчеризация успешна): два кандидата Fin 2 с
НЕПЕРЕСЕКАЮЩИМИСЯ диапазонами `{0}` (стенсил `x₀`) и `{1}` (стенсил `x₁`); в
контексте `[true, false]` в диапазоне только первый, поэтому
диспетчер возвращает в точности его значение `true` (decide). -/
theorem anfFin2_dispatch_ok :
    dispatchOrAbstain false
      ⟨fun x : Fin 2 → Bool => x 0, {0}⟩
      ⟨fun x : Fin 2 → Bool => x 1, {1}⟩
      (fun i => i = 0) = some true := by
  decide


/-! ## Priority dispatch (list order = priority order) -/

/-- Приоритетная диспетчеризация по диапазонам аргументов Python V3, сертифицированная форма:
обходить кандидатов в порядке списка (приоритет); вернуть значение ПЕРВОГО
кандидата в диапазоне; `none`, если ни один кандидат не применим.
В отличие от `dispatchOrAbstain` (который воздерживается, когда два
кандидата сталкиваются с расхождением), приоритетная диспетчеризация РАЗРЕШАЕТ
перекрытие порядком: побеждает более ранний кандидат, более поздние кандидаты в диапазоне
затеняются (см. `dispatchPriority_shadow` — честное
утверждение этого факта). -/
def dispatchPriority {n : ℕ} (cands : List (AnfCand n)) (x : Fin n → Bool) :
    Option Bool :=
  match cands with
  | [] => none
  | c :: cs => if inRange c.argRanges x then some (c.stencil x) else dispatchPriority cs x

/-- Покрытие: если некоторый кандидат в списке в диапазоне, приоритетная
диспетчеризация возвращает значение (никогда не воздерживается). -/
theorem dispatchPriority_eq_some_of_inRange {n : ℕ} (cs : List (AnfCand n))
    (x : Fin n → Bool) (c : AnfCand n) (hc : c ∈ cs) (hin : inRange c.argRanges x) :
    ∃ v, dispatchPriority cs x = some v := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    by_cases hd : inRange d.argRanges x
    · exact ⟨d.stencil x, by simp [dispatchPriority, hd]⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd hin hd
      · have hdd : dispatchPriority (d :: ds) x = dispatchPriority ds x := by
          simp [dispatchPriority, hd]
        rw [hdd]
        exact ih hc

/-- Корректность: если приоритетная диспетчеризация возвращает `some v`, то
список расщепляется как `cs₁ ++ c :: cs₂`, где `c` — ПЕРВЫЙ кандидат в диапазоне
(всё в `cs₁` вне диапазона), а `v` — в точности значение
`c`. (Первый = самый ранний в порядке списка = наивысший
приоритет; форма расщепления — честное утверждение без индексов о том, что
такое «первый».) -/
theorem dispatchPriority_sound {n : ℕ} (cs : List (AnfCand n)) (x : Fin n → Bool)
    (v : Bool) (h : dispatchPriority cs x = some v) :
    ∃ (cs₁ : List (AnfCand n)) (c : AnfCand n) (cs₂ : List (AnfCand n)),
      cs = cs₁ ++ c :: cs₂ ∧ inRange c.argRanges x ∧ v = c.stencil x ∧
        ∀ d ∈ cs₁, ¬ inRange d.argRanges x := by
  induction cs generalizing v with
  | nil => simp [dispatchPriority] at h
  | cons c cs ih =>
    by_cases hc : inRange c.argRanges x
    · refine ⟨[], c, cs, by simp, hc, ?_, by simp⟩
      have hd : dispatchPriority (c :: cs) x = some (c.stencil x) := by
        simp [dispatchPriority, hc]
      rw [hd] at h
      injection h with h
      exact h.symm
    · have hd : dispatchPriority (c :: cs) x = dispatchPriority cs x := by
        simp [dispatchPriority, hc]
      rw [hd] at h
      obtain ⟨cs₁, d, cs₂, hsplit, hin, hval, hpre⟩ := ih v h
      refine ⟨c :: cs₁, d, cs₂, by rw [hsplit]; simp, hin, hval, ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hc
      · exact hpre e he

/-- Затенение (честное утверждение): если кандидат `c` стоит
ПОСЛЕ кандидата в диапазоне `d` (`cs = cs₁ ++ d :: cs₂`, `c ∈ cs₂`),
результат диспетчеризации есть значение некоторого кандидата в диапазоне
`e`, который ТАКЖЕ предшествует `c` (`c ∈ post`), а никогда собственная
диспетчеризация `c`. Когда `(cs.get i).stencil x` случайно совпадает
со значением `e`, булевы значения согласованы, но это согласие, а не
диспетчеризация — приоритет разрешил перекрытие ПОРЯДКОМ; в частности
значение расходящегося более позднего кандидата доказуемо не возвращается
(инъективность `some`, применённая к этой теореме: возвращённое значение
есть `e.stencil x` для предшествующего `e`, поэтому `some c.stencil x`
возвращается только при `c.stencil x = e.stencil x`). -/
theorem dispatchPriority_shadow {n : ℕ} (cs₁ cs₂ : List (AnfCand n))
    (d c : AnfCand n) (x : Fin n → Bool)
    (hd : inRange d.argRanges x) (hc : c ∈ cs₂) :
    ∃ (e : AnfCand n) (pre post : List (AnfCand n)),
      cs₁ ++ d :: cs₂ = pre ++ e :: post ∧ inRange e.argRanges x ∧ c ∈ post ∧
        dispatchPriority (cs₁ ++ d :: cs₂) x = some (e.stencil x) := by
  induction cs₁ generalizing d c with
  | nil =>
    refine ⟨d, [], cs₂, by simp, hd, hc, ?_⟩
    simp [dispatchPriority, hd]
  | cons a cs₁ ih =>
    by_cases ha : inRange a.argRanges x
    · refine ⟨a, [], cs₁ ++ d :: cs₂, by simp, ha,
        List.mem_append_right _ (List.mem_cons_of_mem _ hc), ?_⟩
      simp [dispatchPriority, ha]
    · obtain ⟨e, pre, post, hsplit, hin, hcpost, hres⟩ := ih d c hd hc
      refine ⟨e, a :: pre, post, by simp [hsplit], hin, hcpost, ?_⟩
      have hstep : dispatchPriority (a :: (cs₁ ++ d :: cs₂)) x
          = dispatchPriority (cs₁ ++ d :: cs₂) x := by
        simp only [dispatchPriority, ha, ite_false]
      rw [List.cons_append, hstep]
      exact hres

/-- Корректность согласия: если кандидат `c` в диапазоне и КАЖДЫЙ
кандидат в диапазоне в списке согласен с ним в `x`, приоритетная
диспетчеризация возвращает в точности общее значение — при
попарном согласии упорядочение приоритета по диапазонам аргументов безопасно
(затенение скрывает только согласующихся кандидатов). Это значимое для
безопасности парирование с `dispatchPriority_shadow`. -/
theorem dispatchPriority_agree_sound {n : ℕ} (cs : List (AnfCand n))
    (x : Fin n → Bool) (c : AnfCand n) (hc : c ∈ cs)
    (hin : inRange c.argRanges x)
    (hagr : ∀ d ∈ cs, inRange d.argRanges x → d.stencil x = c.stencil x) :
    dispatchPriority cs x = some (c.stencil x) := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    by_cases hd : inRange d.argRanges x
    · have hag : d.stencil x = c.stencil x := hagr d (by simp) hd
      have hdd : dispatchPriority (d :: ds) x = some (d.stencil x) := by
        simp only [dispatchPriority, hd, ite_true]
      rw [hdd, hag]
    · have hdd : dispatchPriority (d :: ds) x = dispatchPriority ds x := by
        simp only [dispatchPriority, hd, ite_false]
      rw [hdd]
      refine ih ?_ ?_
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd hin hd
        · exact hc
      · intro e he hin'
        exact hagr e (List.mem_cons_of_mem _ he) hin'

/-- Семантический мост: для списка из двух кандидатов БЕЗ
столкновения и хотя бы с одним кандидатом в диапазоне приоритетная
диспетчеризация возвращает в точности то же, что `dispatchOrAbstain` — два
диспетчера согласованы на несталкивающемся перекрытии своих
областей. (Вне этого перекрытия семантики расходятся по
замыслу: при НУЛЕ кандидатов в диапазоне приоритет возвращает `none`,
а воздерживающийся диспетчер — своё значение по умолчанию.) -/
theorem dispatch_two_eq_priority {n : ℕ} (dflt : Bool) (a b : AnfCand n)
    (x : Fin n → Bool) (hnc : ¬ collides a b x)
    (hany : inRange a.argRanges x ∨ inRange b.argRanges x) :
    dispatchPriority [a, b] x = dispatchOrAbstain dflt a b x := by
  rcases hany with ha | hb
  · by_cases hb' : inRange b.argRanges x
    · have heq : a.stencil x = b.stencil x := by
        by_contra h
        exact hnc ⟨ha, hb', h⟩
      simp [dispatchPriority, dispatchOrAbstain, ha, hb', heq]
    · simp [dispatchPriority, dispatchOrAbstain, ha, hb']
  · by_cases ha' : inRange a.argRanges x
    · have heq : a.stencil x = b.stencil x := by
        by_contra h
        exact hnc ⟨ha', hb, h⟩
      simp [dispatchPriority, dispatchOrAbstain, ha', hb, heq]
    · simp [dispatchPriority, dispatchOrAbstain, ha', hb]

/-! ## Fin 2 anchors: three candidates -/

/-- Якорь (затенение срабатывает): три кандидата Fin 2; первые
два ОБА объявлены для `{0}` (порядок приоритета!) со стенсилами
`x₀` и `¬x₀` — они расходятся в контексте `[true, false]`;
третий вне диапазона. Приоритетная диспетчеризация возвращает значение ПЕРВОГО
кандидата `true`; расходящийся второй кандидат затенён
(его `false` никогда не возвращается) — через `decide`. -/
theorem anfFin2_priority_shadow :
    dispatchPriority
      [⟨fun x : Fin 2 → Bool => x 0, {0}⟩,
       ⟨fun x : Fin 2 → Bool => !x 0, {0}⟩,
       ⟨fun x : Fin 2 → Bool => x 1, {1}⟩]
      (fun i => i = 0) = some true := by
  decide

/-- Якорь (согласие): три кандидата Fin 2; два объявлены
для `{0}` с ОДИНАКОВЫМ стенсилом `x₀` (в диапазоне и согласны в
`[true, false]`), третий вне диапазона. Приоритетная диспетчеризация
возвращает общее значение `true` — экземпляр `dispatchPriority_agree_
sound` instance — by `decide`. -/
theorem anfFin2_priority_agree :
    dispatchPriority
      [⟨fun x : Fin 2 → Bool => x 0, {0}⟩,
       ⟨fun x : Fin 2 → Bool => !x 0, {1}⟩,
       ⟨fun x : Fin 2 → Bool => x 0, {0}⟩]
      (fun i => i = 0) = some true := by
  decide

end Hagi.Data.AnfDispatch
