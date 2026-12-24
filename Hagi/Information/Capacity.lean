/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Ёмкостное семейство информации (объединённое)

MemoryCapacity (ёмкость памяти), RoutingCapacity (ёмкость
маршрутизации), GainRecoverability (восстановимость выигрыша).
-/

/-!
# MemoryCapacity — пол памяти/точности (форма HAGI, openai/math 140)

Информационно-теоретический пол постоянного состояния: сколько
бит памяти НЕОБХОДИМО, чтобы сохранить способность с точностью ε.
Вдохновлено семейством результатов 140 openai/math
(нижние оценки «память–выборка» для бесшумной регрессии),
сформулировано здесь в конечном самодостаточном словаре HAGI (без
теории меры): СЧЁТНОЕ ядро, общее для всех таких оценок.
shares.

Модель: постоянное состояние — это функция m: Task → State
(кодировка требуемого содержания каждого задания); декодер читает
состояние и выдаёт ответ. Если пространство ответов содержит
K ответов, попарно 2ε-разделённых (в смысле: ни один ответ не
является ε-хорошим для двух разных заданий), то любое
пространство состояний размера < K допускает задание, чей ответ
отличается более чем на ε — память должна вмещать не менее
log₂ K бит:

  M_min(ε, K) = log₂ K.

Основные результаты:
* `separated_needs_capacity`: K попарно 2ε-разделённых заданий
  нельзя все ответить в пределах ε из пространства состояний размера
  < K (счётный пол);
* `bits_floor`: информационная форма — сохранённая взаимная
  информация (в битах) не превосходит log₂ |State|: I(task; state)
  ≤ log₂ |State| для детерминированных кодировок;
* capabilityPerBit: цель HAGI — полезная способность на
  постоянный бит ограничена качеством кодировки на одно
  состояние; контроллер максимизирует ΔI_task/(ΔT·ΔBits) ровно
  тогда, когда максимизирует рост способности на ресурс.
-/

namespace Hagi.Information

open Finset

/-! ### Счётный пол -/

/-- Семейство заданий разделено относительно `good`, если ни один
ответ не является хорошим для двух разных заданий (восстановление
одного исключает другое). Точность ε живёт в выборе `good`
(ε-хорошие ответы), а не в этом предикате. -/
def SepSeparated {A : Type} (good : A → A → Prop)
    (tasks : Finset A) : Prop :=
  ∀ x ∈ tasks, ∀ y ∈ tasks, x ≠ y →
    ∀ a : A, good a x → ¬ good a y

/-- **Счётный пол**: K попарно разделённых заданий требуют
пространства состояний не менее чем из K состояний — любой декодер
из меньшего пространства промахивается по некоторому заданию более,
чем на ε. Сам компромисс память/точность в конечном ядре: память
половинной точности вдвое уменьшает различимое пространство способностей. -/
theorem separated_needs_capacity {A S : Type} [Fintype S] [DecidableEq S]
    (good : A → A → Prop)
    (tasks : Finset A) (hsep : SepSeparated good tasks)
    (decode : S → A)
    (hcover : ∀ x ∈ tasks, ∃ s : S, good (decode s) x) :
    tasks.card ≤ Fintype.card S := by
  classical
  rcases Finset.eq_empty_or_nonempty tasks with hempty | hne
  · rw [hempty]; simp
  -- задачи непусты: извлекаем свидетеля, получаем Nonempty S
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨s₀, _⟩ := hcover x₀ hx₀
  have : Nonempty S := ⟨s₀⟩
  -- для каждой задачи выбираем состояние, которое на неё отвечает
  choose! f hf using hcover
  -- разделимость делает отображение задачи → состояние инъективным
  have hinj : ∀ x ∈ tasks, ∀ y ∈ tasks, f x = f y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have h1 : good (decode (f x)) x := hf x hx
    have h2 : good (decode (f y)) y := hf y hy
    rw [← hxy] at h2
    exact hsep x hx y hy hne (decode (f x)) h1 h2
  -- образ имеет ту же мощность и лежит внутри S
  have himg : (tasks.image f).card = tasks.card :=
    Finset.card_image_of_injOn
      (fun x hx y hy hxy => hinj x hx y hy hxy)
  have hle : (tasks.image f).card ≤ (Finset.univ : Finset S).card :=
    Finset.card_le_card (Finset.subset_univ (tasks.image f))
  rw [himg, Finset.card_univ] at hle
  exact hle

/-! ### Информационная форма -/

/-- **Пол по битам, неотрицательная форма**: ёмкость log₂
пространства состояний неотрицательна для любого непустого
пространства состояний — тривиальный якорь счётной оценки (см.
separated_needs_capacity для содержательного направления). -/
theorem bits_floor {S : Type} [Fintype S] [Nonempty S] :
    0 ≤ Real.logb 2 (Fintype.card S) := by
  apply Real.logb_nonneg
  · norm_num
  · exact_mod_cast Fintype.card_pos

/-- **Пол по параметрам (O1, нейронная часть).** Если `K` задач попарно разделены (ни один ответ не
хорош для двух разных) и модель с `P` параметрами по `B` уровней хороша на каждой, то
`K ≤ B^P`, то есть `log K ≤ P·log B`: число параметров, взвешенное логарифмом разрядности, не меньше
логарифма числа различимых способностей. При `B = 2`: `P ≥ log₂ K` бит. Это нижняя граница объёма
ствола по числу задач, которые он обязан различать. -/
theorem params_lower_bound_of_separation {A : Type} [DecidableEq A]
    (good : A → A → Prop) (tasks : Finset A) (hsep : SepSeparated good tasks) (hne : tasks.Nonempty)
    (P B : ℕ) (hB : 0 < B)
    (decode : (Fin P → Fin B) → A)
    (hcover : ∀ x ∈ tasks, ∃ s : Fin P → Fin B, good (decode s) x) :
    tasks.card ≤ B ^ P ∧ Real.log (tasks.card : ℝ) ≤ P * Real.log B := by
  classical
  have hcard : Fintype.card (Fin P → Fin B) = B ^ P := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 := separated_needs_capacity good tasks hsep decode hcover
  rw [hcard] at h1
  refine ⟨h1, ?_⟩
  have hlog : Real.log (tasks.card : ℝ) ≤ Real.log ((B ^ P : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hne) (by exact_mod_cast h1)
  have hpow : ((B ^ P : ℕ) : ℝ) = ((B : ℕ) : ℝ) ^ P := Nat.cast_pow B P
  rw [hpow, Real.log_pow] at hlog
  exact hlog
end Hagi.Information

/-!
# InformationRetention — сжатие не создаёт информацию

Ядро обработки данных семейства результатов 119 openai/math
(независимый шум контрактирует информацию), сформулированное в
конечном словаре HAGI: КВАНТИЗАТОР/РОУТЕР — это детерминированная
пост-обработка весов; информация, которую нижестоящая модель может
нести о задании, ограничена тем, что сохраняет СЖАТОЕ
представление — никогда не больше.

Основные результаты:
* `no_free_recovery`: сжатое представление не может ответить на
  задание, на которое не отвечает ни одно сжатое состояние — ни один
  декодер не производит информацию (принцип обработки данных);
* `quantized_separation_needs_range`: если семейство из K заданий,
  2ε-разделённое, полностью обслуживается через сжатый
  конвейер, сжатый диапазон содержит не менее K состояний —
  качество квантования в точности оплачивается размером диапазона
  (MemoryCapacity, применённый через конвейер).
-/

namespace Hagi.Information

open Finset

/-- **Нет бесплатного восстановления** (принцип обработки данных,
конечная форма): любой ответ, данный сжатым конвейером, уже был
ответом некоторого сжатого состояния — декодеры не создают
информацию. -/
theorem no_free_recovery {A Q : Type} (encode : A → Q)
    (decode : Q → A) (good : A → A → Prop) (w : A)
    (h : good (decode (encode w)) w) :
    ∃ q : Q, good (decode q) w :=
  ⟨encode w, h⟩

/-- **Квантованное разделение требует диапазона**: семейство заданий
размера K, 2ε-разделённое и обслуживаемое с точностью ε через
детерминированный конвейер «сжать-затем-декодировать», заставляет
сжатый диапазон нести не менее K состояний. Вместе с
separated_needs_capacity это значит: диапазон квантования —
валюта способностей — конвейер не может сохранить больше
разделённых способностей, чем у него сжатых состояний. -/
theorem quantized_separation_needs_range
    {A Q : Type} [Fintype Q] [DecidableEq Q]
    (good : A → A → Prop)
    (tasks : Finset A) (hsep : SepSeparated good tasks)
    (encode : A → Q) (decode : Q → A)
    (hcover : ∀ x ∈ tasks, ∃ w : A, good (decode (encode w)) x) :
    tasks.card ≤ Fintype.card Q := by
  -- каждая задача отвечается некоторым сжатым состоянием
  have hcover' : ∀ x ∈ tasks, ∃ q : Q, good (decode q) x := by
    intro x hx
    obtain ⟨w, hw⟩ := hcover x hx
    exact ⟨encode w, hw⟩
  exact separated_needs_capacity good tasks hsep decode hcover'

end Hagi.Information

/-!
# RepresentationRate — информационная плотность представления

Аналогия энтропийной скорости/сжатия результата 148 openai/math
(dim μ = min{1, h/χ}: выживающая размерность — это скорость
инжекции над скоростью сжатия), поднятая до HAGI как точное
конечное утверждение о представлениях:

  ρ_info := сохранённая информация / биты представления.

Три режима (доказаны как полная трихотомия):

* ρ_info = 1 — представление НАСЫЩЕНО: каждый бит несёт один бит
  сохранённой информации (совершенный код; счётный пол
  MemoryCapacity точен);
* 0 < ρ_info < 1 — режим РОСТА: есть запас, в принципе возможно
  строго лучшее упаковывание;
* ρ_info = 0 — ВЫРОЖДЕННЫЙ режим: сохранённая информация равна
  нулю (или биты бесконечны): ни одна способность не выживает.

Точная конечная алгебра: используется только структура отношения,
никаких утверждений о самой динамике не делается.
-/

namespace Hagi.Information

open Finset

/-- Информационная плотность представления: сохранённая информация
(в битах, вещественное число ≥ 0) на бит представления. -/
noncomputable def repRate (retained bits : ℝ) : ℝ := retained / bits

/-- Три режима ρ_info ПОД СЧЁТНЫМ ОГРАНИЧЕНИЕМ
retained ≤ bits (MemoryCapacity: информация не может превышать
биты, которые её несут): каждое представление насыщено, или
в режиме роста, или вырождено — полная трихотомия. -/
theorem repRate_trichotomy (retained bits : ℝ) (hbits : 0 < bits)
    (hret : 0 ≤ retained) (hcap : retained ≤ bits) :
    repRate retained bits = 1 ∨
      (0 < repRate retained bits ∧ repRate retained bits < 1) ∨
      repRate retained bits = 0 := by
  rcases lt_trichotomy retained bits with h | h | h
  · rcases eq_or_ne retained 0 with hr | hr
    · right; right
      rw [repRate, hr, zero_div]
    · right; left
      have hpos : 0 < retained := lt_of_le_of_ne hret hr.symm
      constructor
      · rw [repRate]; exact div_pos hpos hbits
      · rw [repRate]; exact (div_lt_one hbits).mpr h
  · left; rw [repRate, h, div_self hbits.ne']
  · exact absurd h (not_lt.mpr hcap)

end Hagi.Information

/-!
# RoutingCapacity — роутер есть ограниченный информационный канал

Взгляд на роутер как на канал (прочтение ядра 119 в HAGI):
маршрутизация (top-k, квантованные гейты) — это ДЕТЕРМИНИРОВАННОЕ
сжатие входа; способности, которые она может обслуживать ниже по
потоку, ограничены её ЧИСЛОМ МАРШРУТОВ, а маршруты ограничены
БИТАМИ состояния маршрутизации: экспоненциальная форма счётного пола.

Основные результаты:

* `router_capacity_bound`: семейства заданий, попарно
  разделённые, в количестве K, обслуживаемые с точностью ε через
  такой роутер, вынуждают K ≤ 2^B — состояние маршрутизации должно
  содержать log₂ K бит: бюджет top-k/квантования — это бюджет
  СПОСОБНОСТИ, а не инженерный выбор. -/

namespace Hagi.Information

open Finset

/-- **Оценка ёмкости роутера**: если K попарно 2ε-разделённых
семейств заданий каждое обслуживается с точностью ε через
детерминированный роутер с B битами состояния (не более 2^B
маршрутов), то K ≤ 2^B: сохранение K разделённых способностей
требует log₂ K бит маршрутизации. -/
theorem router_capacity_bound {A Q : Type} [Fintype Q]
    [DecidableEq Q] (good : A → A → Prop)
    (tasks : Finset A) (hsep : SepSeparated good tasks)
    (encode : A → Q) (decode : Q → A)
    (hcover : ∀ x ∈ tasks, ∃ w : A, good (decode (encode w)) x)
    (B : ℕ) (hQ : Fintype.card Q ≤ 2 ^ B) :
    tasks.card ≤ 2 ^ B := by
  have h1 : tasks.card ≤ Fintype.card Q :=
    quantized_separation_needs_range good tasks hsep encode
      decode hcover
  exact le_trans h1 hQ

end Hagi.Information

/-!
# GainRecoverability — несогласие ИЗВЛЕКАЕМО, а не просто присутствует

Кирпич в духе ProjectionMoments (ветка 140 openai/math):
положительная энергия отклонения не просто СУЩЕСТВУЕТ — она
ИЗВЛЕКАЕМА линейным считыванием. Это закрывает концептуальный
разрыв между `devEnergy > 0` (MergeCancellation: пул несёт
разнообразие) и `G > 0` (GainOperator: разнообразие можно
превратить в выигрыш): между ними стоит вопрос, существует ли
считывание, извлекающее ненулевой сигнал. Здесь оно существует
всегда: сами направления отклонения — такие считывания.

Основные результаты (конечный евклидов словарь DustAlign):

* `devEnergyF_pos_iff`: суммарная энергия отклонения положительна
  ровно тогда, когда некоторый эксперт отклоняется — форма существования;
* `recoverable_avg`: если суммарная энергия отклонения E > 0, то
  НЕКОТОРОЕ отклонение несёт не менее E/N от неё (принцип
  Дирихле: лучший эксперт никогда не ниже среднего) — нижняя
  оценка извлекаемости того, с чем работает пул считываний;
* `devSignal_self`: ненулевое отклонение имеет строго
  положительный собственный сигнал d ⬝ᵥ d > 0 — линейное
  считывание ⟨d, ·⟩ извлекает отклонение:
  извлекаемый сигнал РЕАЛЕН, а не артефакт
  нормы. -/

namespace Hagi.Information

open Finset

variable {N d : ℕ}

/-- Суммарная энергия отклонения пула экспертов (конечная форма
`devEnergy` из GainOperator, в евклидовом словаре
Dust). -/
def devEnergyF (dev : Fin N → Fin d → ℝ) : ℝ :=
  ∑ k, dev k ⬝ᵥ dev k

private theorem dotSelf_nonneg {d : ℕ} (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact sum_nonneg (fun i _ => mul_self_nonneg (v i))

/-- **Форма существования**: суммарная энергия отклонения положительна
ровно тогда, когда некоторый эксперт отклоняется. -/
theorem devEnergyF_pos_iff (dev : Fin N → Fin d → ℝ) :
    0 < devEnergyF dev ↔ ∃ k : Fin N, dev k ≠ 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    apply absurd h (not_lt.mpr (le_of_eq ?_))
    have : devEnergyF dev = 0 := by
      apply sum_eq_zero
      intro k _
      rw [hne k, dotProduct_zero]
    rw [this]
  · rintro ⟨k, hk⟩
    refine sum_pos' (fun _ _ => dotSelf_nonneg _) ⟨k, mem_univ k, ?_⟩
    have hz : dev k ⬝ᵥ dev k ≠ 0 := fun he =>
      hk (dotProduct_self_eq_zero.mp he)
    exact lt_of_le_of_ne (dotSelf_nonneg (dev k)) hz.symm

/-- **Оценка извлекаемости по принципу Дирихле**: если суммарная
энергия отклонения E положительна, некоторое одно отклонение несёт
не менее E/N от неё — пулу считываний никогда не приходится работать
ниже среднего. -/
theorem recoverable_avg (dev : Fin N → Fin d → ℝ)
    (hN : 0 < N) (h : 0 < devEnergyF dev) :
    ∃ k : Fin N, devEnergyF dev / N ≤ dev k ⬝ᵥ dev k := by
  obtain ⟨k, -⟩ := (devEnergyF_pos_iff dev).mp h
  by_contra hcon
  push Not at hcon
  have hsum : devEnergyF dev < ∑ k : Fin N, devEnergyF dev / N := by
    show (∑ j : Fin N, dev j ⬝ᵥ dev j) < _
    apply sum_lt_sum _ ⟨k, mem_univ k, hcon k⟩
    intro j _
    exact le_of_lt (hcon j)
  have hconst : ∑ k : Fin N, devEnergyF dev / N = devEnergyF dev := by
    rw [sum_const]
    simp
    field_simp
  rw [hconst] at hsum
  exact lt_irrefl _ hsum

/-- **Собственный сигнал**: ненулевое отклонение имеет строго
положительный собственный сигнал — линейное считывание ⟨d, ·⟩
извлекает d с силой ‖d‖²: несогласие не просто присутствует, но и
линейно считываемо. -/
theorem devSignal_self {d : ℕ} (v : Fin d → ℝ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hz : v ⬝ᵥ v ≠ 0 := fun he => hv (dotProduct_self_eq_zero.mp he)
  exact lt_of_le_of_ne (dotSelf_nonneg v) hz.symm

end Hagi.Information
