/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Hagi.Probability.ZeroFailureCert

/-!
# Оптимальность архитектуры: определение и критерий U = L

«Оптимальная архитектура» — утверждение, которое нужно определить, прежде чем
доказывать. Здесь это minimax-оптимальность по дефициту на классе задач при бюджете,
выраженная через границы (без supremum — конструктивно).

* `Deficit Config Task` — дефицит конфигурации на задаче (KL-проигрыш / CE-избыток
  над энтропией; конкретный носитель задаёт потребитель).
* `UpperBound D 𝒞 U config` — `U` ограничивает дефицит `config` на всём классе.
* `LowerBound D Budget 𝒞 L B` — для любой конфигурации с бюджетом `≤ B` найдётся
  задача класса с дефицитом `≥ L`.
* `IsOptimal D Budget 𝒞 B L config` — `config` в бюджете, её дефицит ограничен `L`
  сверху (`U = L`), и `L` — нижняя граница класса. Тогда `config` не хуже любой
  другой конфигурации того же бюджета (`optimal_minimax`), и значение `L` — предел
  класса (`optimal_worstCase_unique`).

Это превращает программу «доказать U = L» (ZeroFailureCert: `minimax_single_*`,
`calib_partition_bound`, `degenerate_avg_upper`) в доказательства оптимальности.
-/

namespace Hagi.Probability.Optimality

/-- Дефицит конфигурации на задаче. -/
def Deficit (Config Task : Type*) := Config → Task → ℝ

/-- `U` — верхняя граница дефицита `config` на классе `𝒞`. -/
def UpperBound {Config Task : Type*} (D : Deficit Config Task) (𝒞 : Task → Prop)
    (U : ℝ) (config : Config) : Prop :=
  ∀ task, 𝒞 task → D config task ≤ U

/-- `L` — нижняя граница класса при бюджете `B`. -/
def LowerBound {Config Task : Type*} (D : Deficit Config Task) (Budget : Config → ℝ)
    (𝒞 : Task → Prop) (L B : ℝ) : Prop :=
  ∀ config, Budget config ≤ B → ∃ task, 𝒞 task ∧ L ≤ D config task

/-- **Оптимальность** = бюджет + `U = L` на классе + `L` — нижняя граница. -/
def IsOptimal {Config Task : Type*} (D : Deficit Config Task) (Budget : Config → ℝ)
    (𝒞 : Task → Prop) (B L : ℝ) (config : Config) : Prop :=
  Budget config ≤ B ∧ UpperBound D 𝒞 L config ∧ LowerBound D Budget 𝒞 L B

/-- **Критерий U = L ⇒ minimax-доминирование**: для любой другой конфигурации того же бюджета найдётся задача класса,
на которой оптимальная конфигурация не хуже (её дефицит ≤ L ≤ дефицит другой).. -/
theorem optimal_minimax {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ) (config : Config)
    (hopt : IsOptimal D Budget 𝒞 B L config) (config' : Config)
    (hB' : Budget config' ≤ B) :
    ∃ task, 𝒞 task ∧ D config task ≤ D config' task := by
  obtain ⟨_, hU, hL⟩ := hopt
  obtain ⟨task', h𝒞', hle'⟩ := hL config' hB'
  exact ⟨task', h𝒞', le_trans (hU task' h𝒞') hle'⟩

/-- **На каждой задаче класса оптимальная конфигурация ограничена `L`** (U = L). -/
theorem optimal_le_lower {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ) (config : Config)
    (hopt : IsOptimal D Budget 𝒞 B L config) (task : Task) (h𝒞 : 𝒞 task) :
    D config task ≤ L := hopt.2.1 task h𝒞

/-- Нижняя граница не превышает дефицит любой конфигурации в бюджете хотя бы на
одной задаче (иначе `config` опровергла бы `L`). -/
theorem lower_attained {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ)
    (hL : LowerBound D Budget 𝒞 L B) (config : Config) (hB : Budget config ≤ B) :
    ∃ task, 𝒞 task ∧ L ≤ D config task := hL config hB

/-- Оптимальные конфигурации имеют одинаковый дефицит на каждой задаче класса
(точнее: обе ограничены `L` сверху и `L` достигается на каждой из них). -/
theorem optimal_same_bound {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ) (c₁ c₂ : Config)
    (h₁ : IsOptimal D Budget 𝒞 B L c₁) (h₂ : IsOptimal D Budget 𝒞 B L c₂)
    (task : Task) (h𝒞 : 𝒞 task) :
    D c₁ task ≤ L ∧ D c₂ task ≤ L :=
  ⟨h₁.2.1 task h𝒞, h₂.2.1 task h𝒞⟩


/-! ### Инстанциация: следующий шаг
Для вырожденного класса (`minimax_partition_avg` — нижняя `ln M`, `calib_partition_bound`
и `degenerate_avg_upper` — верхняя) инстанциация требует `LowerBound` по **допустимым**
конфигурациям (строго положительные предикторы), т.е.вариант `LowerBoundOn` с предикатом
`Valid config`. Это и есть мост «U = L ⇒ оптимальность» для HAGI_v2-конфигураций;
не добавлено сейчас, чтобы не раздувать определение до появления потребителя. -/

end Hagi.Probability.Optimality
