/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Step.GPM
import Hagi.Optimization.RankGrowth
import Mathlib.Tactic

set_option relaxedAutoImplicit false

/-!
# Continual — канон непрерывного обучения GPM (→)

Одна линия разработки, один канонический модуль. Каждый концепт
описан здесь РОВНО один раз; четыре раздела сохраняют исторические
пространства имён, поэтому каждое полное имя стабильно.

* Точное нулевое забывание GPM: шаг, строки которого ортогональны
  каждому входу старой задачи, оставляет bench-loss старой задачи
  РОВНО инвариантным — математика проектора изложена в
  `Hagi.Step.GPM` (`gpm_zero_forgetting`); здесь только
  связка «точка-к-сумме» бенча и отрицательный результат для наивного шага.
* Накопление по многим задачам (3+ задач): цепочка точной
  инвариантности фаза за фазой даёт нулевое забывание на КАЖДОЙ
  прошлой задаче; ранговая линия ссылается на
  `Hagi.Optimization.rank_orthogonal_growth`.
* Ослабленная проекция (честный компромисс): на АБСТРАКТНОЙ
  проекции `P` (никакая спектральная конструкция не входит в доказательства),
  GPM с усечением ранга ограничивает забывание утечкой хвостовой энергии
  `sigmaTail P x = ‖x − P·x‖`; `P = 1` возвращает точное
  нулевое забывание, `P = 0` неограничен. Условная проекция A-GEM
  при конфликте градиентов. Теорема компромисса:
  забывание И прогресс управляются ОДНИМ И ТЕМ ЖЕ хвостом.
* Выбор гибридного механизма: детерминированный селектор с разбором по
  состоянию (полнота спана, знак конфликта), корректность которого есть
  дизъюнкция гарантий трёх механизмов.

Ограничения (со стороны бенча, не теоремы): `P` строится точным
рациональным Грамом–Шмидтом (`Q = I − Σ u uᵀ/(u·u)`); SVD никогда
не строится (в общем случае иррационально); хвостовой бюджет
сравнивается в КВАДРАТАХ (`sigmaTail²` — сумма квадратов
рациональных чисел, точная арифметика Fraction); правило ранга усечения —
минимальное `k`, при котором `max_old sigmaTail² ≤ ε²`.

Решение по слою: Theory (7) — потребляет `Hagi.Step.GPM` (слой 5)
и ссылается на `Hagi.Optimization.RankGrowth`; режимы бенча
`continual` / `gpm2` / `hybrid-continual` из
`scripts/bench_bridge.py` потребляют этот модуль.
-/

/-! ## Точный мост GPM к бенчу — `Hagi.Theory.ContinualBench` -/

open scoped Matrix

namespace Hagi.Theory.ContinualBench

variable {n K : ℕ}

/-- bench-loss непрерывного обучения на одной задаче: сумма квадратов ошибок
скалярной линейной головы `W` по входам задачи `xs` и
целям `ys` (бенч использует среднее; сумма отличается положительным
множителем, и утверждение инвариантности то же самое). -/
def gpmBenchLoss (W : Matrix (Fin 1) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ)) (ys : Fin K → ℝ) : ℝ :=
  ∑ k, ((W *ᵥ xs k) 0 - ys k) ^ 2

/-- **gpm_bench_bridge**: шаг GPM (каждая строка `ΔW` ортогональна
каждому входу задачи A, `gpmOrth`) оставляет bench-loss
на задаче A РОВНО инвариантной — `gpm_zero_forgetting`, применённая
к каждой точке структуры бенча. Это машинно-проверенное утверждение
за строкой телеметрии бенча `loss_A before/after
GPM phase` с равными Fraction. -/
theorem gpm_bench_bridge (W ΔW : Matrix (Fin 1) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ)) (ys : Fin K → ℝ)
    (horth : Hagi.Step.gpmOrth ΔW xs) :
    gpmBenchLoss (W + ΔW) xs ys = gpmBenchLoss W xs ys := by
  unfold gpmBenchLoss
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Hagi.Step.gpm_zero_forgetting W ΔW xs horth k]

/-- **naive_step_can_forget**: мини-отрицательный результат — без
ортогональности GPM выход на задаче A НЕ сохраняется: явные
`W`, `ΔW` и вход задачи A, где `gpmOrth` не выполняется и выход
головы на старом входе сдвигается (`1 ≠ 0`, проверено машиной).
Наивный путь бенча не даёт гарантии сохранения; его фактическое
забывание измеряется, а не сертифицируется прочь. -/
theorem naive_step_can_forget :
    ∃ (W ΔW : Matrix (Fin 1) (Fin 2) ℝ)
      (xs : Fin 1 → (Fin 2 → ℝ)),
      ¬ Hagi.Step.gpmOrth ΔW xs
        ∧ (W + ΔW) *ᵥ xs 0 ≠ W *ᵥ xs 0 := by
  refine ⟨Matrix.of (fun _ _ => (0 : ℝ)),
    Matrix.of fun _ j => if j = 0 then 1 else 0,
    fun _ j => if j = 0 then 1 else 0, ?_, ?_⟩
  · intro h
    have h0 := h 0 0
    norm_num [dotProduct, Matrix.of_apply] at h0
  · intro h
    have h0 := congrFun h 0
    norm_num [Matrix.add_mulVec, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.sum_univ_two, Pi.add_apply,
      Matrix.zero_apply, Pi.zero_apply] at h0

end Hagi.Theory.ContinualBench

/-! ## Накопление по многим задачам — `Hagi.Theory.ContinualMulti`

Нулевое забывание по всей последовательности задач, сцепленное из
 моста; ранговая линия через `Hagi.Optimization.rank_orthogonal_growth`. -/

open scoped Matrix

namespace Hagi.Theory.ContinualMulti

variable {n K : ℕ}

/-- **gpm_multi_step_invariant**: если шаг `dW t` фазы
`t+1` GPM-ортогонален каждому входу каждой задачи `s ≤ t`
(ортогональность НАКОПЛЕННОМУ спану задач `1..t`), то bench-loss
на каждой прошлой задаче точно инвариантна относительно шага. -/
theorem gpm_multi_step_invariant
    (dW : ℕ → Matrix (Fin 1) (Fin n) ℝ)
    (xs : ℕ → Fin K → (Fin n → ℝ))
    (ys : ℕ → Fin K → ℝ)
    (W : ℕ → Matrix (Fin 1) (Fin n) ℝ)
    (hchain : ∀ t, W (t+1) = W t + dW t)
    (horth : ∀ t s, s ≤ t → Hagi.Step.gpmOrth (dW t) (xs s)) :
    ∀ t s, s ≤ t →
      Hagi.Theory.ContinualBench.gpmBenchLoss (W (t+1)) (xs s) (ys s)
        = Hagi.Theory.ContinualBench.gpmBenchLoss (W t) (xs s) (ys s) := by
  intro t s hs
  rw [hchain t]
  exact Hagi.Theory.ContinualBench.gpm_bench_bridge (W t) (dW t)
    (xs s) (ys s) (horth t s hs)

/-- **gpm_multi_zero_forgetting (основная)**: если шаг каждой фазы
ортогонален всем входам всех прошлых задач (GPM по
накопленному подпространству), то bench-loss задачи `s` в ЛЮБОЙ
более поздний конец фазы `t ≥ s+1` равен значению сразу после фазы `s` —
нулевое забывание по всей последовательности многих задач, сцепленное
из `gpm_zero_forgetting` шаг за шагом (индукция по `t`).
Ранговая линия: накопленный базис Грама–Шмидта растёт на каждую задачу
на число линейно независимых новых направлений —
`Hagi.Optimization.rank_orthogonal_growth` (k новых ортогональных
независимых строк ⇒ ранг растёт ровно на k). -/
theorem gpm_multi_zero_forgetting
    (dW : ℕ → Matrix (Fin 1) (Fin n) ℝ)
    (xs : ℕ → Fin K → (Fin n → ℝ))
    (ys : ℕ → Fin K → ℝ)
    (W : ℕ → Matrix (Fin 1) (Fin n) ℝ)
    (hchain : ∀ t, W (t+1) = W t + dW t)
    (horth : ∀ t s, s ≤ t → Hagi.Step.gpmOrth (dW t) (xs s)) :
    ∀ t s, s < t →
      Hagi.Theory.ContinualBench.gpmBenchLoss (W t) (xs s) (ys s)
        = Hagi.Theory.ContinualBench.gpmBenchLoss (W (s+1)) (xs s)
            (ys s) := by
  intro t
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
      intro s hs
      by_cases h : s = t
      · subst h; rfl
      · have hst : s ≤ t := by omega
        rw [hchain t]
        rw [Hagi.Theory.ContinualBench.gpm_bench_bridge (W t) (dW t)
          (xs s) (ys s) (horth t s hst)]
        exact ih s (by omega)

end Hagi.Theory.ContinualMulti

/-! ## Ослабленная проекция: компромисс rank-trunc / A-Gem — `Hagi.Theory.GPMRelaxed`

Канон см. в заголовке модуля; вырожденный случай точного GPM
и феномен все-HOLD — два лица одного хвоста. -/

open scoped Matrix

namespace Hagi.Theory.GPMRelaxed

variable {m n K : ℕ}

/-- Евклидова норма на `Fin n → ℝ` через `dotProduct`
(невычислимая: `Real.sqrt`; бенч сравнивает КВАДРАТЫ,
которые рациональны). -/
noncomputable def nrm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

/-- Утечка хвостовой энергии проекции `P` на входе `x`:
`sigmaTail P x = ‖x − P·x‖`. При `P = 1` она равна нулю (точный
GPM); при `P = 0` она равна `‖x‖` (без проекции). -/
noncomputable def sigmaTail {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ := nrm (x - P *ᵥ x)

/-- Ослабленная ортогональность GPM: каждая строка шага `ΔW`
ортогональна СПРОЕЦИРОВАННЫМ старым входам `P *ᵥ xs k` (вариант
top-k подпространства `Hagi.Step.gpmOrth`). -/
def gpmOrthP (ΔW : Matrix (Fin m) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ)) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop := ∀ i k, ΔW i ⬝ᵥ (P *ᵥ xs k) = 0

/-- Неравенство Коши–Буняковского для `dotProduct` (паттерн корпуса,
`Hagi/Step/Joint.lean`). -/
theorem cs_abs {n : ℕ} (v w : Fin n → ℝ) :
    |v ⬝ᵥ w| ≤ nrm v * nrm w := by
  have hcauchy : (v ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    have hconv : (∑ i, v i ^ 2) = ∑ i, v i * v i :=
      Finset.sum_congr rfl fun i _ => pow_two (v i)
    have hconv2 : (∑ i, w i ^ 2) = ∑ i, w i * w i :=
      Finset.sum_congr rfl fun i _ => pow_two (w i)
    rw [hconv, hconv2] at h
    exact h
  have hsq : |v ⬝ᵥ w| * |v ⬝ᵥ w| ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    rw [abs_mul_abs_self (v ⬝ᵥ w), ← pow_two (v ⬝ᵥ w)]
    exact hcauchy
  have h4 : Real.sqrt (|v ⬝ᵥ w| * |v ⬝ᵥ w|)
      ≤ Real.sqrt ((v ⬝ᵥ v) * (w ⬝ᵥ w)) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul_self (abs_nonneg (v ⬝ᵥ w))] at h4
  rw [Real.sqrt_mul (by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)] at h4
  exact h4

/-- Чистая линейная алгебра: любой остаток `r ⬝ᵥ x` равен скалярному
произведению с хвостом `x − P·x` с точностью до спроецированной части.
Никакое свойство проекции `P` не используется. -/
theorem dot_split {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (r x : Fin n → ℝ) :
    r ⬝ᵥ x = r ⬝ᵥ (P *ᵥ x) + r ⬝ᵥ (x - P *ᵥ x) := by
  rw [dotProduct_sub]
  ring

/-- **rank_trunc_forgetting_bound**: шаг GPM с усечением ранга
(строки ортогональны спроецированным старым входам,
`gpmOrthP`) меняет отклик на старом входе `xs k` не более
чем на `‖row‖ · sigmaTail` — бюджет забывания есть утечка хвостовой
энергии, а НЕ ноль (честный компромисс: при `P = 1` хвост
исчезает, как и забывание). -/
theorem rank_trunc_forgetting_bound
    (ΔW : Matrix (Fin m) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ)) (P : Matrix (Fin n) (Fin n) ℝ)
    (horth : gpmOrthP ΔW xs P) (i : Fin m) (k : Fin K) :
    |ΔW i ⬝ᵥ xs k| ≤ nrm (ΔW i) * sigmaTail P (xs k) := by
  have hsplit : ΔW i ⬝ᵥ xs k = ΔW i ⬝ᵥ (xs k - P *ᵥ xs k) := by
    have h := dot_split P (ΔW i) (xs k)
    rw [horth i k, zero_add] at h
    exact h
  rw [hsplit]
  exact cs_abs _ _

/-- **rank_trunc_output_bound**: изменение выхода отдельной строки
на старом входе при шаге GPM с усечением ранга ограничено
величиной `‖row‖ · sigmaTail` (матричная форма
`rank_trunc_forgetting_bound`; через `mulVec_eq_dotProduct`). -/
theorem rank_trunc_output_bound
    (W ΔW : Matrix (Fin m) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ)) (P : Matrix (Fin n) (Fin n) ℝ)
    (horth : gpmOrthP ΔW xs P) (i : Fin m) (k : Fin K) :
    |((W + ΔW) *ᵥ xs k) i - (W *ᵥ xs k) i|
      ≤ nrm (ΔW i) * sigmaTail P (xs k) := by
  have hsplit : ((W + ΔW) *ᵥ xs k) i - (W *ᵥ xs k) i
      = ΔW i ⬝ᵥ xs k := by
    rw [Matrix.add_mulVec, Pi.add_apply, Hagi.Step.mulVec_eq_dotProduct,
      Hagi.Step.mulVec_eq_dotProduct]
    ring
  rw [hsplit]
  exact rank_trunc_forgetting_bound ΔW xs P horth i k

/-- **sigmaTail_one_zero**: при полной проекции
`P = 1` утечка хвостовой энергии равна ровно нулю. -/
theorem sigmaTail_one_zero {n : ℕ} (x : Fin n → ℝ) :
    sigmaTail (1 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  unfold sigmaTail nrm
  rw [Matrix.one_mulVec, sub_self]
  simp

/-- **gpm_full_zero**: при полной проекции `P = 1`
ослабленное условие `gpmOrthP` вырождается в точное
`gpmOrth`, так что экземпляр `k = full` семейства усечений
восстанавливает теорию точного нулевого забывания
(`Hagi.Step.gpm_zero_forgetting`). Обобщение строгое:
`rank_trunc_forgetting_bound` при `P = 1` даёт нулевую оценку
через `sigmaTail_one_zero`. -/
theorem gpm_full_zero (ΔW : Matrix (Fin m) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ))
    (horth : gpmOrthP ΔW xs (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Hagi.Step.gpmOrth ΔW xs := by
  intro i k
  have h := horth i k
  rwa [Matrix.one_mulVec] at h

/-- **rank_zero_unbounded**: отрицательный результат для k = 0 —
БЕЗ проекции (P = 0) забывание неограничено: для любого
бюджета `C > 0` найдутся старый вход и строка шага единичной нормы,
дающие изменение отклика ровно `C`. Качественный
отрицательный результат `naive_step_can_forget` — частный случай `C = 1`;
здесь величина произвольна (единичный шаг, масштабированный вход). -/
theorem rank_zero_unbounded (C : ℝ) (hC : 0 < C) :
    ∃ (xs : Fin 1 → (Fin 2 → ℝ)) (ΔW : Matrix (Fin 1) (Fin 2) ℝ),
      gpmOrthP ΔW xs (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ∧ |ΔW 0 ⬝ᵥ xs 0| = C ∧ nrm (ΔW 0) = 1 := by
  refine ⟨fun _ j => if j = 0 then C else 0,
    Matrix.of fun _ j => if j = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro i k
    rw [Matrix.zero_mulVec]
    simp [dotProduct]
  · norm_num [dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    linarith
  · simp [nrm, dotProduct, Matrix.of_apply, Real.sqrt_one]

/-- **agemStep (def)**: условная проекция A-GEM — шаг
СВОБОДЕН, когда текущий градиент не конфликтует
со старым градиентом (`0 ≤ g ⬝ᵥ g_old`; изменение старой loss в первом
порядке `−η·⟨g, g_old⟩ ≤ 0`), а при конфликте ортогонализуется на
`g_old^⊥` (одна итерация Грама–Шмидта). -/
noncomputable def agemStep {n : ℕ} (g g_old : Fin n → ℝ) : Fin n → ℝ :=
  if 0 ≤ g ⬝ᵥ g_old then g
  else g - (g ⬝ᵥ g_old / (g_old ⬝ᵥ g_old)) • g_old

/-- **agem_step_nonneg_interf**: применённое правило A-GEM
ВСЕГДА имеет неотрицательное старое вмешательство в первом порядке: в
свободной ветке — по гипотезе, в ветке конфликта — ровно ноль
(ортогонализовано). Вместе с чтением свободной ветки это
гарантия условной проекции: вмешательство никогда не
положительно в первом порядке. -/
theorem agem_step_nonneg_interf {n : ℕ} (g g_old : Fin n → ℝ)
    (hne : g_old ⬝ᵥ g_old ≠ 0) :
    0 ≤ agemStep g g_old ⬝ᵥ g_old := by
  unfold agemStep
  split
  · assumption
  · rename_i hneg
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    linarith

/-- **gpm_tradeoff**: честный компромисс — при ОДНОЙ
гипотезе ослабленной ортогональности (строки ортогональны
спроецированным старым входам и спроецированному новому входу) ОБЕ
стороны компромисса непрерывного обучения управляются ОДНИМ И ТЕМ ЖЕ
механизмом хвоста: забывание на каждом старом входе И прогресс на
новом входе каждые не превосходят `‖row‖ · sigmaTail` на
соответствующем входе. Уменьшение хвоста (больший ранг усечения)
уменьшает забывание, но настолько же уменьшает допустимый прогресс;
компромисс ε² точный, а не асимптотический. -/
theorem gpm_tradeoff (ΔW : Matrix (Fin m) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ)) (P : Matrix (Fin n) (Fin n) ℝ)
    (x_new : Fin n → ℝ) (i : Fin m)
    (horth : gpmOrthP ΔW xs P)
    (hnew : ΔW i ⬝ᵥ (P *ᵥ x_new) = 0) :
    (∀ k : Fin K, |ΔW i ⬝ᵥ xs k| ≤ nrm (ΔW i) * sigmaTail P (xs k))
      ∧ |ΔW i ⬝ᵥ x_new| ≤ nrm (ΔW i) * sigmaTail P x_new := by
  constructor
  · intro k
    exact rank_trunc_forgetting_bound ΔW xs P horth i k
  · have hsplit : ΔW i ⬝ᵥ x_new = ΔW i ⬝ᵥ (x_new - P *ᵥ x_new) := by
      have h := dot_split P (ΔW i) x_new
      rw [hnew, zero_add] at h
      exact h
    rw [hsplit]
    exact cs_abs _ _

/-- **gpm_hold_when_covered**: машинно-проверенная форма
феномена все-HOLD — когда проекция покрывает
новый вход (`sigmaTail P x_new = 0`, спан достиг новых
направлений), ЛЮБОЙ допустимый шаг имеет на нём ровно нулевой прогресс:
ни один шаг не является одновременно допустимым и полезным, поэтому метод
пребывает в HOLD. Нулевое забывание при полном покрытии и нулевой прогресс
при покрытии нового входа — два лица одного хвоста. -/
theorem gpm_hold_when_covered (ΔW : Matrix (Fin m) (Fin n) ℝ)
    (xs : Fin K → (Fin n → ℝ)) (P : Matrix (Fin n) (Fin n) ℝ)
    (x_new : Fin n → ℝ) (i : Fin m)
    (horth : gpmOrthP ΔW xs P)
    (hnew : ΔW i ⬝ᵥ (P *ᵥ x_new) = 0)
    (hcover : sigmaTail P x_new = 0) :
    ΔW i ⬝ᵥ x_new = 0 := by
  have hbound := (gpm_tradeoff ΔW xs P x_new i horth hnew).2
  rw [hcover, mul_zero] at hbound
  exact le_antisymm (abs_le.mp hbound).2 (abs_le.mp hbound).1

end Hagi.Theory.GPMRelaxed

/-! ## Выбор гибридного механизма — `Hagi.Theory.HybridContinual`

Детерминированный выбор среди трёх механизмов (full-GPM /
свободный A-GEM / rank-trunc); каждая ветка сохраняет гарантию ИМЕННО
этого механизма — см. раздел выше. -/

namespace Hagi.Theory.HybridContinual

open scoped Matrix
open Hagi.Theory.GPMRelaxed

/-- Три механизма непрерывного обучения таблицы решений:
full-GPM (точная проекция, нулевое забывание), свободный шаг A-GEM
(без конфликта), ослабленный GPM с усечением ранга (поточечная оценка
забывания). -/
inductive HybridMech : Type
  | fullGPM | agemFree | rankTrunc

/-- **hybridSelect (def)**: детерминированный пошаговый
селектор механизмов по двум ИЗМЕРЕННЫМ предикатам
таблицы решений — полнота спана (`spanFree = rank(span A ∪ B) <
dim`, точный рациональный факт Грама–Шмидта) и знак конфликта
`⟨g, g_old⟩`. Никакой случайности, никаких порогов, кроме самих измеренных
чисел. -/
noncomputable def hybridSelect {n : ℕ} (spanFree : Bool)
    (g g_old : Fin n → ℝ) : HybridMech :=
  if spanFree then HybridMech.fullGPM
  else if 0 ≤ g ⬝ᵥ g_old then HybridMech.agemFree
  else HybridMech.rankTrunc

/-- **hybridStep (def)**: направление шага каждого
механизма. `P` — ортогональный проектор на соответствующее старое
подпространство (полный спан старой задачи для full-GPM, сохранённые
направления top-k для rank-trunc); свободная ветка A-GEM берёт
сырой градиент. -/
noncomputable def hybridStep {n : ℕ} (m : HybridMech)
    (g _g_old : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → ℝ :=
  match m with
  | HybridMech.fullGPM => g - P *ᵥ g
  | HybridMech.agemFree => g
  | HybridMech.rankTrunc => g - P *ᵥ g

/-- **proj_compl_orth**: для ортогонального проектора
(`P² = P`, `Pᵀ = P`) направление, спроецированное на дополнение,
ровно ортогонально спроецированному подпространству. Это единое
вычисление питает и ветку full-GPM (точное нулевое
вмешательство с каждым старым входом в спане), и гипотезу
`gpmOrthP` ветки rank-trunc. -/
theorem proj_compl_orth {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P * P = P) (hPs : Pᵀ = P) (g v : Fin n → ℝ) :
    (g - P *ᵥ g) ⬝ᵥ (P *ᵥ v) = 0 := by
  have hgl : (g - P *ᵥ g) ⬝ᵥ (P *ᵥ v)
      = g ⬝ᵥ (P *ᵥ v) - (P *ᵥ g) ⬝ᵥ (P *ᵥ v) := by
    rw [sub_dotProduct]
  have hR : (P *ᵥ g) ⬝ᵥ (P *ᵥ v) = g ⬝ᵥ (P *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hPs, hP]
  rw [hgl, hR, sub_self]

/-- **hybrid_step_sound (основная)**: выбор механизма
непрерывного обучения по измеренному состоянию шага сохраняет гарантию
ВЫБРАННОЙ ветки — дизъюнкцию трёх
механизмов без ослабления. В ветке full-GPM шаг
ровно ортогонален каждому старому входу спроецированного спана
(нулевое забывание, лицо `gpm_zero_forgetting`); в свободной
ветке A-GEM старое вмешательство в первом порядке неотрицательно
(свободный случай `agem_step_nonneg_interf`); в ветке rank-trunc
выполняется поточечная оценка забывания
`rank_trunc_forgetting_bound` (на экземпляре однострочной
матрицы шага, чья гипотеза `gpmOrthP` есть `proj_compl_orth`).
Доказательство — чистый разбор случаев по состоянию. -/
theorem hybrid_step_sound {n : ℕ} (g g_old : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P * P = P) (hPs : Pᵀ = P) (spanFree : Bool) :
    match hybridSelect spanFree g g_old with
    | HybridMech.fullGPM =>
        ∀ x : Fin n → ℝ, x = P *ᵥ x →
          hybridStep HybridMech.fullGPM g g_old P ⬝ᵥ x = 0
    | HybridMech.agemFree =>
        0 ≤ hybridStep HybridMech.agemFree g g_old P ⬝ᵥ g_old
    | HybridMech.rankTrunc =>
        ∀ x : Fin n → ℝ,
          |hybridStep HybridMech.rankTrunc g g_old P ⬝ᵥ x|
            ≤ nrm (g - P *ᵥ g) * sigmaTail P x := by
  unfold hybridSelect
  cases spanFree with
  | true =>
    simp only [ite_true]
    intro x hx
    show (g - P *ᵥ g) ⬝ᵥ x = 0
    rw [hx]
    exact proj_compl_orth P hP hPs g x
  | false =>
    by_cases hdot : 0 ≤ g ⬝ᵥ g_old
    · simp only [ite_eq_left hdot]
      exact hdot
    · simp only [ite_eq_right hdot]
      intro x
      have horth : (g - P *ᵥ g) ⬝ᵥ (P *ᵥ x) = 0 :=
        proj_compl_orth P hP hPs g x
      have hgpmOrthP : gpmOrthP
          (Matrix.of fun _ : Fin 1 => (g - P *ᵥ g) :
             Matrix (Fin 1) (Fin n) ℝ)
          (fun _ : Fin 1 => x) P := by
        intro i k
        exact horth
      have hbound := rank_trunc_forgetting_bound
        (Matrix.of fun _ : Fin 1 => (g - P *ᵥ g) :
           Matrix (Fin 1) (Fin n) ℝ) (fun _ : Fin 1 => x) P
        hgpmOrthP 0 0
      show |hybridStep HybridMech.rankTrunc g g_old P ⬝ᵥ x|
          ≤ nrm (g - P *ᵥ g) * sigmaTail P x
      simpa [hybridStep, Matrix.of_apply, dotProduct, nrm] using hbound

end Hagi.Theory.HybridContinual
