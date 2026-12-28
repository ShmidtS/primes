/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.EmpiricalBernstein
import Hagi.Math.Foundations.Recurrence

/-!
# PairedGain — сертифицированный гейт парного выигрыша адаптера

`paired_gain(before, after)` (selfdev/unified.py): `gain = mean(before − after)`,
нижняя граница `gain − 2.4·SE`, приём при `lower > ADAPTER_MIN_GAIN = 0.005`
на не более чем `ADAPTER_VAL_WINDOWS = 4096` окнах.

* `diffX` — парная разность CE «до − после» как приращение;
* `diffX_sum` — сумма по выборке равна сумме разностей;
* `admit_false_le` — если истинный выигрыш нулевой (`∑ q·D = 0`), разности
  ограничены `b` и имеют дисперсию ≤ `sig`, то с вероятностью ≥ `1 − α` гейт
  НЕ принимает: EB-радиус `radius` заменяет эвристику `2.4·SE`.

Правило кода `2.4·SE` — асимптотическая нормальная аппроксимация;
`radius` даёт конечную выборку гарантию при любом `n`.

* `centX`, `centX_sum` — центрированная разность `D − μ`, `μ = ∑ q·D`;
* `admit_false_le_shifted` — общий случай: истинный выигрыш `μ ≤ g₀` ⇒ приём
  с вероятностью ≤ `α` (гейт `FIBER_MIN_GAIN = 0.01` и адаптерный `0.005`);
* `radius_anti`, `radius_quarter_add`, `radius_quarter_sqrt` — радиус убывает
  по `n`: при `n → 4n` аддитивный член меньше в 4, корневой — в 2 раза;
* `admit_false_union_le` — union bound по раундам ремонта: за `m` раундов
  вероятность хоть одного ложного приёма ≤ `m·α` (код: `paired_margin_eb`
  с `n_states` в `_repair_forgetting`);
* `clip`, `clip_abs_le`, `clip_sub_abs_le_tail`, `mean_clip_bias_le` —
  клиппинг разностей до `c` сужает диапазон `b` (радиус меньше), а смещение
  среднего не превышает среднего хвоста `(|d| − c)₊`;
* `n_suffices` — достаточное число окон: `2σ̂²L/n ≤ (g − g₀ − 2bL/n)²` и
  `2bL/n ≤ g − g₀` дают `radius ≤ g − g₀` — выигрыш `g` проходит гейт;
* `max_gain_le` — winner's curse ограничен: если каждый кандидат в своём
  радиусе (`gain k ≤ μ k + r k`), то `max gain ≤ max μ + max r` — выбор
  максимума не добавляет фактора (совместно с union bound по `K`);
* `short_domain_radius_ge` — цена независимости: при `k ≤ n < 256·k` окно
  `n/k < 256` и радиус не меньше, чем у полной сетки (`radius_anti`);
* `radius_eventually_le` — радиус → 0: при `n ≥ N(ε)` радиус ≤ ε, любой
  фиксированный выигрыш сертификатуем на длинном домене;
* `radiusT sig b α t = √(2σL)·t + 2bL·t²` — радиус в `t = 1/√n`, строго
  возрастает (`radiusT_strict_mono`); `radius_eq_radiusT` — связь;
* `radius_le_iff_root` — точный порог: если `radiusT t* = ε`, то
  `radius(n) ≤ ε ↔ 1/√n ≤ t*` (корень квадратного уравнения, заменяет
  достаточную оценку `N(ε)` из proposal 20 необходимой и достаточной);
* `rootT sig b α ε = (−√(2σL) + √(2σL + 8bLε))/(4bL)` — замкнутая форма
  корня (`rootT_is_root`, `rootT_nonneg`);
* `radius_le_iff_ge_root` — `radius(n) ≤ ε ↔ 1/√n ≤ rootT`: точный порог
  числа окон `n* = ⌈1/rootT²⌉`;
* `prodPq_union_le_sum` — union bound с индивидуальными бюджетами `∑ α r`;
* `delta_budget_scaled` — `δ₀/M` на каждую из `M` проверок на одном holdout
  даёт совокупно `≤ δ₀` (PROPOSAL 21: масштабировать `delta` по числу
  проверок на текущем holdout);
* `radius_delta_cost_le` — цена масштабирования: уровень `α/M` вместо `α`
  увеличивает радиус не более чем на `√(2σ·log M/n) + 2b·log M/n`
  (логарифмическая цена union bound по траектории).
* `radius_mono` — EB-радиус монотонен по `sig` и `b`: выборочные `max|d|`, `var(d)` занижают радиус относительно априорных.
-/

namespace Hagi.Probability.PairedGain
open Hagi.Probability
variable {V : Type} [Fintype V] [Nonempty V]

open Classical in
/-- Гейт адаптера: принять, если нижняя граница парного выигрыша выше `g₀`. -/
def admit (gain r g₀ : ℝ) : Prop := gain - r > g₀
/-- EB-радиус для `n` парных разностей с диапазоном `b` и дисперсией `sig`. -/
noncomputable def radius (sig b n α : ℝ) : ℝ :=
  Real.sqrt (2 * sig * Real.log (2 / α) / n) + 2 * b * Real.log (2 / α) / n
/-- Приращение на шаге `t+1` — парная разность CE «до − после» на окне. -/
def diffX (D : V → ℝ) : ∀ t, (Fin t → V) → ℝ
  | 0, _ => 0
  | t+1, p => D (p (Fin.last t))
omit [Fintype V] [Nonempty V] in
/-- Сумма парных разностей по выборке — то, что измеряет гейт. -/
theorem diffX_sum (D : V → ℝ) (n : ℕ) (ω : Fin n → V) :
    azumaSum (diffX D) n ω = ∑ i, D (ω i) := by
  induction n with
  | zero => simp [azumaSum]
  | succ k ih =>
    rw [azumaSum, ih]
    simp only [diffX]
    rw [Fin.sum_univ_castSucc]
/-- Гейт адаптера с EB-границей: при нулевой гипотезе (средняя разность 0)
вероятность ложного приёма не выше `α`. -/
theorem admit_false_le (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ v, |D v| ≤ b)
    (sig : ℝ) (hsig : 0 < sig) (hmean : ∑ v, q v * D v = 0)
    (hvar : ∑ v, q v * D v ^ 2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (g₀ : ℝ) (hg₀ : 0 ≤ g₀) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ¬ ((∑ i, D (ω i)) / n - radius sig b n α > g₀)) ≥ 1 - α := by
  have hXb : ∀ t pref, |diffX D t pref| ≤ b := by
    intro t pref
    match t, pref with
    | 0, _ => simp [diffX]; exact hb
    | k+1, p => simp [diffX, hbnd]
  have hXm : ∀ t pref, ∑ v, q v * diffX D (t+1) (Fin.snoc pref v) = 0 := by
    intro t pref; simp [diffX, Fin.snoc_last, hmean]
  have hXv : ∀ t pref, ∑ v, q v * diffX D (t+1) (Fin.snoc pref v) ^ 2 ≤ sig := by
    intro t pref; simp [diffX, Fin.snoc_last, hvar]
  have h := empirical_bernstein_mean_bound q hq0 hq1 (diffX D) b hb hXb sig hsig hXm hXv n hn α hα hα2
  simp only [diffX_sum, radius] at h ⊢
  have hmono := prodPq_mono (fun _ : Fin n => q) (fun i => ⟨fun v => hq0 v, hq1⟩)
    (fun ω => |(∑ i, D (ω i)) / n| < radius sig b n α)
    (fun ω => ¬ ((∑ i, D (ω i)) / n - radius sig b n α > g₀)) (by
      intro ω habs hgt
      have hle := (abs_lt.1 habs).2
      linarith)
  exact h.trans hmono

/-- Центрированная парная разность: `D − μ`, `μ = ∑ q·D`. -/
def centX (q : V → ℝ) (D : V → ℝ) : ∀ t, (Fin t → V) → ℝ
  | 0, _ => 0
  | t+1, p => D (p (Fin.last t)) - ∑ v, q v * D v
theorem centX_sum (q : V → ℝ) (D : V → ℝ) (n : ℕ) (ω : Fin n → V) :
    azumaSum (centX q D) n ω = (∑ i, D (ω i)) - n * ∑ v, q v * D v := by
  induction n with
  | zero => simp [azumaSum]
  | succ k ih =>
    rw [azumaSum, ih]
    simp only [centX]
    rw [Fin.sum_univ_castSucc]
    push_cast
    ring
/-- Общий гейт: истинный выигрыш ≤ `g₀` ⇒ приём (среднее − радиус > `g₀`) с вероятностью ≤ `α`. -/
theorem admit_false_le_shifted (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ v, |D v - ∑ v', q v' * D v'| ≤ b)
    (sig : ℝ) (hsig : 0 < sig) (hvar : ∑ v, q v * (D v - ∑ v', q v' * D v')^2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (g₀ : ℝ)
    (hμ : ∑ v, q v * D v ≤ g₀) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ¬ ((∑ i, D (ω i)) / n - radius sig b n α > g₀)) ≥ 1 - α := by
  have hXb : ∀ t pref, |centX q D t pref| ≤ b := by
    intro t pref
    match t, pref with
    | 0, _ => simp [centX]; exact hb
    | k+1, p => simp [centX, hbnd]
  have hXm : ∀ t pref, ∑ v, q v * centX q D (t+1) (Fin.snoc pref v) = 0 := by
    intro t pref
    simp only [centX, Fin.snoc_last, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hq1, one_mul, sub_self]
  have hXv : ∀ t pref, ∑ v, q v * centX q D (t+1) (Fin.snoc pref v) ^ 2 ≤ sig := by
    intro t pref; simp only [centX, Fin.snoc_last]; exact hvar
  have h := empirical_bernstein_mean_bound q hq0 hq1 (centX q D) b hb hXb sig hsig hXm hXv n hn α hα hα2
  simp only [centX_sum, radius] at h ⊢
  have hmono := prodPq_mono (fun _ : Fin n => q) (fun i => ⟨fun v => hq0 v, hq1⟩)
    (fun ω => |((∑ i, D (ω i)) - n * ∑ v, q v * D v) / n| <
      Real.sqrt (2 * sig * Real.log (2 / α) / n) + 2 * b * Real.log (2 / α) / n)
    (fun ω => ¬ ((∑ i, D (ω i)) / n - (Real.sqrt (2 * sig * Real.log (2 / α) / n) +
      2 * b * Real.log (2 / α) / n) > g₀)) (by
      intro ω habs hgt
      have hle := (abs_lt.1 habs).2
      have hdiv : ((∑ i, D (ω i)) - n * ∑ v, q v * D v) / n = (∑ i, D (ω i)) / n - ∑ v, q v * D v := by
        field_simp
      rw [hdiv] at hle
      linarith [hμ])
  exact h.trans hmono

/-- EB-радиус убывает по `n`: больше окон — уже граница. -/
theorem radius_anti (sig b α : ℝ) (hα : 0 < α) (hα2 : α < 1) (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (hsig : 0 ≤ sig) (hb : 0 ≤ b) :
    radius sig b m α ≤ radius sig b n α := by
  have hL : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith [hα2])
  unfold radius
  gcongr <;> omega
/-- При `m = 4n` аддитивный член меньше в 4 раза, корневой — в 2. -/
theorem radius_quarter_add (b α : ℝ) (n : ℕ) (hn : 0 < n) :
    2 * b * Real.log (2 / α) / (4 * n) = (2 * b * Real.log (2 / α) / n) / 4 := by
  field_simp
theorem radius_quarter_sqrt (sig α : ℝ) (hsig : 0 ≤ sig) (hα : 0 < α) (hα2 : α < 1)
    (n : ℕ) (hn : 0 < n) :
    Real.sqrt (2 * sig * Real.log (2 / α) / (4 * n)) = Real.sqrt (2 * sig * Real.log (2 / α) / n) / 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (((4:ℝ)) * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (show 0 ≤ (4:ℝ) by norm_num)]; norm_num
  have hL : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have hnn : 0 ≤ 2 * sig * Real.log (2 / α) := by positivity
  push_cast
  rw [Real.sqrt_div hnn, Real.sqrt_div hnn, hsqrt, div_div, mul_comm (Real.sqrt (n : ℝ)) ((2:ℝ))]

variable {n : ℕ}
open Finset
open Classical in
/-- Оценка объединения по раундам починки: каждый раунд `r < m` проверяет
свою парную выборку `ω` с EB-радиусом на уровне `α`; вероятность, что
ХОТЯ БЫ один раунд ложно допускает, не превосходит `m·α`. (В коде
paired_margin_eb делает то же через α/n_states, передавая n_states.) -/
theorem admit_false_union_le {n : ℕ} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (α : ℝ) (m : ℕ) (A : Fin m → (Fin n → V) → Prop)
    (hA : ∀ r : Fin m, prodPq (fun _ : Fin n => q) (A r) ≤ α) :
    prodPq (fun _ : Fin n => q) (fun ω => ∃ r, A r ω) ≤ m * α := by
  classical
  have hu := prodPq_union_finset (fun _ : Fin n => q) (fun i => ⟨fun v => hq0 v, hq1⟩) univ A
  have heq : prodPq (fun _ : Fin n => q) (fun ω => ∃ r, A r ω)
      = prodPq (fun _ : Fin n => q) (fun ω => ∃ i ∈ univ, A i ω) :=
    prodPq_iff _ _ _ (fun ω => ⟨fun ⟨r, hr⟩ => ⟨r, Finset.mem_univ r, hr⟩,
      fun ⟨r, _, hr⟩ => ⟨r, hr⟩⟩)
  rw [heq]
  calc prodPq (fun _ : Fin n => q) (fun ω => ∃ i ∈ univ, A i ω)
      ≤ ∑ r : Fin m, prodPq (fun _ : Fin n => q) (A r) := by
        convert hu using 1 <;> congr 1 <;> exact Subsingleton.elim _ _
    _ ≤ ∑ _r : Fin m, α := Finset.sum_le_sum fun r _ => hA r
    _ = m * α := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]

/-- Клиппинг разности в `[-c, c]`. -/
noncomputable def clip (c x : ℝ) : ℝ := max (-c) (min c x)
theorem clip_abs_le (c x : ℝ) (hc : 0 ≤ c) : |clip c x| ≤ c := by
  unfold clip
  rw [abs_le]
  exact ⟨by linarith [le_max_left (-c) (min c x)], max_le (by linarith) (min_le_left _ _)⟩
/-- Клиппинг меняет `x` только за пределами `[-c, c]`, на расстояние ≤ хвост. -/
theorem clip_sub_abs_le_tail (c x : ℝ) (hc : 0 ≤ c) : |clip c x - x| ≤ max 0 (|x| - c) := by
  unfold clip
  rcases lt_or_ge x (-c) with hx | hx
  · have hxc : x ≤ c := by linarith
    rw [min_eq_right hxc, max_eq_left hx.le]
    rw [abs_of_pos (by linarith [hx]), abs_of_neg (by linarith [hx])]
    have hpos : 0 < -x - c := by linarith [hx]
    rw [max_eq_right hpos.le]
    linarith
  · rcases le_or_gt x c with hxc | hxc
    · rw [min_eq_right hxc, max_eq_right hx]
      simp
    · rw [min_eq_left hxc.le, show max (-c) c = c from max_eq_right (by linarith [hc])]
      rw [abs_of_neg (sub_neg.2 hxc), abs_of_pos (by linarith [hxc, hc])]
      rw [max_eq_right (sub_nonneg.2 hxc.le)]
      linarith
/-- Смещение среднего от клиппинга ≤ средний хвост `(|d_i| − c)₊`. -/
theorem mean_clip_bias_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (d : Fin n → ℝ) :
    |(∑ i, d i) / n - (∑ i, clip c (d i)) / n| ≤ (∑ i, max 0 (|d i| - c)) / n := by
  have h : ∀ i, |clip c (d i) - d i| ≤ max 0 (|d i| - c) := fun i => clip_sub_abs_le_tail c (d i) hc
  have hs : |(∑ i, d i) - (∑ i, clip c (d i))| ≤ ∑ i, max 0 (|d i| - c) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (d i - clip c (d i))| ≤ ∑ i, |d i - clip c (d i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |clip c (d i) - d i| := Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      _ ≤ ∑ i, max 0 (|d i| - c) := Finset.sum_le_sum fun i _ => h i
  by_cases hn : n = 0
  · simp [hn]
  · have hnpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [show (∑ i, d i) / (n:ℝ) - (∑ i, clip c (d i)) / (n:ℝ)
        = ((∑ i, d i) - (∑ i, clip c (d i))) / (n:ℝ) by ring, abs_div, abs_of_pos hnpos]
    exact div_le_div_of_nonneg_right hs hnpos.le

/-- Достаточное число окон: если наблюдаемый выигрыш `g` и `n` таковы, что
радиус ≤ `g − g₀`, гейт (`mean − r > g₀`) срабатывает. -/
theorem n_suffices (sig b α g g₀ : ℝ) (hα : 0 < α) (hα2 : α < 1) (_hsig : 0 ≤ sig)
    (_hb : 0 ≤ b) (_hg : 0 < g - g₀) (n : ℕ) (_hn : 0 < n)
    (hsq : 2 * sig * Real.log (2 / α) / n ≤ (g - g₀ - 2 * b * Real.log (2 / α) / n) ^ 2)
    (hadd : 2 * b * Real.log (2 / α) / n ≤ g - g₀) :
    radius sig b n α ≤ g - g₀ := by
  have hL : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith [hα2])
  unfold radius
  have hsqrt : Real.sqrt (2 * sig * Real.log (2 / α) / n) ≤ g - g₀ - 2 * b * Real.log (2 / α) / n := by
    exact Real.sqrt_le_iff.2
      ⟨by linarith [hadd], hsq⟩
  linarith

/-- Проклятие победителя в ограниченной форме: если выигрыш каждого
кандидата отстоит от истинного не дальше своего радиуса
(`gain k ≤ μ k + r k`), выбранный максимум отстоит от лучшего истинного
не дальше худшего радиуса: `max gain ≤ max μ + max r`. Отбор без лишнего множителя. -/
theorem max_gain_le (S : Finset ℕ) (hS : S.Nonempty) (gain μ r : ℕ → ℝ)
    (hE : ∀ k ∈ S, gain k ≤ μ k + r k) :
    (S.image gain).max' (image_nonempty.2 hS) ≤
      (S.image μ).max' (image_nonempty.2 hS) + (S.image r).max' (image_nonempty.2 hS) := by
  apply Finset.max'_le
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  have h1 : μ k ≤ (S.image μ).max' (image_nonempty.2 hS) :=
    le_max' _ _ (Finset.mem_image.2 ⟨k, hk, rfl⟩)
  have h2 : r k ≤ (S.image r).max' (image_nonempty.2 hS) :=
    le_max' _ _ (Finset.mem_image.2 ⟨k, hk, rfl⟩)
  linarith [hE k hk]

/-- Цена независимости на коротком домене: при `n < 256·k` сетка из
`windows_exist` берёт `m = n/k < 256` окон, и EB-радиус не меньше, чем у
полной сетки из 256 окон. -/
theorem short_domain_radius_ge (sig b α : ℝ) (hα : 0 < α) (hα2 : α < 1)
    (hsig : 0 ≤ sig) (hb : 0 ≤ b) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (h : n < 256 * k) :
    radius sig b 256 α ≤ radius sig b ((n / k : ℕ) : ℝ) α := by
  have hlt : n / k < 256 := (Nat.div_lt_iff_lt_mul (by omega)).2 h
  have hpos : 0 < n / k := Nat.div_pos hkn hk
  exact radius_anti sig b α hα hα2 (n / k) 256 hpos (by omega) hsig hb

/-- Радиус EB сколь угодно мал на длинном домене: при `n ≥ N(ε)` радиус ≤ ε
(`N = max(⌈8σL/ε²⌉+1, ⌈4bL/ε⌉+1)`, `L = log(2/α)`) — любой фиксированный
выигрыш `g − g₀ > ε` сертификатуем на достаточно длинном домене (`n_suffices`). -/
theorem radius_eventually_le (sig b α ε : ℝ) (hα : 0 < α) (hα2 : α < 1) (_hsig : 0 ≤ sig)
    (_hb : 0 ≤ b) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → radius sig b n α ≤ ε := by
  have hL : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith [hα2])
  set L := Real.log (2 / α) with hLdef
  have hε2 : 0 < ε ^ 2 / 4 := by positivity
  have hεh : 0 < ε / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, (0:ℝ) < N₁ ∧ 2 * sig * L ≤ ε ^ 2 / 4 * N₁ := by
    refine ⟨Nat.ceil (2 * sig * L / (ε ^ 2 / 4)) + 1, by positivity, ?_⟩
    have hc := Nat.le_ceil (2 * sig * L / (ε ^ 2 / 4))
    have hcR : (2 * sig * L / (ε ^ 2 / 4) : ℝ) ≤ Nat.ceil (2 * sig * L / (ε ^ 2 / 4)) := by exact_mod_cast hc
    rw [div_le_iff₀ hε2] at hcR
    push_cast
    nlinarith
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, (0:ℝ) < N₂ ∧ 2 * b * L ≤ ε / 2 * N₂ := by
    refine ⟨Nat.ceil (2 * b * L / (ε / 2)) + 1, by positivity, ?_⟩
    have hc := Nat.le_ceil (2 * b * L / (ε / 2))
    have hcR : (2 * b * L / (ε / 2) : ℝ) ≤ Nat.ceil (2 * b * L / (ε / 2)) := by exact_mod_cast hc
    rw [div_le_iff₀ hεh] at hcR
    push_cast
    nlinarith
  refine ⟨max N₁ N₂, fun n hn _ => ?_⟩
  have hnR : (0:ℝ) < n := by positivity
  have hmax1 : (N₁ : ℝ) ≤ n := by exact_mod_cast (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hmax2 : (N₂ : ℝ) ≤ n := by exact_mod_cast (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h1 : 2 * sig * L / n ≤ ε ^ 2 / 4 := by
    rw [div_le_iff₀ hnR]
    calc 2 * sig * L ≤ ε ^ 2 / 4 * N₁ := hN₁.2
      _ ≤ ε ^ 2 / 4 * n := by nlinarith [hε2]
  have h2 : 2 * b * L / n ≤ ε / 2 := by
    rw [div_le_iff₀ hnR]
    calc 2 * b * L ≤ ε / 2 * N₂ := hN₂.2
      _ ≤ ε / 2 * n := by nlinarith [hεh]
  show Real.sqrt (2 * sig * L / (n:ℝ)) + 2 * b * L / (n:ℝ) ≤ ε
  have hsq : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
  have hsqrt : Real.sqrt (2 * sig * L / (n:ℝ)) ≤ ε / 2 := by
    have h := Real.sqrt_le_sqrt (show 2 * sig * L / (n:ℝ) ≤ (ε / 2) ^ 2 by rw [hsq]; exact h1)
    rw [Real.sqrt_sq (by linarith)] at h
    exact h
  linarith

/-- Радиус в переменной `t = 1/√n`: `A·t + B·t²`, строго возрастает по `t ≥ 0`. -/
noncomputable def radiusT (sig b α t : ℝ) : ℝ :=
  Real.sqrt (2 * sig * Real.log (2 / α)) * t + 2 * b * Real.log (2 / α) * t ^ 2
theorem radiusT_strict_mono (sig b α : ℝ) (hα : 0 < α) (hα2 : α < 1) (hsig : 0 < sig) (hb : 0 ≤ b)
    (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h : t₁ < t₂) : radiusT sig b α t₁ < radiusT sig b α t₂ := by
  have hL : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith [hα2])
  unfold radiusT
  have hA : 0 < Real.sqrt (2 * sig * Real.log (2 / α)) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 ≤ 2 * b * Real.log (2 / α) := by positivity
  have h1 : Real.sqrt (2 * sig * Real.log (2 / α)) * t₁ < Real.sqrt (2 * sig * Real.log (2 / α)) * t₂ := mul_lt_mul_of_pos_left h hA
  have h2 : 2 * b * Real.log (2 / α) * t₁ ^ 2 ≤ 2 * b * Real.log (2 / α) * t₂ ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hB
    nlinarith
  linarith
/-- Радиус как функция `n` — это `radiusT` в `t = 1/√n`. -/
theorem radius_eq_radiusT (sig b α : ℝ) (hα : 0 < α) (hα2 : α < 1) (hsig : 0 ≤ sig)
    (n : ℕ) (hn : 0 < n) :
    radius sig b n α = radiusT sig b α (1 / Real.sqrt n) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  have hA : (0:ℝ) ≤ 2 * sig * Real.log (2 / α) := mul_nonneg (by linarith) hL.le
  unfold radius radiusT
  rw [Real.sqrt_div hA ↑n]
  rw [div_pow, one_pow, Real.sq_sqrt hnR.le]
  ring
/-- Точный порог: если `t*` — корень `radiusT t* = ε`, то `radius(n) ≤ ε ⇔ 1/√n ≤ t*`. -/
theorem radius_le_iff_root (sig b α ε : ℝ) (hα : 0 < α) (hα2 : α < 1) (hsig : 0 < sig) (hb : 0 ≤ b)
    (tstar : ℝ) (ht0 : 0 ≤ tstar) (hroot : radiusT sig b α tstar = ε) (n : ℕ) (hn : 0 < n) :
    radius sig b n α ≤ ε ↔ 1 / Real.sqrt n ≤ tstar := by
  rw [radius_eq_radiusT sig b α hα hα2 hsig.le n hn]
  constructor
  · intro h
    by_contra hcon
    have hlt : tstar < 1 / Real.sqrt n := lt_of_not_ge hcon
    have := radiusT_strict_mono sig b α hα hα2 hsig hb tstar (1 / Real.sqrt n) ht0 hlt
    linarith
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · have h0 : (0:ℝ) ≤ 1 / Real.sqrt n := by positivity
      have := radiusT_strict_mono sig b α hα hα2 hsig hb (1 / Real.sqrt n) tstar h0 hlt
      linarith
    · rw [heq, hroot]

/-- Замкнутая форма корня: `t* = (−A + √(A² + 4Bε)) / (2B)`,
`A = √(2σL)`, `B = 2bL`. -/
noncomputable def rootT (sig b α ε : ℝ) : ℝ :=
  let A := Real.sqrt (2 * sig * Real.log (2 / α))
  let B := 2 * b * Real.log (2 / α)
  (-A + Real.sqrt (A ^ 2 + 4 * B * ε)) / (2 * B)
theorem rootT_nonneg (sig b α ε : ℝ) (hα : 0 < α) (hα2 : α < 1) (_hsig : 0 ≤ sig)
    (hb : 0 < b) (he : 0 < ε) : 0 ≤ rootT sig b α ε := by
  have hL : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  have hA : 0 ≤ Real.sqrt (2 * sig * Real.log (2 / α)) := Real.sqrt_nonneg _
  have hB : 0 < 2 * b * Real.log (2 / α) := by positivity
  unfold rootT
  have hs : Real.sqrt (2 * sig * Real.log (2 / α)) ≤
      Real.sqrt (Real.sqrt (2 * sig * Real.log (2 / α)) ^ 2 + 4 * (2 * b * Real.log (2 / α)) * ε) := by
    apply (Real.le_sqrt hA (show (0:ℝ) ≤ Real.sqrt (2 * sig * Real.log (2 / α)) ^ 2
        + 4 * (2 * b * Real.log (2 / α)) * ε by positivity)).2
    nlinarith
  apply div_nonneg _ (by positivity)
  linarith
theorem rootT_is_root (sig b α ε : ℝ) (hα : 0 < α) (hα2 : α < 1) (hsig : 0 ≤ sig)
    (hb : 0 < b) (he : 0 < ε) : radiusT sig b α (rootT sig b α ε) = ε := by
  have hL : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  unfold rootT radiusT
  have hA : 0 ≤ Real.sqrt (2 * sig * Real.log (2 / α)) := Real.sqrt_nonneg _
  have hB : 0 < 2 * b * Real.log (2 / α) := by positivity
  set A := Real.sqrt (2 * sig * Real.log (2 / α)) with hAdef
  set B := 2 * b * Real.log (2 / α) with hBdef
  set D := A ^ 2 + 4 * B * ε with hD
  have hDpos : 0 < D := by nlinarith
  have hDsqrt : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by linarith)
  have hAsq : A ^ 2 = 2 * sig * Real.log (2 / α) := Real.sq_sqrt (by positivity)
  -- раскрываем
  show A * ((-A + Real.sqrt D) / (2 * B)) + B * ((-A + Real.sqrt D) / (2 * B)) ^ 2 = ε
  field_simp [hB.ne']
  nlinarith [hDsqrt, hAsq, mul_pos hB he]
/-- Точный порог числа окон: `n ≥ n* = ⌈1/t*²⌉` ⇔ радиус ≤ ε. -/
theorem radius_le_iff_ge_root (sig b α ε : ℝ) (hα : 0 < α) (hα2 : α < 1) (hsig : 0 < sig)
    (hb : 0 < b) (he : 0 < ε) (n : ℕ) (hn : 0 < n) :
    radius sig b n α ≤ ε ↔ 1 / Real.sqrt n ≤ rootT sig b α ε :=
  radius_le_iff_root sig b α ε hα hα2 hsig hb.le (rootT sig b α ε)
    (rootT_nonneg sig b α ε hα hα2 hsig.le hb he)
    (rootT_is_root sig b α ε hα hα2 hsig.le hb he) n hn

open scoped Classical in
/-- Union bound с индивидуальными бюджетами: `P(∃ r, A r) ≤ ∑ α r`. -/
theorem prodPq_union_le_sum {n : ℕ} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (m : ℕ) (A : Fin m → (Fin n → V) → Prop) (α : Fin m → ℝ)
    (hA : ∀ r, prodPq (fun _ : Fin n => q) (A r) ≤ α r) :
    prodPq (fun _ : Fin n => q) (fun ω => ∃ r, A r ω) ≤ ∑ r, α r := by
  classical
  have hu := prodPq_union_finset (fun _ : Fin n => q) (fun i => ⟨fun v => hq0 v, hq1⟩) univ A
  have heq : prodPq (fun _ : Fin n => q) (fun ω => ∃ r, A r ω)
      = prodPq (fun _ : Fin n => q) (fun ω => ∃ i ∈ univ, A i ω) :=
    prodPq_iff _ _ _ (fun ω => ⟨fun ⟨r, hr⟩ => ⟨r, Finset.mem_univ r, hr⟩,
      fun ⟨r, _, hr⟩ => ⟨r, hr⟩⟩)
  rw [heq]
  calc prodPq (fun _ : Fin n => q) (fun ω => ∃ i ∈ univ, A i ω)
      ≤ ∑ r : Fin m, prodPq (fun _ : Fin n => q) (A r) := by
        convert hu using 1 <;> congr 1 <;> exact Subsingleton.elim _ _
    _ ≤ ∑ r, α r := Finset.sum_le_sum fun r _ => hA r

open scoped Classical in
/-- Бюджет `δ₀`, разделённый на `M` проверок на одном holdout: совокупная
вероятность ложного приёма `≤ δ₀` независимо от `M`. -/
theorem delta_budget_scaled {n : ℕ} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (δ₀ : ℝ) (M : ℕ) (hM : 0 < M) (A : Fin M → (Fin n → V) → Prop)
    (hA : ∀ r, prodPq (fun _ : Fin n => q) (A r) ≤ δ₀ / M) :
    prodPq (fun _ : Fin n => q) (fun ω => ∃ r, A r ω) ≤ δ₀ := by
  calc prodPq (fun _ : Fin n => q) (fun ω => ∃ r, A r ω) ≤ ∑ _r : Fin M, δ₀ / M :=
      prodPq_union_le_sum q hq0 hq1 M A (fun _ => δ₀ / M) hA
    _ = δ₀ := by
        have h : (∑ x : Fin M, δ₀) / (M:ℝ) = δ₀ := by simp [ne_of_gt hM]
        exact (Finset.sum_div _ _ _).symm.trans h

/-- Цена union bound по `M` проверкам: уровень `α` становится `α/M`, радиус
растёт не более чем на `√(2σ·log M/n) + 2b·log M/n`. -/
theorem radius_delta_cost_le (sig b α : ℝ) (hα : 0 < α) (hαM : α < 1) (hsig : 0 ≤ sig)
    (_hb : 0 ≤ b) (n : ℕ) (hn : 0 < n) (M : ℝ) (hM : 1 ≤ M) :
    radius sig b n (α / M) ≤ radius sig b n α
      + Real.sqrt (2 * sig * Real.log M / n) + 2 * b * Real.log M / n := by
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hαM' : 0 < α / M := div_pos hα hMpos
  have hαM2 : α / M < 1 := by rw [div_lt_iff₀ hMpos]; linarith
  have hL : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  have hLM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hsplit : Real.log (2 / (α / M)) = Real.log (2 / α) + Real.log M := by
    rw [show 2 / (α / M) = (2 / α) * M by field_simp]
    rw [Real.log_mul (by positivity) (by positivity)]
  unfold radius
  rw [hsplit]
  have h1 : Real.sqrt (2 * sig * (Real.log (2 / α) + Real.log M) / n)
      ≤ Real.sqrt (2 * sig * Real.log (2 / α) / n) + Real.sqrt (2 * sig * Real.log M / n) := by
    rw [show 2 * sig * (Real.log (2 / α) + Real.log M) / n
        = (2 * sig * Real.log (2 / α) / n) + (2 * sig * Real.log M / n) by ring]
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    have hA := Real.sq_sqrt (show 0 ≤ 2 * sig * Real.log (2 / α) / n by positivity)
    have hB := Real.sq_sqrt (show 0 ≤ 2 * sig * Real.log M / n by positivity)
    have hnn : 0 ≤ Real.sqrt (2 * sig * Real.log (2 / α) / n) * Real.sqrt (2 * sig * Real.log M / n) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have h2 : 2 * b * (Real.log (2 / α) + Real.log M) / n
      = 2 * b * Real.log (2 / α) / n + 2 * b * Real.log M / n := by ring
  rw [h2]
  linarith

/-- Разбиение бюджета окон `W` поровну на `m` старых доменов (OLD_GATE_WINDOWS
в HAGI_v2): радиус каждого домена radius(σ, b, W/m, α) лежит между √m-кратным
и m-кратным радиусом одного домена с полным бюджетом: шумовое слагаемое растёт
как `√m`, смещение — как `m`. Худший домен при ограниченном бюджете стоит
дороже именно по смещению. -/
theorem budget_split_radius_bounds (sig b W α m : ℝ) (hsig : 0 < sig) (hb : 0 ≤ b)
    (hW : 0 < W) (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hm : 1 ≤ m) :
    Real.sqrt m * Real.sqrt (2 * sig * Real.log (2 / α) / W)
        ≤ radius sig b (W / m) α
      ∧ radius sig b (W / m) α ≤ m * radius sig b W α := by
  have hL : 0 < Real.log (2 / α) := by
    apply Real.log_pos
    have : 1 < 2 / α := (lt_div_iff₀ hα).2 (by linarith)
    linarith
  have hm0 : 0 < m := by linarith
  have hWm : 0 < W / m := div_pos hW hm0
  constructor
  · unfold radius
    have hdiv : 2 * sig * Real.log (2 / α) / (W / m)
        = m * (2 * sig * Real.log (2 / α) / W) := by
      field_simp [ne_of_gt hWm, ne_of_gt hW]
    have h1 : Real.sqrt (2 * sig * Real.log (2 / α) / (W / m))
        = Real.sqrt m * Real.sqrt (2 * sig * Real.log (2 / α) / W) := by
      rw [hdiv, Real.sqrt_mul (by positivity : (0:ℝ) ≤ m), mul_comm]
    rw [h1]
    have h2 : 0 ≤ 2 * b * Real.log (2 / α) / (W / m) := by positivity
    linarith
  · unfold radius
    have hdiv : 2 * sig * Real.log (2 / α) / (W / m)
        = m * (2 * sig * Real.log (2 / α) / W) := by
      field_simp [ne_of_gt hWm, ne_of_gt hW]
    have h1 : Real.sqrt (2 * sig * Real.log (2 / α) / (W / m))
        ≤ m * Real.sqrt (2 * sig * Real.log (2 / α) / W) := by
      rw [hdiv, Real.sqrt_mul (by positivity : (0:ℝ) ≤ m), mul_comm]
      have hs : Real.sqrt m ≤ m := by
        have := Real.sq_sqrt (show 0 ≤ m by linarith)
        nlinarith [Real.sqrt_nonneg m]
      have hA : 0 ≤ Real.sqrt (2 * sig * Real.log (2 / α) / W) := Real.sqrt_nonneg _
      nlinarith
    have h3 : 2 * b * Real.log (2 / α) / (W / m) = m * (2 * b * Real.log (2 / α) / W) := by
      field_simp [ne_of_gt hWm, ne_of_gt hW]
    rw [h3]
    linarith

/-- Clamp бюджета окон (HAGI_v2 `w = min 256, max 16, W/n`): при любом числе
доменов `n` на домен приходится не меньше 16 окон, поэтому радиус шума не
превосходит `radius(16)` — константа, не зависящая от `n` (измерено кодом:
0.16 нат при 16 окнах). Цена: при `n > W/16` худший домен не отличает
прирост, меньший `radius(16)`, от шума. -/
theorem clamped_budget_radius_le (sig b α : ℝ) (hα : 0 < α) (hα2 : α < 1)
    (hsig : 0 ≤ sig) (hb : 0 ≤ b) (w : ℕ) (hw : 16 ≤ w) :
    radius sig b w α ≤ radius sig b 16 α :=
  radius_anti sig b α hα hα2 16 w (by norm_num) hw hsig hb

open scoped Classical in
/-- Worst-гейт по `m` старым доменам (HAGI_v2 _worst_exceeds): если каждый
домен на своей парной выборке ложно превышает допуск с вероятностью ≤ α
(admit_false_le на уровне α), то вероятность ложного отката «хотя бы один
домен» ≤ m·α. При m = 138 и индивидуальном α это объясняет ложные откаты
при бюджете 2048 (радиус 0.16 нат на 16 окнах): без деления α на m гейт
срабатывает по шуму; бюджет 32768 (ca8bb9a) уменьшает радиус до 0.044. -/
theorem worst_gate_false_rollback_le {V : Type} [Fintype V] [Nonempty V] {n : ℕ} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v)
    (hq1 : ∑ v, q v = 1) (α : ℝ) (m : ℕ) (A : Fin m → (Fin n → V) → Prop)
    (hA : ∀ r : Fin m, prodPq (fun _ : Fin n => q) (A r) ≤ α) :
    prodPq (fun _ : Fin n => q) (fun ω => ∃ r, A r ω) ≤ (m : ℝ) * α := by
  classical
  exact admit_false_union_le q hq0 hq1 α m A hA

open scoped Classical in
/-- Сертифицированный worst-гейт (HAGI_v2 _worst_exceeds с WORST_GATE_MARGIN):
по каждому домену `r` решение «откат» = `mean_r − radius_r > tol`. При нулевом
истинном росте во всех доменах вероятность ложного отката хотя бы по одному
домену ≤ m·α (admit_false_le по домену + union). Это точная форма кода:
`grow − paired_margin_eb(…) > WORST_TOL_ROLLBACK`. -/
theorem worst_gate_certified_false_rollback {V : Type} [Fintype V] [Nonempty V]
    {n m : ℕ} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : Fin m → V → ℝ) (b sig α tol : ℝ) (hb : 0 ≤ b) (hbnd : ∀ r v, |D r v| ≤ b)
    (hsig : 0 < sig) (hmean : ∀ r, ∑ v, q v * D r v = 0) (hvar : ∀ r, ∑ v, q v * D r v ^ 2 ≤ sig)
    (hn : 0 < n) (hα : 0 < α) (hα2 : α < 1) (htol : 0 ≤ tol) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ r : Fin m, (∑ i, D r (ω i)) / n - radius sig b n α > tol)
      ≤ (m : ℝ) * α := by
  have hA : ∀ r : Fin m, prodPq (fun _ : Fin n => q)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol) ≤ α := by
    intro r
    have := admit_false_le q hq0 hq1 (D r) b hb (hbnd r) sig hsig (hmean r) (hvar r) n hn α hα hα2 tol htol
    have hcomp := prodPq_compl (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol)
    have hle1 := prodPq_le_one (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol)
    rw [hcomp] at this
    linarith
  exact worst_gate_false_rollback_le q hq0 hq1 α m (fun r ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol) hA

/-- Сдвинутая форма worst-domain rollback: при истинном ухудшении каждого домена `≤ tol`
вероятность «хотя бы один домен принят при превышении допуска» ≤ `m·α` (Bonferroni). -/
theorem worst_gate_certified_false_rollback_shifted {V : Type} [Fintype V] [Nonempty V]
    {n m : ℕ} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : Fin m → V → ℝ) (b sig α tol : ℝ) (hb : 0 ≤ b)
    (hbnd : ∀ r v, |D r v - ∑ v', q v' * D r v'| ≤ b)
    (hsig : 0 < sig) (hμ : ∀ r, ∑ v, q v * D r v ≤ tol)
    (hvar : ∀ r, ∑ v, q v * (D r v - ∑ v', q v' * D r v') ^ 2 ≤ sig)
    (hn : 0 < n) (hα : 0 < α) (hα2 : α < 1) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ r : Fin m, (∑ i, D r (ω i)) / n - radius sig b n α > tol)
      ≤ (m : ℝ) * α := by
  have hA : ∀ r : Fin m, prodPq (fun _ : Fin n => q)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol) ≤ α := by
    intro r
    have := admit_false_le_shifted q hq0 hq1 (D r) b hb (hbnd r) sig hsig (hvar r) n hn α hα hα2 tol (hμ r)
    have hcomp := prodPq_compl (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol)
    have hle1 := prodPq_le_one (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol)
    rw [hcomp] at this
    linarith
  exact worst_gate_false_rollback_le q hq0 hq1 α m (fun r ω => (∑ i, D r (ω i)) / n - radius sig b n α > tol) hA

/-- Клипнутый радиус валиден: для `D' = clip c ∘ D` граница `|D' − E D'| ≤ c` выполняется
автоматически (`clip_abs_le`), и если истинное среднее `E D ≤ g₀ − E(|D| − c)₊`,
то `E D' ≤ g₀` (смещение клипа — не больше среднего хвоста, `mean_clip_bias_le`).
Тогда `P(mean D' − radius(σ'², c, n, α) > g₀) ≤ α`. Это делает радиус с `b = c`
вместо `b = max|d|` честным: при тяжёлом хвосте (замер кода: `|d|` до 24.5 нат)
радиус падает в 2–2.5 раза, а платой служит измеренный хвост. -/
theorem admit_false_le_clipped {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (c : ℝ) (hc : 0 ≤ c) (sig : ℝ) (hsig : 0 < sig)
    (hvar : ∑ v, q v * (clip c (D v) - ∑ v', q v' * clip c (D v'))^2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (g₀ : ℝ)
    (hμ : ∑ v, q v * D v + ∑ v, q v * max 0 (|D v| - c) ≤ g₀) :
    prodPq (fun _ : Fin n => q)
      (fun (ω : Fin n → V) => ¬ ((∑ i, clip c (D (ω i))) / n - radius sig (2 * c) n α > g₀)) ≥ 1 - α := by
  have hbnd : ∀ v, |clip c (D v) - ∑ v', q v' * clip c (D v')| ≤ 2 * c := by
    intro v
    have h1 := clip_abs_le c (D v) hc
    have h2 : |∑ v', q v' * clip c (D v')| ≤ c := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc ∑ v', |q v' * clip c (D v')| = ∑ v', q v' * |clip c (D v')| := by
            apply Finset.sum_congr rfl; intro v' _; rw [abs_mul, abs_of_nonneg (hq0 v')]
        _ ≤ ∑ v', q v' * c := Finset.sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left (clip_abs_le c (D v') hc) (hq0 v')
        _ = c := by rw [← Finset.sum_mul, hq1, one_mul]
    calc |clip c (D v) - ∑ v', q v' * clip c (D v')| ≤ |clip c (D v)| + |∑ v', q v' * clip c (D v')| := abs_sub _ _
      _ ≤ c + c := add_le_add h1 h2
      _ = 2 * c := by linarith
  have hmu' : ∑ v, q v * clip c (D v) ≤ g₀ := by
    have hle : ∀ v, clip c (D v) ≤ D v + max 0 (|D v| - c) := by
      intro v; have h := clip_sub_abs_le_tail c (D v) hc; have : clip c (D v) - D v ≤ |clip c (D v) - D v| := le_abs_self _; linarith
    calc ∑ v, q v * clip c (D v) ≤ ∑ v, q v * (D v + max 0 (|D v| - c)) := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hle v) (hq0 v)
      _ = ∑ v, q v * D v + ∑ v, q v * max 0 (|D v| - c) := by rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _; ring
      _ ≤ g₀ := hμ
  exact admit_false_le_shifted q hq0 hq1 (fun v => clip c (D v)) (2 * c) (by linarith) hbnd sig hsig hvar n hn α hα hα2 g₀ hmu'

/-- Два условия приёма (ответ HAGI_v2 91c2eff/1614fa1): домен принят, если и смесь, и нейрон
превысили свой радиус. Ложный приём — хотя бы одна из величин в среднем не превысила свой
порог; его вероятность ≤ `α₁ + α₂` (union bound по двум EB-гарантиям `admit_false_le_shifted`). -/
theorem admit_two_conditions_false_le {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v)
    (hq1 : ∑ v, q v = 1) (D₁ D₂ : V → ℝ) (b₁ b₂ : ℝ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hbnd₁ : ∀ v, |D₁ v - ∑ v', q v' * D₁ v'| ≤ b₁) (hbnd₂ : ∀ v, |D₂ v - ∑ v', q v' * D₂ v'| ≤ b₂)
    (sig₁ sig₂ : ℝ) (hsig₁ : 0 < sig₁) (hsig₂ : 0 < sig₂)
    (hvar₁ : ∑ v, q v * (D₁ v - ∑ v', q v' * D₁ v') ^ 2 ≤ sig₁)
    (hvar₂ : ∑ v, q v * (D₂ v - ∑ v', q v' * D₂ v') ^ 2 ≤ sig₂)
    (n : ℕ) (hn : 0 < n) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₁₂ : α₁ < 1) (hα₂ : 0 < α₂)
    (hα₂₂ : α₂ < 1) (g₁ g₂ : ℝ) (hμ₁ : ∑ v, q v * D₁ v ≤ g₁) (hμ₂ : ∑ v, q v * D₂ v ≤ g₂) :
    prodPq (fun _ : Fin n => q) (fun ω : Fin n → V => ¬ (((∑ i, D₁ (ω i)) / n - radius sig₁ b₁ n α₁ > g₁) ∧
      ((∑ i, D₂ (ω i)) / n - radius sig₂ b₂ n α₂ > g₂))) ≥ 1 - (α₁ + α₂) := by
  classical
  have hps : IsProbSys (fun _ : Fin n => q) := fun _ => ⟨hq0, hq1⟩
  have h1 := admit_false_le_shifted q hq0 hq1 D₁ b₁ hb₁ hbnd₁ sig₁ hsig₁ hvar₁ n hn α₁ hα₁ hα₁₂ g₁ hμ₁
  have h2 := admit_false_le_shifted q hq0 hq1 D₂ b₂ hb₂ hbnd₂ sig₂ hsig₂ hvar₂ n hn α₂ hα₂ hα₂₂ g₂ hμ₂
  rw [prodPq_compl _ hps]
  rw [prodPq_compl _ hps] at h1 h2
  have hmono := prodPq_mono (fun _ : Fin n => q) hps
    (q := fun ω : Fin n → V => (∑ i, D₁ (ω i)) / n - radius sig₁ b₁ n α₁ > g₁ ∧ (∑ i, D₂ (ω i)) / n - radius sig₂ b₂ n α₂ > g₂)
    (r := fun ω : Fin n → V => (∑ i, D₁ (ω i)) / n - radius sig₁ b₁ n α₁ > g₁ ∨ (∑ i, D₂ (ω i)) / n - radius sig₂ b₂ n α₂ > g₂)
    (fun ω hω => Or.inl hω.1)
  have hu := prodPq_union_le (fun _ : Fin n => q) hps
    (fun ω : Fin n → V => (∑ i, D₁ (ω i)) / n - radius sig₁ b₁ n α₁ > g₁) (fun ω : Fin n → V => (∑ i, D₂ (ω i)) / n - radius sig₂ b₂ n α₂ > g₂)
  linarith

/-- Взвешенный Bonferroni для worst-domain (сдвинутая форма): каждому домену свой `α_r = w_r·α`,
`Σ w_r ≤ 1` ⇒ ложный откат ≤ α. Позволяет отдать больший budget важным доменам вместо
поровну `α/397`. -/
theorem worst_gate_weighted_shifted {V : Type} [Fintype V] [Nonempty V]
    {n m : ℕ} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : Fin m → V → ℝ) (b sig alpha : ℝ) (tol : Fin m → ℝ) (w : Fin m → ℝ) (hb : 0 ≤ b)
    (hbnd : ∀ r v, |D r v - ∑ v', q v' * D r v'| ≤ b)
    (hsig : 0 < sig) (hμ : ∀ r, ∑ v, q v * D r v ≤ tol r)
    (hvar : ∀ r, ∑ v, q v * (D r v - ∑ v', q v' * D r v') ^ 2 ≤ sig)
    (hn : 0 < n) (hα : 0 < alpha) (hα2 : alpha < 1)
    (hw : ∀ r, 0 < w r) (hwsum : ∑ r, w r ≤ 1) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ r : Fin m, (∑ i, D r (ω i)) / n - radius sig b n (w r * alpha) > tol r)
      ≤ alpha := by
  classical
  have hA : ∀ r : Fin m, prodPq (fun _ : Fin n => q)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n (w r * alpha) > tol r) ≤ w r * alpha := by
    intro r
    have hwa : 0 < w r * alpha := mul_pos (hw r) hα
    have hwa2 : w r * alpha < 1 := by
      have : w r * alpha ≤ (1:ℝ) * alpha := by
        have := Finset.single_le_sum (f := w) (fun r _ => (hw r).le) (Finset.mem_univ r)
        nlinarith [hwsum]
      nlinarith
    have := admit_false_le_shifted q hq0 hq1 (D r) b hb (hbnd r) sig hsig (hvar r) n hn (w r * alpha) hwa hwa2 (tol r) (hμ r)
    have hcomp := prodPq_compl (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n (w r * alpha) > tol r)
    have hle1 := prodPq_le_one (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩)
      (fun ω => (∑ i, D r (ω i)) / n - radius sig b n (w r * alpha) > tol r)
    rw [hcomp] at this
    linarith
  have hu := prodPq_union_le_sum q hq0 hq1 m
    (fun r ω => (∑ i, D r (ω i)) / n - radius sig b n (w r * alpha) > tol r) (fun r => w r * alpha) hA
  have : ∑ r, w r * alpha = alpha * ∑ r, w r := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [this] at hu
  calc prodPq (fun _ : Fin n => q) (fun ω => ∃ r : Fin m, (∑ i, D r (ω i)) / n - radius sig b n (w r * alpha) > tol r)
      ≤ alpha * ∑ r, w r := hu
    _ ≤ alpha * 1 := mul_le_mul_of_nonneg_left hwsum hα.le
    _ = alpha := mul_one _
/-! ### Односторонний клиппинг (HAGI-Prime `math_cert.py`, fix Clipped-EB)
Симметричный хвост `(‖d‖ − c)₊` штрафует и большие УЛУЧШЕНИЯ `d > c`, хотя клиппинг
сверху только занижает выигрыш. Нижняя граница среднего должна вычитать только
отрицательный хвост `(−c − d)₊`. -/

/-- Односторонняя нижняя граница: `clip c x − (−c − x)₊ ≤ x`; при `x ≥ −c` разность
ровно 0 — клиппинг сверху (x > c) выигрыш не занижает (x > c ≥ clip). -/
theorem clip_lower_one_sided (c x : ℝ) (hc : 0 ≤ c) : clip c x - max 0 (-c - x) ≤ x := by
  unfold clip
  rcases lt_or_ge x (-c) with hx | hx
  · rw [min_eq_right (by linarith [hc] : x ≤ c), max_eq_left hx.le,
      max_eq_right (by linarith [hx] : 0 ≤ -c - x)]
    linarith
  · have h0 : max 0 (-c - x) = 0 := by apply max_eq_left; linarith
    rw [h0]
    rcases le_or_gt x c with hxc | hxc
    · rw [min_eq_right hxc, max_eq_right hx]; simp
    · rw [min_eq_left hxc.le, show max (-c) c = c from max_eq_right (by linarith)]
      linarith

/-- Нижняя граница среднего без штрафа за большие улучшения:
`E[clip c d] − E[(−c − d)₊] ≤ E[d]`. -/
theorem mean_clip_lower_one_sided (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (d : Fin n → ℝ) :
    (∑ i, clip c (d i)) / n - (∑ i, max 0 (-c - (d i))) / n ≤ (∑ i, d i) / n := by
  have h : ∀ i, clip c (d i) - max 0 (-c - (d i)) ≤ d i := fun i => clip_lower_one_sided c (d i) hc
  have hs : (∑ i, clip c (d i)) - (∑ i, max 0 (-c - (d i))) ≤ ∑ i, d i := by
    have e1 : (∑ i, clip c (d i)) - (∑ i, max 0 (-c - (d i)))
        = ∑ i, (clip c (d i) - max 0 (-c - (d i))) := by rw [Finset.sum_sub_distrib]
    rw [e1]
    exact Finset.sum_le_sum fun i _ => h i
  by_cases hn : n = 0
  · simp [hn]
  · have hnpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [show (∑ i, clip c (d i)) / (n:ℝ) - (∑ i, max 0 (-c - (d i))) / (n:ℝ)
        = ((∑ i, clip c (d i)) - (∑ i, max 0 (-c - (d i)))) / (n:ℝ) by ring]
    exact div_le_div_of_nonneg_right hs hnpos.le

/-- Односторонний хвост ≤ симметричного: исправление никогда не ослабляет старую границу. -/
theorem clip_one_sided_le_sym (c x : ℝ) (hc : 0 ≤ c) : max 0 (-c - x) ≤ max 0 (|x| - c) := by
  rcases lt_or_ge x (-c) with hx | hx
  · rw [max_eq_right (by linarith [hx] : 0 ≤ -c - x), abs_of_neg (by linarith [hx]),
      max_eq_right (by linarith [hx] : 0 ≤ -x - c)]
    linarith
  · have h0 : max 0 (-c - x) = 0 := by apply max_eq_left; linarith
    rw [h0]; exact le_max_left _ _

/-- Односторонняя версия `admit_false_le_clipped`: посылка о среднем вычитает только
отрицательный хвост `(−c − D)₊` — большие улучшения `D > c` не штрафуются, поэтому
условие слабее (больше доменов проходят), а заключение то же. -/
theorem admit_false_le_clipped_one_sided {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (c : ℝ) (hc : 0 ≤ c) (sig : ℝ) (hsig : 0 < sig)
    (hvar : ∑ v, q v * (clip c (D v) - ∑ v', q v' * clip c (D v'))^2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (g₀ : ℝ)
    (hμ : ∑ v, q v * D v + ∑ v, q v * max 0 (-c - D v) ≤ g₀) :
    prodPq (fun _ : Fin n => q)
      (fun (ω : Fin n → V) => ¬ ((∑ i, clip c (D (ω i))) / n - radius sig (2 * c) n α > g₀)) ≥ 1 - α := by
  have hbnd : ∀ v, |clip c (D v) - ∑ v', q v' * clip c (D v')| ≤ 2 * c := by
    intro v
    have h1 := clip_abs_le c (D v) hc
    have h2 : |∑ v', q v' * clip c (D v')| ≤ c := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc ∑ v', |q v' * clip c (D v')| = ∑ v', q v' * |clip c (D v')| := by
            apply Finset.sum_congr rfl; intro v' _; rw [abs_mul, abs_of_nonneg (hq0 v')]
        _ ≤ ∑ v', q v' * c := Finset.sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left (clip_abs_le c (D v') hc) (hq0 v')
        _ = c := by rw [← Finset.sum_mul, hq1, one_mul]
    calc |clip c (D v) - ∑ v', q v' * clip c (D v')| ≤ |clip c (D v)| + |∑ v', q v' * clip c (D v')| := abs_sub _ _
      _ ≤ c + c := add_le_add h1 h2
      _ = 2 * c := by linarith
  have hmu' : ∑ v, q v * clip c (D v) ≤ g₀ := by
    have hle : ∀ v, clip c (D v) ≤ D v + max 0 (-c - D v) := by intro v; have := clip_lower_one_sided c (D v) hc; linarith
    calc ∑ v, q v * clip c (D v) ≤ ∑ v, q v * (D v + max 0 (-c - D v)) := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hle v) (hq0 v)
      _ = ∑ v, q v * D v + ∑ v, q v * max 0 (-c - D v) := by rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _; ring
      _ ≤ g₀ := hμ
  exact admit_false_le_shifted q hq0 hq1 (fun v => clip c (D v)) (2 * c) (by linarith) hbnd sig hsig hvar n hn α hα hα2 g₀ hmu'


/-- Следствие для кода (c8f2c17): δ/2 на каждое условие ⇒ ложный приём ≤ δ. -/
theorem admit_two_conditions_half_delta {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v)
    (hq1 : ∑ v, q v = 1) (D₁ D₂ : V → ℝ) (b₁ b₂ : ℝ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hbnd₁ : ∀ v, |D₁ v - ∑ v', q v' * D₁ v'| ≤ b₁) (hbnd₂ : ∀ v, |D₂ v - ∑ v', q v' * D₂ v'| ≤ b₂)
    (sig₁ sig₂ : ℝ) (hsig₁ : 0 < sig₁) (hsig₂ : 0 < sig₂)
    (hvar₁ : ∑ v, q v * (D₁ v - ∑ v', q v' * D₁ v') ^ 2 ≤ sig₁)
    (hvar₂ : ∑ v, q v * (D₂ v - ∑ v', q v' * D₂ v') ^ 2 ≤ sig₂)
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 2) (g₁ g₂ : ℝ)
    (hμ₁ : ∑ v, q v * D₁ v ≤ g₁) (hμ₂ : ∑ v, q v * D₂ v ≤ g₂) :
    prodPq (fun _ : Fin n => q) (fun ω : Fin n → V => ¬ (((∑ i, D₁ (ω i)) / n - radius sig₁ b₁ n (δ / 2) > g₁) ∧
      ((∑ i, D₂ (ω i)) / n - radius sig₂ b₂ n (δ / 2) > g₂))) ≥ 1 - δ := by
  have hp : 0 < δ / 2 := by linarith
  have hlt : δ / 2 < 1 := by linarith
  have h := admit_two_conditions_false_le q hq0 hq1 D₁ D₂ b₁ b₂ hb₁ hb₂ hbnd₁ hbnd₂ sig₁ sig₂ hsig₁ hsig₂
    hvar₁ hvar₂ n hn (δ / 2) (δ / 2) hp hlt hp hlt g₁ g₂ hμ₁ hμ₂
  rw [show δ / 2 + δ / 2 = δ by ring] at h
  exact h

section DecayTol

/-- **Фиксированный толеранс — неограниченный бюджет забывания:** гейт `grow_t ≤ tol`
  за `T` шагов пропускает суммарный рост до `T·tol` (линейный рост; код `WORST_TOL = 0.25`). -/
theorem tol_fixed_cumulative_unbounded (tol : ℝ) (T : ℕ) (grow : ℕ → ℝ)
    (hg : ∀ t < T, grow t ≤ tol) :
    ∑ t ∈ Finset.range T, grow t ≤ T * tol := by
  calc ∑ t ∈ Finset.range T, grow t ≤ ∑ _t ∈ Finset.range T, tol :=
        Finset.sum_le_sum fun t ht => hg t (Finset.mem_range.mp ht)
    _ = T * tol := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

/-- **Геометрическая сумма ограничена:** `∑_{t<T} tol₀·ρ^t ≤ tol₀/(1−ρ)` при `ρ ∈ [0,1)`. -/
theorem geom_sum_le_bound (tol0 ρ : ℝ) (htol0 : 0 ≤ tol0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, tol0 * ρ ^ t ≤ tol0 / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ h1, mul_comm]
  have h2 : (1 - ρ) * ∑ t ∈ Finset.range T, tol0 * ρ ^ t = tol0 * (1 - ρ ^ T) := by
    rw [Finset.mul_sum,
      Finset.sum_congr rfl (fun t _ => by ring :
        ∀ t ∈ Finset.range T, (1 - ρ) * (tol0 * ρ ^ t) = tol0 * ((1 - ρ) * ρ ^ t)),
      ← Finset.mul_sum, ← Finset.mul_sum, ← Hagi.Foundations.geom_telescope]
  have hp1 : ρ ^ T ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [h2]
  have hle : 1 - ρ ^ T ≤ 1 := sub_le_self _ (pow_nonneg hρ0 _)
  simpa using mul_le_mul_of_nonneg_left hle htol0

/-- **Затухающий толеранс `tol_t = tol₀·ρ^t`, `ρ ∈ [0,1)` — суммарный бюджет забывания
  ограничен** `tol₀/(1−ρ)` независимо от числа шагов (при фиксированном `tol₀` бюджет
  растёт как `T·tol₀`). Совместно с `radius_eventually_le`: пока `tol_t > radius_t`
  гейт остаётся различимым; выбирая `ρ = 1 − tol₀/ε∞·…` нет — `ρ` фиксирован,
  `tol_t → 0`, поэтому спад следует останавливать на уровне `radius_t(n_t)`. -/
theorem tol_decaying_sum_bounded (tol0 ρ : ℝ) (htol0 : 0 ≤ tol0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (grow : ℕ → ℝ) (hg : ∀ t < T, grow t ≤ tol0 * ρ ^ t) :
    ∑ t ∈ Finset.range T, grow t ≤ tol0 / (1 - ρ) := by
  have hsum : ∑ t ∈ Finset.range T, tol0 * ρ ^ t = tol0 * ∑ t ∈ Finset.range T, ρ ^ t := by
    rw [Finset.mul_sum]
  have h1 : 0 < 1 - ρ := by linarith
  have hpos : 0 ≤ ∑ t ∈ Finset.range T, ρ ^ t := by
    exact Finset.sum_nonneg fun t _ => pow_nonneg hρ0 _
  calc ∑ t ∈ Finset.range T, grow t ≤ ∑ t ∈ Finset.range T, tol0 * ρ ^ t :=
        Finset.sum_le_sum fun t ht => hg t (Finset.mem_range.mp ht)
    _ = tol0 * ∑ t ∈ Finset.range T, ρ ^ t := hsum
    _ ≤ tol0 / (1 - ρ) := by
      have h2 : (1 - ρ) * (tol0 * ∑ t ∈ Finset.range T, ρ ^ t) = tol0 * (1 - ρ ^ T) := by
        rw [mul_left_comm (1 - ρ), Hagi.Foundations.geom_telescope]
      have hp1 : ρ ^ T ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      rw [le_div_iff₀ h1, mul_comm, h2]
      have hle : 1 - ρ ^ T ≤ 1 := sub_le_self _ (pow_nonneg hρ0 _)
      simpa using mul_le_mul_of_nonneg_left hle htol0

/-- **Затухающий толеранс падает ниже любого `ε > 0`:** при `ρ ∈ [0,1)` найдётся `t₀` с
  `tol₀·ρ^t ≤ ε` для всех `t ≥ t₀` (`tol_t → 0`). -/
theorem tol_decaying_eventually_le (tol0 ρ ε : ℝ) (_htol0 : 0 ≤ tol0) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (he : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → tol0 * ρ ^ t ≤ ε := by
  have h : Filter.Tendsto (fun t : ℕ => tol0 * ρ ^ t) Filter.atTop (nhds 0) := by
    have htp : Filter.Tendsto (fun t : ℕ => ρ ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_nonneg hρ0]; exact hρ1)
    simpa using htp.const_mul tol0
  have hmem : Set.Iio ε ∈ nhds (0:ℝ) :=
    IsOpen.mem_nhds (isOpen_Iio) (by rw [Set.mem_Iio]; linarith)
  have hev := h.eventually hmem
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨t₀, fun t ht => ?_⟩
  exact le_of_lt (ht₀ t ht)


/-- **Мощность худшего гейта требует `tol ≥ radius`:** если измеренный рост
детерминированно ограничен величиной `mu_star` и `mu_star < tol + radius`,
откат не сработает никогда — гейт слеп к истинному росту до `mu_star`. Допуск
ниже EB-радиуса даёт «никогда не откатывать» (нет ложных откатов, но нет и истинных). -/
theorem worst_gate_blind_below_radius (tol radius mu_star : ℝ)
    (hbound : ∀ mean : ℝ, mean ≤ mu_star) (hblind : mu_star < tol + radius) :
    ¬ ∃ mean : ℝ, mean - radius > tol := by
  rintro ⟨mean, h⟩
  have := hbound mean
  linarith

/-- **Допуск с EB-полом:** `tol_t = max (tol₀·ρ^t) (radius t)` сохраняет гейт
мощным (истинный рост выше `tol_t + radius_t` обнаружим) и ограничивает
бюджет забывания величиной `tol₀/(1−ρ)` плюс суммой радиусов по горизонту. -/
theorem tol_floor_sum_bound (tol0 ρ : ℝ) (htol0 : 0 ≤ tol0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (T : ℕ)
    (radius : ℕ → ℝ) (hr0 : ∀ t, 0 ≤ radius t) (grow : ℕ → ℝ)
    (hg : ∀ t < T, grow t ≤ max (tol0 * ρ ^ t) (radius t)) :
    ∑ t ∈ Finset.range T, grow t ≤ tol0 / (1 - ρ) + ∑ t ∈ Finset.range T, radius t := by
  have h1 : ∑ t ∈ Finset.range T, grow t
      ≤ ∑ t ∈ Finset.range T, (tol0 * ρ ^ t + radius t) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ha : 0 ≤ tol0 * ρ ^ t := mul_nonneg htol0 (pow_nonneg hρ0 _)
    have hb : 0 ≤ radius t := hr0 t
    exact (hg t (Finset.mem_range.mp ht)).trans (by
      by_cases h : tol0 * ρ ^ t ≤ radius t
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left (le_of_not_ge h)]; linarith)
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ t ∈ Finset.range T, tol0 * ρ ^ t ≤ tol0 / (1 - ρ) :=
    geom_sum_le_bound tol0 ρ htol0 hρ0 hρ1 T
  linarith


/-- **Нижняя граница скорости затухания допуска.** Чтобы floor-условие `tol_t ≥ radius`
  (гейт остаётся мощным, `worst_gate_blind_below_radius`) выполнялось на горизонте
  `t ≤ T`, достаточно `ρ^T ≥ radius/tol₀`, т.е. `ρ ≥ (radius/tol₀)^{1/T}`; бюджет
  забывания при этом `tol₀/(1−ρ)` (`tol_floor_sum_bound`). -/
theorem rho_lower_bound_for_floor (tol0 radius ρ : ℝ) (T : ℕ) (htol0 : 0 < tol0)
    (hr : 0 < radius) (hrho : 0 < ρ) (hρ1 : ρ < 1)
    (hfloor : (radius / tol0) ^ ((1 : ℝ) / T) ≤ ρ) :
    radius ≤ tol0 * ρ ^ T := by
  have hT : (0:ℝ) < T := by
    have : T ≠ 0 := by
      intro h0; rw [h0] at hfloor; norm_num at hfloor; linarith
    exact_mod_cast Nat.pos_of_ne_zero this
  have h1 : Real.log ((radius / tol0) ^ ((1 : ℝ) / T)) ≤ Real.log ρ :=
    Real.log_le_log (Real.rpow_pos_of_pos (div_pos hr htol0) _) hfloor
  rw [Real.log_rpow (div_pos hr htol0)] at h1
  have hlog : Real.log (radius / tol0) ≤ T * Real.log ρ := by
    have h2 := mul_le_mul_of_nonneg_right h1 hT.le
    have hid : ((1:ℝ) / T) * Real.log (radius / tol0) * T = Real.log (radius / tol0) := by
      field_simp
    rw [hid] at h2
    simpa [mul_comm] using h2
  have hexp : Real.exp (Real.log (radius / tol0)) ≤ Real.exp (T * Real.log ρ) :=
    Real.exp_le_exp.2 hlog
  have hpow : Real.exp ((T:ℝ) * Real.log ρ) = ρ ^ T := by
    rw [← Real.rpow_natCast ρ T, Real.rpow_def_of_pos hrho, mul_comm]
  rw [Real.exp_log (div_pos hr htol0), hpow] at hexp
  calc radius = tol0 * (radius / tol0) := by field_simp
    _ ≤ tol0 * ρ ^ T := mul_le_mul_of_nonneg_left hexp htol0.le

end DecayTol

open Classical in
/-- **Выбор лучшего из K кандидатов (best-of-K).** `K` состояний блока
оцениваются на одной парной выборке; выбор `s*` (любое правило, например
`argmax` нижней границы) ложен (`E[D] + tail ≤ g₀`), только если ложен хоть
один из допущенных. При бюджете `δ/K` на состояние вероятность ложного
выбора ≤ `δ`. -/
theorem best_of_K_false_select_le {n K : ℕ} (hK : 0 < K) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : Fin K → V → ℝ) (c : ℝ) (hc : 0 ≤ c) (sig : ℝ) (hsig : 0 < sig)
    (hvar : ∀ s, ∑ v, q v * (clip c (D s v) - ∑ v', q v' * clip c (D s v'))^2 ≤ sig)
    (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδK : δ / K < 1) (g₀ : ℝ)
    (pick : (Fin n → V) → Fin K)
    (hmean : ∀ s, ∑ v, q v * D s v + ∑ v, q v * max 0 (-c - D s v) ≤ g₀) :
    prodPq (fun _ : Fin n => q)
        (fun ω => let s := pick ω
          ¬ ((∑ i, clip c (D s (ω i))) / n - radius sig (2 * c) n (δ / K) > g₀)) ≥ 1 - δ := by
  have hsingle : ∀ s : Fin K,
      prodPq (fun _ : Fin n => q)
        (fun ω => ¬ ((∑ i, clip c (D s (ω i))) / n - radius sig (2 * c) n (δ / K) > g₀))
        ≥ 1 - δ / K :=
    fun s => admit_false_le_clipped_one_sided q hq0 hq1 (D s) c hc sig hsig (hvar s) n hn
      (δ / K) (div_pos hδ (Nat.cast_pos.2 hK)) hδK g₀ (hmean s)
  classical
  have hp : IsProbSys (fun _ : Fin n => q) := fun _ => ⟨hq0, hq1⟩
  have hKc : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hK)
  have hbad : ∀ s : Fin K, prodPq (fun _ : Fin n => q)
        (fun ω => (∑ i, clip c (D s (ω i))) / n - radius sig (2 * c) n (δ / K) > g₀)
      ≤ δ / K := by
    intro s
    have h := hsingle s
    have hc' := prodPq_compl (fun _ : Fin n => q) hp
      (fun ω => (∑ i, clip c (D s (ω i))) / n - radius sig (2 * c) n (δ / K) > g₀)
    linarith
  have hu : prodPq (fun _ : Fin n => q)
        (fun ω => ∃ s : Fin K, (∑ i, clip c (D s (ω i))) / n
          - radius sig (2 * c) n (δ / K) > g₀) ≤ δ := by
    refine le_trans (admit_false_union_le (n := n) q hq0 hq1 (δ / K) K _ hbad) ?_
    rw [mul_div_cancel₀ _ hKc]
  have hmono : prodPq (fun _ : Fin n => q)
        (fun ω => ¬ ((∑ i, clip c (D (pick ω) (ω i))) / n
          - radius sig (2 * c) n (δ / K) > g₀))
      ≥ prodPq (fun _ : Fin n => q)
        (fun ω => ¬ ∃ s : Fin K, (∑ i, clip c (D s (ω i))) / n
          - radius sig (2 * c) n (δ / K) > g₀) :=
    prodPq_mono _ hp _ _ (fun ω hω hs => hω ⟨pick ω, hs⟩)
  have hc'' := prodPq_compl (fun _ : Fin n => q) hp
      (fun ω => ∃ s : Fin K, (∑ i, clip c (D s (ω i))) / n
        - radius sig (2 * c) n (δ / K) > g₀)
  linarith
/-- **EB-радиус монотонен по дисперсии и диапазону.** Подстановка в радиус
меньших `sig`, `b` даёт меньший (менее консервативный) радиус. Поэтому
выборочные `b = max|d|`, `sig = var(d)` занижают радиус относительно
корректного, берущего априорные `sig`, `b`: теорема о ложном приёме к
такому радиусу неприменима. -/
theorem radius_mono (sig b sig' b' n α : ℝ) (hα : 0 < α) (hα2 : α < 1)
    (hs : 0 ≤ sig) (hs' : sig' ≤ sig) (hb : 0 ≤ b) (hb' : b' ≤ b) (hn : 0 < n) :
    radius sig' b' n α ≤ radius sig b n α := by
  unfold radius
  have hL : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by
    rw [le_div_iff₀ hα]; linarith)
  have h1 : 2 * sig' * Real.log (2 / α) / n ≤ 2 * sig * Real.log (2 / α) / n := by
    gcongr
  have h2 : 2 * b' * Real.log (2 / α) / n ≤ 2 * b * Real.log (2 / α) / n := by
    gcongr
  have hns : 0 ≤ 2 * sig * Real.log (2 / α) / n := by positivity
  have hnb : 0 ≤ 2 * b * Real.log (2 / α) / n := by positivity
  exact add_le_add (Real.sqrt_le_sqrt (by nlinarith)) h2
/-- **Фиксированное состояние блока — одна гипотеза.** Если `s₀` выбрано по выборке,
не зависящей от проверочной, то на проверочной выборке `s₀` — константа и применима
граница для одного состояния с полным бюджетом `α` (без деления на число состояний `K`,
как в `best_of_K_false_select_le`). -/
theorem fixed_state_false_accept_le {V : Type} [Fintype V] [Nonempty V] {n : ℕ}
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    {K : ℕ} (D : Fin K → V → ℝ) (s₀ : Fin K) (c : ℝ) (hc : 0 ≤ c) (sig : ℝ) (hsig : 0 < sig)
    (hvar : ∑ v, q v * (clip c (D s₀ v) - ∑ v', q v' * clip c (D s₀ v'))^2 ≤ sig)
    (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (g₀ : ℝ)
    (hμ : ∑ v, q v * D s₀ v + ∑ v, q v * max 0 (|D s₀ v| - c) ≤ g₀) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ¬ ((∑ i, clip c (D s₀ (ω i))) / n - radius sig (2 * c) n α > g₀)) ≥ 1 - α :=
  admit_false_le_clipped q hq0 hq1 (D s₀) c hc sig hsig hvar n hn α hα hα2 g₀ hμ

/-- **Цена best-of-K на общей выборке:** избыток радиуса при бюджете `α/K` против
`α` равен `√(2σ/n)·(√L_K − √L) + (2b/n)·(L_K − L)`, где `L = ln(2/α)`,
`L_K = ln(2K/α)`. При `n = 2048`, `c = 0.1` (`b = 2c`), `K = 61`, `α = 0.05`
линейная часть `2b·(L_K − L)/n = 0.4·4.11/2048 ≈ 0.0008` — сравнима с удвоением
выборки, но выбор по отдельной выборке в ~20 раз дешевле. -/
theorem radius_split_cost (sig b n α : ℝ) (K : ℝ) (hsig : 0 ≤ sig)
    (hn : 0 < n) (hα : 0 < α) (hα2 : α < 1) (hK : 1 ≤ K) :
    radius sig b n (α / K) - radius sig b n α
      = Real.sqrt (2 * sig / n) * (Real.sqrt (Real.log (2 * K / α)) - Real.sqrt (Real.log (2 / α)))
        + (2 * b / n) * (Real.log (2 * K / α) - Real.log (2 / α)) := by
  have hLa : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hLK : Real.log (2 * K / α) = Real.log (2 / α) + Real.log K := by
    rw [show (2 * K / α : ℝ) = (2 / α) * K by field_simp]
    exact Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt hK0)
  have hsn : 0 ≤ 2 * sig / n := by positivity
  have hs : Real.sqrt (2 * sig * Real.log (2 * K / α) / n)
      = Real.sqrt (2 * sig / n) * Real.sqrt (Real.log (2 * K / α)) := by
    rw [show (2 * sig * Real.log (2 * K / α) / n : ℝ) = (2 * sig / n) * Real.log (2 * K / α) by ring,
      Real.sqrt_mul hsn]
  have hdiv : (2 / (α / K) : ℝ) = 2 * K / α := by field_simp
  rw [radius, radius, hdiv, hs]
  have hs2 : Real.sqrt (2 * sig * Real.log (2 / α) / n)
      = Real.sqrt (2 * sig / n) * Real.sqrt (Real.log (2 / α)) := by
    rw [show (2 * sig * Real.log (2 / α) / n : ℝ) = (2 * sig / n) * Real.log (2 / α) by ring,
      Real.sqrt_mul hsn]
  rw [hs2]; ring

/-- **ADOPT-гейт с MDL-штрафом.** Кандидат принимается, если парный выигрыш CE минус
`lam·(прирост закодированных байтов на символ)` превышает радиус: `gain − lam·c − r > g₀`. -/
def adoptMDL (gain c lam r g₀ : ℝ) : Prop := gain - lam * c - r > g₀

open Classical in
/-- **Ложный ADOPT маловероятен.** Если истинный выигрыш CE не превосходит `g₀ + lam·c`
(кандидат не окупает свои байты), то вероятность приёма не выше `α`. Штраф за байты —
постоянный сдвиг парной разности, поэтому центрение, диапазон и дисперсия не меняются. -/
theorem adoptMDL_false_le (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hbnd : ∀ v, |D v - ∑ v' : V, q v' * D v'| ≤ b)
    (sig : ℝ) (hsig : 0 < sig) (hvar : ∑ v, q v * (D v - ∑ v' : V, q v' * D v') ^ 2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (g₀ c lam : ℝ)
    (hμ : ∑ v, q v * D v ≤ g₀ + lam * c) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ¬ adoptMDL ((∑ i, D (ω i)) / n) c lam (radius sig b n α) g₀) ≥ 1 - α := by
  have hmean : ∑ v, q v * (lam * c) = lam * c := by rw [← Finset.sum_mul, hq1, one_mul]
  have eD : ∀ v : V, D v - lam * c - ∑ v' : V, q v' * (D v' - lam * c)
      = D v - ∑ v' : V, q v' * D v' := by
    intro v
    simp only [mul_sub, Finset.sum_sub_distrib, hmean]
    ring
  have hvar' : ∑ v, q v * ((D v - lam * c) - ∑ v' : V, q v' * (D v' - lam * c)) ^ 2 ≤ sig := by
    calc ∑ v, q v * ((D v - lam * c) - ∑ v' : V, q v' * (D v' - lam * c)) ^ 2
        = ∑ v, q v * (D v - ∑ v' : V, q v' * D v') ^ 2 :=
          Finset.sum_congr rfl fun v _ => by rw [eD v]
      _ ≤ sig := hvar
  have hμ' : ∑ v, q v * (D v - lam * c) ≤ g₀ := by
    simp only [mul_sub, Finset.sum_sub_distrib, hmean]
    linarith [hμ]
  have eavg : ∀ ω : Fin n → V, (∑ i, (D (ω i) - lam * c)) / (n : ℝ)
      = (∑ i, D (ω i)) / (n : ℝ) - lam * c := by
    intro ω
    rw [Finset.sum_sub_distrib]
    have hc : (∑ _i : Fin n, lam * c) = (n : ℝ) * (lam * c) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [hc]
    field_simp
  simp only [adoptMDL, ← eavg]
  exact admit_false_le_shifted q hq0 hq1 (fun v => D v - lam * c) b hb
    (fun v => by rw [eD v]; exact hbnd v) sig hsig hvar' n hn α hα hα2 g₀ hμ'
/-- **Гейт забывания.** Шаг принимается, только если измеренный прирост CE на старых данных
`D` не превосходит `ε − r`. Если истинное забывание `μ = E[D] > ε`, вероятность принять
шаг ≤ `α`: EB на центрированной разности `D − μ` даёт нижний хвост. -/
theorem forget_gate_false_le (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hbnd : ∀ v, |D v - ∑ v' : V, q v' * D v'| ≤ b)
    (sig : ℝ) (hsig : 0 < sig) (hvar : ∑ v, q v * (D v - ∑ v' : V, q v' * D v') ^ 2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (ε : ℝ)
    (hμ : ε < ∑ v, q v * D v) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ¬ ((∑ i, D (ω i)) / (n : ℝ) ≤ ε - radius sig b n α)) ≥ 1 - α := by
  set μ : ℝ := ∑ v, q v * D v with hμdef
  have hsum : (∑ v, q v * (D v - μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hμdef, ← Finset.sum_mul, hq1, one_mul, sub_self]
  have hXm : ∀ t pref, ∑ v, q v * diffX (fun v => D v - μ) (t+1) (Fin.snoc pref v) = 0 := by
    intro t pref; simp only [diffX, Fin.snoc_last, hsum]
  have hbnd' : ∀ v : V, |D v - μ| ≤ b := hbnd
  have hXb : ∀ t pref, |diffX (fun v => D v - μ) t pref| ≤ b := by
    intro t pref
    match t, pref with
    | 0, _ => simp [diffX]; exact hb
    | k+1, p => simp only [diffX]; exact hbnd' _
  have hvar' : ∀ t pref, ∑ v, q v * (diffX (fun v => D v - μ) (t+1) (Fin.snoc pref v)) ^ 2
      ≤ sig := by
    intro t pref; simp only [diffX, Fin.snoc_last]; exact hvar
  have hEB := empirical_bernstein_mean_bound q hq0 hq1 (diffX (fun v => D v - μ)) b hb hXb
    sig hsig hXm hvar' n hn α hα hα2
  have hsumD : ∀ ω : Fin n → V, azumaSum (diffX (fun v => D v - μ)) n ω = ∑ i, (D (ω i) - μ) := by
    intro ω; exact diffX_sum (fun v => D v - μ) n ω
  have hmono := prodPq_mono (fun _ : Fin n => q) (fun i => ⟨fun v => hq0 v, hq1⟩)
    (fun ω => |azumaSum (diffX (fun v => D v - μ)) n ω / (n : ℝ)| < radius sig b n α)
    (fun ω => ¬ ((∑ i, D (ω i)) / (n : ℝ) ≤ ε - radius sig b n α))
    (by
      intro ω habs hac
      rw [hsumD ω] at habs
      have hle := (abs_lt.1 habs).1
      have havg : (∑ i, (D (ω i) - μ)) / (n : ℝ) = (∑ i, D (ω i)) / (n : ℝ) - μ := by
        have hc : (∑ _i : Fin n, μ) = (n : ℝ) * μ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_sub_distrib, hc]; field_simp
      rw [havg] at hle
      have hμ' : ε < μ := hμ
      linarith)
  simp only [radius] at hmono
  exact hEB.trans hmono
/-! ### Правило кода paired_gain_lcb безопасно (хвост в правиле — строже теоремы) -/
theorem code_rule_implies_theorem_rule (c : ℝ) (n : ℕ) (d : Fin n → ℝ) (sig r g₀ α : ℝ)
    (h : (∑ i, clip c (d i)) / n - (∑ i, max 0 (-c - d i)) / n - radius sig r n α > g₀) :
    (∑ i, clip c (d i)) / n - radius sig r n α > g₀ := by
  have htail : 0 ≤ (∑ i, max 0 (-c - d i)) / n := by positivity
  linarith

/-- **Правило кода paired_gain_lcb безопасно.** Код принимает по
`mean(clip c d) − mean((−c−d)₊) − radius > g₀` — это **строже**, чем правило теоремы
`admit_false_le_clipped_one_sided` (`mean(clip c d) − radius > g₀`): событие кода —
подмножество события теоремы, значит его вероятность ≤ α при тех же посылках. -/
theorem admit_false_le_code_rule {V : Type} [Fintype V] [Nonempty V] (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (D : V → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (sig : ℝ) (hsig : 0 < sig)
    (hvar : ∑ v, q v * (clip c (D v) - ∑ v', q v' * clip c (D v'))^2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (g₀ : ℝ)
    (hμ : ∑ v, q v * D v + ∑ v, q v * max 0 (-c - D v) ≤ g₀) :
    prodPq (fun _ : Fin n => q)
      (fun ω : Fin n → V =>
        ¬ ((∑ i, clip c (D (ω i))) / n - (∑ i, max 0 (-c - D (ω i))) / n
            - radius sig (2 * c) n α > g₀)) ≥ 1 - α := by
  have himpl : ∀ ω : Fin n → V,
      ((∑ i, clip c (D (ω i))) / n - (∑ i, max 0 (-c - D (ω i))) / n
          - radius sig (2 * c) n α > g₀) →
      ((∑ i, clip c (D (ω i))) / n - radius sig (2 * c) n α > g₀) :=
    fun ω h => code_rule_implies_theorem_rule c n (fun i => D (ω i)) sig (2 * c) g₀ α h
  have hgood : ∀ ω : Fin n → V,
      (¬ ((∑ i, clip c (D (ω i))) / n - radius sig (2 * c) n α > g₀)) →
      (¬ ((∑ i, clip c (D (ω i))) / n - (∑ i, max 0 (-c - D (ω i))) / n
            - radius sig (2 * c) n α > g₀)) :=
    fun ω h hcode => h (himpl ω hcode)
  have hmain := admit_false_le_clipped_one_sided q hq0 hq1 D c hc sig hsig hvar n hn α hα hα2 g₀ hμ
  have hsys : IsProbSys (fun _ : Fin n => q) := fun _ => ⟨hq0, hq1⟩
  have hmono := prodPq_mono (fun _ : Fin n => q) hsys
    (fun ω : Fin n → V => ¬ ((∑ i, clip c (D (ω i))) / n - radius sig (2 * c) n α > g₀))
    (fun ω : Fin n → V => ¬ ((∑ i, clip c (D (ω i))) / n - (∑ i, max 0 (-c - D (ω i))) / n
        - radius sig (2 * c) n α > g₀)) hgood
  linarith
/-! ### Anytime-распределение против δ/t при остановке по данным -/
/-- **Телескопирующее anytime-распределение**: сумма `1/(t(t+1))` по `t = 1..n+1`
равна `1 − 1/(n+2) ≤ 1`. Корректная замена кодовому `δ/t` при остановке по данным. -/
theorem telescoping_inv_succ (n : ℕ) :
    (∑ t ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))) = 1 - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      field_simp
      ring

/-- **Кодовое распределение `δ/t` не суммируемо** (блоки степеней двойки): сумма `1/t` по
`t ∈ [2^k, 2^{k+1})` не меньше `1/2`. Поэтому union bound с радиусом `δ/t` **не** покрывает
остановку по данным (stall < 3 в коде): для любого порога сумма его превосходит. -/
theorem dyadic_block_lower (k : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (t : ℝ) := by
  have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1) : ℕ)).card = 2 ^ k := by
    rw [Nat.card_Ico, pow_succ]
    have h1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hpow : (0 : ℝ) < (2 ^ (k + 1) : ℕ) := by positivity
  calc (1 / 2 : ℝ) = ((Finset.Ico (2 ^ k) (2 ^ (k + 1) : ℕ)).card : ℝ) / (2 ^ (k + 1) : ℕ) := by
        rw [hcard, pow_succ]; push_cast; field_simp
    _ ≤ ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) : ℕ), (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
        exact le_refl _
    _ ≤ ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (t : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht2 : (t : ℕ) ≤ (2 ^ (k + 1) : ℕ) := le_of_lt (Finset.mem_Ico.mp ht).2
        have htpos : (0 : ℝ) < (t : ℕ) := by
          have hlo := (Finset.mem_Ico.mp ht).1
          have h1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
          have : (1 : ℕ) ≤ t := by omega
          exact_mod_cast this
        refine (div_le_div_iff₀ hpow htpos).mpr ?_
        rw [one_mul, one_mul]
        exact Nat.cast_le.mpr ht2
/-! ## Радиус Lean и радиус кода: код консервативнее по свободному члену -/

open Real

/-- **Свободный член радиуса кода не меньше Lean-овского.** `2/n ≤ 14/(3(n−1))` при `n ≥ 2`,
умноженное на `b·ln(2/δ) > 0`. -/
theorem code_free_term_ge_lean (b n δ : ℝ) (hb : 0 < b) (hn : 2 ≤ n)
    (hδ : 0 < δ) (hδ2 : δ < 2) :
    2 * b * log (2 / δ) / n ≤ 14 * b * log (2 / δ) / (3 * (n - 1)) := by
  have h1lt : 1 < 2 / δ := by
    rw [one_lt_div (by linarith : (0 : ℝ) < δ)]
    linarith
  have hlog : 0 < log (2 / δ) := Real.log_pos h1lt
  have hn1 : 0 < n - 1 := by linarith
  have hpos : 0 < b * log (2 / δ) := mul_pos hb hlog
  have hfrac : (2 : ℝ) / n ≤ 14 / (3 * (n - 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  calc 2 * b * log (2 / δ) / n = (2 / n) * (b * log (2 / δ)) := by field_simp
    _ ≤ (14 / (3 * (n - 1))) * (b * log (2 / δ)) := mul_le_mul_of_nonneg_right hfrac hpos.le
    _ = 14 * b * log (2 / δ) / (3 * (n - 1)) := by field_simp

/-- **Радиус кода не меньше радиуса Lean.** Код (`trunk_ops.py`, paired_margin_eb_clipped):
`√(2σL/n) + 14·b·L/(3(n−1))`. Lean (`radius`): `√(2σL/n) + 2bL/n`. Квадратные корни
совпадают; свободный член — по `code_free_term_ge_lean`. Следовательно все Lean-теоремы
о пороге отзыва дают **нижнюю** границу порога кода (код консервативнее). -/
theorem code_radius_ge_lean (sig b n δ : ℝ) (hb : 0 < b)
    (hn : 2 ≤ n) (hδ : 0 < δ) (hδ2 : δ < 2) :
    radius sig b n δ ≤ sqrt (2 * sig * log (2 / δ) / n) + 14 * b * log (2 / δ) / (3 * (n - 1)) := by
  unfold radius
  have h := code_free_term_ge_lean b n δ hb hn hδ hδ2
  linarith

/-- **Критерий доказанного вреда и его свойства.** Вред `harm`, радиус `r ≥ 0`;
`proven = harm − r` — нижняя граница. Гейт срабатывает (в коде — флаг beyond) ⟺ `proven > tol`.
Если `proven ≤ 0`, вред не доказан **ни при каком** `tol ≥ 0`. -/
theorem harm_not_proven_of_nonpos (harm r tol : ℝ) (hr : 0 ≤ r) (htol : 0 ≤ tol)
    (hp : harm - r ≤ 0) : ¬ (harm - r > tol) := by
  intro hgt
  have h0 : 0 < harm - r := lt_of_le_of_lt htol hgt
  linarith

/-- **Отсутствие доказанного вреда не означает отсутствие вреда.** Сырой `harm` может
быть строго положительным, пока он не превышает радиус: `0 < harm ≤ r` даёт
`proven ≤ 0` при положительном вреде. Это точное описание прогона: вред хвосту > 0
в 51.6 % приёмов, `proven` < 0 во всех 343. -/
theorem harm_pos_but_not_proven (harm r : ℝ) (h0 : 0 < harm) (hr : harm ≤ r) :
    0 < harm ∧ harm - r ≤ 0 := ⟨h0, by linarith⟩

/-- **Потолок среднего клипнутого вреда.** Каждое клипнутое значение не превосходит `c`,
поэтому их среднее тоже не превосходит `c`. -/
theorem clipped_mean_le_c (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (d : Fin n → ℝ) :
    (∑ i, clip c (d i)) / (n : ℝ) ≤ c := by
  by_cases hn : n = 0
  · simp [hn]; exact hc
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hs : ∑ i, clip c (d i) ≤ ∑ _i : Fin n, c := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := clip_abs_le c (d i) hc
      linarith [(abs_le.mp h1).2]
    have h2 : (∑ _i : Fin n, c) = (n : ℝ) * c := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [div_le_iff₀ hnpos]
    linarith [h2]

/-- **Потолок доказуемого вреда.** Нижняя граница вреда
`lcb = mean(clip_c(h)) − tail − r` не превосходит `c − r`: клип ограничивает не только
радиус, но и саму доказуемую величину. Следствие для выбора константы: чтобы доказать
равномерный вред `H`, нужно `c ≥ H + r`. Замер P2-80 на 25 волокнах: потолок при
`c = 0.05 / 1 / 3` равен `0.036 / 0.850 / 2.580` ната. -/
theorem harm_lcb_le_ceiling (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (h : Fin n → ℝ)
    (tail r : ℝ) (ht : 0 ≤ tail) :
    (∑ i, clip c (h i)) / (n : ℝ) - tail - r ≤ c - r := by
  have := clipped_mean_le_c c hc n h
  linarith

end Hagi.Probability.PairedGain
