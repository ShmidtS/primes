/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Architecture.CortexFiber
import Hagi.Core.FrobOuter

set_option linter.style.header false

/-!
# AlignedMerge: штраф за рассогласование

* `dotCS` — Коши–Шварц для `dotProduct`, квадратичная форма.
* `frobSubord` — норма Фробениуса подчинена:
  `(M *ᵥ w) ⬝ᵥ (M *ᵥ w) ≤ frobSq M * (w ⬝ᵥ w)`.
* `misalignCross` — перекрёстный член слияния удовлетворяет
  `((V *ᵥ r) ⬝ᵥ (W *ᵥ s)) ^ 2 ≤
  frobSq (Vᵀ * W) * (r ⬝ᵥ r) * (s ⬝ᵥ s)`.
* `mergeEnergyPerturbed` — при ортонормированных `V`, `W`
  объединённая энергия отклоняется от пифагорова значения
  `(r ⬝ᵥ r) + (s ⬝ᵥ s)` by at most
  `2 * (frobSq (Vᵀ * W)).sqrt * (r ⬝ᵥ r).sqrt * (s ⬝ᵥ s).sqrt`.

Версия с главными углами (спектральная) не формализована.
-/

namespace Hagi.Architecture

open Finset Matrix

/-- Квадрат нормы Фробениуса матрицы (бюджет
рассогласования). -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Hagi.Core.frobSq M

/-- Коши–Шварц для dotProduct, квадратичная форма. -/
theorem dotCS {n : ℕ} (a b : Fin n → ℝ) :
    (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  unfold dotProduct
  have h := sum_mul_sq_le_sq_mul_sq univ a b
  simp only [← pow_two] at h ⊢
  exact h

/-- Норма Фробениуса подчинена: применение M стоит не
более frobSq(M) раз входной энергии (неравенство
Коши–Шварца по строкам). -/
theorem frobSubord {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin n → ℝ) :
    (M *ᵥ w) ⬝ᵥ (M *ᵥ w) ≤ frobSq M * (w ⬝ᵥ w) := by
  have key : ∀ i : Fin m,
      (∑ j, M i j * w j) ^ 2
        ≤ (∑ j, (M i j) ^ 2) * (∑ j, (w j) ^ 2) :=
    fun i => sum_mul_sq_le_sq_mul_sq univ (fun j => M i j) w
  unfold frobSq Hagi.Core.frobSq dotProduct
  simp only [pow_two, Matrix.mulVec]
  show (∑ i, (∑ j, M i j * w j) * (∑ j, M i j * w j))
      ≤ (∑ i, ∑ j, M i j * M i j) * (∑ i, w i * w i)
  have key : ∀ i : Fin m,
      (∑ j, M i j * w j) * (∑ j, M i j * w j)
        ≤ (∑ j, M i j * M i j) * (∑ j, w j * w j) := by
    intro i
    have h := sum_mul_sq_le_sq_mul_sq univ (fun j => M i j) w
    simp only [pow_two] at h
    exact h
  calc (∑ i, (∑ j, M i j * w j) * (∑ j, M i j * w j))
      ≤ ∑ i, ((∑ j, M i j * M i j) * (∑ j, w j * w j)) :=
        Finset.sum_le_sum fun i _ => key i
    _ = (∑ i, ∑ j, M i j * M i j) * (∑ j, w j * w j) := by
        rw [← Finset.sum_mul]

/-- Перекрёстный член слияния двух волокон удовлетворяет
`((V *ᵥ r) ⬝ᵥ (W *ᵥ s)) ^ 2 ≤ frobSq (Vᵀ * W) * (r ⬝ᵥ r) * (s ⬝ᵥ s)`;
выровненные волокна (`Vᵀ * W = 0`) не платят ничего. -/
theorem misalignCross {d r1 r2 : ℕ} (V : Matrix (Fin d) (Fin r1) ℝ)
    (W : Matrix (Fin d) (Fin r2) ℝ)
    (r : Fin r1 → ℝ) (s : Fin r2 → ℝ) :
    ((V *ᵥ r) ⬝ᵥ (W *ᵥ s)) ^ 2
      ≤ frobSq (Vᵀ * W) * (r ⬝ᵥ r) * (s ⬝ᵥ s) := by
  have hgram : (V *ᵥ r) ⬝ᵥ (W *ᵥ s) = r ⬝ᵥ ((Vᵀ * W) *ᵥ s) := by
    rw [Matrix.dotProduct_mulVec, mulVec_vecMul_gram, Matrix.dotProduct_mulVec]
  rw [hgram]
  have h1 := dotCS r ((Vᵀ * W) *ᵥ s)
  have h2 := frobSubord (Vᵀ * W) s
  have hfrob : 0 ≤ frobSq (Vᵀ * W) := by
    unfold frobSq
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  have hr : 0 ≤ r ⬝ᵥ r := by
    unfold dotProduct
    apply Finset.sum_nonneg
    intro i _
    exact mul_self_nonneg _
  have hs : 0 ≤ s ⬝ᵥ s := by
    unfold dotProduct
    apply Finset.sum_nonneg
    intro i _
    exact mul_self_nonneg _
  calc (r ⬝ᵥ ((Vᵀ * W) *ᵥ s)) ^ 2
      ≤ (r ⬝ᵥ r) * (((Vᵀ * W) *ᵥ s) ⬝ᵥ ((Vᵀ * W) *ᵥ s)) := h1
    _ ≤ (r ⬝ᵥ r) * (frobSq (Vᵀ * W) * (s ⬝ᵥ s)) :=
          mul_le_mul_of_nonneg_left h2 hr
    _ = frobSq (Vᵀ * W) * (r ⬝ᵥ r) * (s ⬝ᵥ s) := by ring

/-- При ортонормированных базисах волокон `V` и `W` объединённая
энергия отклоняется от пифагорова значения `(r ⬝ᵥ r) + (s ⬝ᵥ s)`
не более чем на `2 * (frobSq (Vᵀ * W)).sqrt * (r ⬝ᵥ r).sqrt *
(s ⬝ᵥ s).sqrt`. -/
theorem mergeEnergyPerturbed {d r1 r2 : ℕ} (V : Matrix (Fin d) (Fin r1) ℝ)
    (W : Matrix (Fin d) (Fin r2) ℝ)
    (hV : IsOrthoCol V) (hW : IsOrthoCol W)
    (r : Fin r1 → ℝ) (s : Fin r2 → ℝ) :
    (V *ᵥ r + W *ᵥ s) ⬝ᵥ (V *ᵥ r + W *ᵥ s)
      ≤ (r ⬝ᵥ r) + (s ⬝ᵥ s)
        + 2 * (frobSq (Vᵀ * W)).sqrt * (r ⬝ᵥ r).sqrt * (s ⬝ᵥ s).sqrt := by
  have hsplit : (V *ᵥ r + W *ᵥ s) ⬝ᵥ (V *ᵥ r + W *ᵥ s)
      = (V *ᵥ r) ⬝ᵥ (V *ᵥ r) + 2 * ((V *ᵥ r) ⬝ᵥ (W *ᵥ s))
        + (W *ᵥ s) ⬝ᵥ (W *ᵥ s) := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]
    linarith [dotProduct_comm (V *ᵥ r) (W *ᵥ s)]
  have hfrob : 0 ≤ frobSq (Vᵀ * W) := by
    unfold frobSq
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  have hr : 0 ≤ r ⬝ᵥ r := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs : 0 ≤ s ⬝ᵥ s := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set X : ℝ := (frobSq (Vᵀ * W)).sqrt * (r ⬝ᵥ r).sqrt * (s ⬝ᵥ s).sqrt with hXdef
  have hXpos : 0 ≤ X := by
    rw [hXdef]
    positivity
  have hXsq : X ^ 2 = frobSq (Vᵀ * W) * (r ⬝ᵥ r) * (s ⬝ᵥ s) := by
    rw [hXdef, mul_pow, mul_pow, Real.sq_sqrt hfrob, Real.sq_sqrt hr,
      Real.sq_sqrt hs]
  have hcrossle : (V *ᵥ r) ⬝ᵥ (W *ᵥ s) ≤ X :=
    le_of_sq_le_sq (by
      rw [hXsq]
      exact misalignCross V W r s) hXpos
  rw [hsplit, orthoNorm V hV r, orthoNorm W hW s]
  nlinarith [hcrossle, hXpos]

section MergeJensen

/-- **Слияние усреднением не хуже среднего энергий (h_emp_merge с G = 0 гарантированно).**
Для квадратичной энергии `E w = ‖w − y‖²` (или `‖X w − y‖²` по линейности):
`‖(a+b)/2 − y‖² = ½‖a−y‖² + ½‖b−y‖² − ¼‖a−b‖²`, поэтому `E(merged) ≤ Emean` —
зазор `G = ¼‖a−b‖² ≥ 0` (растёт с рассогласованием: после Procrustes/Re-Basin
выравнивания `‖a−b‖²` уменьшается, но и G — это бонус к гарантии, не риск).
Для CE по логитам (выпуклая) — то же по Йенсену. -/
theorem merge_jensen_quad {n : ℕ} (a b y : Fin n → ℝ) :
    (∑ i, (((a i + b i) / 2 - y i)) ^ 2)
      = (∑ i, (a i - y i) ^ 2) / 2 + (∑ i, (b i - y i) ^ 2) / 2
        - (∑ i, (a i - b i) ^ 2) / 4 := by
  have h : ∀ i, ((a i + b i) / 2 - y i) ^ 2
      = (a i - y i) ^ 2 / 2 + (b i - y i) ^ 2 / 2 - (a i - b i) ^ 2 / 4 := by
    intro i
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]

/-- **Следствие: `E merged ≤ Emean`** (h_emp_merge с G = ¼‖a−b‖²). -/
theorem merge_energy_le_mean {n : ℕ} (a b y : Fin n → ℝ) :
    (∑ i, ((a i + b i) / 2 - y i) ^ 2) + (∑ i, (a i - b i) ^ 2) / 4
      ≤ (∑ i, (a i - y i) ^ 2) / 2 + (∑ i, (b i - y i) ^ 2) / 2 := by
  rw [merge_jensen_quad]
  linarith

/-- **Ошибка слияния не превышает худшей из сливаемых веток.** Из `merge_energy_le_mean`
с `G = ¼‖a−b‖² ≥ 0`: `E merged ≤ (E a + E b)/2 ≤ max E a E b`. Поэтому merger двух
веток (после Procrustes-выравнивания — с меньшим G) — это QuantEvent с гарантированным
`E' ≤ E_before` (если обе ветки имели ошибку ≤ E_before): биты убывают (одна ветка вместо
двух), CE не растёт. Merger — путь роста, который окупается сразу, в отличие от widen
(14t–14v: widen требует долгого хвоста обучения). -/
theorem merge_error_le_max {n : ℕ} (a b y : Fin n → ℝ) :
    (∑ i, ((a i + b i) / 2 - y i) ^ 2)
      ≤ max (∑ i, (a i - y i) ^ 2) (∑ i, (b i - y i) ^ 2) := by
  have h := merge_energy_le_mean a b y
  have hG : (0:ℝ) ≤ (∑ i, (a i - b i) ^ 2) / 4 := by positivity
  have hmax : (∑ i, (a i - y i) ^ 2) / 2 + (∑ i, (b i - y i) ^ 2) / 2
      ≤ max (∑ i, (a i - y i) ^ 2) (∑ i, (b i - y i) ^ 2) := by
    rcases le_total (∑ i, (a i - y i) ^ 2) (∑ i, (b i - y i) ^ 2) with h | h
    · rw [max_eq_right h]
      have : (∑ i, (a i - y i) ^ 2) / 2 ≤ (∑ i, (b i - y i) ^ 2) / 2 := by gcongr
      linarith
    · rw [max_eq_left h]
      have : (∑ i, (b i - y i) ^ 2) / 2 ≤ (∑ i, (a i - y i) ^ 2) / 2 := by gcongr
      linarith
  linarith

/-- **Merger как QuantEvent: E' ≤ E_before при обеих ветках ≤ E_before.** Если обе
ветки имели ошибку ≤ E₀, слияние даёт ошибку ≤ E₀, биты убывают на dB ≥ 0 —
`QuantEvent E mNorm B F lamB dB s s'` с `hE : E s' ≤ E s + lamB·dB/2` выполнено
тривиально (даже с E' ≤ E). -/
theorem merge_error_le_of_both {n : ℕ} (a b y : Fin n → ℝ) (E₀ : ℝ)
    (ha : (∑ i, (a i - y i) ^ 2) ≤ E₀) (hb : (∑ i, (b i - y i) ^ 2) ≤ E₀) :
    (∑ i, ((a i + b i) / 2 - y i) ^ 2) ≤ E₀ :=
  (merge_error_le_max a b y).trans (max_le ha hb)

/-- **Допустимость слияния: `E merged ≤ min(E a, E b) + λ_B·dB_m` при расхождении веток
`|E a − E b| ≤ 2·λ_B·dB_m`.** Из Йенсена `E merged ≤ (E a + E b)/2 = min + |E a − E b|/2`.
Раздельное обучение k шагов увеличивает расхождение `|E a − E b|` (ветки расходятся),
поэтому слияние оптимально делать при минимальном k, когда Economия бит покрывает
расхождение: `k* = min{k : |E_a(k) − E_b(k)| ≤ 2λ_B·dB_m}`. -/
theorem merge_admissible {n : ℕ} (a b y : Fin n → ℝ) (lamB dBm : ℝ)
    (hgap : |(∑ i, (a i - y i) ^ 2) - (∑ i, (b i - y i) ^ 2)| ≤ 2 * lamB * dBm) :
    (∑ i, ((a i + b i) / 2 - y i) ^ 2)
      ≤ min (∑ i, (a i - y i) ^ 2) (∑ i, (b i - y i) ^ 2) + lamB * dBm := by
  have hJ := merge_energy_le_mean a b y
  have habs := abs_le.1 hgap
  have hG : (0:ℝ) ≤ (∑ i, (a i - b i) ^ 2) / 4 := by positivity
  rcases le_total (∑ i, (a i - y i) ^ 2) (∑ i, (b i - y i) ^ 2) with h | h
  · rw [min_eq_left h]
    linarith [habs.1, habs.2]
  · rw [min_eq_right h]
    linarith [habs.1, habs.2]

/-- **Бюджет расхождения для merger из разных доменов.** Пусть начальное расхождение веток
`|E_a⁰ − E_b⁰| ≤ gap₀`, а раздельное обучение на разных доменах добавляет к расхождению
не больше `W_forget = Σ_t w_t·d_t` (w_t — forgetting rate, 14m: Σ w d ≤ W). Тогда
`|E_a − E_b| ≤ gap₀ + W_forget`, и слияние допустимо (14y) при
`gap₀ + W_forget ≤ 2·λ_B·dB_m`. Следствие: ветки из ОДНОГО домена (w = 0 ⇒ W_forget = 0)
сливаются при `gap₀ ≤ 2λ_B·dB_m` — всегда раньше, чем ветки из разных доменов. -/
theorem merge_gap_budget (Ea0 Eb0 Ea Eb lamB dBm gap0 Wf : ℝ)
    (_hWf : 0 ≤ Wf) (hgap0 : |Ea0 - Eb0| ≤ gap0)
    (hgrow : |Ea - Eb| ≤ |Ea0 - Eb0| + Wf)
    (hbudget : gap0 + Wf ≤ 2 * lamB * dBm) :
    |Ea - Eb| ≤ 2 * lamB * dBm := by
  linarith

/-- **Верхняя граница горизонта merger-цикла.** Раздельное обучение k шагов на чужих
доменах с forgetting rate w (const) даёт расхождение `gap(k) ≤ gap₀ + w·k` (15c);
слияние допустимо при `gap ≤ 2·λ_B·dB_m` (14y). Значит цикл обязан завершиться слиянием
при `k ≤ (2·λ_B·dB_m − gap₀)/w` — иначе расхождение превысит бюджет и merger-цикл
не окупится (останутся две ветки = widen без слияния, 14p: Ψ₄-убыток λ_B·δB). -/
theorem merge_k_upper (gap₀ w lamB dBm k : ℝ)
    (hw : 0 < w) (hgap : gap₀ + w * k ≤ 2 * lamB * dBm) :
    k ≤ (2 * lamB * dBm - gap₀) / w := by
  rw [le_div_iff₀ hw]
  linarith

/-- **Сходимость веток на одном домене (contraction).** Если обе ветки видят одинаковые
данные и градиент L-гладкий / μ-сильно выпуклый локально, шаги GD с `η ≤ 2/(L+μ)` дают
`gap(k+1) ≤ (1 − η·μ)·gap(k)` (стандартная contraction-оценка для разности траекторий).
Тогда `gap(k) ≤ (1 − ημ)ᵏ·gap₀ → 0`: на одном домене ветки-клоны НЕ расходятся, а сходятся —
merger допустим с самого начала (k* = 0, 15c) и расхождение не растёт с k. Merger-цикл
имеет смысл только при разных данных (15c: W_forget) или разной инициализации. -/
theorem branch_gap_contract (gap : ℕ → ℝ) (η μ : ℝ) (_hη : 0 < η) (_hμ : 0 ≤ μ) (hημ : η * μ ≤ 1)
    (hcontract : ∀ k, gap (k + 1) ≤ (1 - η * μ) * gap k) (hgap : ∀ k, 0 ≤ gap k) (k : ℕ) :
    gap k ≤ (1 - η * μ) ^ k * gap 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hcontract k
    have : (0:ℝ) ≤ gap k := hgap k
    calc gap (k + 1) ≤ (1 - η * μ) * gap k := h1
      _ ≤ (1 - η * μ) * ((1 - η * μ) ^ k * gap 0) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - η * μ) ^ (k + 1) * gap 0 := by ring

/-- **Следствие: на одном домене (w = 0, 15c) при contraction ветки сходятся — merger
допустим с k = 0** и `gap(k) ≤ gap₀ ≤ 2λ_B·dB_m` выполняется на любом k. -/
theorem merge_same_domain_admissible (gap : ℕ → ℝ) (η μ lamB dBm : ℝ)
    (hη : 0 < η) (hμ : 0 ≤ μ) (hημ : η * μ ≤ 1)
    (hcontract : ∀ k, gap (k + 1) ≤ (1 - η * μ) * gap k) (hgap : ∀ k, 0 ≤ gap k)
    (hb : gap 0 ≤ 2 * lamB * dBm) (k : ℕ) :
    gap k ≤ 2 * lamB * dBm := by
  have h := branch_gap_contract gap η μ hη hμ hημ hcontract hgap k
  have hgap0 : 0 ≤ gap 0 := hgap 0
  have : (1 - η * μ) ^ k * gap 0 ≤ gap 0 := by
    have : (0:ℝ) ≤ (1 - η * μ) ^ k * gap 0 := by positivity
    have hημ0 : (0:ℝ) ≤ η * μ := mul_nonneg hη.le hμ
    have h1 : (1 - η * μ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 hgap0]
  linarith

section MergeList

/-- Иерархическое слияние списка веток: `foldl` попарного усреднения от первого элемента. -/
noncomputable def mergeAvg {n : ℕ} (acc a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (acc i + a i) / 2

noncomputable def mergeList {n : ℕ} : List (Fin n → ℝ) → (Fin n → ℝ)
  | [] => 0
  | a :: t => t.foldl mergeAvg a

/-- **Иерархический merger: ошибка ≤ max ошибок всех веток.** Индукция по хвосту с
`merge_error_le_of_both` (14w): если каждая ветка имеет ошибку ≤ E₀, fold-слияние — тоже ≤ E₀,
а биты экономятся на (n−1)·dB_m. -/
theorem mergeList_error_le {n : ℕ} (y : Fin n → ℝ) (E₀ : ℝ) :
    ∀ l : List (Fin n → ℝ), l.length ≥ 1 → (∀ a ∈ l, (∑ i, (a i - y i) ^ 2) ≤ E₀) →
      (∑ i, (mergeList l i - y i) ^ 2) ≤ E₀ := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp)
  | cons a t ih =>
      intro hlen hall
      have ha : (∑ i, (a i - y i) ^ 2) ≤ E₀ := hall a List.mem_cons_self
      have hfold : ∀ (t' : List (Fin n → ℝ)) (acc : Fin n → ℝ), (∑ i, (acc i - y i) ^ 2) ≤ E₀ → (∀ c ∈ t', (∑ i, (c i - y i) ^ 2) ≤ E₀) →
          (∑ i, ((t'.foldl mergeAvg acc) i - y i) ^ 2) ≤ E₀ := by
        intro t'
        induction t' with
        | nil => intro acc hacc _; simpa using hacc
        | cons b t'' ih' =>
            intro acc hacc hall'
            have hb : (∑ i, (b i - y i) ^ 2) ≤ E₀ := hall' b List.mem_cons_self
            have hab := merge_error_le_of_both acc b y E₀ hacc hb
            have hrest : ∀ c ∈ t'', (∑ i, (c i - y i) ^ 2) ≤ E₀ :=
              fun c hc => hall' c (List.mem_cons_of_mem _ hc)
            have h := ih' _ hab hrest
            rw [List.foldl_cons]
            exact h
      have htail : ∀ c ∈ t, (∑ i, (c i - y i) ^ 2) ≤ E₀ :=
        fun c hc => hall c (List.mem_cons_of_mem _ hc)
      simpa [mergeList] using hfold t a ha htail

/-- **Дефект foldl-слияния: веса смещены к последним веткам.** `mergeList [a, b, a]` даёт
`(3a + b)/4`, а не равномерное `(2a + b)/3`: попарное усредление не ассоциативно. Для
иерархического merger нужен взвешенный fold с счётчиком (см. `mergeListW`). -/
theorem mergeList_skew (a b : Fin 1 → ℝ) :
    mergeList [a, b, a] = fun i => (3 * a i + b i) / 4 := by
  simp only [mergeList, List.foldl_cons, List.foldl_nil]
  funext i
  unfold mergeAvg
  fin_cases i
  ring

/-- Взвешенное слияние с счётчиком k = число уже усреднённых элементов:
`acc_k + (x − acc_k)/(k+1)` — бегущее среднее, равномерные веса. -/
noncomputable def mergeStepW {n : ℕ} (k : ℕ) (acc x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => acc i + (x i - acc i) / ((k : ℝ) + 1)

/-- `mergeListW l = (Σ a_i)/|l|` — равномерное среднее (бегущее среднее от первого элемента). -/
noncomputable def mergeListW {n : ℕ} (l : List (Fin n → ℝ)) : Fin n → ℝ :=
  (l.tail.foldl (fun p a => (p.1 + 1, mergeStepW p.1 p.2 a)) (1, l.headD 0)).2

/-- **Взвешенное слияние = среднее арифметическое** (равномерные веса). -/
theorem mergeListW_eq_avg {n : ℕ} (a b c : Fin n → ℝ) :
    mergeListW [a, b, c] = fun i => (a i + b i + c i) / 3 := by
  show ((List.foldl (fun p a => (p.1 + 1, mergeStepW p.1 p.2 a)) (1, a) [b, c]).2) = _
  simp only [List.foldl_cons, List.foldl_nil]
  funext i
  unfold mergeStepW
  ring

end MergeList
end MergeJensen

section BranchDivergence

/-- **Скорость расхождения веток по доменам (последний открытый пункт «What is not proved»).**
Две ветки `θ_a`, `θ_b` разошлись в `t = 0` на `d₀ = ‖θ_a − θ_b‖`; динамика каждой —
`λ`-Липшицева по начальным данным: `d(t) ≤ d₀·e^{λt}`.
Если CE на домене `G`-Липшицев по параметрам, расхождение CE веток ≤ `G·d₀·e^{λt}`.
Клон–слияние безопасно только до горизонта `t* = ln(D/(G·d₀))/λ` (`D` — допуск расхождения),
затем merger (15i) уже не может гарантировать `|E_a − E_b| ≤ 2λ_B·dB_m` (14y). -/
theorem branch_divergence_lyapunov (d : ℕ → ℝ) (lam : ℝ) (_hlam : 0 < lam)
    (hstep : ∀ t, d (t + 1) ≤ Real.exp lam * d t) (t : ℕ) :
    d t ≤ d 0 * Real.exp lam ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc d (t + 1) ≤ Real.exp lam * d t := hstep t
      _ ≤ Real.exp lam * (d 0 * Real.exp lam ^ t) := mul_le_mul_of_nonneg_left ih (Real.exp_pos lam).le
      _ = d 0 * Real.exp lam ^ (t + 1) := by ring

/-- **Горизонт расхождения:** при `t ≤ ln(D/(G·d₀))/λ` расхождение CE веток ≤ `D`. -/
theorem branch_divergence_horizon (lam d₀ G D t : ℝ) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hG : 0 < G) (hD : 0 < D)
    (ht : t ≤ Real.log (D / (G * d₀)) / lam) :
    G * d₀ * Real.exp (lam * t) ≤ D := by
  have hlog : lam * t ≤ Real.log (D / (G * d₀)) := by
    rw [le_div_iff₀ hlam] at ht
    linarith
  have h2 : Real.exp (lam * t) ≤ Real.exp (Real.log (D / (G * d₀))) :=
    Real.exp_le_exp.2 (by linarith [hlog])
  rw [Real.exp_log (div_pos hD (mul_pos hG hd₀))] at h2
  have h3 : G * d₀ * Real.exp (lam * t) ≤ G * d₀ * (D / (G * d₀)) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hG.le hd₀.le)
  rw [mul_div_cancel₀ _ (ne_of_gt (mul_pos hG hd₀))] at h3
  linarith

/-- **Правило merger-цикла:** чтобы merger оставался в допуске `D` (14y), слияние должно
происходить не позже `t* = ln(D/(G·d₀))/λ`; после `t*` расхождение не гарантировано и merger
нужен с повторным Procrustes-выравниванием (14z). -/
theorem merge_deadline_from_divergence (lam d₀ G D : ℝ) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hG : 0 < G) (hD : 0 < D) (t : ℝ) (ht : t ≤ Real.log (D / (G * d₀)) / lam) :
    G * d₀ * Real.exp (lam * t) ≤ D :=
  branch_divergence_horizon lam d₀ G D t hlam hd₀ hG hD ht

/-- **Измеренная λ̂ (закрывает «measured λ per domain»).** Секущая между ветками за шаг
`r_t = d(t+1)/d(t)`; если `r_t ≤ ρ` при всех `t`, то `d(t) ≤ d₀·ρ^t` — горизонт (16c) с
`λ̂ = ln ρ`, вычисляемой из журнала секущих, без знания истинной динамики. -/
theorem branch_growth_from_secants (d : ℕ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsec : ∀ t, d (t + 1) ≤ ρ * d t) (t : ℕ) :
    d t ≤ d 0 * ρ ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc d (t + 1) ≤ ρ * d t := hsec t
      _ ≤ ρ * (d 0 * ρ ^ t) := mul_le_mul_of_nonneg_left ih hρ
      _ = d 0 * ρ ^ (t + 1) := by ring

/-- **Оценка `λ̂ = ln ρ` из журнала секущих:** при `ρ > 1` горизонт расхождения
`t* = ln(D/(G·d₀))/ln ρ`; при `ρ < 1` ветки сходятся и расхождение ограничено `d₀` — merger
безопасен в любой момент. -/
theorem lambda_hat_horizon (ρ d₀ G D : ℝ) (hρ : 1 < ρ) (hd₀ : 0 < d₀) (hG : 0 < G) (hD : 0 < D)
    (t : ℝ) (ht : t ≤ Real.log (D / (G * d₀)) / Real.log ρ) :
    G * d₀ * ρ ^ t ≤ D := by
  have hlρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlog : t * Real.log ρ ≤ Real.log (D / (G * d₀)) :=
    (le_div_iff₀ hlρ).1 ht
  have hrp : ρ ^ t = Real.exp (Real.log ρ * t) := by
    rw [Real.rpow_def_of_nonneg (by linarith) t, ite_eq_right (ne_of_gt (by linarith : 0 < ρ))]
  have h2 : Real.exp (t * Real.log ρ) ≤ Real.exp (Real.log (D / (G * d₀))) :=
    Real.exp_le_exp.2 hlog
  rw [Real.exp_log (div_pos hD (mul_pos hG hd₀))] at h2
  have h3 : G * d₀ * Real.exp (t * Real.log ρ) ≤ G * d₀ * (D / (G * d₀)) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hG.le hd₀.le)
  rw [mul_div_cancel₀ _ (ne_of_gt (mul_pos hG hd₀))] at h3
  rw [hrp]
  have : Real.log ρ * t = t * Real.log ρ := mul_comm _ _
  rw [this]
  exact h3

/-- **Сходящиеся ветки (`ρ < 1`):** расхождение не превышает `d₀` — merger безопасен без
дедлайна; `16c` нужен только при `ρ > 1`. -/
theorem branch_converges_no_deadline (d : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1)
    (hsec : ∀ t, d (t + 1) ≤ ρ * d t) (t : ℕ) (hd : 0 ≤ d 0) :
    d t ≤ d 0 := by
  have h := branch_growth_from_secants d ρ hρ0 hsec t
  have hpow : ρ ^ t ≤ 1 := by
    exact pow_le_one₀ hρ0 hρ
  calc d t ≤ d 0 * ρ ^ t := h
    _ ≤ d 0 * 1 := mul_le_mul_of_nonneg_left hpow hd
    _ = d 0 := mul_one _

/-- **Clone→step→merge = один шаг по среднему градиенту.** Ветка `a`: `θ_a − η·g_a`, ветка `b`:
`θ_b − η·g_b`; merger — среднее (15n `mergeListW_eq_avg`): результат `θ̄ − η·ḡ`, где
`θ̄ = (θ_a + θ_b)/2`, `ḡ = (g_a + g_b)/2`. Цикл наследует сходимость градиентного спуска:
его неподвижная точка ⇔ `ḡ = 0`. -/
theorem merge_cycle_eq_avg_step {V : Type*} [AddCommGroup V] [Module ℝ V] (θa θb ga gb : V)
    (η : ℝ) :
    (1 / 2 : ℝ) • (θa - η • ga) + (1 / 2 : ℝ) • (θb - η • gb)
      = ((1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb) - η • ((1 / 2 : ℝ) • ga + (1 / 2 : ℝ) • gb) := by
  module

/-- **Неподвижная точка цикла — стационарна:** если merger вернул `θ̄` (среднее не изменилось),
то `η·ḡ = 0`; при `η ≠ 0` средний градиент `ḡ = 0`. -/
theorem merge_cycle_fixed_point_stationary {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θa θb ga gb : V) (η : ℝ) (hη : η ≠ 0)
    (hfix : (1 / 2 : ℝ) • (θa - η • ga) + (1 / 2 : ℝ) • (θb - η • gb)
      = (1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb) :
    (1 / 2 : ℝ) • ga + (1 / 2 : ℝ) • gb = 0 := by
  rw [merge_cycle_eq_avg_step] at hfix
  have h1 : η • ((1 / 2 : ℝ) • ga + (1 / 2 : ℝ) • gb) = 0 := by
    have h2 : (1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb
        - η • ((1 / 2 : ℝ) • ga + (1 / 2 : ℝ) • gb)
        - ((1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb) = 0 := sub_eq_zero.mpr hfix
    have h3 : (1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb - η • ((1 / 2 : ℝ) • ga + (1 / 2 : ℝ) • gb)
        = (1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb := sub_eq_zero.mp h2
    have h5 : ((1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb - η • ((1 / 2 : ℝ) • ga + (1 / 2 : ℝ) • gb))
        - ((1 / 2 : ℝ) • θa + (1 / 2 : ℝ) • θb) = 0 := by rw [h3]; abel
    have h4 : η • ((1 / 2 : ℝ) • ga + (1 / 2 : ℝ) • gb) = 0 := by
      abel_nf at h5
      rw [neg_smul, neg_eq_zero] at h5
      rw [one_smul] at h5
      have h6 := smul_eq_zero.mp h5
      rcases h6 with h | h
      · exact absurd h hη
      · rw [h]; simp
    simpa using h4
  exact smul_eq_zero.mp h1 |>.resolve_left hη

/-- **Неподвижная точка цикла — оптимум:** при сильной выпуклости CE (`‖∇CE(x)‖ ≥ μ‖x − x*‖`)
и `ḡ = 0` для симметричного (клонированного) старта (`g_a = g_b = ∇CE(θ̄)`) получаем
`μ‖θ̄ − x*‖ ≤ 0` ⇒ `θ̄ = x*`. Таким образом clone–merge цикл не имеет ложных
неподвижных точек. -/
theorem merge_cycle_fixed_point_optimal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (θbar xstar : V) (μ : ℝ) (hμ : 0 < μ)
    (gbar : V) (hg : μ * ‖θbar - xstar‖ ≤ ‖gbar‖) (hzero : gbar = 0) : θbar = xstar := by
  have h1 : μ * ‖θbar - xstar‖ ≤ 0 := by rw [hzero] at hg; simpa using hg
  have h2 : ‖θbar - xstar‖ = 0 := by
    by_contra h
    have hpos : 0 < ‖θbar - xstar‖ := norm_pos_iff.mpr (fun h0 => h (norm_eq_zero.mpr h0))
    have := mul_pos hμ hpos
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

end BranchDivergence


section SwiGLUPerm

/-- SwiGLU-блок со скрытой шириной `K`: `f(x) = Σ_k silu(x·Wg k)·(x·Wu k)·Wd k`. -/
noncomputable def swiglu (K : ℕ) (Wg Wu Wd : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, (x * Wg k) / (1 + Real.exp (-(x * Wg k))) * (x * Wu k) * Wd k

/-- **Перестановка скрытых каналов — симметрия SwiGLU:** любая `π` одновременно на
`Wg, Wu, Wd` не меняет функцию. -/
theorem swiglu_perm_invariant (K : ℕ) (Wg Wu Wd : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (x : ℝ) :
    swiglu K (fun k => Wg (π k)) (fun k => Wu (π k)) (fun k => Wd (π k)) x = swiglu K Wg Wu Wd x := by
  unfold swiglu
  exact Fintype.sum_equiv π _ _ (fun k => by simp)

/-- **Наивный мердж без выравнивания ломает функцию.** A: `Wg = (1, 0)`, `Wu = (0, 1)`,
`Wd = (1, 1)`; B = A с перестановкой каналов (`f^B = f^A = 0`). Наивный мердж
`(Wg^A, Wu^B, Wd^A)` даёт `silu(x)·x` — не равно ни `f^A`, ни `f^B`. -/
theorem swiglu_naive_merge_mismatch (x : ℝ) (hx : x ≠ 0) :
    swiglu 2 (fun k => if k = 0 then 1 else 0) (fun k => if k = 0 then 0 else 1) (fun _ => 1) x = 0
    ∧ swiglu 2 (fun k => if k = 0 then 0 else 1) (fun k => if k = 0 then 1 else 0) (fun _ => 1) x = 0
    ∧ swiglu 2 (fun k => if k = 0 then 1 else 0) (fun k => if k = 0 then 1 else 0) (fun _ => 1) x ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold swiglu; simp
  · unfold swiglu; simp
  · unfold swiglu
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h0, h1, ite_false, ite_true, mul_one, mul_zero, zero_mul, add_zero, Fin.sum_univ_two]
    have he : (0:ℝ) < 1 + Real.exp (-x) := by positivity
    have hd : x / (1 + Real.exp (-x)) ≠ 0 := div_ne_zero hx he.ne'
    simpa [mul_comm, mul_one] using mul_ne_zero hx (mul_ne_zero hd one_ne_zero)

end SwiGLUPerm

end Hagi.Architecture
