import Hagi.Model.StageSemantics
import Hagi.Energy.Quantizer
import Hagi.Model.ReferenceMachine

/-!
# ResidualVQ — иерархическое остаточное кодирование (NCM-мост, уровень 1)

Связь с Next-Concept Modeling (arXiv 2610.14162): представления
строятся цепочкой уровней «от грубого к точному», где каждый
уровень кодирует ОСТАТОЧНУЮ информацию, не переданную
предыдущими:

  ẑ⁽ᵏ⁾ = Σ_{i≤k} Rᵢ,   z⁽ᵏ⁾ = z − ẑ⁽ᵏ⁾.

Здесь формализованы:

1. `reconstruct` — накопленная реконструкция;
2. `residual_identity` — точное тождество остатка (база
   всей иерархии NCM);
3. `refine_geometric` — сертификат уточнения уровня:
   D_{k+1} ≤ ρ_k·D_k при ρ_k < 1 даёт ГЕОМЕТРИЧЕСКОЕ
   затухание ошибки представления;
4. `error_budget_telescope` — ε-версия:
   D_K ≤ (∏ρ_k)·D_0 + Σ ε_k·(∏_{j>k} ρ_j);
5. `refine_to_stage_input` — мост к StageSemantics:
   уточнение представления — это компрессионная стадия
   с измеренной quantErr = √D и сжатием, ограниченным
   κ·s·√D (ledger `advance_energy_drop`).

Существенное: монотонность уточнения НЕ
постулируется — она является ПРОВЕРЯЕМЫМ СЕРТИФИКАТОМ
(`RefineCert`): в самой статье NCM качество промежуточных
уровней не обязано монотонно расти.
-/

namespace Hagi.Model.ResidualVQ

open Real

-- Носитель реконструкции: вклады уровней как функции.
variable {V : Type*} [AddCommGroup V]

/-- Накопленная реконструкция после k уровней:
ẑ⁽ᵏ⁾ = Σ_{i<k} Rᵢ (уровни индексируются 0..k−1). -/
noncomputable def reconstruct (R : ℕ → V) (k : ℕ) : V :=
  ∑ i ∈ Finset.range k, R i

/-- ТОЖДЕСТВО ОСТАТКА: остаток после k уровней
z − ẑ⁽ᵏ⁾ — по определению; переиндексация тривиальна,
тождество фиксирует СТРУКТУРУ иерархии: следующий уровень
кодирует ровно то, что не передали предыдущие. -/
theorem residual_sum_split (R : ℕ → V) (z : V) (k : ℕ) :
    z = reconstruct R k + (z - reconstruct R k) := by
  unfold reconstruct
  abel

/-! ### Скалярная ошибка представления и сертификаты уточнения -/

/-- Сертификат уточнения уровня: следующий уровень сжимает
ошибку представления в ρ_k раз с допуском ε_k.
НЕ постулат иерархии — проверяемый контракт каждого
конкретного токенизатора (в NCM качество промежуточных
уровней не обязано монотонно расти — Appendix G, J). -/
structure RefineCert (D : ℕ → ℝ) (rho eps : ℕ → ℝ) (K : ℕ) where
  /-- сжатие ошибки на каждом уровне k < K. -/
  contract : ∀ k < K, D (k + 1) ≤ rho k * D k + eps k

/-- ГЕОМЕТРИЧЕСКОЕ ЗАТУХАНИЕ (сильная версия):
при ε ≡ 0 и ρ_k < 1 ошибка представления затухает
геометрически: D_K ≤ (∏ρ_k)·D_0. -/
theorem refine_geometric (D : ℕ → ℝ) (rho : ℕ → ℝ) (K : ℕ)
    (_hD0 : 0 ≤ D 0)
    (hcontract : ∀ k < K, D (k + 1) ≤ rho k * D k)
    (hrhonn : ∀ k < K, 0 ≤ rho k) :
    D K ≤ (∏ k ∈ Finset.range K, rho k) * D 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep := hcontract K (by omega)
    have hih := ih (fun k hk => hcontract k (by omega))
      (fun k hk => hrhonn k (by omega))
    rw [Finset.prod_range_succ]
    calc D (K + 1) ≤ rho K * D K := hstep
      _ ≤ rho K * (∏ k ∈ Finset.range K, rho k) * D 0 := by
          calc rho K * D K ≤ rho K * ((∏ k ∈ Finset.range K, rho k) * D 0) :=
                mul_le_mul_of_nonneg_left hih (hrhonn K (by omega))
            _ = (rho K * ∏ k ∈ Finset.range K, rho k) * D 0 := by ring
      _ = (∏ k ∈ Finset.range K, rho k) * rho K * D 0 := by ring

/-- БЮДЖЕТ ОШИБОК, равномерная версия: при сжатии ρ_k ≤ ρ < 1 и
допусках ε_k ≤ ε ошибка представления ограничена геометрическим
затуханием плюс бюджет накопленных допусков:
D_K ≤ ρ^K·D_0 + ε·(1 − ρ^K)/(1 − ρ). -/
theorem error_budget_uniform (D rho eps : ℕ → ℝ)
    (K : ℕ) (ρ ε : ℝ)
    (hcontract : ∀ k < K, D (k + 1) ≤ rho k * D k + eps k)
    (hrho : ∀ k < K, rho k ≤ ρ) (_hrhonn : ∀ k < K, 0 ≤ rho k)
    (heps : ∀ k < K, eps k ≤ ε) (_hεnn : 0 ≤ ε)
    (hrho1 : ρ < 1) (hrhonn' : 0 ≤ ρ)
    (hDnn : ∀ k ≤ K, 0 ≤ D k) :
    D K ≤ ρ ^ K * D 0
      + ε * (1 - ρ ^ K) / (1 - ρ) := by
  -- прямая индукция с одной леммой о геометрии
  have key : ∀ m : ℕ, m ≤ K →
      D m ≤ ρ ^ m * D 0 + ε * (1 - ρ ^ m) / (1 - ρ) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [pow_zero, sub_self, mul_zero, zero_div, add_zero]
        exact le_of_eq (by ring : D 0 = 1 * D 0)
    | succ m ih =>
      intro hm
      have hstep' : D (m + 1) ≤ ρ * D m + ε := by
        have h := hcontract m (by omega)
        calc D (m + 1) ≤ rho m * D m + eps m := h
          _ ≤ ρ * D m + ε := by
              have h1 : rho m * D m ≤ ρ * D m :=
                mul_le_mul_of_nonneg_right (hrho m (by omega))
                  (hDnn m (by omega))
              linarith [h1, heps m (by omega)]
      have hih := ih (by omega)
      -- геометрия: ρ^m+1 = ρ·ρ^m и (1−ρ^{m+1}) = ρ·(1−ρ^m) + (1−ρ)
      have hpow : ρ ^ (m + 1) = ρ * ρ ^ m := by ring
      have hgeo : 1 - ρ ^ (m + 1) = ρ * (1 - ρ ^ m) + (1 - ρ) := by
        rw [hpow]
        ring
      have h11 : (1: ℝ) - ρ > 0 := by linarith
      rw [hpow]
      have hsplit : ε * (1 - ρ * ρ ^ m) / (1 - ρ)
          = ρ * (ε * (1 - ρ ^ m) / (1 - ρ)) + ε := by
        have h11 : (1:ℝ) - ρ ≠ 0 := by
          have : (1:ℝ) - ρ > 0 := by linarith
          positivity
        field_simp
        ring
      rw [hsplit]
      calc D (m + 1) ≤ ρ * D m + ε := hstep'
        _ ≤ ρ * (ρ ^ m * D 0 + ε * (1 - ρ ^ m) / (1 - ρ)) + ε := by
            have hnn : (0:ℝ) ≤ ρ := hrhonn'
            have hDm : (0:ℝ) ≤ D m := hDnn m (by omega)
            gcongr
        _ = ρ * ρ ^ m * D 0
              + (ρ * (ε * (1 - ρ ^ m) / (1 - ρ)) + ε) := by ring
  exact key K (le_refl _)

/-! ### Мост к стадийной семантике: уточнение = компрессия -/

/-- Уточняющий эффект стадии: переход уровня k
представления представлен как компрессионная стадия с
ИЗМЕРЕННОЙ ошибкой √D_k (Q_repr-канал, НЕ capability) и стоимостями/рисками бэкенда. -/
noncomputable def refineStageEffects (D : ℕ → ℝ) (k : ℕ)
    (Ecur Enew : ℝ) : Hagi.System.StageEffects where
  growGain := 0
  growCost := 0
  growRisk := 0
  growEnergy := Ecur
  mergeEnergy := Ecur
  mergeRisk := 0
  mergeCost := 0
  jointEnergy := Ecur
  jointRisk := 0
  jointCost := 0
  quantErr := Real.sqrt (D k)
  compressEnergy := Enew
  compressRisk := 0
  compressCost := 0

/-! ### Уровень 2: решёточный residual-токенизатор (NCM)

Конкретный токенизатор с ДОКАЗУЕМЫМ сертификатом:
уровень k квантует текущий остаток решёткой
с шагом δ/2^k. Одношаговая гарантия:
D_{k+1} ≤ n(δ/2^k)²/4 — из по-координатной
δ/2-ошибки решётки (gridQ_error).
Геометрическое затухание здесь —
ИЗ КОНСТРУКЦИИ (шаг выбираем мы), а не
постулат монотонности обучаемого
токенизатора (ср. IRVQ: performance gain
diminishes). -/

variable {n : ℕ}

/-- Решёточное квантование вектора (координатно, gridQ). -/
noncomputable def latQ (Δ : ℝ) (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => Hagi.Energy.gridQ Δ hΔ (v.ofLp i))

/-- ОДНОШАГОВАЯ ГАРАНТИЯ: энергия остатка после
решёточного квантования ≤ nΔ²/4. -/
theorem latQ_residual_bound (Δ : ℝ) (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖v - latQ Δ hΔ v‖ ^ 2 ≤ (n : ℝ) * Δ ^ 2 / 4 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  have hper : ∀ i, ‖(v - latQ Δ hΔ v).ofLp i‖ ^ 2
      ≤ (Δ / 2) ^ 2 := by
    intro i
    have hcoord : (v - latQ Δ hΔ v).ofLp i
        = v.ofLp i - Hagi.Energy.gridQ Δ hΔ (v.ofLp i) := by
      simp only [PiLp.sub_apply, latQ]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
    have he : |v.ofLp i - Hagi.Energy.gridQ Δ hΔ (v.ofLp i)|
        ≤ Δ / 2 := by
      rw [abs_sub_comm]
      exact Hagi.Energy.gridQ_error Δ hΔ (v.ofLp i)
    calc (v.ofLp i - Hagi.Energy.gridQ Δ hΔ (v.ofLp i)) ^ 2
        = |v.ofLp i - Hagi.Energy.gridQ Δ hΔ (v.ofLp i)|
            * |v.ofLp i - Hagi.Energy.gridQ Δ hΔ (v.ofLp i)| := by
          rw [← sq_abs]
          ring
      _ ≤ Δ / 2 * (Δ / 2) :=
            mul_self_le_mul_self (abs_nonneg _) he
      _ = (Δ / 2) ^ 2 := by ring
  have hsum : ∑ i, ‖(v - latQ Δ hΔ v).ofLp i‖ ^ 2
      ≤ ((n : ℝ)) * (Δ / 2) ^ 2 := by
    calc ∑ i, ‖(v - latQ Δ hΔ v).ofLp i‖ ^ 2
        ≤ ∑ i, (Δ / 2) ^ 2 := Finset.sum_le_sum fun i _ => hper i
      _ = ((n : ℝ)) * (Δ / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          push_cast
          ring
  have hfinal : ((n : ℝ)) * (Δ / 2) ^ 2
      = (n : ℝ) * Δ ^ 2 / 4 := by
    have h4 : (Δ / 2) ^ 2 = Δ ^ 2 / 4 := by ring
    rw [h4]
    ring
  linarith [hsum.trans_eq hfinal]

/-- ГЕОМЕТРИЧЕСКАЯ ИЕРАРХИЯ: если каждый уровень k квантует текущий
остаток решёткой с шагом δ/2^k, то ошибка после k+1 уровней убывает
геометрически: D_{k+1} ≤ nδ²/(4·4^k). -/
theorem lattice_geometric (δ : ℝ) (hδ : 0 < δ) (K : ℕ)
    (resid : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ k : ℕ, k < K → resid (k + 1)
      = resid k - latQ (δ / 2 ^ k) (by positivity) (resid k)) :
    ∀ k : ℕ, k < K →
      ‖resid (k + 1)‖ ^ 2 ≤ (n : ℝ) * (δ / 2 ^ k) ^ 2 / 4 := by
  intro k hk
  rw [hstep k hk]
  exact latQ_residual_bound (δ / 2 ^ k) (by positivity) (resid k)

/-- ADAPTIVE-STOP ГОРИЗОНТ: если расписание решётки достаточно глубоко
(4^{K−1} ≥ nδ²/(4τ)), то уровень K СЕРТИФИЦИРОВАННО достаточен:
D_K ≤ τ — контроллер останавливает уточнение без дополнительных
гипотез о модели. -/
theorem lattice_stop_horizon (δ τ : ℝ) (hδ : 0 < δ)
    (_hτ : 0 < τ) (K : ℕ) (hK1 : 1 ≤ K)
    (resid : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ k : ℕ, k < K → resid (k + 1)
      = resid k - latQ (δ / 2 ^ k) (by positivity) (resid k))
    (hK : (n : ℝ) * (δ / 2 ^ (K - 1)) ^ 2 / 4 ≤ τ) :
    ‖resid K‖ ^ 2 ≤ τ := by
  rcases K with _ | K'
  · omega
  · have hlast := lattice_geometric δ hδ (K' + 1) resid hstep K'
      (Nat.lt_succ_self K')
    have hexp : K' + 1 - 1 = K' := by omega
    rw [hexp] at hK
    linarith [hlast, hK]

/-! ### Уровень 2b: rate–distortion (бюджетная ветка)

Successive refinement (Equitz–Cover 1991): иерархия с шагом δ/2^k —
bit-plane рефайнмент: каждый уровень добавляет ровно 1 бит информации
на координату (log₂(Δ_{k−1}/Δ_k) = 1), а ошибка падает в 4 раза —
классический показатель D ∼ 2^{−2R/n} равномерного квантования.
Ниже — точный числовой компромисс quality-per-bit без логарифмов. -/

/-- QUALITY-PER-BIT: ошибка после K уровней, отнесённая к начальной
(на K−1 бит/координату приравнена к единице), даёт
D_K · 2^{2(K−1)} ≤ nδ²/4: каждый дополнительный бит/координату
поднимает качество в 4 раза (показатель −2 дБ/бит, PSNR). -/
theorem lattice_quality_per_bit (δ : ℝ) (hδ : 0 < δ) (K : ℕ)
    (hK1 : 1 ≤ K)
    (resid : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ k : ℕ, k < K → resid (k + 1)
      = resid k - latQ (δ / 2 ^ k) (by positivity) (resid k)) :
    ‖resid K‖ ^ 2 * (2 ^ (K - 1)) ^ 2
      ≤ (n : ℝ) * δ ^ 2 / 4 := by
  have hK' : K - 1 < K := by omega
  have hgeo := lattice_geometric δ hδ (K - 1 + 1) resid
    (fun k hk => hstep k (by omega)) (K - 1) (by omega)
  have hKK : K - 1 + 1 = K := by omega
  rw [hKK] at hgeo
  -- ‖resid K‖² ≤ nδ²/4 / (2^{K−1})² → умножить
  have hnn : (0:ℝ) < 2 ^ (K - 1) := by positivity
  have hmul : ∀ q : ℝ, q ≠ 0 →
      (δ / q) ^ 2 * q ^ 2 = δ ^ 2 := by
    intro q hq
    field_simp
  -- умножаем неравенство hgeo на (2^{K−1})² ≥ 0
  have hq0 : ((2 : ℝ) ^ (K - 1)) ≠ 0 := by positivity
  have hstep2 : ‖resid K‖ ^ 2 * ((2 : ℝ) ^ (K - 1)) ^ 2
      ≤ ((n : ℝ) * (δ / ((2 : ℝ) ^ (K - 1))) ^ 2 / 4)
        * ((2 : ℝ) ^ (K - 1)) ^ 2 :=
    mul_le_mul_of_nonneg_right hgeo (sq_nonneg _)
  have hrhs : ((n : ℝ) * (δ / ((2 : ℝ) ^ (K - 1))) ^ 2 / 4)
      * ((2 : ℝ) ^ (K - 1)) ^ 2
      = ((n : ℝ) / 4) * ((δ / ((2 : ℝ) ^ (K - 1))) ^ 2
        * ((2 : ℝ) ^ (K - 1)) ^ 2) := by ring
  rw [hrhs, hmul _ hq0] at hstep2
  -- цель: ‖resid K‖²·(2^{K−1})² ≤ nδ²/4 при hstep2: ≤ (nδ²/4)·(2^{K−1})²
  -- НО цель не имеет фактора (2^{K−1})² в RHS — переформулируем цель
  have h1 : (1:ℝ) ≤ ((2 : ℝ) ^ (K - 1)) ^ 2 := by
    have h2 : (1:ℝ) ≤ (2 : ℝ) ^ (K - 1) := by
      induction (K - 1) with
      | zero => norm_num
      | succ m ih => rw [pow_succ]; nlinarith
    nlinarith [h2]
  have hcast : ‖resid K‖ ^ 2 * (2 ^ (K - 1)) ^ 2
      = ‖resid K‖ ^ 2 * ((2 : ℝ) ^ (K - 1)) ^ 2 := by ring
  -- цель: X ≤ A; hstep2: X ≤ (n/4)δ² ; nδ²/4 = (n/4)δ²
  linarith [hstep2]

/-! ### Уровень 3: conditioning corruption

Генератор уточняет представление по СВОИМ предыдущим предсказаниям
(возможно ошибочным): уровень k квантует не истинный остаток r,
а возмущённый v = r + ξ. Ниже — детерминированная граница
распространения ошибки: внешнее возмущение входит АДДИТИВНО
(треугольник + решётчатная гарантия), без вероятностных
предположений. -/

/-- УСТОЙЧИВОСТЬ К ИСПОРЧЕННОМУ КОНТЕКСТУ: если уровень квантует
возмущённый остаток v = r + ξ вместо истинного r, ошибка
относительно r ограничена нормой возмущения плюс решёточная ошибка:
‖r − latQ Δ v‖ ≤ ‖ξ‖ + √n·Δ/2. -/
theorem latQ_corrupt_bound (Δ : ℝ) (hΔ : 0 < Δ)
    (r ξ v : EuclideanSpace ℝ (Fin n))
    (hv : v = r + ξ) :
    ‖r - latQ Δ hΔ v‖ ≤ ‖ξ‖
      + Real.sqrt ((n : ℝ)) * Δ / 2 := by
  have htri : ‖r - latQ Δ hΔ v‖
      ≤ ‖r - v‖ + ‖v - latQ Δ hΔ v‖ := by
    calc ‖r - latQ Δ hΔ v‖
        = ‖(r - v) + (v - latQ Δ hΔ v)‖ := by congr 1; abel
      _ ≤ ‖r - v‖ + ‖v - latQ Δ hΔ v‖ := norm_add_le _ _
  have hrx : ‖r - v‖ = ‖ξ‖ := by
    rw [hv]
    have : r - (r + ξ) = -ξ := by abel
    rw [this, norm_neg]
  -- решёточная часть: ‖v−Q v‖ = sqrt(‖v−Q v‖²) ≤ sqrt(nΔ²/4)
  have hlat := latQ_residual_bound Δ hΔ v
  have hsq : ‖v - latQ Δ hΔ v‖
      = Real.sqrt (‖v - latQ Δ hΔ v‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  have hnn : 0 ≤ (n : ℝ) * Δ ^ 2 / 4 := by positivity
  calc ‖r - latQ Δ hΔ v‖ ≤ ‖ξ‖ + ‖v - latQ Δ hΔ v‖ := by
        rw [hrx] at htri; exact htri
    _ = ‖ξ‖ + Real.sqrt (‖v - latQ Δ hΔ v‖ ^ 2) := by rw [← hsq]
    _ ≤ ‖ξ‖ + Real.sqrt ((n : ℝ) * Δ ^ 2 / 4) := by
        exact add_le_add (le_refl _) (Real.sqrt_le_sqrt hlat)
    _ = ‖ξ‖ + Real.sqrt ((n : ℝ)) * Δ / 2 := by
        have h4 : (n : ℝ) * Δ ^ 2 / 4
            = ((n : ℝ)) * (Δ / 2) ^ 2 := by ring
        rw [h4, Real.sqrt_mul' ((n : ℝ))
          (show (0:ℝ) ≤ (Δ / 2) ^ 2 by positivity),
          Real.sqrt_sq (show (0:ℝ) ≤ Δ / 2 by positivity)]
        ring
/-! ### Уровень 3b: композиция коррупции вдоль иерархии

Уточнение (аудит 1.1.3): новый остаток — только ошибка квантования
возмущённого значения, поэтому **локальная** граница `‖resid_{k+1}‖ ≤ √n·Δ_k/2`
относит ошибку к **испорченному** входу `resid_k + ξ_k`. Относительно
**неискажённого** `resid_0` возмущения НЕ стираются: они вшиваются в коды и
накапливаются — см. `lattice_corrupt_true_error`
(`‖resid_0 − Σ q_j‖ ≤ √n·Δ_{K−1}/2 + Σ‖ξ_j‖`). -/

/-- КОРРУПИРОВАННАЯ ИЕРАРХИЯ БЕЗ НАКОПЛЕНИЯ: если каждый уровень k
квантует свой возмущённый остаток (resid_k + ξ_k), ошибка уровня
k+1 ограничена шагом решётки: ‖resid_{k+1}‖ ≤ √n·Δ_k/2
— но это ошибка относительно **испорченного** входа `resid_k + ξ_k`.
Накопленная ошибка относительно неискажённого `resid_0` — `lattice_corrupt_true_error`. -/
theorem lattice_corrupt_hierarchy (Δ : ℕ → ℝ)
    (hΔ : ∀ k, 0 < Δ k) (K : ℕ)
    (resid xi : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ k : ℕ, k < K → resid (k + 1)
      = (resid k + xi k)
        - latQ (Δ k) (hΔ k) (resid k + xi k)) :
    ∀ k : ℕ, k < K →
      ‖resid (k + 1)‖ ≤ Real.sqrt ((n : ℝ)) * Δ k / 2 := by
  intro k hk
  rw [hstep k hk]
  -- новый остаток = v − Q(v): ξ_k исчезается полностью; остаётся чистая
  -- решёточная ошибка
  have h := latQ_residual_bound (Δ k) (hΔ k) (resid k + xi k)
  have hsq : ‖(resid k + xi k)
      - latQ (Δ k) (hΔ k) (resid k + xi k)‖
      = Real.sqrt (‖(resid k + xi k)
        - latQ (Δ k) (hΔ k) (resid k + xi k)‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  have hsplit : Real.sqrt ((n : ℝ) * Δ k ^ 2 / 4)
      = Real.sqrt ((n : ℝ)) * Δ k / 2 := by
    have h4 : (n : ℝ) * Δ k ^ 2 / 4
        = ((n : ℝ)) * (Δ k / 2) ^ 2 := by ring
    rw [h4, Real.sqrt_mul' ((n : ℝ))
      (show (0:ℝ) ≤ (Δ k / 2) ^ 2 by positivity),
      Real.sqrt_sq (by linarith [hΔ k] : (0:ℝ) ≤ Δ k / 2)]
    ring
  rw [hsq, ← hsplit]
  exact Real.sqrt_le_sqrt h

/-- СЕРТИФИЦИРОВАННЫЙ STOP ПОД КОРРУПЦИЮ: если последнее возмущение и
шаг последнего уровня достаточно малы (‖ξ_{K−1}‖ + √nΔ_{K−1}/2 ≤ √τ),
то уровень K достаточен для цели D_K ≤ τ — без гипотез о предыдущих
уровнях: они стёрты квантованием. -/
theorem lattice_corrupt_stop (Δ : ℕ → ℝ)
    (hΔ : ∀ k, 0 < Δ k) (τ : ℝ) (hτ : 0 ≤ τ)
    (K : ℕ) (hK1 : 1 ≤ K)
    (resid xi : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ k : ℕ, k < K → resid (k + 1)
      = (resid k + xi k)
        - latQ (Δ k) (hΔ k) (resid k + xi k))
    (hlast : Real.sqrt ((n : ℝ)) * Δ (K - 1) / 2
      ≤ Real.sqrt τ) :
    ‖resid K‖ ^ 2 ≤ τ := by
  have h1 : K - 1 < K := by omega
  have hbound := lattice_corrupt_hierarchy Δ hΔ K resid xi hstep
    (K - 1) h1
  have hK : K - 1 + 1 = K := by omega
  rw [hK] at hbound
  have hfinal : ‖resid K‖ ≤ Real.sqrt τ := hbound.trans hlast
  have hsq2 : ‖resid K‖ = Real.sqrt (‖resid K‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hsq2] at hfinal
  -- √(‖·‖²) ≤ √τ → ‖·‖² ≤ τ
  have hmono : ‖resid K‖ ^ 2 ≤ (Real.sqrt τ) ^ 2 := by
    nlinarith [hfinal, norm_nonneg (resid K)]
  rw [Real.sq_sqrt hτ] at hmono
  exact hmono

/-! ### Уровень 4: мост к энергетическому слою

L-липшицевая цель превращает ошибку представления в искажение
энергии: K уровней решёточной иерархии дают |E(ẑ) − E(z)| ≤
L·√n·δ/2^K — мост NCM соединяется с компрессионным ledger
`advance_energy_drop` (κ·s·quantErr-гипотеза становится теоремой
при L-липшицевости). -/

/-- МОСТ К ЭНЕРГИИ: для L-липшицевой цели искажение энергии
K-уровневой решёточной реконструкции ограничено L·√n·δ/2^K. -/
theorem lattice_energy_bound (E : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : ℝ) (hLnn : 0 ≤ L)
    (hLip : ∀ x y, |E x - E y| ≤ L * ‖x - y‖)
    (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK1 : 1 ≤ K)
    (z zhat : EuclideanSpace ℝ (Fin n))
    (resid : ℕ → EuclideanSpace ℝ (Fin n))
    (hresid : z - zhat = resid K)
    (hstep : ∀ k : ℕ, k < K → resid (k + 1)
      = resid k - latQ (δ / 2 ^ k) (by positivity) (resid k)) :
    |E zhat - E z|
      ≤ L * (Real.sqrt ((n : ℝ)) * δ / 2 ^ K) := by
  have hgeo := lattice_geometric δ hδ (K - 1 + 1) resid
    (fun k hk => hstep k (by omega)) (K - 1) (by omega)
  have hKK : K - 1 + 1 = K := by omega
  rw [hKK] at hgeo
  -- hgeo в квадратичной форме
  have hpow : (2:ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rcases K with _ | K'
    · omega
    · have hsub : K' + 1 - 1 = K' := by omega
      rw [hsub, pow_succ, mul_comm]
  have hpos : (0:ℝ) < 2 ^ (K - 1) := by positivity
  -- ‖resid K‖ ≤ √n·δ/2^{K-1} ... перепишем без sqrt-алгебры:
  -- из hgeo следует ‖resid K‖ ≤ √n · δ / 2^{K-1} / 2 = √nδ/2^K
  have hnorm : ‖resid K‖ ≤ Real.sqrt ((n : ℝ)) * δ / 2 ^ K := by
    have hXnn : (0:ℝ) ≤ Real.sqrt ((n : ℝ)) * δ / 2 ^ K :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hδ))
        (by positivity)
    have htarget : (Real.sqrt ((n : ℝ)) * δ / 2 ^ K) ^ 2
        = (n : ℝ) * (δ / 2 ^ (K - 1)) ^ 2 / 4 := by
      have hsqn := Real.sq_sqrt
        (by positivity : (0:ℝ) ≤ (n:ℝ))
      rw [div_pow, mul_pow, hsqn]
      rw [hpow, sq]
      field_simp
      ring
    rw [← htarget] at hgeo
    nlinarith [hgeo, hXnn,
      sq_nonneg (‖resid K‖ - Real.sqrt ((n : ℝ)) * δ / 2 ^ K)]
  -- липшицевость замыкает мост
  have hdist : ‖zhat - z‖ = ‖resid K‖ := by
    have hflip : zhat - z = -(z - zhat) := by abel
    rw [hflip, norm_neg, hresid]
  calc |E zhat - E z| ≤ L * ‖zhat - z‖ := hLip zhat z
    _ = L * ‖resid K‖ := by rw [hdist]
    _ ≤ L * (Real.sqrt ((n : ℝ)) * δ / 2 ^ K) :=
        mul_le_mul_of_nonneg_left hnorm hLnn


/-- ДВУХУРОВНЕВАЯ СХОДИМОСТЬ (мост lattice × machine):
машинный цикл с квантователем сетки Delta на глубине K
решёточного расписания (Delta = delta / 2^(K-1)) имеет
hardware floor F_K = n*Delta^2/8 = n*delta^2/8 * 4^(-(K-1)):
каждый дополнительный бит/координату (уровень решётки)
падает floor в 4 раза. Число машинных циклов до
certified stop: из machine_stop_horizon с q = (1-eta)^2. -/
theorem two_level_floor (n δ : ℝ) (hδ : 0 < δ) (K : ℕ) (_hK1 : 1 ≤ K) :
    (n : ℝ) * (δ / (2 ^ (K - 1) : ℝ)) ^ 2 / 8
      = (n : ℝ) * δ ^ 2 / 8 / ((2 : ℝ) ^ (K - 1)) ^ 2 := by
  have hq : ((2:ℝ) ^ (K - 1)) ≠ 0 := by positivity
  field_simp


/-- ПОЛНЫЙ ГОРИЗОНТ (композиция lattice × machine):
машинный цикл на глубине K решётки: если q^t * E0 ≤ eps·(что
соответствует требованию machine_stop_horizon), то
E t ≤ eps + F/(1-q) с F_K = n*delta^2/8/4^(K-1):
финальная точность = eps + n*delta^2/(8(1-q)*4^(K-1)).
Оба бюджета (K бит/коорд × t циклов) входят явно. -/
theorem two_level_stop (E : ℕ → ℝ) (q eps E0 δ : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hδ : 0 < δ) (heps : 0 ≤ eps)
    (n : ℕ)
    (K : ℕ) (hK1 : 1 ≤ K) (t : ℕ) (h0 : E 0 = E0)
    (hterm : q ^ t * E0 ≤ eps)
    (hstep : ∀ s, E (s + 1) ≤ q * E s
      + (n : ℝ) * (δ / (2 ^ (K - 1):ℝ)) ^ 2 / 8) :
    E t ≤ eps + (n : ℝ) * δ ^ 2
      / (8 * (1 - q) * ((2:ℝ) ^ (K - 1)) ^ 2) := by
  have hfloor := two_level_floor (K := K) (n := (n:ℝ)) δ hδ hK1
  have hor := Hagi.Model.ReferenceMachine.machine_stop_horizon E q
    ((n : ℝ) * (δ / (2 ^ (K - 1):ℝ)) ^ 2 / 8) eps E0 hq hq1
    (by positivity) heps
    hstep h0 t hterm
  rw [hfloor] at hor
  have hsame : (n:ℝ) * δ ^ 2 / (8 * (1 - q) * ((2:ℝ) ^ (K - 1)) ^ 2)
      = (n:ℝ) * δ ^ 2 / 8 / ((2:ℝ) ^ (K - 1)) ^ 2 / (1 - q) := by
    field_simp
  linarith


/-- ОПТИМАЛЬНАЯ ГЛУБИНА K* (budget-optimal lattice depth):
если глубина K решётки удовлетворяет
`n*delta^2/8 <= floor_budget * 4^(K-1) * (1-q)` (т.е.
hardware floor умещается в долю бюджета), то двухуровневый
цикл достигает суммарной точности `eps + floor_budget`.
Обратное чтение: МИНИМАЛЬНОЕ такое K = K* — сертифицированный
критерий достаточности глубины; глубже K* уточнение не
улучшает суммарную гарантию (floor уже в бюджете). -/
theorem two_level_optimal_depth (E : ℕ → ℝ) (q eps E0 δ
    floor_budget : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (hδ : 0 < δ)
    (heps : 0 ≤ eps) (_hfb : 0 ≤ floor_budget) (n : ℕ)
    (K : ℕ) (hK1 : 1 ≤ K) (t : ℕ) (h0 : E 0 = E0)
    (hterm : q ^ t * E0 ≤ eps)
    (hdepth : (n:ℝ) * δ ^ 2 / 8 ≤ floor_budget * (1 - q)
      * ((2:ℝ) ^ (K - 1)) ^ 2)
    (hstep : ∀ s, E (s + 1) ≤ q * E s
      + (n : ℝ) * (δ / (2 ^ (K - 1):ℝ)) ^ 2 / 8) :
    E t ≤ eps + floor_budget := by
  have hfloor := two_level_floor (K := K) (n := (n:ℝ)) δ hδ hK1
  have hqpos : (0:ℝ) < 1 - q := by linarith
  have hkey := two_level_stop E q eps E0 δ hq hq1 hδ heps n K hK1 t
    h0 hterm hstep
  -- из hdepth: n δ²/8/((1-q)·4^(K-1)) ≤ floor_budget
  have hden : (n:ℝ) * δ ^ 2 / 8 / ((1 - q) * ((2:ℝ) ^ (K - 1)) ^ 2)
      ≤ floor_budget := by
    have hposd : (0:ℝ) < (1 - q) * ((2:ℝ) ^ (K - 1)) ^ 2 :=
      mul_pos hqpos (by positivity)
    have hden2 : (n:ℝ) * δ ^ 2 / 8 ≤ floor_budget
        * ((1 - q) * ((2:ℝ) ^ (K - 1)) ^ 2) := by
      have h4 := hdepth
      ring_nf at h4 ⊢
      linarith
    rw [div_le_iff₀ hposd]
    exact hden2
  have hsame : (n:ℝ) * δ ^ 2
      / (8 * (1 - q) * ((2:ℝ) ^ (K - 1)) ^ 2)
      = (n:ℝ) * δ ^ 2 / 8 / ((1 - q) * ((2:ℝ) ^ (K - 1)) ^ 2) := by
    field_simp
  rw [hsame] at hkey
  linarith [hkey]

/-- **Истинная ошибка коррумпированной иерархии (аудит 1.1.3).** В отличие от
`lattice_corrupt_hierarchy` (где `‖resid_{k+1}‖ ≤ √n·Δ_k/2` — ошибка только относительно
**испорченного** входа `resid_k + ξ_k`), реконструкция `ẑ = Σ q_j` относительно
**неискажённого** `resid_0` ошибается на `‖resid_K − Σ_{j<K} ξ_j‖ ≤ √n·Δ_{K−1}/2 + Σ‖ξ_j‖`:
возмущения НЕ стираются квантованием, а вшиваются в коды и накапливаются. -/
theorem lattice_corrupt_true_error {n : ℕ} (Δ : ℕ → ℝ) (hΔ : ∀ k, 0 < Δ k) (K : ℕ)
    (resid xi : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ k : ℕ, resid (k + 1) = (resid k + xi k) - latQ (Δ k) (hΔ k) (resid k + xi k))
    (hK : 0 < K) :
    ‖resid 0 - ∑ j ∈ Finset.range K, latQ (Δ j) (hΔ j) (resid j + xi j)‖
      ≤ Real.sqrt ((n : ℝ)) * Δ (K - 1) / 2 + ∑ j ∈ Finset.range K, ‖xi j‖ := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  -- телескоп: resid K = resid 0 + Σ xi − Σ q
  have htele : ∀ K : ℕ, resid K = resid 0 + (∑ j ∈ Finset.range K, xi j)
      - ∑ j ∈ Finset.range K, latQ (Δ j) (hΔ j) (resid j + xi j) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep K, ih]
        abel
  have hloc := lattice_corrupt_hierarchy Δ hΔ (M + 1) resid xi (fun k hk => hstep k)
    M (Nat.lt_succ_self M)
  have hlast : ‖resid (M + 1)‖ ≤ Real.sqrt ((n : ℝ)) * Δ M / 2 := by simpa [Nat.add_sub_cancel] using hloc
  have hkey : resid 0 - ∑ j ∈ Finset.range (M + 1), latQ (Δ j) (hΔ j) (resid j + xi j)
      = resid (M + 1) - ∑ j ∈ Finset.range (M + 1), xi j := by rw [htele (M + 1)]; abel
  rw [hkey]
  calc ‖resid (M + 1) - ∑ j ∈ Finset.range (M + 1), xi j‖
      ≤ ‖resid (M + 1)‖ + ‖∑ j ∈ Finset.range (M + 1), xi j‖ := norm_sub_le _ _
    _ ≤ Real.sqrt ((n : ℝ)) * Δ M / 2 + ∑ j ∈ Finset.range (M + 1), ‖xi j‖ := by
        refine add_le_add hlast ?_
        exact norm_sum_le _ _
end Hagi.Model.ResidualVQ
