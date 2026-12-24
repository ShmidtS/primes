/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.LMCompose
import Hagi.Model.SoftmaxHead

/-!
# BlockLipschitz — выведенные lip/causal для ВЕЩЕСТВЕННЫХ атомов (RMSNorm, MLP,
внимание с ограниченными весами)

Посылки по блокам
`CertifiedBlock.hLip` / `hCausal` (`Hagi.Model.LMCompose`, разрядка
заявлена в разделе Limits того модуля) РАЗРЯЖАЮТСЯ здесь для конкретных
атомов реального мира с выведенными константами (выводимость, а не точность):

* (a) Атом RMSNorm `x ↦ g·x/(‖x‖₂/√n + ε)` (семантика ε-пола HAGI_v2,
   `C:/HAGI_v2/hagi/lm.py`): ГЛОБАЛЬНАЯ ℓ1-константа Липшица
   `G·(n+1)/ε` (`rmsN_l1_lip`) — безусловная, через оценку
   насыщения `|y_v| ≤ √n·dy` (нормированный выход никогда не превосходит √n, поэтому
   НИКАКОЙ посылки ограниченности входов не нужно).  CertifiedBlock:
   `certifiedRMSNorm`, lip = `1 + G·(n+1)/ε` (residual + norm).
* (b) Атом MLP `x ↦ W₂·relu(W₁·x)`: ℓ1-константа
   `√n·‖W₂‖_F·‖W₁‖_F` (`mlp_l1_lip`)
   через `linear_lipschitz_frobenius` (цитируется) на первом слое + построчный
   Коши–Буняковский + relu 1-Липшиц (`relu_lip_abs`; леммы о ReLU в
   корпусе нет — NormAct имеет только swish).  CertifiedBlock: `certifiedMLP`,
   lip = `1 + √n·F₂·F₁`.
* (c) Причинное внимание `attAgg` с ограниченными весами и геометрическим затуханием
   весов `w k = 2^-(k+1)` (сумма строк ≤ 1 — выпуклая комбинация; сумма
   столбцов ≤ 1 — `geom_tail_le_one`): ℓ1-сжатие по стороне значений
   (`convAtt_l1`), CertifiedBlock `certifiedConvAtt` с lip = 2,
   безусловно.  Контекст softmax с ограниченными логитами: `Hagi.Model.QKNorm.attP`
   / `qk_no_saturation` (цитируется).
* (d) Attention with x-DEPENDENT scoring (softmax weights `w x` of
  the scores) under a CERTIFIED value bound: `attn_xdep_lipschitz`
  derives the block Lipschitz constant `B_V·(1 + L_w·R_x)` from the
   `≤ (Σ|Δw|)·B_V·R_x` через оценку оператора + радиус входа;
   звено сдвига значений `≤ B_V·d` через выпуклость `Σ w = 1`).  Закрывает
   ограничение: носитель с ограниченными значениями существует как
   теорема на ограниченном домене (явные посылки радиуса/значений), а не как
   безусловный
   `CertifiedBlock`.

## Ограничения (негативные результаты и пределы)

- Внимание со скорами, ЗАВИСЯЩИМИ ОТ x, БЕЗ оценки значений НЕ глобально
   Липшиц даже при `|logits| ≤ B`: звено сдвига весов ограничено
   величиной `M·‖w(x)−w(y)‖₁` с `M = sup_i ‖x i‖∞` — препятствие в
   НЕОГРАНИЧЕННЫХ ЗНАЧЕНИЯХ, а не в softmax (сам softmax глобально
   ≤ 1/2-Липшиц в ℓ2, Pauli et al. 2023 — цитируется, не перепроверяется).
   При сертифицированной оценке значений положительная сторона
   выводима — `attn_xdep_lipschitz` даёт `B_V·(1 + L_w·R_x)` при
   (i) оценке оператора `‖A u − A z‖₁ ≤ B_V·‖u − z‖₁`, (ii) радиусе
   входа `‖x i‖₁ ≤ R_x`, (iii) устойчивости весов
   `‖w(x)−w(y)‖₁ ≤ L_w·‖x−y‖₁` (классически `L_w = 2·L_s` через
   оценку TV для softmax `‖sm a − sm b‖₁ ≤ 2‖a−b‖∞` — цитируется, не
   перепроверяется).  `CertifiedBlock.hLip` остаётся безусловным, поэтому
  версия с ограниченными значениями — теорема на ограниченном домене, а не
   экземпляр `CertifiedBlock` — честная асимметрия сохраняется.
- RMSNorm БЕЗ ε-пола (`x ↦ x/‖x‖`) не определена в 0 и
   не Липшиц при сменах знака (x и −x схлопываются в противоположные
   единичные векторы); ε-пол — это именно то, что делает безусловную
   константу выводимой.  Выведенная `G(n+1)/ε` честна, но НЕ точна
   (истинный наклон вблизи нуля — `1/ε` на координату плюс насыщение).
- Константа MLP использует оценку Фробениуса (`‖W‖₂ ≤ ‖W‖_F`);
   лемма об оп-норме отсутствует в Mathlib закреплённой версии.
- Константы — позиционные ℓ1 (метрика `dPre` из LMCompose);
  переходы ℓ2→ℓ1 стоят множителей √n.  Цель — выводимость,
  а не оптимальность.
-/


namespace Hagi.Theory.BlockLipschitz

open scoped BigOperators NNReal

variable {V : Type} [Fintype V]

/-! ## Вспомогательные леммы о нормах (мост ℓ2/ℓ1, обратный треугольник) -/

/-- ℓ2 ≤ ℓ1: норма суммы корней доминируется суммой абсолютных
значений (диагональное доминирование квадрата суммы ℓ1). -/
theorem sqrt_sum_sq_le_sum_abs (r : V → ℝ) :
    Real.sqrt (∑ v, r v ^ 2) ≤ ∑ v, |r v| := by
  have hkey : (∑ v, r v ^ 2) ≤ (∑ v, |r v|) * ∑ v, |r v| := by
    calc (∑ v, r v ^ 2) ≤ ∑ v, |r v| * (∑ w, |r w|) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hsq : r v ^ 2 = |r v| * |r v| := by
            rw [← sq_abs (r v), pow_two]
          rw [hsq, Finset.mul_sum]
          exact Finset.single_le_sum
            (f := fun w => |r v| * |r w|)
            (fun w _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ v)
      _ = (∑ v, |r v|) * ∑ v, |r v| := (Finset.sum_mul _ _ _).symm
  have habs : (0:ℝ) ≤ ∑ v, |r v| :=
    Finset.sum_nonneg (fun v _ => abs_nonneg _)
  calc Real.sqrt (∑ v, r v ^ 2) ≤ Real.sqrt ((∑ v, |r v|) * ∑ v, |r v|) :=
        Real.sqrt_le_sqrt hkey
    _ = Real.sqrt ((∑ v, |r v|) ^ 2) := by
          have h : (∑ v, |r v|) * ∑ v, |r v| = (∑ v, |r v|) ^ 2 := by ring
          rw [h]
    _ = ∑ v, |r v| := Real.sqrt_sq habs

/-- Односторонний обратный треугольник для нормы суммы корней (Коши–Буняковский
на перекрёстном члене разложения `a = b + (a − b)`). -/
theorem sqrt_le_sqrt_add (a b : V → ℝ) :
    Real.sqrt (∑ v, a v ^ 2)
      ≤ Real.sqrt (∑ v, b v ^ 2) + Real.sqrt (∑ v, (a v - b v) ^ 2) := by
  have hexp : (∑ v, a v ^ 2)
      = (∑ v, b v ^ 2) + (∑ v, (a v - b v) ^ 2)
        + 2 * (∑ v, b v * (a v - b v)) := by
    have h : ∀ v : V, a v ^ 2
        = b v ^ 2 + (a v - b v) ^ 2 + 2 * (b v * (a v - b v)) :=
      fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => h v)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v => b v) (fun v => a v - b v)
  have hB : (0:ℝ) ≤ ∑ v, b v ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hC : (0:ℝ) ≤ ∑ v, (a v - b v) ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hnn : (0:ℝ) ≤ (∑ v, b v ^ 2) * ∑ v, (a v - b v) ^ 2 :=
    mul_nonneg hB hC
  have habs : (∑ v, b v * (a v - b v))
      ≤ Real.sqrt (∑ v, b v ^ 2) * Real.sqrt (∑ v, (a v - b v) ^ 2) := by
    have hle : |∑ v, b v * (a v - b v)|
        ≤ Real.sqrt ((∑ v, b v ^ 2) * ∑ v, (a v - b v) ^ 2) :=
      abs_le_of_sq_le_sq
        (by rw [Real.sq_sqrt hnn]; exact hcs) (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul hB] at hle
    linarith [hle, le_abs_self (∑ v, b v * (a v - b v))]
  have hsb : (Real.sqrt (∑ v, b v ^ 2)) ^ 2 = ∑ v, b v ^ 2 :=
    Real.sq_sqrt hB
  have hsc : (Real.sqrt (∑ v, (a v - b v) ^ 2)) ^ 2
      = ∑ v, (a v - b v) ^ 2 := Real.sq_sqrt hC
  have hs : (0:ℝ) ≤ Real.sqrt (∑ v, b v ^ 2)
      + Real.sqrt (∑ v, (a v - b v) ^ 2) := by positivity
  have hle : (∑ v, a v ^ 2)
      ≤ (Real.sqrt (∑ v, b v ^ 2)
          + Real.sqrt (∑ v, (a v - b v) ^ 2)) ^ 2 := by
    nlinarith [hexp, habs, hsb, hsc]
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq hs] at this

/-- Обратный треугольник для нормы суммы корней. -/
theorem abs_sqrt_sub_sqrt_le (a b : V → ℝ) :
    |Real.sqrt (∑ v, a v ^ 2) - Real.sqrt (∑ v, b v ^ 2)|
      ≤ Real.sqrt (∑ v, (a v - b v) ^ 2) := by
  have h1 := sqrt_le_sqrt_add a b
  have h2 := sqrt_le_sqrt_add b a
  have h2' : Real.sqrt (∑ v, b v ^ 2)
      ≤ Real.sqrt (∑ v, a v ^ 2) + Real.sqrt (∑ v, (a v - b v) ^ 2) := by
    have hsub : (∑ v, (b v - a v) ^ 2) = (∑ v, (a v - b v) ^ 2) :=
      Finset.sum_congr rfl fun v _ => by ring
    rwa [hsub] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Одна координата доминируется нормой ℓ2 (простая форма, а не
форма разности из `BlockSmooth.coord_le_l2`). -/
theorem coord_abs_le_l2 (r : V → ℝ) (v : V) :
    |r v| ≤ Real.sqrt (∑ w, r w ^ 2) := by
  have h1 : r v ^ 2 ≤ ∑ w, r w ^ 2 :=
    Finset.single_le_sum (f := fun w => r w ^ 2)
      (fun w _ => sq_nonneg _) (Finset.mem_univ v)
  calc |r v| = Real.sqrt (r v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ w, r w ^ 2) := Real.sqrt_le_sqrt h1

/-! ## (a) Атом RMSNorm: безусловная константа G·(n+1)/ε -/

/-- Общая оценка координаты для нормализации с ε-полом:
`|a/dx − b/dy| ≤ |a−b|/ε + S/ε` при данном тождестве разбиения координат,
насыщении `|b| ≤ n·dy`, сдвиге знаменателя `|dy−dx| ≤ S/n` (n > 0)
и ε-поле `ε ≤ dx`. -/
theorem coord_norm_bound {a b dx dy S n : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) (hex : ε ≤ dx) (hε : 0 < ε)
    (hsplit : a / dx - b / dy = (a - b) / dx + b * (dy - dx) / (dx * dy))
    (hsat : |b| ≤ n * dy) (hsub : |dy - dx| ≤ S / n) (hn : 0 < n)
    (hS : 0 ≤ S) :
    |a / dx - b / dy| ≤ |a - b| / ε + S / ε := by
  rw [hsplit]
  refine le_trans (abs_add_le ((a - b) / dx)
    (b * (dy - dx) / (dx * dy))) ?_
  have h1 : |(a - b) / dx| ≤ |a - b| / ε := by
    rw [abs_div, abs_of_pos hdx]
    exact div_le_div_of_nonneg_left (abs_nonneg (a - b)) hε hex
  have hnum : |b| * |dy - dx| ≤ dy * S := by
    have h2 : |b| * |dy - dx| ≤ n * dy * (S / n) :=
      mul_le_mul hsat hsub (abs_nonneg _) (mul_nonneg hn.le (le_of_lt hdy))
    have h3 : n * dy * (S / n) = dy * S := by
      field_simp [hn.ne']
    linarith
  have hstep : |b * (dy - dx) / (dx * dy)| ≤ dy * S / (dx * dy) := by
    rw [abs_div]
    simp only [abs_mul, abs_of_pos hdx, abs_of_pos hdy]
    rw [div_le_div_iff₀ (mul_pos hdx hdy) (mul_pos hdx hdy)]
    nlinarith [hnum, mul_pos hdx hdy]
  have hcancel : dy * S / (dx * dy) = S / dx := by
    field_simp [hdx.ne', hdy.ne']
  have hlast : S / dx ≤ S / ε :=
    div_le_div_of_nonneg_left hS hε hex
  have h2 := hstep.trans (hcancel ▸ hlast)
  linarith

section RMS

variable [Nonempty V]

/-- Знаменатель RMSNorm: `‖x‖₂/√n + ε` (семантика ε-пола HAGI_v2,
`hagi/lm.py` — нормализация на rms-шкалу с ε-полом). -/
noncomputable def rmsDen (ε : ℝ) (x : V → ℝ) : ℝ :=
  Real.sqrt (∑ v, x v ^ 2) / Real.sqrt (Fintype.card V) + ε

/-- Выход атома RMSNorm (усиление применяет вызывающая сторона). -/
noncomputable def rmsN (ε : ℝ) (x : V → ℝ) (v : V) : ℝ :=
  x v / rmsDen ε x

/-- Атом RMSNorm ГЛОБАЛЬНО ℓ1-Липшиц с безусловной
константой `(n+1)/ε` — без посылки ограниченности входов: оценка
насыщения `|y_v| ≤ √n·dy` ограничивает звено сдвига весов. -/
theorem rmsN_l1_lip (ε : ℝ) (hε : 0 < ε) (x y : V → ℝ) :
    (∑ v, |rmsN ε x v - rmsN ε y v|)
      ≤ ((Fintype.card V : ℝ) + 1) / ε * (∑ v, |x v - y v|) := by
  have hn : (0:ℝ) < Real.sqrt (Fintype.card V) := by
    have hp : (0:ℝ) < (Fintype.card V : ℝ) := by positivity
    exact Real.sqrt_pos.mpr hp
  have hnn : (0:ℝ) ≤ Real.sqrt (Fintype.card V) := hn.le
  have hdx : (0:ℝ) < rmsDen ε x := by
    have h1 : (0:ℝ) ≤ Real.sqrt (∑ v, x v ^ 2) := Real.sqrt_nonneg _
    have hd := div_nonneg h1 hnn
    unfold rmsDen; linarith
  have hdy : (0:ℝ) < rmsDen ε y := by
    have h1 : (0:ℝ) ≤ Real.sqrt (∑ v, y v ^ 2) := Real.sqrt_nonneg _
    have hd := div_nonneg h1 hnn
    unfold rmsDen; linarith
  have hex : ε ≤ rmsDen ε x := by
    have h1 : (0:ℝ) ≤ Real.sqrt (∑ v, x v ^ 2) := Real.sqrt_nonneg _
    have hd := div_nonneg h1 hnn
    unfold rmsDen; linarith
  -- тождество разбиения координат
  have hsplit : ∀ v : V, rmsN ε x v - rmsN ε y v
      = (x v - y v) / rmsDen ε x
        + y v * (rmsDen ε y - rmsDen ε x)
          / (rmsDen ε x * rmsDen ε y) := by
    intro v
    unfold rmsN
    field_simp [hdx.ne', hdy.ne']
    ring
  -- сдвиг знаменателя через обратный треугольник
  have hsub : |rmsDen ε y - rmsDen ε x|
      ≤ Real.sqrt (∑ w, (x w - y w) ^ 2) / Real.sqrt (Fintype.card V) := by
    have hrw : rmsDen ε x - rmsDen ε y
        = (Real.sqrt (∑ w, x w ^ 2) - Real.sqrt (∑ w, y w ^ 2))
          / Real.sqrt (Fintype.card V) := by
      unfold rmsDen
      field_simp [hn.ne']
      ring
    have hrt := abs_sqrt_sub_sqrt_le x y
    have hnabs : |Real.sqrt (Fintype.card V)|
        = Real.sqrt (Fintype.card V) := abs_of_nonneg hnn
    rw [abs_sub_comm, hrw, abs_div, hnabs, div_le_div_iff₀ hn hn]
    nlinarith [hrt]
  -- saturation
  have hsat : ∀ v : V,
      |y v| ≤ Real.sqrt (Fintype.card V) * rmsDen ε y := by
    intro v
    have hyv : |y v| ≤ Real.sqrt (∑ w, y w ^ 2) :=
      coord_abs_le_l2 y v
    have hd : Real.sqrt (Fintype.card V) * rmsDen ε y
        = Real.sqrt (∑ w, y w ^ 2) + Real.sqrt (Fintype.card V) * ε := by
      unfold rmsDen
      field_simp [hn.ne']
    rw [hd]
    have hprod : (0:ℝ) ≤ Real.sqrt (Fintype.card V) * ε :=
      mul_nonneg hnn hε.le
    linarith
  -- применение покоординатно
  set Δ : ℝ := ∑ w, (x w - y w) ^ 2 with hΔ
  have hcoord : ∀ v : V, |rmsN ε x v - rmsN ε y v|
      ≤ |x v - y v| / ε + Real.sqrt Δ / ε := fun v =>
    coord_norm_bound hdx hdy hex hε (hsplit v) (hsat v) hsub hn
      (Real.sqrt_nonneg _)
  have hl2 : Real.sqrt Δ ≤ ∑ v, |x v - y v| :=
    sqrt_sum_sq_le_sum_abs (fun w => x w - y w)
  calc (∑ v, |rmsN ε x v - rmsN ε y v|)
      ≤ ∑ v, (|x v - y v| / ε + Real.sqrt Δ / ε) :=
        Finset.sum_le_sum (fun v _ => hcoord v)
    _ = (∑ v, |x v - y v|) / ε
        + (Fintype.card V : ℝ) * (Real.sqrt Δ / ε) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.sum_div]
    _ ≤ ((Fintype.card V : ℝ) + 1) / ε * (∑ v, |x v - y v|) := by
        have hmono : Real.sqrt Δ / ε ≤ (∑ v, |x v - y v|) / ε := by
          rw [div_le_div_iff₀ hε hε]
          nlinarith [hl2]
        have h2 : (∑ v, |x v - y v|) / ε
            + (Fintype.card V : ℝ) * ((∑ v, |x v - y v|) / ε)
          = ((Fintype.card V : ℝ) + 1) / ε * (∑ v, |x v - y v|) := by
          field_simp
          ring
        nlinarith [hmono]

/-- CertifiedBlock для атома RMSNorm (attn = id, norm = g·rmsN ε):
`hLip` ВЫВЕДЕН с lip = `1 + G·(n+1)/ε` (residual + выведенная константа
нормы), `hCausal` ВЫВЕДЕН (только позиционная зависимость).
Выигрыш ограничен G покоординатно. -/
noncomputable def certifiedRMSNorm (g : V → ℝ) (G : ℝ≥0) (ε : ℝ)
    (hε : 0 < ε) (hg : ∀ v, |g v| ≤ (G : ℝ)) :
    Hagi.Model.LMCompose.CertifiedBlock V where
  attn := fun x t => x t
  norm := fun z v => g v * rmsN ε z v
  nH := 1
  nKv := 1
  d := 1
  lip := ⟨1 + (G : ℝ) * (((Fintype.card V : ℝ) + 1) / ε),
    by positivity⟩
  hLip := by
    intro x y t
    -- покоординатно: остаток + разбиение усиления
    have hcoord : ∀ i : ℕ, ∀ v : V,
        |(x i v + g v * rmsN ε (x i) v)
          - (y i v + g v * rmsN ε (y i) v)|
        ≤ |x i v - y i v|
          + (G : ℝ) * |rmsN ε (x i) v - rmsN ε (y i) v| := by
      intro i v
      have hsplit : (x i v + g v * rmsN ε (x i) v)
          - (y i v + g v * rmsN ε (y i) v)
        = (x i v - y i v)
          + g v * (rmsN ε (x i) v - rmsN ε (y i) v) := by ring
      rw [hsplit]
      refine le_trans (abs_add_le (x i v - y i v)
        (g v * (rmsN ε (x i) v - rmsN ε (y i) v))) ?_
      have hgain : |g v * (rmsN ε (x i) v - rmsN ε (y i) v)|
        ≤ (G : ℝ) * |rmsN ε (x i) v - rmsN ε (y i) v| :=
        calc |g v * (rmsN ε (x i) v - rmsN ε (y i) v)|
            = |g v| * |rmsN ε (x i) v - rmsN ε (y i) v| := abs_mul _ _
          _ ≤ (G : ℝ) * |rmsN ε (x i) v - rmsN ε (y i) v| :=
              mul_le_mul_of_nonneg_right (hg v) (abs_nonneg _)
      exact add_le_add le_rfl hgain
    -- позиционная оценка ℓ1 через выведенную константу RMSNorm
    have hpos : ∀ i : ℕ,
        (∑ v, |(x i v + g v * rmsN ε (x i) v)
          - (y i v + g v * rmsN ε (y i) v)|)
        ≤ (1 + (G : ℝ) * (((Fintype.card V : ℝ) + 1) / ε))
          * ∑ v, |x i v - y i v| := by
      intro i
      have hlip := rmsN_l1_lip ε hε (x i) (y i)
      calc (∑ v, |(x i v + g v * rmsN ε (x i) v)
            - (y i v + g v * rmsN ε (y i) v)|)
          ≤ ∑ v, (|x i v - y i v|
            + (G : ℝ) * |rmsN ε (x i) v - rmsN ε (y i) v|) :=
            Finset.sum_le_sum (fun v _ => hcoord i v)
        _ = (∑ v, |x i v - y i v|)
            + (G : ℝ) * (∑ v, |rmsN ε (x i) v - rmsN ε (y i) v|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ v, |x i v - y i v|)
            + (G : ℝ) * ((((Fintype.card V : ℝ) + 1) / ε)
              * ∑ v, |x i v - y i v|) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hlip
              (NNReal.coe_nonneg _))
        _ = (1 + (G : ℝ) * (((Fintype.card V : ℝ) + 1) / ε))
            * ∑ v, |x i v - y i v| := by ring
    -- собираем dPre
    show (∑ i ∈ Finset.range (t + 1),
            ∑ v, |x i v + g v * rmsN ε (x i) v
              - (y i v + g v * rmsN ε (y i) v)|)
        ≤ (1 + (G : ℝ) * (((Fintype.card V : ℝ) + 1) / ε))
            * ∑ i ∈ Finset.range (t + 1), ∑ v, |x i v - y i v|
    calc (∑ i ∈ Finset.range (t + 1),
            ∑ v, |x i v + g v * rmsN ε (x i) v
              - (y i v + g v * rmsN ε (y i) v)|)
        ≤ ∑ i ∈ Finset.range (t + 1),
            (1 + (G : ℝ) * (((Fintype.card V : ℝ) + 1) / ε))
            * ∑ v, |x i v - y i v| :=
          Finset.sum_le_sum (fun i _ => hpos i)
      _ = (1 + (G : ℝ) * (((Fintype.card V : ℝ) + 1) / ε))
            * ∑ i ∈ Finset.range (t + 1), ∑ v, |x i v - y i v| :=
          (Finset.mul_sum _ _ _).symm
  hCausal := by
    intro x y t hagree v
    have hfun : x t = y t := funext (hagree t (Nat.le_refl t))
    simp only [Hagi.Model.LMCompose.blockApply, hfun]

end RMS

/-! ## (b) атом MLP: relu + два линейных слоя, √n·‖W₂‖_F·‖W₁‖_F -/

/-- Активация ReLU (явная развилка). -/
noncomputable def relu (z : ℝ) : ℝ := if 0 ≤ z then z else 0

/-- ReLU 1-Липшиц покоординатно (разбор 4 случаев; леммы о ReLU
в корпусе нет — NormAct имеет только swish). -/
theorem relu_lip_abs (a b : ℝ) :
    |relu a - relu b| ≤ |a - b| := by
  unfold relu
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [if_pos ha, if_pos hb]
    · rw [if_pos ha, if_neg hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith : 0 ≤ a - b)]
      linarith
  · by_cases hb : 0 ≤ b
    · rw [if_neg ha, if_pos hb, zero_sub, abs_neg,
        abs_of_nonneg hb, abs_of_nonpos (by linarith : a - b ≤ 0)]
      linarith
    · rw [if_neg ha, if_neg hb, sub_self, abs_zero]
      exact abs_nonneg _

/-- Атом MLP: `x ↦ W₂ · relu (W₁ · x)` с матрицами как обычные
функции `V → V → ℝ` (KISS: тип Matrix для оценки ℓ1 не нужен).
estimate). -/
noncomputable def mlpApply (W₁ W₂ : V → V → ℝ) (x : V → ℝ) (v : V) : ℝ :=
  ∑ j, W₂ v j * relu (∑ k, W₁ j k * x k)

/-- Атом MLP ℓ1-Липшиц с константой
`√n·‖W₂‖_F·‖W₁‖_F`: цепочка по слоям из построчного Коши–Буняковского
(`Finset.sum_mul_sq_le_sq_mul_sq`, механика — звено Фробениуса первого слоя
ЦИТИРУЕТСЯ в стиле `BlockSmooth.linear_lipschitz_frobenius`),
relu 1-Липшиц и мостов ℓ2→ℓ1. -/
theorem mlp_l1_lip (W₁ W₂ : V → V → ℝ) (x y : V → ℝ) :
    (∑ v, |mlpApply W₁ W₂ x v - mlpApply W₁ W₂ y v|)
      ≤ Real.sqrt (Fintype.card V)
        * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
        * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2)
        * ∑ k, |x k - y k| := by
  classical
  set d : V → ℝ := fun k => |x k - y k| with hd
  -- разность на первом слое — обычная линейная разность
  have hlin : ∀ j : V,
      (∑ k, W₁ j k * x k) - ∑ k, W₁ j k * y k
        = ∑ k, W₁ j k * (x k - y k) := by
    intro j
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- оценка разности relu
  have hmid : ∀ j : V,
      |relu (∑ k, W₁ j k * x k) - relu (∑ k, W₁ j k * y k)|
        ≤ ∑ k, |W₁ j k| * d k := by
    intro j
    refine le_trans (relu_lip_abs _ _) ?_
    rw [hlin j]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum fun k _ => le_of_eq (abs_mul _ _)
  -- пронос по координатам
  have hpt : ∀ v : V, |mlpApply W₁ W₂ x v - mlpApply W₁ W₂ y v|
      ≤ ∑ j, ∑ k, |W₂ v j| * |W₁ j k| * d k := by
    intro v
    have hdiff : mlpApply W₁ W₂ x v - mlpApply W₁ W₂ y v
        = ∑ j, W₂ v j * (relu (∑ k, W₁ j k * x k)
          - relu (∑ k, W₁ j k * y k)) := by
      unfold mlpApply
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
    rw [hdiff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    calc |W₂ v j * (relu (∑ k, W₁ j k * x k)
          - relu (∑ k, W₁ j k * y k))|
        = |W₂ v j| * |relu (∑ k, W₁ j k * x k)
          - relu (∑ k, W₁ j k * y k)| :=
          abs_mul _ _
      _ ≤ |W₂ v j| * ∑ k, |W₁ j k| * d k :=
          mul_le_mul_of_nonneg_left (hmid j) (abs_nonneg _)
      _ = ∑ k, |W₂ v j| * |W₁ j k| * d k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  set FB : ℝ := Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2) with hFB
  set FA : ℝ := Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2) with hFA
  have hFBn : 0 ≤ FB := Real.sqrt_nonneg _
  have hFAn : 0 ≤ FA := Real.sqrt_nonneg _
  have hFBsq : FB ^ 2 = ∑ v, ∑ j, W₂ v j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun v _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hFAsq : FA ^ 2 = ∑ j, ∑ k, W₁ j k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => sq_nonneg _)
  -- звено 1: ℓ1 ≤ √n·ℓ2 для каждого столбца W₂
  have hleg1 : ∀ j : V, (∑ v, |W₂ v j|)
      ≤ Real.sqrt (Fintype.card V)
        * Real.sqrt (∑ v, W₂ v j ^ 2) := by
    intro j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : V => (1:ℝ)) (fun v => |W₂ v j|)
    simp only [one_mul, one_pow] at hcs
    have hcardsum : (∑ v : V, (1:ℝ)) = (Fintype.card V : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hcardsum] at hcs
    have habs2 : ∑ v, |W₂ v j| ^ 2 = ∑ v, W₂ v j ^ 2 :=
      Finset.sum_congr rfl fun v _ => sq_abs _
    have hcs2 : (∑ v, |W₂ v j|) ^ 2
        ≤ (Fintype.card V : ℝ) * ∑ v, W₂ v j ^ 2 :=
      hcs.trans_eq (by rw [habs2])
    have hp : (0:ℝ) ≤ ∑ v, |W₂ v j| :=
      Finset.sum_nonneg fun v _ => abs_nonneg _
    have hcard : (0:ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    have hS : (0:ℝ) ≤ ∑ v, W₂ v j ^ 2 :=
      Finset.sum_nonneg fun v _ => sq_nonneg _
    have hsN := Real.sq_sqrt hcard
    have hsS := Real.sq_sqrt hS
    have h2 : (∑ v, |W₂ v j|) ^ 2
        ≤ (Real.sqrt (Fintype.card V)
          * Real.sqrt (∑ v, W₂ v j ^ 2)) ^ 2 := by
      rw [mul_pow, hsN, hsS]
      exact hcs2
    have h3 := Real.sqrt_le_sqrt h2
    have h4 : Real.sqrt ((Real.sqrt (Fintype.card V)
        * Real.sqrt (∑ v, W₂ v j ^ 2)) ^ 2)
        = Real.sqrt (Fintype.card V)
          * Real.sqrt (∑ v, W₂ v j ^ 2) :=
      Real.sqrt_sq (by positivity)
    have h5 : Real.sqrt ((∑ v, |W₂ v j|) ^ 2) = ∑ v, |W₂ v j| :=
      Real.sqrt_sq hp
    rw [h5, h4] at h3
    exact h3
  -- оценка скалярного произведения по столбцу через К-Б по j
  have hI : ∀ k : V, (∑ v, ∑ j, |W₂ v j| * |W₁ j k|)
      ≤ Real.sqrt (Fintype.card V) * FB * FA := by
    intro k
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : V => |W₁ j k|) (fun j => ∑ v, |W₂ v j|)
    have hcard : (0:ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    have hinner : (∑ v, ∑ j, |W₂ v j| * |W₁ j k|)
        = ∑ j, |W₁ j k| * ∑ v, |W₂ v j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    -- столбец W₁ внутри шара Фробениуса
    have hcolA : (∑ j, |W₁ j k| ^ 2) ≤ FA ^ 2 := by
      have h1 : (∑ j, |W₁ j k| ^ 2) = ∑ j, W₁ j k ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [sq_abs]
      have h2 : (∑ j, W₁ j k ^ 2) ≤ ∑ j, ∑ k', W₁ j k' ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun k' => W₁ j k' ^ 2)
            (fun k' _ => sq_nonneg _) (Finset.mem_univ k)
      rw [h1, hFAsq]
      exact h2
    -- суммы квадратов по столбцам W₂
    have hswap : (∑ j, ∑ v, W₂ v j ^ 2) = ∑ v, ∑ j, W₂ v j ^ 2 :=
      Finset.sum_comm
    have hper : ∀ j : V, (∑ v, |W₂ v j|) ^ 2
        ≤ (Fintype.card V : ℝ) * ∑ v, W₂ v j ^ 2 := by
      intro j
      have h1 := hleg1 j
      have hp : (0:ℝ) ≤ ∑ v, |W₂ v j| :=
        Finset.sum_nonneg fun v _ => abs_nonneg _
      have hS : (0:ℝ) ≤ ∑ v, W₂ v j ^ 2 :=
        Finset.sum_nonneg fun v _ => sq_nonneg _
      have hsq : (∑ v, |W₂ v j|) ^ 2
          ≤ (Real.sqrt (Fintype.card V)
            * Real.sqrt (∑ v, W₂ v j ^ 2)) ^ 2 := by
        have hs0 : (0:ℝ) ≤ Real.sqrt (Fintype.card V)
          * Real.sqrt (∑ v, W₂ v j ^ 2) := by positivity
        nlinarith [h1, hp, hs0]
      have hexp : (Real.sqrt (Fintype.card V)
          * Real.sqrt (∑ v, W₂ v j ^ 2)) ^ 2
          = (Fintype.card V : ℝ) * ∑ v, W₂ v j ^ 2 := by
        rw [← Real.sqrt_mul hcard, Real.sq_sqrt
          (mul_nonneg hcard hS)]
      exact hsq.trans (by rw [hexp])
    have hcolB' : (∑ j, (∑ v, |W₂ v j|) ^ 2)
        ≤ (Fintype.card V : ℝ) * FB ^ 2 := by
      have h4 : FB ^ 2 = ∑ j, ∑ v, W₂ v j ^ 2 := hFBsq.trans hswap.symm
      calc (∑ j, (∑ v, |W₂ v j|) ^ 2)
          ≤ ∑ j, ((Fintype.card V : ℝ) * ∑ v, W₂ v j ^ 2) :=
            Finset.sum_le_sum fun j _ => hper j
        _ = (Fintype.card V : ℝ) * ∑ j, ∑ v, W₂ v j ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (Fintype.card V : ℝ) * FB ^ 2 := by rw [h4]
    -- явная мультипликативная цепочка (без nlinarith на квадратах)
    have hnA : (0:ℝ) ≤ ∑ j, |W₁ j k| ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hnB : (0:ℝ) ≤ ∑ j, (∑ v, |W₂ v j|) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hFA2 : (0:ℝ) ≤ FA ^ 2 := sq_nonneg _
    have hFB2 : FB ^ 2 = ∑ v, ∑ j, W₂ v j ^ 2 := hFBsq
    have step1 : (∑ j, |W₁ j k| ^ 2) * (∑ j, (∑ v, |W₂ v j|) ^ 2)
        ≤ FA ^ 2 * (∑ j, (∑ v, |W₂ v j|) ^ 2) :=
      mul_le_mul_of_nonneg_right hcolA hnB
    have hC : (∑ j, (∑ v, |W₂ v j|) ^ 2)
        ≤ (Fintype.card V : ℝ) * FB ^ 2 := hcolB'
    have step2 : FA ^ 2 * (∑ j, (∑ v, |W₂ v j|) ^ 2)
        ≤ FA ^ 2 * ((Fintype.card V : ℝ) * FB ^ 2) :=
      mul_le_mul_of_nonneg_left hC hFA2
    have hnonneg : (0:ℝ) ≤ ∑ v, ∑ j, |W₂ v j| * |W₁ j k| :=
      Finset.sum_nonneg fun v _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hprod : (0:ℝ) ≤ Real.sqrt (Fintype.card V) * FB * FA := by positivity
    have hgoal2 : (∑ v, ∑ j, |W₂ v j| * |W₁ j k|) ^ 2
        ≤ (Real.sqrt (Fintype.card V) * FB * FA) ^ 2 := by
      rw [hinner]
      have htgt : (Real.sqrt (Fintype.card V) * FB * FA) ^ 2
          = FA ^ 2 * ((Fintype.card V : ℝ) * FB ^ 2) := by
        have hsN : (Real.sqrt (Fintype.card V)) ^ 2
            = (Fintype.card V : ℝ) :=
          Real.sq_sqrt hcard
        have e1 : (Real.sqrt (Fintype.card V) * FB) ^ 2
            = (Fintype.card V : ℝ) * FB ^ 2 := by
          nlinarith [hsN, hFBn]
        rw [mul_pow, e1]
        ring
      have h1 := hcs2
      nlinarith [h1, step1, step2, htgt, hnA, hnB, hFA2, hcard]
    calc (∑ v, ∑ j, |W₂ v j| * |W₁ j k|)
        = Real.sqrt ((∑ v, ∑ j, |W₂ v j| * |W₁ j k|) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((Real.sqrt (Fintype.card V) * FB * FA) ^ 2) :=
          Real.sqrt_le_sqrt hgoal2
      _ = Real.sqrt (Fintype.card V) * FB * FA := Real.sqrt_sq hprod
  -- выносим сумму по k наружу и собираем
  have hcomm1 : (∑ v, ∑ j, ∑ k, |W₂ v j| * |W₁ j k| * d k)
      = ∑ v, ∑ k, ∑ j, |W₂ v j| * |W₁ j k| * d k :=
    Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have hcomm2 : (∑ v, ∑ k, ∑ j, |W₂ v j| * |W₁ j k| * d k)
      = ∑ k, ∑ v, ∑ j, |W₂ v j| * |W₁ j k| * d k := Finset.sum_comm
  have hpull : (∑ k, ∑ v, ∑ j, |W₂ v j| * |W₁ j k| * d k)
      = ∑ k, d k * (∑ v, ∑ j, |W₂ v j| * |W₁ j k|) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (d k) (∑ v, ∑ j, |W₂ v j| * |W₁ j k|)]
    simp only [Finset.sum_mul]
  calc (∑ v, |mlpApply W₁ W₂ x v - mlpApply W₁ W₂ y v|)
      ≤ ∑ k, d k * (∑ v, ∑ j, |W₂ v j| * |W₁ j k|) := by
        exact (Finset.sum_le_sum fun v _ => hpt v).trans
          (by rw [hcomm1, hcomm2, hpull])
    _ ≤ ∑ k, d k * (Real.sqrt (Fintype.card V) * FB * FA) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hI k) (abs_nonneg _)
    _ = Real.sqrt (Fintype.card V) * FB * FA * ∑ k, d k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- CertifiedBlock для атома MLP (attn = id, norm = mlpApply):
`hLip` ВЫВЕДЕН с lip = `1 + √n·‖W₂‖_F·‖W₁‖_F` (residual +
выведенная константа MLP), `hCausal` ВЫВЕДЕН (позиционный). -/
noncomputable def certifiedMLP (W₁ W₂ : V → V → ℝ) :
    Hagi.Model.LMCompose.CertifiedBlock V where
  attn := fun x t => x t
  norm := mlpApply W₁ W₂
  nH := 1
  nKv := 1
  d := 1
  lip := ⟨1 + Real.sqrt (Fintype.card V)
    * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
    * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2), by positivity⟩
  hLip := by
    intro x y t
    have hcoord : ∀ i : ℕ, ∀ v : V,
        |(x i v + mlpApply W₁ W₂ (x i) v)
          - (y i v + mlpApply W₁ W₂ (y i) v)|
        ≤ |x i v - y i v|
          + |mlpApply W₁ W₂ (x i) v - mlpApply W₁ W₂ (y i) v| := by
      intro i v
      have hsplit : (x i v + mlpApply W₁ W₂ (x i) v)
          - (y i v + mlpApply W₁ W₂ (y i) v)
        = (x i v - y i v)
          + (mlpApply W₁ W₂ (x i) v - mlpApply W₁ W₂ (y i) v) := by
        ring
      rw [hsplit]
      exact abs_add_le _ _
    have hpos : ∀ i : ℕ,
        (∑ v, |(x i v + mlpApply W₁ W₂ (x i) v)
          - (y i v + mlpApply W₁ W₂ (y i) v)|)
        ≤ (1 + Real.sqrt (Fintype.card V)
          * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
          * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2))
          * ∑ v, |x i v - y i v| := by
      intro i
      have hlip := mlp_l1_lip W₁ W₂ (x i) (y i)
      calc (∑ v, |(x i v + mlpApply W₁ W₂ (x i) v)
            - (y i v + mlpApply W₁ W₂ (y i) v)|)
          ≤ ∑ v, (|x i v - y i v|
            + |mlpApply W₁ W₂ (x i) v - mlpApply W₁ W₂ (y i) v|) :=
            Finset.sum_le_sum (fun v _ => hcoord i v)
        _ = (∑ v, |x i v - y i v|)
            + ∑ v, |mlpApply W₁ W₂ (x i) v
              - mlpApply W₁ W₂ (y i) v| := Finset.sum_add_distrib
        _ ≤ (∑ v, |x i v - y i v|)
            + (Real.sqrt (Fintype.card V)
              * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
              * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2)
              * ∑ v, |x i v - y i v|) :=
            add_le_add le_rfl hlip
        _ = (1 + Real.sqrt (Fintype.card V)
              * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
              * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2))
            * ∑ v, |x i v - y i v| := by ring
    show (∑ i ∈ Finset.range (t + 1),
            ∑ v, |x i v + mlpApply W₁ W₂ (x i) v
              - (y i v + mlpApply W₁ W₂ (y i) v)|)
        ≤ (1 + Real.sqrt (Fintype.card V)
            * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
            * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2))
            * ∑ i ∈ Finset.range (t + 1), ∑ v, |x i v - y i v|
    calc (∑ i ∈ Finset.range (t + 1),
            ∑ v, |x i v + mlpApply W₁ W₂ (x i) v
              - (y i v + mlpApply W₁ W₂ (y i) v)|)
        ≤ ∑ i ∈ Finset.range (t + 1),
            (1 + Real.sqrt (Fintype.card V)
              * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
              * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2))
            * ∑ v, |x i v - y i v| :=
          Finset.sum_le_sum (fun i _ => hpos i)
      _ = (1 + Real.sqrt (Fintype.card V)
            * Real.sqrt (∑ v, ∑ j, W₂ v j ^ 2)
            * Real.sqrt (∑ j, ∑ k, W₁ j k ^ 2))
            * ∑ i ∈ Finset.range (t + 1), ∑ v, |x i v - y i v| :=
          (Finset.mul_sum _ _ _).symm
  hCausal := by
    intro x y t hagree v
    have hfun : x t = y t := funext (hagree t (Nat.le_refl t))
    simp only [Hagi.Model.LMCompose.blockApply, hfun]

/-! ## (в) атом причинного внимания с ограниченными весами: lip = 2 -/

/-- Вес внимания с геометрическим затуханием `w k = (1/2)^(k+1)` (сумма строк
≤ 1 — выпуклая комбинация; сумма столбцов ≤ 1 — геометрический хвост). -/
noncomputable def attW (k : ℕ) : ℝ := (2:ℝ)⁻¹ ^ (k + 1)

/-- Точная частичная сумма геометрической прогрессии для весов затухания. -/
theorem attW_sum_eq (m : ℕ) :
    ∑ k ∈ Finset.range m, attW k = 1 - (2:ℝ)⁻¹ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hhalf : (2:ℝ)⁻¹ ^ (m + 1) * 2 = (2:ℝ)⁻¹ ^ m := by
        rw [pow_succ]
        field_simp
      unfold attW
      linarith

/-- Агрегатор с причинами и весами геометрического затухания: позиция `t`
читает только позиции `i ≤ t`. -/
noncomputable def attAgg (x : ℕ → V → ℝ) (t : ℕ) (v : V) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), attW (t - i) * x i v

/-- Треугольный обмен + геометрический хвост: взвешенная префиксная сумма
с суммами столбцов ≤ 1 доминируется невзвешенной префиксной суммой. -/
theorem attAgg_tri (D : ℕ → ℝ) (hD : ∀ i, 0 ≤ D i) (t : ℕ) :
    (∑ s ∈ Finset.range (t + 1),
        ∑ i ∈ Finset.range (s + 1), attW (s - i) * D i)
      ≤ ∑ i ∈ Finset.range (t + 1), D i := by
  have hstep : ∀ s ∈ Finset.range (t + 1),
      (∑ i ∈ Finset.range (s + 1), attW (s - i) * D i)
      = ∑ i ∈ Finset.range (t + 1),
          (if i ≤ s then attW (s - i) * D i else 0) := by
    intro s hs
    have hsle : s < t + 1 := Finset.mem_range.mp hs
    have hfil : (Finset.range (s + 1))
        = (Finset.range (t + 1)).filter (fun i => i ≤ s) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hfil, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun s hs => hstep s hs), Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  -- factor out D i
  have hfactor : (∑ s ∈ Finset.range (t + 1),
      (if i ≤ s then attW (s - i) * D i else 0))
      = D i * ∑ s ∈ Finset.range (t + 1),
          (if i ≤ s then attW (s - i) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : i ≤ s <;> simp [h, mul_comm]
  rw [hfactor]
  have h1 : (∑ s ∈ Finset.range (t + 1),
      (if i ≤ s then attW (s - i) else 0)) ≤ 1 := by
    by_cases hi : i ≤ t
    · -- хвост: срез на Ico, сдвиг, геометрическая сумма ≤ 1
      have hfilter : ∑ s ∈ Finset.range (t + 1),
          (if i ≤ s then attW (s - i) else 0)
          = ∑ s ∈ (Finset.range (t + 1)).filter (fun s => i ≤ s),
              attW (s - i) := (Finset.sum_filter _ _).symm
      have hIco : (Finset.range (t + 1)).filter (fun s => i ≤ s)
          = Finset.Ico i (t + 1) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ico]
        omega
      rw [hfilter, hIco, Finset.sum_Ico_eq_sum_range]
      have hshift : (∑ k ∈ Finset.range (t + 1 - i),
          attW (i + k - i))
          = ∑ k ∈ Finset.range (t + 1 - i), attW k :=
        Finset.sum_congr rfl fun k _ => by
          unfold attW
          congr 1
          omega
      rw [hshift, attW_sum_eq]
      have hpw : (0:ℝ) ≤ (2:ℝ)⁻¹ ^ (t + 1 - i) := by positivity
      linarith
    · -- i > t: каждое слагаемое равно нулю
      have hz : ∀ s ∈ Finset.range (t + 1), ¬ i ≤ s := by
        intro s hs
        have := Finset.mem_range.mp hs
        omega
      exact (Finset.sum_eq_zero fun s hs => if_neg (hz s hs)).le.trans
        zero_le_one
  nlinarith [h1, hD i]

/-- CertifiedBlock для атома причинного внимания с ограниченными весами
(attn = attAgg, norm = id): `hLip` ВЫВЕДЕН с lip = 2
(residual + сжатие с суммой столбцов ≤ 1), `hCausal` ВЫВЕДЕН
(носитель только `i ≤ t`). -/
noncomputable def certifiedConvAtt : Hagi.Model.LMCompose.CertifiedBlock V where
  attn := attAgg
  norm := fun z v => z v
  nH := 1
  nKv := 1
  d := 1
  lip := 2
  hLip := by
    intro x y t
    have hWn : ∀ k : ℕ, 0 ≤ attW k := fun k => by
      unfold attW
      positivity
    have hagg : ∀ s : ℕ, ∀ v : V,
        |attAgg x s v - attAgg y s v|
        ≤ ∑ i ∈ Finset.range (s + 1),
            attW (s - i) * |x i v - y i v| := by
      intro s v
      have hdiff : attAgg x s v - attAgg y s v
          = ∑ i ∈ Finset.range (s + 1),
              attW (s - i) * (x i v - y i v) := by
        unfold attAgg
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
      rw [hdiff]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hWn _)]
    have hpos : ∀ s : ℕ,
        (∑ v, |attAgg x s v - attAgg y s v|)
        ≤ ∑ i ∈ Finset.range (s + 1),
            attW (s - i) * (∑ v, |x i v - y i v|) := by
      intro s
      calc (∑ v, |attAgg x s v - attAgg y s v|)
          ≤ ∑ v, ∑ i ∈ Finset.range (s + 1),
              attW (s - i) * |x i v - y i v| :=
            Finset.sum_le_sum fun v _ => hagg s v
        _ = ∑ i ∈ Finset.range (s + 1),
            ∑ v, attW (s - i) * |x i v - y i v| := Finset.sum_comm
        _ = ∑ i ∈ Finset.range (s + 1),
            attW (s - i) * (∑ v, |x i v - y i v|) :=
            Finset.sum_congr rfl fun i _ =>
              (Finset.mul_sum _ _ _).symm
    have hD : ∀ i, 0 ≤ ∑ v, |x i v - y i v| :=
      fun i => Finset.sum_nonneg fun v _ => abs_nonneg _
    have htri := attAgg_tri (fun i => ∑ v, |x i v - y i v|) hD t
    change (∑ s ∈ Finset.range (t + 1),
            ∑ v, |x s v + attAgg x s v
              - (y s v + attAgg y s v)|)
        ≤ 2 * ∑ s ∈ Finset.range (t + 1), ∑ v, |x s v - y s v|
    have hsplit : ∀ s ∈ Finset.range (t + 1), ∀ v : V,
        (x s v + attAgg x s v) - (y s v + attAgg y s v)
        = (x s v - y s v)
          + (attAgg x s v - attAgg y s v) := by
      intro s _ v
      ring
    have hterm : ∀ s ∈ Finset.range (t + 1), ∀ v : V,
        |x s v + attAgg x s v - (y s v + attAgg y s v)|
        ≤ |x s v - y s v| + |attAgg x s v - attAgg y s v| := by
      intro s hs v
      rw [hsplit s hs v]
      exact abs_add_le _ _
    calc (∑ s ∈ Finset.range (t + 1),
            ∑ v, |x s v + attAgg x s v - (y s v + attAgg y s v)|)
        ≤ ∑ s ∈ Finset.range (t + 1),
            ∑ v, (|x s v - y s v|
              + |attAgg x s v - attAgg y s v|) :=
          Finset.sum_le_sum fun s hs =>
            Finset.sum_le_sum fun v _ => hterm s hs v
      _ = (∑ s ∈ Finset.range (t + 1), ∑ v, |x s v - y s v|)
          + ∑ s ∈ Finset.range (t + 1),
              ∑ v, |attAgg x s v - attAgg y s v| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_add_distrib
      _ ≤ (∑ s ∈ Finset.range (t + 1), ∑ v, |x s v - y s v|)
          + ∑ s ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (s + 1),
              attW (s - i) * (∑ v, |x i v - y i v|) :=
          add_le_add le_rfl (Finset.sum_le_sum fun s _ => hpos s)
      _ ≤ (∑ s ∈ Finset.range (t + 1), ∑ v, |x s v - y s v|)
          + ∑ i ∈ Finset.range (t + 1), ∑ v, |x i v - y i v| :=
          add_le_add le_rfl htri
      _ = 2 * ∑ s ∈ Finset.range (t + 1), ∑ v, |x s v - y s v| := by ring
  hCausal := by
    intro x y t hagree v
    have hfun : ∀ i ∈ Finset.range (t + 1), x i = y i := by
      intro i hi
      have := Finset.mem_range.mp hi
      exact funext (hagree i (by omega))
    simp only [Hagi.Model.LMCompose.blockApply]
    have hxA : attAgg x t v = attAgg y t v := by
      unfold attAgg
      exact Finset.sum_congr rfl fun i hi => by rw [hfun i hi]
    rw [hxA, hfun t (Finset.mem_range.mpr (Nat.lt_succ_self t))]

/-! ## (d) Скоринг внимания, зависящий от x, при сертифицированной оценке
значений -/

variable {n : ℕ}

/-- Проекция значений `valProj A u = A • u`, применённая к одному вектору
контекста (строка `A v`, скалярное произведение с `u`). -/
def attnXDepVal (A : V → V → ℝ) (u : V → ℝ) (v : V) : ℝ :=
  ∑ q, A v q * u q

/-- Выход внимания, зависящего от x: на позиции запроса выпуклые
веса `w x` (например, softmax от зависящих от x скоров) по
контексту `Fin n`, значения `A • x i`. -/
def attnXDepOut (A : V → V → ℝ) (w : (Fin n → V → ℝ) → Fin n → ℝ)
    (x : Fin n → V → ℝ) (v : V) : ℝ :=
  ∑ i, w x i * attnXDepVal A (x i) v

/-- **Внимание, зависящее от x, Липшиц при сертифицированной оценке
значений**: при выпуклых зависящих от x весах
`w x` (неотрицательны, сумма 1), оценке оператора значений
`‖A u − A z‖₁ ≤ B_V·‖u − z‖₁`, радиусе входа `‖x i‖₁ ≤ R_x` и
устойчивости весов `‖w(x) − w(y)‖₁ ≤ L_w·‖x − y‖₁` выход внимания
Липшиц с ВЫВЕДЕННОЙ константой
`B_V·(1 + L_w·R_x)` — классическое разложение на два звена:
сдвиг весов `≤ (Σ|Δw|)·B_V·R_x`, сдвиг значений `≤ B_V·d` (выпуклость
`Σ w = 1`).  Без оценки значений отображение НЕ глобально
Липшиц (см. Ограничения модуля); радиус — в точности
требуемый носитель на ограниченном домене.  Устойчивость весов с
`L_w = 2·L_s` следует из липшицевости скоров через оценку
TV для softmax `‖sm a − sm b‖₁ ≤ 2‖a − b‖∞` (цитируется, не перепроверяется). -/
theorem attn_xdep_lipschitz
    (A : V → V → ℝ) (w : (Fin n → V → ℝ) → Fin n → ℝ)
    (x y : Fin n → V → ℝ)
    (Bv Lw Rx : ℝ) (hBv : 0 ≤ Bv) (hRx : 0 ≤ Rx)
    (hop : ∀ u z : V → ℝ,
      ∑ p, |attnXDepVal A u p - attnXDepVal A z p|
        ≤ Bv * ∑ q, |u q - z q|)
    (hw_nonneg : ∀ z : Fin n → V → ℝ, ∀ i, 0 ≤ w z i)
    (hw_sum : ∀ z : Fin n → V → ℝ, ∑ i, w z i = 1)
    (hw_lip : ∀ a b : Fin n → V → ℝ,
      ∑ i, |w a i - w b i| ≤ Lw * ∑ i, ∑ v, |a i v - b i v|)
    (hradx : ∀ i : Fin n, ∑ v, |x i v| ≤ Rx) :
    ∑ v, |attnXDepOut A w x v - attnXDepOut A w y v|
      ≤ Bv * (1 + Lw * Rx) * ∑ i, ∑ v, |x i v - y i v| := by
  set d : ℝ := ∑ i, ∑ v, |x i v - y i v| with hd
  -- per-i algebra: a*b - c*d = (a-c)*b + c*(b-d)
  have key : ∀ v : V, (attnXDepOut A w x v - attnXDepOut A w y v)
      = ∑ i, ((w x i - w y i) * attnXDepVal A (x i) v
          + w y i * (attnXDepVal A (x i) v
            - attnXDepVal A (y i) v)) := by
    intro v
    rw [attnXDepOut, attnXDepOut, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hzero : ∀ p : V, attnXDepVal A 0 p = 0 := by
    intro p
    unfold attnXDepVal
    simp
  -- звено модуля: |A • u| через hop в точке z = 0
  have hmag : ∀ i : Fin n,
      ∑ p, |attnXDepVal A (x i) p| ≤ Bv * Rx := by
    intro i
    have h0 := hop (x i) 0
    have h0' : ∑ p, |attnXDepVal A (x i) p| ≤ Bv * ∑ q, |x i q| := by
      simpa only [hzero, sub_zero, Pi.zero_apply] using h0
    exact h0'.trans (mul_le_mul_of_nonneg_left (hradx i) hBv)
  -- звено сдвига значений через hop
  have hvshift : ∀ i : Fin n,
      ∑ p, |attnXDepVal A (x i) p - attnXDepVal A (y i) p|
        ≤ Bv * ∑ q, |x i q - y i q| :=
    fun i => hop (x i) (y i)
  -- расстояние по позиции контекста — слагаемое d
  have hgd : ∀ i : Fin n, ∑ q, |x i q - y i q| ≤ d := fun i =>
    Finset.single_le_sum
      (f := fun j => ∑ v, |x j v - y j v|)
      (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  -- выпуклые веса собирают звено сдвига значений на d
  have hwg : ∑ i, w y i * ∑ q, |x i q - y i q| ≤ d := by
    have h1 : ∑ i, w y i * ∑ q, |x i q - y i q|
        ≤ ∑ i, w y i * d :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hgd i) (hw_nonneg y i)
    exact h1.trans_eq (by
      rw [← Finset.sum_mul, hw_sum y, one_mul])
  -- main triangle
  calc ∑ v, |attnXDepOut A w x v - attnXDepOut A w y v|
      ≤ ∑ v, ∑ i, (|(w x i - w y i) * attnXDepVal A (x i) v|
          + |w y i * (attnXDepVal A (x i) v
            - attnXDepVal A (y i) v)|) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [key v]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = ∑ i, (|w x i - w y i| * ∑ v, |attnXDepVal A (x i) v|
        + w y i * ∑ v, |attnXDepVal A (x i) v
          - attnXDepVal A (y i) v|) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [abs_mul, abs_of_nonneg (hw_nonneg y i),
          Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ i, |w x i - w y i|) * (Bv * Rx)
        + Bv * (∑ i, w y i * ∑ q, |x i q - y i q|) := by
        rw [Finset.sum_add_distrib]
        have e1 : ∑ i, |w x i - w y i| * ∑ v, |attnXDepVal A (x i) v|
            ≤ (∑ i, |w x i - w y i|) * (Bv * Rx) := by
          calc ∑ i, |w x i - w y i| * ∑ v, |attnXDepVal A (x i) v|
              ≤ ∑ i, |w x i - w y i| * (Bv * Rx) :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (hmag i) (abs_nonneg _)
            _ = (∑ i, |w x i - w y i|) * (Bv * Rx) :=
                (Finset.sum_mul _ _ _).symm
        have e2 : ∑ i, w y i * ∑ v, |attnXDepVal A (x i) v
              - attnXDepVal A (y i) v|
            ≤ Bv * (∑ i, w y i * ∑ q, |x i q - y i q|) := by
          calc ∑ i, w y i * ∑ v, |attnXDepVal A (x i) v
                - attnXDepVal A (y i) v|
              ≤ ∑ i, w y i * (Bv * ∑ q, |x i q - y i q|) :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (hvshift i) (hw_nonneg y i)
            _ = Bv * ∑ i, w y i * ∑ q, |x i q - y i q| := by
                rw [Finset.mul_sum
                  (f := fun i => w y i * ∑ q, |x i q - y i q|)]
                exact Finset.sum_congr rfl fun i _ => by ring
        exact add_le_add e1 e2
    _ ≤ (Lw * d) * (Bv * Rx) + Bv * d := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hw_lip x y)
          (by positivity)) ?_
        exact mul_le_mul_of_nonneg_left hwg hBv
    _ = Bv * (1 + Lw * Rx) * d := by ring

end Hagi.Theory.BlockLipschitz

/-! ## BlockSmooth — вспомогательная геометрия (координаты и L2); пространство имён сохранено -/

/-!
# BlockSmooth — выведенные константы Липшица для head softmax-CE
на линейном блоке

Эмпирические посылки `h_emp_smooth` / `h_emp_lip` (константа Липшица
loss, взятая как ИЗМЕРЕННАЯ) скрывают то, что для канонического
класса моделей — линейный блок `W` с последующим head CE
(`Hagi.Model.SoftmaxHead.headCE` при `LogitMap.ident`, т.е.
`Hagi.ceOneHot`) — константа ВЫВОДИМА из первых принципов:

* линейный блок: `‖W.mulVec x − W.mulVec y‖₂ ≤ ‖W‖_F · ‖x − y‖₂`
   (`linear_lipschitz_frobenius`), где `‖·‖_F` — норма Фробениуса
   (построчный Коши–Буняковский);
* head softmax-CE: `L_soft = 2`, замороженная оценка сжатия в sup-норме
  `Hagi.Model.CEQuantized.ceOneHot_le_of_abs_sub_le`
  (`headCE_abs_sub_le_of_l2`);
* композиция (правило цепочки в форме констант): `blockCE_lipschitz`
  даёт `L = L_soft · ‖W‖_F = 2·‖W‖_F`.

Теорема потребления `quant_loss_bridge_derived` — выведенный вариант
без посылок `Hagi.Research.Legacy.TopLevel.quant_loss_bridge`
(чья посылка `hlip`/kappa — её собственная документированная «посылка в стиле
h_emp_lip»): квантование линейного блока с покомпонентной ошибкой `D`
меняет CE его выхода не более чем на `2·D·√(m·n)·‖x‖₂` с явной
константой в пространстве весов `kappa = 2·‖x‖₂`
(`blockCE_weight_lipschitz`).

## Ограничения (чего этот вывод НЕ покрывает)

- Только класс линейный блок + ident-CE.  Произвольные стволы (внимание,
   RoPE, нелинейные стеки) сохраняют абстрактные посылки `h_emp_smooth` /
   `h_emp_lip` — для них `Hagi.Unified.lip_energy_from_gradient`
   (мост DerivAlong) по-прежнему требует измеренного `κ = sup‖∇E‖`.
- Фробениус — верхняя оценка ℓ2-операторной нормы
   (`‖W‖₂ ≤ ‖W‖_F`); точная лемма об оп-норме `mulVec` отсутствует в
   Mathlib закреплённой версии, поэтому вывод использует элементарную оценку Фробениуса.
- `L_soft = 2` — замороженная внутрирепозиторная оценка (сжатие в sup-норме),
   а не точная евклидова константа.
-/


namespace Hagi.Theory.BlockSmooth

open scoped BigOperators

variable {V : Type} [Fintype V]

/-- Одна координата доминируется нормой ℓ2 вектора
(в стиле суммы корней). -/
theorem coord_le_l2 (z y : V → ℝ) (v : V) :
    |z v - y v| ≤ Real.sqrt (∑ w, (z w - y w) ^ 2) := by
  have h1 : (z v - y v) ^ 2 ≤ ∑ w, (z w - y w) ^ 2 :=
    Finset.single_le_sum (f := fun w => (z w - y w) ^ 2)
      (fun w _ => sq_nonneg _) (Finset.mem_univ v)
  calc |z v - y v| = Real.sqrt ((z v - y v) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ w, (z w - y w) ^ 2) := Real.sqrt_le_sqrt h1

/-! ## (a) линейный блок: константа Липшица = матричная норма Фробениуса -/

/-- Линейный блок `W.mulVec ·` Липшиц с константой
Фробениуса: `‖W.mulVec x − W.mulVec y‖₂ ≤ ‖W‖_F · ‖x − y‖₂` в явном
стиле нормы суммы корней из мостов квантования.  Фробениус
доминирует ℓ2-операторную норму, поэтому это честная (не точная)
формула для `L`. -/
theorem linear_lipschitz_frobenius
    (W : Matrix V (Fin n) ℝ) (x y : Fin n → ℝ) :
    Real.sqrt (∑ i : V, (W.mulVec x i - W.mulVec y i) ^ 2)
      ≤ Real.sqrt (∑ i : V, ∑ j : Fin n, W i j ^ 2)
        * Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2) := by
  have hrow : ∀ i : V,
      (∑ j : Fin n, W i j * (x j - y j)) ^ 2
        ≤ (∑ j : Fin n, W i j ^ 2) * ∑ j : Fin n, (x j - y j) ^ 2 :=
    fun i => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => W i j) (fun j => x j - y j)
  have hE : ∀ i : V, W.mulVec x i - W.mulVec y i
      = ∑ j : Fin n, W i j * (x j - y j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hsq : ∀ i : V, (W.mulVec x i - W.mulVec y i) ^ 2
      ≤ (∑ j : Fin n, W i j ^ 2) * ∑ j : Fin n, (x j - y j) ^ 2 := by
    intro i
    rw [hE i]
    exact hrow i
  have hsum : (∑ i : V, (W.mulVec x i - W.mulVec y i) ^ 2)
      ≤ (∑ i : V, ∑ j : Fin n, W i j ^ 2) * ∑ j : Fin n, (x j - y j) ^ 2 := by
    calc (∑ i : V, (W.mulVec x i - W.mulVec y i) ^ 2)
        ≤ ∑ i : V, (∑ j : Fin n, W i j ^ 2) * ∑ j : Fin n, (x j - y j) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hsq i)
      _ = (∑ i : V, ∑ j : Fin n, W i j ^ 2) * ∑ j : Fin n, (x j - y j) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
  have hX : (0:ℝ) ≤ ∑ j : Fin n, (x j - y j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hF : (0:ℝ) ≤ ∑ i : V, ∑ j : Fin n, W i j ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  calc Real.sqrt (∑ i : V, (W.mulVec x i - W.mulVec y i) ^ 2)
      ≤ Real.sqrt ((∑ i : V, ∑ j : Fin n, W i j ^ 2)
        * ∑ j : Fin n, (x j - y j) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ i : V, ∑ j : Fin n, W i j ^ 2)
        * Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2) :=
        Real.sqrt_mul hF _


variable [Nonempty V] {n : ℕ}

/-! ## (b) голова softmax-CE: L_soft = 2 -/

/-- Head softmax-CE 2-Липшиц в норме ℓ2 логитов:
`|headCE .ident t z − headCE .ident t y| ≤ 2·‖z − y‖₂`.  Это
евклидова форма замороженной оценки сжатия в sup-норме
(`headCE_le_of_abs_sub_le`), применённая симметрично.  Константа
`L_soft = 2` — выведенная константа Липшица softmax-head. -/
theorem headCE_abs_sub_le_of_l2 (t : V) (z y : V → ℝ) :
    |Hagi.Model.SoftmaxHead.headCE .ident t z
      - Hagi.Model.SoftmaxHead.headCE .ident t y|
      ≤ 2 * Real.sqrt (∑ w, (z w - y w) ^ 2) := by
  set r := Real.sqrt (∑ w, (z w - y w) ^ 2) with hr
  have hz : ∀ v, |z v - y v| ≤ r := coord_le_l2 z y
  have hy : ∀ v, |y v - z v| ≤ r := by
    intro v; rw [abs_sub_comm]; exact hz v
  have h1 := Hagi.Model.SoftmaxHead.headCE_le_of_abs_sub_le
    .ident t z y r hz
  have h2 := Hagi.Model.SoftmaxHead.headCE_le_of_abs_sub_le
    .ident t y z r hy
  rw [abs_le]
  constructor <;> linarith

/-! ## (c) оценка композиции: L = L_soft · ‖W‖_F -/

/-- Оценка композиции (правило цепочки в форме констант): CE выхода
линейного блока `2·‖W‖_F`-Липшиц по входу блока —
`L_soft · L_lin` с `L_soft = 2` и `L_lin = ‖W‖_F`.  Это константа
гладкости на уровне блока, выведенная из первых принципов для класса
линейный + softmax-CE. -/
theorem blockCE_lipschitz (t : V) (W : Matrix V (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    |Hagi.Model.SoftmaxHead.headCE .ident t (W.mulVec x)
      - Hagi.Model.SoftmaxHead.headCE .ident t (W.mulVec y)|
      ≤ 2 * Real.sqrt (∑ i : V, ∑ j : Fin n, W i j ^ 2)
        * Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2) := by
  have hlin := linear_lipschitz_frobenius W x y
  have hce := headCE_abs_sub_le_of_l2 t (W.mulVec x) (W.mulVec y)
  calc |Hagi.Model.SoftmaxHead.headCE .ident t (W.mulVec x)
        - Hagi.Model.SoftmaxHead.headCE .ident t (W.mulVec y)|
      ≤ 2 * Real.sqrt (∑ i : V, (W.mulVec x i - W.mulVec y i) ^ 2) :=
        hce
    _ ≤ 2 * (Real.sqrt (∑ i : V, ∑ j : Fin n, W i j ^ 2)
        * Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hlin (by positivity : (0:ℝ) ≤ 2)
    _ = 2 * Real.sqrt (∑ i : V, ∑ j : Fin n, W i j ^ 2)
        * Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2) := by ring

/-! ## (d) константа в пространстве весов: kappa = 2·‖x‖₂ -/

/-- CE выхода линейного блока Липшиц по ВЕСАМ с
явной константой `kappa = 2·‖x‖₂`:
`|CE t (W.mulVec x) − CE t (V.mulVec x)| ≤ 2·‖x‖₂·‖W − V‖_F`.  Это
разряжает посылку в стиле `h_emp_lip` (измеренный `κ` loss)
для класса линейный + softmax-CE выведенной формулой. -/
theorem blockCE_weight_lipschitz (t : V) (W V' : Matrix V (Fin n) ℝ)
    (x : Fin n → ℝ) :
    |Hagi.Model.SoftmaxHead.headCE .ident t (W.mulVec x)
      - Hagi.Model.SoftmaxHead.headCE .ident t (V'.mulVec x)|
      ≤ 2 * Real.sqrt (∑ i : V, ∑ j : Fin n, (W i j - V' i j) ^ 2)
        * Real.sqrt (∑ j : Fin n, x j ^ 2) := by
  have hcoord : ∀ i : V,
      |W.mulVec x i - V'.mulVec x i|
        ≤ Real.sqrt (∑ i : V, ∑ j : Fin n, (W i j - V' i j) ^ 2)
          * Real.sqrt (∑ j : Fin n, x j ^ 2) := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => W i j - V' i j) x
    have hsum : (∑ j : Fin n, (W i j - V' i j) ^ 2)
        ≤ ∑ i : V, ∑ j : Fin n, (W i j - V' i j) ^ 2 :=
      Finset.single_le_sum
        (f := fun i => ∑ j : Fin n, (W i j - V' i j) ^ 2)
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
        (Finset.mem_univ i)
    have hE : W.mulVec x i - V'.mulVec x i
        = ∑ j : Fin n, (W i j - V' i j) * x j := by
      simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    have hX : (0:ℝ) ≤ ∑ j : Fin n, x j ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hA : (0:ℝ) ≤ Real.sqrt (∑ i : V, ∑ j : Fin n, (W i j - V' i j) ^ 2)
        * Real.sqrt (∑ j : Fin n, x j ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (W.mulVec x i - V'.mulVec x i) ^ 2
        ≤ (Real.sqrt (∑ i : V, ∑ j : Fin n, (W i j - V' i j) ^ 2)
          * Real.sqrt (∑ j : Fin n, x j ^ 2)) ^ 2 := by
      rw [hE, mul_pow,
        Real.sq_sqrt (by positivity : (0:ℝ)
          ≤ ∑ i : V, ∑ j : Fin n, (W i j - V' i j) ^ 2),
        Real.sq_sqrt hX]
      nlinarith [hcs, hsum, hX]
    rw [abs_le]
    constructor <;> nlinarith
  have hce := Hagi.Model.SoftmaxHead.headCE_le_of_abs_sub_le .ident t
    (W.mulVec x) (V'.mulVec x) _ hcoord
  have hce' := Hagi.Model.SoftmaxHead.headCE_le_of_abs_sub_le .ident t
    (V'.mulVec x) (W.mulVec x) _ (fun i => by
      rw [abs_sub_comm]; exact hcoord i)
  rw [abs_le]
  constructor <;> nlinarith

/-! ## (e) применение: выведенный мост потерь квантования -/

/-- **Выведенный мост квантование→loss**: если
каждый вес `m×n` линейного блока, питающего head CE, округлён
с покомпонентной ошибкой не более `D`, то CE выхода блока
меняется не более чем на

  `|CE t (Wq.mulVec x) − CE t (W.mulVec x)| ≤ 2 · D · √(m·n) · ‖x‖₂`,

БЕЗ посылки Липшица: гипотеза `hlip`/`kappa`
`Hagi.Research.Legacy.TopLevel.quant_loss_bridge` (её документированная посылка в стиле h_emp_lip)
ВЫВЕДЕНА здесь с `kappa = 2` для линейного блока +
head softmax-CE.  Ограничения: только класс линейный/ident-CE; оценка Фробениуса. -/
theorem quant_loss_bridge_derived (t : V) (W Wq : Matrix V (Fin n) ℝ)
    (x : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hres : ∀ i j, |Wq i j - W i j| ≤ D) :
    |Hagi.Model.SoftmaxHead.headCE .ident t (Wq.mulVec x)
      - Hagi.Model.SoftmaxHead.headCE .ident t (W.mulVec x)|
      ≤ 2 * D * Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ))
        * Real.sqrt (∑ j : Fin n, x j ^ 2) := by
  have hsq : ∀ i : V, ∀ j : Fin n, (Wq i j - W i j) ^ 2 ≤ D ^ 2 := by
    intro i j
    have hr := hres i j
    rw [abs_le] at hr
    nlinarith [hr.1, hr.2]
  have hn : ∑ j : Fin n, D ^ 2 = (n : ℝ) * D ^ 2 := by
    simp [Finset.sum_const]
  have hsum : (∑ i : V, ∑ j : Fin n, (Wq i j - W i j) ^ 2)
      ≤ (Fintype.card V : ℝ) * (n : ℝ) * D ^ 2 := by
    calc (∑ i : V, ∑ j : Fin n, (Wq i j - W i j) ^ 2)
        ≤ ∑ i : V, ∑ j : Fin n, D ^ 2 :=
          Finset.sum_le_sum (fun i _ =>
            Finset.sum_le_sum (fun j _ => hsq i j))
      _ = (Fintype.card V : ℝ) * ((n : ℝ) * D ^ 2) := by
          rw [Finset.sum_congr rfl (fun i _ => hn), Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * (n : ℝ) * D ^ 2 := by ring
  have hS : (0:ℝ) ≤ Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ)) :=
    Real.sqrt_nonneg _
  have hpos : (0:ℝ) ≤ Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ)) * D :=
    mul_nonneg hS hD
  have hR : (Fintype.card V : ℝ) * (n : ℝ) * D ^ 2
      = (Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ)) * D) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ)
      ≤ (Fintype.card V : ℝ) * (n : ℝ))]
  rw [hR] at hsum
  have hfrob : Real.sqrt (∑ i : V, ∑ j : Fin n, (Wq i j - W i j) ^ 2)
      ≤ Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ)) * D := by
    calc Real.sqrt (∑ i : V, ∑ j : Fin n, (Wq i j - W i j) ^ 2)
        ≤ Real.sqrt ((Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ)) * D) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ)) * D :=
          Real.sqrt_sq hpos
  have hw := blockCE_weight_lipschitz t Wq W x
  have hx : (0:ℝ) ≤ 2 * Real.sqrt (∑ j : Fin n, x j ^ 2) := by
    positivity
  calc |Hagi.Model.SoftmaxHead.headCE .ident t (Wq.mulVec x)
        - Hagi.Model.SoftmaxHead.headCE .ident t (W.mulVec x)|
      ≤ 2 * Real.sqrt (∑ i : V, ∑ j : Fin n, (Wq i j - W i j) ^ 2)
          * Real.sqrt (∑ j : Fin n, x j ^ 2) := hw
    _ ≤ 2 * (Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ)) * D)
          * Real.sqrt (∑ j : Fin n, x j ^ 2) := by
        nlinarith [hfrob, hx, hD, hS]
    _ = 2 * D * Real.sqrt ((Fintype.card V : ℝ) * (n : ℝ))
          * Real.sqrt (∑ j : Fin n, x j ^ 2) := by ring

end Hagi.Theory.BlockSmooth

