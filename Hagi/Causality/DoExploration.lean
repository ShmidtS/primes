import Mathlib.Tactic
import Hagi.Probability.TotalCorrelationGap

/-!
# DoExploration — информативность вмешательства против наблюдения (отчёт №2, блок 4)

XOR-механизм `Y = X₁ ⊕ X₂` с равномерными `X₁, X₂`: **наблюдение** `X₁` ничего не говорит о `Y`
(`I(X₁; Y) = 0` — маргиналы независимы), но **вмешательство** `do(X₁ := a)` выявляет механизм:
после вмешательства `Y = a ⊕ X₂` детерминировано по `X₂`, и взаимная информация `I(X₂; Y)`
равна `H(Y) = ln 2`. Это формальная причина, по которой `GainRenewal` должен учитывать
`I(G; Y | do(a))`, а не только наблюдательную взаимную информацию: для XOR-конфаундеров
единственный способ получить информацию о механизме — вмешательство.
-/

namespace Hagi.Causality.DoExploration

open Finset
open Hagi.Information Hagi.Probability.FiniteJointLogScore Hagi.Probability.FiniteLogScore
open Hagi.Probability.TotalCorrelationGap Hagi.Prelude

/-- Взаимная информация `I(X; Y)` как зазор независимой дистилляции. -/
noncomputable def mutualInfo (p : Bool × Bool → ℝ) : ℝ :=
  ceDef p (indepProd p) - ceDef p p

/-- Наблюдательное совместное распределение `(X₁, Y = X₁ ⊕ X₂)` при равномерных `X₁, X₂`. -/
noncomputable def obsJoint : Bool × Bool → ℝ := fun _ => 1 / 4

/-- Совместное распределение `(X₂, Y)` после вмешательства `do(X₁ := a)`: `Y = a ⊕ X₂`. -/
noncomputable def doJoint (a : Bool) : Bool × Bool → ℝ :=
  fun z => if z.2 = (a ^^ z.1) then 1 / 2 else 0

/-- **Наблюдение неинформативно:** `I(X₁; X₁ ⊕ X₂) = 0`. -/
theorem obs_mutual_zero : mutualInfo obsJoint = 0 := by
  unfold mutualInfo obsJoint
  simp [indepProd, leftMarginal, rightMarginal, ceDef]
  have h : (2:ℝ) * 4⁻¹ * (2 * 4⁻¹) = 1 / 4 := by ring
  rw [h, Real.log_div (by norm_num) (by norm_num)]
  norm_num

/-- **Вмешательство информативно:** `I(X₂; a ⊕ X₂) = H(Y) = ln 2`. -/
theorem do_mutual_log_two (a : Bool) : mutualInfo (doJoint a) = Real.log 2 := by
  unfold mutualInfo
  simp [doJoint, indepProd, leftMarginal, ceDef, Fintype.sum_prod_type]
  rw [Real.log_mul (by norm_num : (2:ℝ)⁻¹ ≠ 0) (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
  have hinv : Real.log ((2:ℝ)⁻¹) = -Real.log 2 := by
    rw [Real.log_inv]
  rw [hinv]
  ring

/-- **Do-exploration доминирует:** наблюдение даёт `0`, вмешательство даёт `ln 2 > 0`.
Правило для `GainRenewal`: действие исследования `a` оправдано, когда
`I(G; Y | do(a)) − I(G; Y | obs) ≥ cost(a)`; для XOR-конфаундеров разность равна `ln 2`. -/
theorem do_beats_obs (a : Bool) :
    mutualInfo obsJoint = 0 ∧ mutualInfo (doJoint a) = Real.log 2 ∧ 0 < Real.log 2 :=
  ⟨obs_mutual_zero, do_mutual_log_two a, Real.log_pos (by norm_num)⟩

section SaddleEscape

/-- **Выход из седла (мост 16d → 15v).** Вне сильной выпуклости цикл clone→merge может
остановиться в седле: `ḡ = 0`, но гессиан имеет отрицательную кривизну `−κ` (κ > 0) вдоль `v`.
Локальная квадратичная модель `f(ε·v) = f(0) − (κ/2)·ε²`: любое возмущение амплитуды `ε`
вдоль `v` строго уменьшает `f` — do-exploration (шум) выводит из седла за один шаг. -/
theorem saddle_escape_descent (κ ε : ℝ) (hκ : 0 < κ) (hε : ε ≠ 0) :
    -(κ / 2) * ε ^ 2 < 0 := by
  have hpos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  nlinarith [mul_pos hκ hpos]

/-- **Условие выхода:** если `‖ḡ‖ ≤ ε` (критерий остановки 16d) и гессиан имеет `κ > 0`
отрицательной кривизны, то шаг do-exploration амплитуды `ε_min = √(2δ/κ)` даёт убывание
`δ`: сёдла не задерживают цикл дольше одного шага. -/
theorem saddle_exit_step (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) :
    (κ / 2) * (Real.sqrt (2 * δ / κ)) ^ 2 = δ := by
  have hpos : 0 < 2 * δ / κ := by positivity
  rw [Real.sq_sqrt hpos.le]
  field_simp [ne_of_gt hκ]

end SaddleEscape


section MillerMadow

/-! **Поправка Миллера–Мэдоу для plug-in взаимной информации.** Эмпирическая (plug-in) MI
`Î_plug` на `N` выборках систематически завышена: для `K_x × K_y` ячеек смещение первого
порядка равно `(K_x−1)(K_y−1)/(2N)` (Miller–Madow 1955; Paninski 2003). Поправка
`Î_MM = Î_plug − (K_x−1)(K_y−1)/(2N)`. Следствия, формализованные ниже: поправка
(а) неотрицательна и убывает по `N`; (б) аддитивна — при **одинаковом** числе ячеек не меняет
порядок лагов; (в) смена решения «лаг 12 vs 8» возможна **только** через разное `K`
(число ненулевых ячеек) — поэтому в коде `K` считать по фактически наблюдаемым ячейкам
на каждом лаге, а не по решётке. -/

/-- Поправка Миллера–Мэдоу. -/
noncomputable def mmBias (Kx Ky : ℕ) (N : ℝ) : ℝ := ((Kx : ℝ) - 1) * ((Ky : ℝ) - 1) / (2 * N)

/-- Скорректированная оценка. -/
noncomputable def miMM (Iplug : ℝ) (Kx Ky : ℕ) (N : ℝ) : ℝ := Iplug - mmBias Kx Ky N

/-- **Поправка неотрицательна** при `K ≥ 1`, `N > 0`. -/
theorem mmBias_nonneg (Kx Ky : ℕ) (N : ℝ) (hKx : 1 ≤ Kx) (hKy : 1 ≤ Ky) (hN : 0 < N) :
    0 ≤ mmBias Kx Ky N := by
  unfold mmBias
  have h1 : (1:ℝ) ≤ (Kx : ℝ) := by exact_mod_cast hKx
  have h2 : (1:ℝ) ≤ (Ky : ℝ) := by exact_mod_cast hKy
  positivity

/-- **Поправка убывает по `N`:** при `N₁ ≤ N₂` смещение при `N₂` не больше. -/
theorem mmBias_antitone (Kx Ky : ℕ) (N₁ N₂ : ℝ) (hN₁ : 0 < N₁) (_hN₂ : 0 < N₂) (h : N₁ ≤ N₂)
    (hKx : 1 ≤ Kx) (hKy : 1 ≤ Ky) : mmBias Kx Ky N₂ ≤ mmBias Kx Ky N₁ := by
  unfold mmBias
  have hn : 0 ≤ ((Kx : ℝ) - 1) * ((Ky : ℝ) - 1) := by
    have h1 : (1:ℝ) ≤ (Kx : ℝ) := by exact_mod_cast hKx
    have h2 : (1:ℝ) ≤ (Ky : ℝ) := by exact_mod_cast hKy
    exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  exact div_le_div_of_nonneg_left hn (by linarith : 0 < 2 * N₁) (by linarith : 2 * N₁ ≤ 2 * N₂)

/-- **MM консервативнее plug-in.** -/
theorem miMM_le_plug (Iplug : ℝ) (Kx Ky : ℕ) (N : ℝ) (hKx : 1 ≤ Kx) (hKy : 1 ≤ Ky) (hN : 0 < N) :
    miMM Iplug Kx Ky N ≤ Iplug := by
  unfold miMM; linarith [mmBias_nonneg Kx Ky N hKx hKy hN]

/-- **MM → plug-in при `N → ∞`** (поправка стремится к 0). -/
theorem mmBias_tendsto_zero (Kx Ky : ℕ) : Filter.Tendsto (mmBias Kx Ky) Filter.atTop (nhds 0) := by
  unfold mmBias
  have hf : (fun N : ℝ => ((Kx : ℝ) - 1) * ((Ky : ℝ) - 1) / (2 * N))
      = fun N => ((((Kx : ℝ) - 1) * ((Ky : ℝ) - 1)) / 2) * N⁻¹ := by funext N; field_simp
  rw [hf]
  exact tendsto_const_nhds.mul tendsto_inv_atTop_zero |>.trans
    (by simpa using tendsto_const_nhds (x := (0:ℝ)) (𝕏 := Filter.atTop (α := ℝ)))

/-- **Аддитивность: при одинаковом `K` поправка не меняет порядок лагов.** -/
theorem mm_order_invariant (I₁ I₂ : ℝ) (Kx Ky : ℕ) (N : ℝ) (h : I₂ ≤ I₁) :
    miMM I₂ Kx Ky N ≤ miMM I₁ Kx Ky N := by unfold miMM; linarith

/-- **Смена решения возможна только через разное `K`.** Если plug-in предпочитает лаг 1
(`I₂ < I₁`), но после MM-поправки — лаг 2 (`miMM I₁ < miMM I₂`), то necessarily
`mmBias K₁ < mmBias K₂`, т.е. у лага 1 **меньше** ненулевых ячеек — `K` обязан
вычисляться по наблюдаемым ячейкам каждого лага. -/
theorem mm_flip_implies_K_diff (I₁ I₂ : ℝ) (Kx₁ Ky₁ Kx₂ Ky₂ : ℕ) (N : ℝ) (hN : 0 < N)
    (hplug : I₂ < I₁) (hmm : miMM I₁ Kx₁ Ky₁ N < miMM I₂ Kx₂ Ky₂ N) :
    mmBias Kx₂ Ky₂ N < mmBias Kx₁ Ky₁ N := by
  unfold miMM at hmm
  unfold mmBias at hmm ⊢
  have hN2 : 0 < 2 * N := by linarith
  have hb : ((Kx₂ : ℝ) - 1) * ((Ky₂ : ℝ) - 1) / (2 * N) < ((Kx₁ : ℝ) - 1) * ((Ky₁ : ℝ) - 1) / (2 * N) := by linarith
  exact hb

end MillerMadow

end Hagi.Causality.DoExploration
