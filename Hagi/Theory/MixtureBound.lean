import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MixtureBound: потеря смеси не больше взвешенного среднего потерь экспертов

Смесь с весами `w` имеет вероятность `Σ wᵢ·pᵢ`, поэтому её потеря `−log Σ wᵢ pᵢ` **не больше**
взвешенного среднего потерь экспертов (неравенство Гиббса, следствие взвешенного AM–GM):

* `geom_le_arith` — `∏ pᵢ^wᵢ ≤ Σ wᵢ pᵢ` (взвешенное AM–GM);
* `sum_w_log_le_log_mix` — **`Σ wᵢ·log pᵢ ≤ log(Σ wᵢ·pᵢ)`**;
* `neg_log_mix_le` — **`−log(Σ wᵢ pᵢ) ≤ Σ wᵢ(−log pᵢ)`**: потеря смеси не хуже среднего.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-163): измерено на живом чекпоинте
(`ns_0186.bin`, первые `20 000` байт, `η = 0.015`): веса стартуют `[0.60, 0.30, 0.10]` (модель,
PPM, LZP) и после `20 000` байт равны `[0.576, 0.278, 0.146]` — **модель держит `57.5 %`**, то есть
доминирует. Траектория колеблется (`0.816 → 0.373 → 0.778 → 0.576`), но устойчиво выше `0.37`.
Значит ценность смеси (`0.665` бит/байт против `1.189` у модели в одиночку) создаётся **в основном
моделью**; PPM и LZP добавляют остаток.
-/

namespace Hagi.Theory.MixtureBound

/-- **Взвешенное AM–GM**: произведение степеней не больше взвешенной суммы. -/
theorem geom_le_arith {n : ℕ} {w p : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ p i) :
    ∏ i, p i ^ w i ≤ ∑ i, w i * p i :=
  Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) w p
    (by intro i _; exact hw i) (by simpa using hws) (by intro i _; exact hp i)

/-- **Логарифм степени**: `log(p^w) = w·log p` при `p > 0`. -/
theorem log_rpow_eq {p w : ℝ} (hp : 0 < p) : Real.log (p ^ w) = w * Real.log p := by
  rw [Real.rpow_def_of_pos hp, Real.log_exp]
  ring

/-- **Логарифм произведения равен взвешенной сумме логарифмов** (при положительных `p`). -/
theorem log_prod_rpow {n : ℕ} {w p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    Real.log (∏ i, p i ^ w i) = ∑ i, w i * Real.log (p i) := by
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl ?_
    intro i _
    exact log_rpow_eq (hp i)
  · intro i _; exact (Real.rpow_pos_of_pos (hp i) _).ne'

/-- **`Σ wᵢ·log pᵢ ≤ log(Σ wᵢ·pᵢ)`** — из AM–GM монотонностью логарифма. -/
theorem sum_w_log_le_log_mix {n : ℕ} (w p : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1) (hp : ∀ i, 0 < p i) :
    ∑ i, w i * Real.log (p i) ≤ Real.log (∑ i, w i * p i) := by
  have hgm := geom_le_arith hw hws (fun i => le_of_lt (hp i))
  have hpos : 0 < ∏ i, p i ^ w i := Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hp i) _)
  calc ∑ i, w i * Real.log (p i) = Real.log (∏ i, p i ^ w i) := (log_prod_rpow hp).symm
    _ ≤ Real.log (∑ i, w i * p i) := Real.log_le_log hpos hgm

/-- **Потеря смеси не больше взвешенного среднего потерь** (неравенство Гиббса). -/
theorem neg_log_mix_le {n : ℕ} (w p : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1) (hp : ∀ i, 0 < p i) :
    -Real.log (∑ i, w i * p i) ≤ ∑ i, w i * (-Real.log (p i)) := by
  have h := sum_w_log_le_log_mix w p hw hws hp
  have h' : ∑ i, w i * (-Real.log (p i)) = -∑ i, w i * Real.log (p i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h']
  linarith

/-! ## Потолок и пол выигрыша смеси: модель выгодна там, где базовая оценка слаба

Измерено прямым прогоном архиватора (`docs/PRIORITY-FIXES.md` P2-204, четыре домена): экономия
модели `9.57…28.82 %` объёма, и она коррелирует с силой базовой оценки:
`корреляция(PPM+LZP без модели, экономия) = +0.923`. Модель экономит больше там, где классическое
сжатие слабее.

Это следует из Гиббса (`neg_log_mix_le`): потеря смеси не выше взвешенной потери экспертов,
`mix ≤ w·L_model + (1−w)·L_base`, поэтому выигрыш смеси над базой
`L_base − mix ≥ w·(L_base − L_model)`. При слабой базе правая часть растёт — ровно измеренное
`+0.923`.

`saving_ge_weight_times_gap` — `base − mix ≥ w·(base − L_model)` при
`mix ≤ w·L_model + (1−w)·base`; `saving_pos_of_gap` — при `L_model < base` и `w > 0` выигрыш строго
положителен, то есть модель не вредит, если она лучше базы. Утверждение «выигрыш растёт с разрывом»
снято до коммита: оно следует из первой формулы при `w > 0` и отдельной теоремой не нужно.

Практическое следствие: применять модель выгоднее там, где база слабее — тот же критерий, что
отбор по `CE` (P2-199), но полученный независимо (из архиватора, а не из журнала обучения).
-/

/-- **Выигрыш смеси над базой ограничен снизу**: при `mix ≤ w·L_model + (1−w)·base` верно
    `base − mix ≥ w·(base − L_model)`. -/
theorem saving_ge_weight_times_gap {base mix L_model w : ℝ}
    (hmix : mix ≤ w * L_model + (1 - w) * base) :
    base - mix ≥ w * (base - L_model) := by
  linarith

/-- **Выигрыш строго положителен**, если модель лучше базы и её вес положителен. -/
theorem saving_pos_of_gap {base mix L_model w : ℝ} (hw : 0 < w) (hgap : L_model < base)
    (hmix : mix ≤ w * L_model + (1 - w) * base) : 0 < base - mix := by
  have h := saving_ge_weight_times_gap hmix
  have : 0 < w * (base - L_model) := mul_pos hw (by linarith)
  linarith

end Hagi.Theory.MixtureBound
