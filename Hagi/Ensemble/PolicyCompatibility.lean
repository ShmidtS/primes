/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Ensemble.MergePrice

/-!
# PolicyCompatibility — поправка MOPD к гейту слияния

Эмпирический источник (помечено, не доказано): MOPD (multi-teacher
on-policy distillation). Когда подключался значительно более сильный
учитель с большим разрывом распределений политик, начальный KL был
примерно в 5 раз больше, варианты с policy-gradient деградировали,
а варианты с top-k расходились. Ценность интеграции — это
не только capability:

  прирост capability × совместимость

должна быть положительной. Сильный, но далёкий эксперт может быть ХУЖЕ,
чем отсутствие интеграции.

Пункт совместимости, добавленный к гейту слияния
`merge_gate_certified` (ортогональный, второй гейт):

* `integration_net_gain` — знаковая ценность интеграции:
  twoGap минус цена;
* `MOPDApproved` — гейт из двух пунктов: положительный чистый выигрыш
  И расхождение политик под потолком;
* `integration_rejects_far_teacher` — ОТРИЦАТЕЛЬНЫЙ результат:
  расхождение выше потолка держит гейт закрытым, каким бы большим
  ни был разрыв сырого capability — формальное ядро поправки MOPD;
* `mopd_kl_scaling_warning` — under the (flagged) empirical
  scaling law, a λ-fold divergence growth forces the tolerance
  budget down by the same factor.
-/

namespace Hagi.Ensemble

/-- Знаковая ценность интеграции: разрыв ансамбля минус общая
цена (величина, которую сертифицированный гейт сравнивает с нулём). -/
noncomputable def integration_net_gain (twoGap : ℝ)
    (price : ℝ) : ℝ := twoGap - price

/-- Гейт MOPD из двух пунктов: интегрировать тогда и только тогда, когда чистый
выигрыш положителен И расхождение политик укладывается
в потолок совместимости. Пункты независимы: сырой capability
не заменяет совместимость. -/
def MOPDApproved (twoGap price Dpolicy Dmax : ℝ) : Prop :=
  0 < integration_net_gain twoGap price ∧ Dpolicy ≤ Dmax

theorem integration_net_gain_pos {twoGap price Dpolicy Dmax : ℝ}
    (h : MOPDApproved twoGap price Dpolicy Dmax) :
    0 < integration_net_gain twoGap price := h.1

/-- Отрицательный результат поправки MOPD: расхождение
выше потолка совместимости держит гейт закрытым при ЛЮБОМ
уровне capability — не существует настолько большого twoGap,
чтобы купить совместимость. -/
theorem integration_rejects_far_teacher {twoGap price Dpolicy Dmax : ℝ}
    (hfar : Dmax < Dpolicy) :
    ¬ MOPDApproved twoGap price Dpolicy Dmax :=
  fun h => absurd h.2 (not_le.2 hfar)

/-- Условное масштабирование нестабильности (помеченная эмпирическая
посылка): если расхождение политик масштабируется как λ раз
опорный уровень (режим MOPD с далёким учителем, измерено λ ≈ 5),
то любой допуск ε на траектории KL сжимает бюджет расхождения
в то же число раз λ: далёкого учителя нужно интегрировать
в λ раз мягче или не интегрировать вовсе. -/
theorem mopd_kl_scaling_warning {Dbase Dpolicy : ℝ}
    (h_emp_scaling : Dpolicy = 5 * Dbase)
    (_hbase : 0 < Dbase)
    {ε : ℝ} (heps : 0 < ε)
    (hsafe : Dpolicy * ε ≤ 1) :
    Dbase ≤ 1 / ε / 5 := by
  have h1 : 5 * Dbase * ε ≤ 1 := by
    rw [← h_emp_scaling]; exact hsafe
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 5)]
  rw [le_div_iff₀ heps]
  linarith

/-- **Условное масштабирование при произвольном lam.** Если расхождение политик в `lam ≥ 1` раз
выше опорного уровня (далёкий учитель), то допуск ε на траектории KL сжимает бюджет
расхождения в то же число раз: `Dbase ≤ 1/(ε·lam)`. В отличие от `mopd_kl_scaling_warning`,
где lam было вшито как ровно 5 (точное равенство с измеренной величиной), здесь lam — любое
измеренное не меньше единицы: теорема применима и к lam = 4.9, и к lam = 5.1. Измеренное
значение нельзя формализовать точным равенством — только неравенством или диапазоном. -/
theorem mopd_kl_scaling_general {Dbase Dpolicy lam : ℝ}
    (hscale : Dpolicy = lam * Dbase) (hlam : 1 ≤ lam)
    (hbase : 0 < Dbase)
    {ε : ℝ} (heps : 0 < ε)
    (hsafe : Dpolicy * ε ≤ 1) :
    Dbase ≤ 1 / ε / lam := by
  have h1 : lam * Dbase * ε ≤ 1 := by
    rw [← hscale]; exact hsafe
  rw [le_div_iff₀ (by linarith : (0:ℝ) < lam)]
  rw [le_div_iff₀ heps]
  nlinarith


end Hagi.Ensemble

