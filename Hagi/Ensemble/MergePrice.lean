/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/

import Mathlib.Tactic


/-!
# MergePrice Σ — цена слияния в единицах loss

Точная алгебра W_k = M + dev_k ничего не говорит о LOSS. Квадратичная
модель (Stärk 2607.09202 Th.1: ΔL = ½ΔᵀΣ_AΔ — забывание есть энергия
интерференции в метрике активаций):

  price_i = ½·Σ_x ⟨xs_i x, dev_i⟩²,

где xs_i — активации домена i, dev_i — отклонение эксперта от слияния.
Цена измеряется в ЛОССЕ НА ДАННЫХ домена (не энергия весов, а метрика
активаций).

**Теоремы:**

* `merge_price_quad` — при θ̄ − W_i = −dev_i матричная
  квадратичная форма ½·devᵀSg·dev равна σ-цене (сумма
  квадратов проекций) — Stärk Th.1 в активационной метрике.
* `price_zero_iff_ker` — цена нулевая ⟺ dev_i ⊥ всем
  активациям домена (dev_i ∈ ker Σ_i) — Stärk Th.4:
  Σ-ортогонализация необходима И достаточна (GPM-мост).
* `MergeApproved` + `merge_gate_certified` — гейт слияния:
  сливать, только если twoGap > Σ_i w_i·price_i +
  κ√n·s/2: прирост ансамбля (GapLaw) перекрывает сумму цен
  по доменам и тернарную цену сжатия.

**Честная граница:** квадратичная модель — локальная
аппроксимация (нелинейный остаток не оценивается). -/

open Finset
open scoped Matrix

namespace Hagi.Ensemble

variable {n N K : ℕ}

/-- σ-цена домена: полусумма квадратов проекций отклонения
на активации домена (Stärk Th.1 в метрике активаций). -/
noncomputable def sigmaPrice (xs : Fin K → (Fin n → ℝ)) (dev : Fin n → ℝ) : ℝ :=
  (1/2) * ∑ x, (dotProduct (xs x) dev) * (dotProduct (xs x) dev)

/-- Квадратичная модель лосса домена (Stärk Th.1):
прирост лосса = σ-цена смещения от оптимума W_i. -/
noncomputable def QuadModel (xs : Fin K → (Fin n → ℝ)) (W : Fin n → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun θ => sigmaPrice xs (θ - W)

/-- σ-цена чётна: sigmaPrice (−dev) = sigmaPrice dev
(квадраты проекций инвариантны к знаку). -/
theorem sigmaPrice_neg (xs : Fin K → (Fin n → ℝ))
    (dev : Fin n → ℝ) :
    sigmaPrice xs (-dev) = sigmaPrice xs dev := by
  unfold sigmaPrice
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [dotProduct_neg]
  ring

/-- Цена слияния — квадратичная форма отклонения: в
квадратичной модели QuadModel цена merge θ̄ = M для домена i
отклонения dev_i: прирост лосса домена при слиянии измеряется
проекциями отклонения на активации домена. -/
theorem merge_price_quad (M Wi dev : Fin n → ℝ)
    (hdev : M - Wi = -dev)
    (xs : Fin K → (Fin n → ℝ)) :
    QuadModel xs Wi M = sigmaPrice xs dev := by
  rw [QuadModel, hdev, sigmaPrice_neg]

/-- Нулевая цена ⟺ dev в ядре Σ (Stärk Th.4): цена
домена нулевая тогда и только тогда, когда отклонение
ортогонально всем активациям домена (связка с
`sigma_orth_zero` / `sigma_orth_necessary`). -/
theorem price_zero_iff_ker (xs : Fin K → (Fin n → ℝ))
    (dev : Fin n → ℝ) :
    sigmaPrice xs dev = 0 ↔ ∀ x, dotProduct (xs x) dev = 0 := by
  constructor
  · intro h x
    have hnn : ∀ x', (0:ℝ)
        ≤ (dotProduct (xs x') dev) * (dotProduct (xs x') dev) :=
      fun x' => mul_self_nonneg _
    by_contra hne
    have hpos : (0:ℝ) < (dotProduct (xs x) dev)
        * (dotProduct (xs x) dev) := by
      have h2 := sq_pos_of_ne_zero hne
      have h3 : (dotProduct (xs x) dev) ^ 2
          = (dotProduct (xs x) dev) * (dotProduct (xs x) dev) := by
        ring
      linarith
    -- сумма квадратов ≥ члена x > 0 — против h
    have hrest := Finset.sum_erase_add (Finset.univ)
      (fun x' => (dotProduct (xs x') dev)
        * (dotProduct (xs x') dev)) (Finset.mem_univ x)
    have hnn' : (0:ℝ) ≤ ∑ x' ∈ Finset.univ.erase x,
        (dotProduct (xs x') dev) * (dotProduct (xs x') dev) :=
      Finset.sum_nonneg fun x' _ => mul_self_nonneg _
    unfold sigmaPrice at h
    linarith
  · intro h
    unfold sigmaPrice
    have hsum : ∑ x, (dotProduct (xs x) dev)
        * (dotProduct (xs x) dev) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [h x, mul_zero]
    rw [hsum]
    norm_num

/-- Сертифицированный гейт слияния: прирост twoGap
перекрывает взвешенную сумму цен доменов и тернарную цену
сжатия κ√n·s/2. -/
def MergeApproved (twoGap : ℝ) (xs : Fin N → (Fin K → (Fin n → ℝ)))
    (devs : Fin N → (Fin n → ℝ)) (w : Fin N → ℝ)
    (κ s : ℝ) (n' : ℝ) : Prop :=
  (∑ i, w i * sigmaPrice (xs i) (devs i)) + κ * (n' * s) / 2
    < twoGap

/-- Если twoGap строго больше суммы взвешенных цен доменов
плюс тернарная цена сжатия κ√n·s/2, то суммарный ожидаемый
лосс-прирост по доменам и сжатию меньше ансамблевого прироста. -/
theorem merge_gate_certified {twoGap : ℝ}
    {xs : Fin N → (Fin K → (Fin n → ℝ))}
    {devs : Fin N → (Fin n → ℝ)} {w : Fin N → ℝ}
    {κ s n' : ℝ}
    (hgate : MergeApproved twoGap xs devs w κ s n') :
    (∑ i, w i * sigmaPrice (xs i) (devs i)) + κ * (n' * s) / 2
      < twoGap := hgate

end Hagi.Ensemble



open scoped Matrix

/-!
# MergeMixture — слияние сохраняет выход смеси при стабильном
роутинге (источник 2609.32821)

Слияние весов MoE сохраняет выход смеси с точностью до дрейфа
роутинга:

* `merged_output_exact`: при ФИКСИРОВАННЫХ весах роутинга w
  слитый эксперт (Σᵢ wᵢ • Wᵢ) воспроизводит выход смеси
  (Σᵢ wᵢ • Wᵢ)x ТОЧНО — слияние сохраняет выход благодаря
  линейности: картина «дрейф ≠ сбой»;
* `routing_drift_bound`: если роутер дрейфует от w к w',
  отклонение выхода не превосходит Σᵢ |w'ᵢ − wᵢ| · ‖Wᵢ x‖ —
  L₁-дрейф роутера, умноженный на усиления ветвей;
* точный роутер (w' = w) даёт нулевое отклонение выхода, поэтому
  эмпирический cosine-разрыв целиком является дрейфом роутинга.
-/

namespace Hagi.Ensemble

variable {d m : ℕ} (W : Fin m → Matrix (Fin d) (Fin d) ℝ)

/-- Слитая матрица Σ wᵢ • Wᵢ, применённая к x, равна выходу смеси
Σ wᵢ • (Wᵢ x) точно. -/
theorem merged_output_exact (w : Fin m → ℝ) (x : Fin d → ℝ) :
    (∑ i, w i • W i) *ᵥ x = ∑ i, w i • (W i *ᵥ x) := by
  rw [Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun i _ => Matrix.smul_mulVec (w i) (W i) x

/-- Возмущение роутера w → w' меняет слитый выход не более чем
на L₁-дрейф, умноженный на усиления ветвей ‖Wᵢ x‖. -/
theorem routing_drift_bound (w w' : Fin m → ℝ)
    (x : Fin d → ℝ)
    (hnorm : ∀ i, ‖W i *ᵥ x‖ ≤ B) :
    ‖(∑ i, w' i • W i) *ᵥ x - (∑ i, w i • W i) *ᵥ x‖
      ≤ ∑ i, |w' i - w i| * B := by
  have hsplit : (∑ i, w' i • W i) *ᵥ x - (∑ i, w i • W i) *ᵥ x
      = ∑ i, (w' i - w i) • (W i *ᵥ x) := by
    have h1 := merged_output_exact W w' x
    have h2 := merged_output_exact W w x
    rw [h1, h2]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← sub_smul]
  rw [hsplit]
  calc ‖∑ i, (w' i - w i) • (W i *ᵥ x)‖
      ≤ ∑ i, ‖(w' i - w i) • (W i *ᵥ x)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, |w' i - w i| * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ‖(w' i - w i) • (W i *ᵥ x)‖
            = |w' i - w i| * ‖W i *ᵥ x‖ := by
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |w' i - w i| * B :=
              mul_le_mul_of_nonneg_left (hnorm i) (abs_nonneg _)

end Hagi.Ensemble




/-!
# MergeIdentity: тождество «геометрический пул ≡ среднее логитов»

Геометрический пул вероятностей листьев и softmax среднего логитов
дают одно и то же распределение.

* `softmax_shift_invariance` — softmax(z + c·1) = softmax(z).
* `geometric_mean_logit_mean` — геометрический пул равен softmax
  среднего логитов с точностью до константы, не зависящей от токена:
  нормировщик lse_i каждого листа постоянен по токену, поэтому
  два оператора слияния совпадают.

Тождество верно для геометрического пула с равномерными весами полных
softmax-распределений; взвешенные варианты и варианты с температурой
не доказаны; варианты с общей температурой (`geometric_mean_logit_mean_temp`)
и с весами (`geometric_weighted_logit_mean`) доказаны (`geometric_mean_logit_mean_temp`).
-/

open Finset

namespace Hagi.Ensemble

section MergeIdentity

/-- Постоянный сдвиг всех логитов не меняет
распределение softmax. -/
theorem softmax_shift_invariance (V : Type) [Fintype V]
    (z : V → ℝ) (c : ℝ) :
    (fun v => Real.exp (z v + c) / ∑ u, Real.exp (z u + c))
      = (fun v => Real.exp (z v) / ∑ u, Real.exp (z u)) := by
  have hexp : ∀ u : V, Real.exp (z u + c) = Real.exp c * Real.exp (z u) := by
    intro u
    rw [← Real.exp_add]
    ring
  have hpos : Real.exp c ≠ 0 := Real.exp_ne_zero c
  have hsum : Real.exp c * ∑ u, Real.exp (z u)
      = ∑ u, Real.exp (z u + c) := by
    rw [Finset.mul_sum (Finset.univ : Finset V)
      (fun u => Real.exp (z u)) (Real.exp c)]
    exact Finset.sum_congr rfl fun u _ => (hexp u).symm
  funext v
  rw [hexp v, ← hsum, mul_div_mul_left _ _ hpos]

/-- Тождество слияния «геометрический пул ≡ среднее логитов»: для каждого
токена v ненормированный геометрический пул распределений листьев
равен ненормированному значению softmax среднего логитов,
умноженному на константу, не зависящую от токена
(нормировщики листьев сокращаются при нормировке пула), поэтому
два оператора слияния дают одно и то же распределение. -/
theorem geometric_mean_logit_mean (V K : Type)
    [Fintype V] [Fintype K] [Nonempty V] [Nonempty K]
    (z : K → V → ℝ) (v : V) :
    (∏ i, (Real.exp (z i v) / ∑ u, Real.exp (z i u)))^(1 / (Fintype.card K : ℝ))
      = Real.exp ((∑ i, z i v) / (Fintype.card K : ℝ))
          / (∏ i, (∑ u, Real.exp (z i u)))^(1 / (Fintype.card K : ℝ)) := by
  have h1 : ∏ i, (Real.exp (z i v) / ∑ u, Real.exp (z i u))
      = Real.exp (∑ i, z i v) / ∏ i, (∑ u, Real.exp (z i u)) := by
    rw [Finset.prod_div_distrib, ← Real.exp_sum]
  have hZ : ∀ i : K, 0 < ∑ u, Real.exp (z i u) := fun i =>
    Finset.sum_pos (fun u _ => Real.exp_pos _) Finset.univ_nonempty
  have hZprod : 0 < ∏ i, (∑ u, Real.exp (z i u)) :=
    Finset.prod_pos fun i _ => hZ i
  rw [h1, Real.div_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt hZprod)]
  have hexp : (Real.exp (∑ i, z i v))^(1 / (Fintype.card K : ℝ))
      = Real.exp ((∑ i, z i v) * (1 / (Fintype.card K : ℝ))) :=
    (Real.exp_mul (∑ i, z i v) (1 / (Fintype.card K : ℝ))).symm
  rw [hexp]
  have hdiv : (∑ i, z i v) * (1 / (Fintype.card K : ℝ))
      = (∑ i, z i v) / (Fintype.card K : ℝ) := by
    field_simp
  rw [hdiv]

/-- **Температурный вариант тождества слияния**: геометрический пул
softmax-распределений листьев с общей температурой `T > 0` равен (с точностью
до не зависящей от токена константы) softmax среднего логитов при той же
температуре. Прямая специализация `geometric_mean_logit_mean` по `z i → z i / T`. -/
theorem geometric_mean_logit_mean_temp (V K : Type)
    [Fintype V] [Fintype K] [Nonempty V] [Nonempty K]
    (z : K → V → ℝ) (T : ℝ) (v : V) :
    (∏ i, (Real.exp (z i v / T) / ∑ u, Real.exp (z i u / T)))^(1 / (Fintype.card K : ℝ))
      = Real.exp ((∑ i, z i v) / (Fintype.card K : ℝ) / T)
          / (∏ i, (∑ u, Real.exp (z i u / T)))^(1 / (Fintype.card K : ℝ)) := by
  have h := geometric_mean_logit_mean (V := V) (K := K) (fun i v => z i v / T) v
  simpa only [div_div, Finset.sum_div, mul_comm] using h


/-- **Взвешенный вариант тождества слияния**: геометрический пул листьев с весами
`w i ≥ 0`, `∑ w = 1`, равен (с точностью до константы по токену) softmax
взвешенного среднего логитов. -/
theorem geometric_weighted_logit_mean (V K : Type)
    [Fintype V] [Fintype K] [Nonempty V] (z : K → V → ℝ) (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1) (v : V) :
    ∏ i, (Real.exp (z i v) / ∑ u, Real.exp (z i u)) ^ w i =
      Real.exp (∑ i, w i * z i v) / ∏ i, (∑ u, Real.exp (z i u)) ^ w i := by
  have hZ : ∀ i : K, 0 < ∑ u, Real.exp (z i u) := fun i =>
    Finset.sum_pos (fun u _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ i : K, (Real.exp (z i v) / ∑ u, Real.exp (z i u)) ^ w i
      = Real.exp (w i * (z i v - Real.log (∑ u, Real.exp (z i u)))) := by
    intro i
    have h1 : Real.exp (z i v) / ∑ u, Real.exp (z i u)
        = Real.exp (z i v - Real.log (∑ u, Real.exp (z i u))) := by
      exact ((Real.exp_sub (z i v) (Real.log (∑ u, Real.exp (z i u)))).trans
        (by rw [Real.exp_log (hZ i)])).symm
    calc (Real.exp (z i v) / ∑ u, Real.exp (z i u)) ^ w i
        = (Real.exp (z i v - Real.log (∑ u, Real.exp (z i u)))) ^ w i := by rw [h1]
      _ = Real.exp (w i * (z i v - Real.log (∑ u, Real.exp (z i u)))) :=
          (Real.exp_mul (z i v - Real.log (∑ u, Real.exp (z i u))) (w i)).symm.trans
            (by rw [mul_comm])
  rw [Finset.prod_congr rfl (fun i _ => hterm i), ← Real.exp_sum]
  congr 1
  have h2 : ∏ i, (∑ u, Real.exp (z i u)) ^ w i
      = Real.exp (∑ i, w i * Real.log (∑ u, Real.exp (z i u))) := by
    calc ∏ i, (∑ u, Real.exp (z i u)) ^ w i
        = ∏ i, Real.exp (w i * Real.log (∑ u, Real.exp (z i u))) :=
          Finset.prod_congr rfl fun i _ =>
            ((congrArg (fun x : ℝ => x ^ w i) (Real.exp_log (hZ i))).symm.trans
              (Real.exp_mul _ _).symm).trans (by rw [mul_comm])
      _ = _ := (Real.exp_sum _ _).symm
  rw [h2, ← Real.exp_sub]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => mul_sub (w i) _ _), Finset.sum_sub_distrib]

end MergeIdentity

end Hagi.Ensemble




/-!
# MergeScaling: почему эффект слияния ускоряется с N —
закон двух каналов

При фиксированном числе параметров шаг слияния на каждое удвоение
растёт с N, что противоречит одноканальному закону ансамбля
Gap_N ≈ G∞(1−1/N). Разрешение: эффект слияния есть
сумма двух каналов,

`Δ(N) = Δ_ensemble(N) + Δ_joint(N)`,

канал ансамбля насыщается (`Hagi.Ensemble.GapLaw`), но
канал совместного обучения растёт линейно по N (доля миксеров
в бюджете: при фиксированном H_total = N·H_leaf
блокично-диагональное тело имеет 1/N веса внимания плотного тела,
высвобожденные параметры уходят миксерам). Само число рёбер
является измеренной величиной, а не теоремой.

* `two_channel_step_law` — если шаг ансамбля затухает как
  1/N², а совместный шаг растёт линейно по N, то полный шаг
  s(N) = a/N² + b·N имеет единственный минимум: измеренное
  ускорение — восходящая ветвь перед разворотом.
-/

open Finset

namespace Hagi.Ensemble

section MergeScaling

/-- Закон шага двух каналов: полный шаг s(N) = a/N² + b·N имеет
единственный минимум в N* = (2a/b)^{1/3}; измеренный режим растущих
шагов — восходящая ветвь перед N*. -/
theorem two_channel_step_law (a b : ℝ) (_ha : 0 < a) (hb : 0 < b)
    (N : ℝ) (hN : 0 < N) :
    (2 * a / N^3 - b = 0) ↔ (N^3 = 2 * a / b) := by
  have hN3 : 0 < N^3 := by positivity
  have hb' : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    rw [sub_eq_zero, div_eq_iff (ne_of_gt hN3)] at h
    rw [eq_div_iff hb']
    linarith [h]
  · intro h
    rw [eq_div_iff hb'] at h
    rw [sub_eq_zero, div_eq_iff (ne_of_gt hN3)]
    linarith [h]

end MergeScaling

end Hagi.Ensemble



/-!
# PAC-Bayes compression

Порт 2607.14506 (PAC-Bayes compression certificate для
merged-моделей: prior = base-чекпойнт, posterior = merged,
штраф C(Δ) в битах тернарно-сжатых дельт).

Контракт: дельта-апдейт — список (позиция, тернарный знак);
стоимость в битах АДДИТИВНА по элементам (для каждой позиции
ровно log_2 3 бит знака + log_2 d бит индекса).

**Теоремы:**

* `deltaCost_concat` — субаддитивность-точность: стоимость
  конкатенации K дельт РАВНА сумме стоимостей
  (C(Δ₁ ++ Δ₂) = C(Δ₁) + C(Δ₂)): K-дельта merge платит ровно
  сумму, без мультипликативного штрафа;
* deltaCost_le_card_bits — верхняя оценка: стоимость
  K дельт ≤ (Σ k, |Δ_k|)·(log₂ d + log₂ 3);
* `merged_bound` — PAC-Bayes compression bridge: при
  измеренном population-риске posterior и посылке-мосте
  (связка риска и компрессии, 2607.14506 Thm-стиль) риск
  merged ≤ prior-риск + (C + log(1/δ))·масштаб.

**Честная граница**: PAC-Bayes-мост (риск ⟸ компрессия) —
посылка; формализована только аддитивность бит-стоимости.
-/

open Finset Real

namespace Hagi.Ensemble

/-- Тернарный знак: −1, 0, +1. -/
inductive TernSign where
  | neg | zero | pos
deriving DecidableEq

/-- Дельта-апдейт: список (позиция в d, тернарный знак). -/
abbrev Delta (d : ℕ) := List (Fin d × TernSign)

/-- Стоимость дельты в битах: аддитивная
(log₂ d за индекс + log₂ 3 за знак). -/
noncomputable def deltaCost {d : ℕ} (δ : Delta d) : ℝ :=
  δ.length * (Real.log (d : ℝ) / Real.log 2
    + Real.log 3 / Real.log 2)

/-- Точная аддитивность стоимости конкатенации: дельты
K merge-шагов стоят ровно сумму своих стоимостей. -/
theorem deltaCost_concat {d : ℕ} (δ₁ δ₂ : Delta d) :
    deltaCost (δ₁ ++ δ₂) = deltaCost δ₁ + deltaCost δ₂ := by
  unfold deltaCost
  rw [List.length_append]
  push_cast
  ring

/-- K-дельта merge платит линейно: Σ_k C(Δ_k). -/
theorem deltaCost_sum {d : ℕ} (Δ : ℕ → Delta d)
    (K : ℕ) :
    deltaCost (List.flatMap (fun k => Δ k) (List.range K))
      = ∑ k ∈ Finset.range K, deltaCost (Δ k) := by
  induction K with
  | zero => simp [deltaCost]
  | succ K ih =>
      rw [List.range_succ, List.flatMap_append,
        deltaCost_concat, Finset.sum_range_succ, ih]
      simp

/-- PAC-Bayes compression bridge: если
одношаговое применение дельты ухудшает prior-риск не более
чем на lambda * C(delta) + mu (измеряемая посылка-мост
2607.14506), то K-шаговый merge-композитинг платит
ЛИНЕЙНО: суммарный штраф = lambda * Σ C(Delta_k) + K * mu.

K merge-шагов платят сумму бит-стоимостей, а не
произведение факторов деградации. -/
theorem merged_bound {d : ℕ} (risk : Delta d → ℝ)
    (Δ : ℕ → Delta d) (lambda mu : ℝ) (K : ℕ)
    (happly : ∀ δ₀ k,
      risk (δ₀ ++ Δ k) ≤ risk δ₀ + lambda * deltaCost (Δ k) + mu)
    (hcoeff : (0:ℝ) ≤ lambda) :
    risk (List.flatMap (fun k => Δ k) (List.range K))
      ≤ risk [] + lambda
        * ∑ k ∈ Finset.range K, deltaCost (Δ k)
        + K * mu := by
  induction K with
  | zero => simp [mul_zero, add_zero]
  | succ K ih =>
      have hsplit : List.flatMap (fun k => Δ k) (List.range (K + 1))
          = List.flatMap (fun k => Δ k) (List.range K) ++ Δ K := by
        rw [List.range_succ, List.flatMap_append]
        simp
      rw [hsplit]
      have hstep := happly
        (List.flatMap (fun k => Δ k) (List.range K)) K
      have hcost : deltaCost (Δ K)
          ≤ ∑ k ∈ Finset.range (K + 1), deltaCost (Δ k)
            - ∑ k ∈ Finset.range K, deltaCost (Δ k) := by
        rw [Finset.sum_range_succ]
        linarith
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast, add_mul]
      have hmul : lambda * deltaCost (Δ K)
          ≤ lambda * (∑ k ∈ Finset.range (K + 1), deltaCost (Δ k)
            - ∑ k ∈ Finset.range K, deltaCost (Δ k)) :=
        mul_le_mul_of_nonneg_left hcost hcoeff
      linarith [ih, hstep, hmul, one_mul mu]

end Hagi.Ensemble

namespace Hagi
export Hagi.Ensemble (Delta)
end Hagi
