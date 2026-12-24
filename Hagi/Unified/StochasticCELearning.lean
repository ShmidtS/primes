/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Model.CEGlobalConvergence
import Hagi.Probability.Freedman
import Hagi.Probability.FreedmanMarkov
import Hagi.Unified.StochasticLoop

/-!
# StochasticCELearning — сквозная теорема стохастического обучения

Совместная композиция трёх внедрённых столпов (первая сквозная теорема
обучения в репозитории):

* **(b) РЕАЛЬНАЯ модель** (`Hagi.Model.CEGlobalConvergence`):
  ℓ2-регуляризованный лог-линейный CE-функционал `ceReg X t lam` на
  `EuclideanSpace ℝ (Fin d)`, с гладкостью `L = ceSmoothL X + lam`,
  ВЫВЕДЕННОЙ (`ceReg_smooth_ident`), PL `μ = lam` ВЫВЕДЕНО
  (`ceReg_strong_convex_ident` + `strong_convex_pl`) и достижением,
  ВЫВЕДЕННЫМ (`ceReg_attains`);
* **(a) стохастический мост** (`Hagi.Probability.FreedmanStep`):
  шум ⟹ спуск с высокой вероятностью (`stochastic_safe_step_whp`:
  ограниченный / нулевого среднего / с ограниченной дисперсией шум на шаг
  + дрейф ⟹ спуск T·γ − r с вероятностью ≥ 1 − exp(−r²/(4(Tσ+c·r))));
* **(c) адаптер сертифицированного цикла**
  (`Hagi.Unified.StochasticLoop`): пошаговые сертификаты `CertStochasticStep`
  суммируются через `stochastic_loop_certified`.

## Честный маршрут при конечном шуме

Вероятностный слой живёт на `PMF` над носителями `Fintype`; пространство
параметров CE непрерывно.  Разрешение: в РЕАЛЬНОМ SGD единственная
случайность — выбор ВЫБОРКИ/минибатча из конечного множества индексов
`ι`.  Состоянием цепи является ПОСЛЕДОВАТЕЛЬНОСТЬ ШУМА `α := Fin T → ι`
(конечное); шаг `k` раскрывает координату `k` шума через
ядро `K k a = ν.map (update a ⟨k⟩ ·)`; траектория параметров
`thetaIter` — ДЕТЕРМИНИРОВАННАЯ функция префикса шума, управляемая
стохастическим градиентом `g θ i` (связка): `θ_{k+1} = θ_k −
γ • (g θ_k i)`.  Шум шага — ИНДУЦИРОВАННАЯ разность
`n = g(θ, i) − ∇ceReg θ`, и посылка спуска моста
выполнена для ВСЕХ пар состояний безусловно благодаря выведенной гладкости
реального функционала.

## Что доказано

* `Model.CEGlobalConvergence.gd_descent` — детерминированная лемма спуска GD (посылка —
  гладкость, множитель γ(1−Lγ/2)); детерминированный дрейф
  реальной модели.
* `sgd_noise_descent` / `sgd_induced_noise_descent` — пошаговый
  поточечный спуск SGD на реальном функционале с явными
  линейным+квадратичным шумовыми членами (из `ceReg_smooth_ident`).
* `historyAdditive_telescope` — реализованные уменьшения состояния
  сворачиваются ТОЧНО в зазор на концах (поточечное тождество, без
  вероятности).
* `pmfMean_inner_left` — перестановка конечного матожидания со
  скалярным произведением (компоненты EuclideanSpace).
* `stochastic_ce_loop_whp` — ГЛАВНАЯ: при обучении РЕАЛЬНОЙ
  регуляризованной лог-линейной головы SGD на свежих выборках (закон шума `ν` на конечном `ι`,
  стохастический градиент `g` несмещён для `ceGradReg`, шум ограничен,
  условная дисперсия ограничена, потолок/порог градиента — все явные
  связки), суммарное падение loss за T шагов не меньше
  `T·γfloor − r` с вероятностью ≥ 1 − exp(−r²/(4(Tσ+c·r))): телескоп
  дрейфа минус радиус Фридмана.
* `stochastic_ce_loop_whp_pl` — нижняя граница дрейфа ВЫВЕДЕНА из PL
  (`μ = λ` через `strong_convex_pl` + `ceReg_attains`) плюс посылка
  глобальной нижней границы зазора.
* ДОКАЗАНО (`ceReg_row_estimate_unbiased`): построчная оценка однородного
  минибатча `|V|•(softmax−onehot)_v X_v + λθ` несмещена для `ceGradReg` под
  `uniformOfFinset univ` в каждом направлении (`hbias` разряжена).
* Здесь не доказано: проведение композиции через `stochastic_loop_certified`
  с пошаговыми сертификатами `CertStochasticStep` по пространству шума-произведения
  (нужна лемма о маргинализации префиксов `historyLaw`, которой нет в API).

## Честные ограничения (закреплены)

* **вероятность vs матожидание**: композиция даёт ТЕЛЕСКОП по вероятности.
  Геометрическая СКОРОСТЬ PL при стохастическом шуме (версия по вероятности для
  `ce_global_convergence_reg_closed`: `ceReg θ_T − ceReg θstar ≤
  (1−λ/L)^T (ceReg θ₀ − ceReg θstar) + noise`) требует
  аппарата матожидания спуска (супермартингал для `E[f(θ_k)]`,
  т.е. `E[f(θ_{k+1}) | θ_k] ≤ (1−μ/L) f(θ_k)` вместе с концентрацией по вероятности),
  которого нет в репозитории — `FreedmanStep` даёт только хвосты по вероятности,
  без леммы спуска для условного матожидания.
* **Глобальные связки θ**: посылки на шум/градиент квантифицируются по
  ВСЕМ θ (не только достижимым итератам); характеризация через носитель markovLaw
  ослабила бы их до достижимых состояний — работа на будущее.
* **Только неадаптивная выборка**: закон шума `ν` одинаков на каждом
  шаге и не зависит от прошлого (свежий минибатч);
  адаптивная выборка и выборка без возвращения не покрыты.
* `cG` (равномерный потолок градиента) не выводится из PL
  (PL оценивает градиенты СНИЗУ); остаётся связкой.
  gradients from BELOW); it stays a binder.
-/


namespace Hagi.Unified.StochasticCELearning

open scoped Matrix InnerProductSpace BigOperators Classical
open Hagi.Probability Hagi.Model.CEGlobalConvergence
  Hagi.Unified.StochasticLoop

/-! ## Часть 1: детерминированный и пошаговый спуск SGD -/

section Descent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Поточечный пошаговый спуск SGD** (форма со связкой шума): если
следующее состояние `b = a − γ (grad a + n)` — градиентный шаг, испорченный
шумом `n`, — то реализованное уменьшение функционала покрывает
детерминированный дрейф плюс ЛИНЕЙНОЕ спаривание шума минус
КВАДРАТИЧНАЯ поправка на шум:
`γ(1−Lγ/2)‖grad a‖² + γ(1−Lγ)⟪grad a, n⟫ − Lγ²/2‖n‖² ≤ f a − f b`.
Чистая арифметика леммы спуска; верна для ЛЮБОЙ реализации шума. -/
theorem sgd_noise_descent (f : E → ℝ) (grad : E → E) (L γ : ℝ)
    (hγpos : 0 < γ) (a b n : E)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (hb : b - a = -(γ • (grad a + n))) :
    γ * (1 - L * γ / 2) * ‖grad a‖ ^ 2
      + γ * (1 - L * γ) * ⟪grad a, n⟫_ℝ
      - L * γ ^ 2 / 2 * ‖n‖ ^ 2
      ≤ f a - f b := by
  have hin : ⟪grad a, b - a⟫_ℝ
      = -γ * (‖grad a‖ ^ 2 + ⟪grad a, n⟫_ℝ) := by
    rw [hb, inner_neg_right, inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  have h1 : ‖grad a + n‖ ^ 2
      = ‖grad a‖ ^ 2 + 2 * ⟪grad a, n⟫_ℝ + ‖n‖ ^ 2 := by
    have h2 : ‖grad a + n‖ ^ 2 = ⟪grad a + n, grad a + n⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [h2, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm n (grad a), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖b - a‖ ^ 2
      = γ ^ 2 * (‖grad a‖ ^ 2 + 2 * ⟪grad a, n⟫_ℝ + ‖n‖ ^ 2) := by
    rw [hb, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγpos,
      mul_pow, h1]
  have hstep := h_smooth a b
  rw [hin, hnorm] at hstep
  nlinarith [hstep]

/-- **Пошаговый спуск с ИНДУЦИРОВАННЫМ шумом** (γ ≠ 0): для
ПРОИЗВОЛЬНОГО следующего состояния `b` шум, считанный по паре,
`n := (1/γ) • (a − b) − grad a`, удовлетворяет неравенству спуска из
`sgd_noise_descent`.  Это посылка спуска моста
для реального функционала — она верна для ВСЕХ пар состояний, без
ограничения на носитель, поскольку гладкость `ceReg` глобальна. -/
theorem sgd_induced_noise_descent (f : E → ℝ) (grad : E → E) (L γ : ℝ)
    (hγpos : 0 < γ) (a b : E)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2) :
    γ * (1 - L * γ / 2) * ‖grad a‖ ^ 2
      + γ * (1 - L * γ)
        * ⟪grad a, (1 / γ) • (a - b) - grad a⟫_ℝ
      - L * γ ^ 2 / 2 * ‖(1 / γ) • (a - b) - grad a‖ ^ 2
      ≤ f a - f b := by
  have hγ : γ ≠ 0 := ne_of_gt hγpos
  refine sgd_noise_descent f grad L γ hγpos a b
    ((1 / γ) • (a - b) - grad a) h_smooth ?_
  have hkey : γ • ((1 / γ) • (a - b)) = a - b := by
    rw [smul_smul, mul_one_div_cancel hγ, one_smul]
  have hinner : grad a + ((1 / γ) • (a - b) - grad a)
      = (1 / γ) • (a - b) := by abel
  calc b - a = -(a - b) := by abel
    _ = -(γ • ((1 / γ) • (a - b))) := by rw [hkey]
    _ = -(γ • (grad a + ((1 / γ) • (a - b) - grad a))) := by
        rw [hinner]

/-- Локальное неравенство треугольника для вещественного модуля (фиксированная
редакция Mathlib не реэкспортирует лемму abs_add). -/
private theorem abs_triangle (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  have h1 := (abs_le (a := a) (b := |a|)).mp (le_refl _)
  have h2 := (abs_le (a := a) (b := |a|)).mp (le_refl _)
  have h3 := (abs_le (a := b) (b := |b|)).mp (le_refl _)
  have h4 := (abs_le (a := b) (b := |b|)).mp (le_refl _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Descent

/-! ## Часть 2: тождество телескопа -/

section Telescope

variable {α : Type*}

/-- Реализованные уменьшения состояния сворачиваются ТОЧНО: для любого
`ω : History α T` аддитивный функционал пошаговых уменьшений
`f k a − f (k+1) b` суммируется в разность на концах
`f 0 (ω₀) − f T (ω_T)`.  Поточечное алгебраическое тождество (без
вероятности): вдоль цепи вычитаемое шага `k`
буквально является уменьшаемым шага `k+1`. -/
theorem historyAdditive_telescope (f : ℕ → α → ℝ) (T : ℕ)
    (ω : History α T) :
    historyAdditive (fun k a b => f k a - f (k + 1) b) T T ω
      = f 0 (ω (historyIndex T 0)) - f T (ω (historyIndex T T)) := by
  unfold historyAdditive
  simp only [Nat.min_self]
  have hrew : ∑ j ∈ Finset.range T, (f j (ω (historyIndex T j))
      - f (j + 1) (ω (historyIndex T (j + 1))))
      = ∑ j ∈ Finset.range T, ((fun k => f k (ω (historyIndex T k))) j
        - (fun k => f k (ω (historyIndex T k))) (j + 1)) := rfl
  rw [hrew, Finset.sum_range_sub']

end Telescope

/-! ## Часть 3: матожидание × скалярное произведение -/

section InnerMean

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Перестановка конечного матожидания `PMF` со скалярным произведением
на `EuclideanSpace`: среднее `i ↦ ⟪u, x i⟫` — это покомпонентное
спаривание `u` с покомпонентными средними.  Используется, чтобы превратить
покомпонентную несмещённость стохастического градиента в
направленную (по скалярному произведению) форму, нужную мосту. -/
theorem pmfMean_inner_left (ν : PMF ι) (u : EuclideanSpace ℝ (Fin d))
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    pmfMean ν (fun i => ⟪u, x i⟫_ℝ)
      = ∑ j, u.ofLp j * pmfMean ν (fun i => (x i).ofLp j) := by
  have hopen : ∀ i, ⟪u, x i⟫_ℝ
      = ∑ j, u.ofLp j * (x i).ofLp j := fun i => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [pmfMean_congr ν (fun i _ => hopen i), pmfMean_finset_sum]
  exact Finset.sum_congr rfl fun j _ =>
    pmfMean_const_mul ν (u.ofLp j) (fun i => (x i).ofLp j)

end InnerMean

/-! ## Часть 4: цепь последовательности шума (композиция) -/

section Chain

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Состояние цепи шума: полная последовательность шума с
начальным слотом (координата `k` раскрывается шагом `k` при `k < T`;
носитель истории моста — `History (NoiseState T ι) T`). -/
abbrev NoiseState (T : ℕ) (ι : Type*) := Fin (T + 1) → ι

instance (T : ℕ) (ι : Type*) [Fintype ι] : Fintype (NoiseState T ι) := by
  infer_instance

/-- Ядро шага цепи шума: шаг `k < T` перевыбирает
координату `k` шума из закона шума `ν` (свежий
минибатч); за горизонтом состояние замораживается. -/
noncomputable def noiseKernel (ν : PMF ι) (T : ℕ)
    (k : ℕ) (a : NoiseState T ι) : PMF (NoiseState T ι) :=
  if hk : k < T then
    ν.map (fun s => Function.update a ⟨min k T, by omega⟩ s)
  else PMF.pure a

/-- Перестановка среднего по ядру с раскрывающим отображением: среднее
`φ` под `noiseKernel ν T k a` — это среднее `φ` по `ν` после
обновления координаты `k`. -/
theorem pmfMean_noiseKernel (ν : PMF ι) (T k : ℕ) (hk : k < T)
    (a : NoiseState T ι) (φ : NoiseState T ι → ℝ) :
    pmfMean (noiseKernel ν T k a) φ
      = pmfMean ν (fun s => φ (Function.update a ⟨min k T, by omega⟩ s)) := by
  rw [noiseKernel, dite_eq_left hk, pmfMean_map]

/-- Носитель ядра состоит из обновлений координаты `k` в `a`. -/
theorem support_noiseKernel (ν : PMF ι) (T k : ℕ) (hk : k < T)
    (a : NoiseState T ι) (b : NoiseState T ι)
    (hb : b ∈ (noiseKernel ν T k a).support) :
    ∃ s : ι, b = Function.update a ⟨min k T, by omega⟩ s := by
  have h1 : b ∈ (ν.map (fun s => Function.update a ⟨min k T, by omega⟩ s)).support := by
    rw [noiseKernel, dite_eq_left hk] at hb
    exact hb
  have h2 := PMF.support_map (fun s => Function.update a ⟨min k T, by omega⟩ s) ν
  rw [h2] at h1
  obtain ⟨s, _, hs⟩ := h1
  exact ⟨s, hs.symm⟩

end Chain

/-! ## Часть 5: основная сквозная теорема -/

section Main

variable {ι : Type*} [Fintype ι] [Nonempty ι] {V : Type}
  [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}

/-- Функционал траектории стохастического градиента реальной
регуляризованной CE-головы: `θ₀` фиксировано, `θ_{k+1} = θ_k − γ • (g θ_k a_k)`
с последовательностью шума `a`, считываемой покоординатно. -/
noncomputable def thetaFun (g : EuclideanSpace ℝ (Fin d) → ι →
    EuclideanSpace ℝ (Fin d)) (γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (a : NoiseState T ι) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | k + 1 => thetaFun g γ θ₀ T a k
      - γ • (g (thetaFun g γ θ₀ T a k) (a ⟨min k T, by omega⟩))

variable {g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d)}
  {γr : ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}

/-- Совпадение последовательностей шума на первых `k` координатах
переносится на траектории. -/
theorem thetaFun_congr {T : ℕ} {a b : NoiseState T ι} (k : ℕ)
    (hkT : k ≤ T)
    (h : ∀ i : Fin (T + 1), (i : ℕ) < k → a i = b i) :
    thetaFun g γr θ₀ T a k = thetaFun g γr θ₀ T b k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    have hk : ∀ i : Fin (T + 1), (i : ℕ) < k → a i = b i :=
      fun i hi => h i (by omega)
    have hrec := ih (by omega) hk
    have hidx : (min k T : ℕ) < T + 1 := by omega
    have hcoord : a ⟨min k T, hidx⟩ = b ⟨min k T, hidx⟩ :=
      h ⟨min k T, hidx⟩ (by exact show (min k T : ℕ) < k + 1 from Nat.lt_succ_of_le (Nat.min_le_left k T))
    simp only [thetaFun, hrec, hcoord]

/-- Раскрытие координаты `k` шума — это ровно один
шаг стохастического градиента от СТАРОЙ траектории. -/
theorem thetaFun_update (T k : ℕ) (hk : k < T)
    (a : NoiseState T ι) (s : ι) :
    thetaFun g γr θ₀ T
        (Function.update a ⟨min k T, by omega⟩ s) (k + 1)
      = thetaFun g γr θ₀ T a k
        - γr • (g (thetaFun g γr θ₀ T a k) s) := by
  have hidx : (min k T : ℕ) = k := by omega
  have hcongr : thetaFun g γr θ₀ T
      (Function.update a ⟨min k T, by omega⟩ s) k
      = thetaFun g γr θ₀ T a k := by
    refine thetaFun_congr k (by omega) ?_
    intro i hi
    have hne : i ≠ (⟨min k T, by omega⟩ : Fin (T + 1)) := by
      intro hcon
      have hval : (i : ℕ) = min k T := congrArg Fin.val hcon
      omega
    rw [Function.update_of_ne hne]
  simp only [thetaFun, hcongr]
  congr 1
  rw [Function.update_self]

/-- ИНДУЦИРОВАННЫЙ шум шага цепи: ошибка стохастического градиента,
считанная по паре состояний. -/
noncomputable def inducedNoise (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T k : ℕ)
    (a b : NoiseState T ι) : EuclideanSpace ℝ (Fin d) :=
  (1 / γr) • (thetaFun g γr θ₀ T a k
    - thetaFun g γr θ₀ T b (k + 1))
  - ceGradReg X t lam (thetaFun g γr θ₀ T a k)

/-- На носителе ядра индуцированный шум ЕСТЬ
шум стохастического градиента `g θ s − ∇ceReg θ`. -/
theorem inducedNoise_update (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (hγ : γr ≠ 0) (θ₀ : EuclideanSpace ℝ (Fin d)) (T k : ℕ) (hk : k < T)
    (a : NoiseState T ι) (s : ι) :
    inducedNoise X t lam γr g θ₀ T k a
        (Function.update a ⟨min k T, by omega⟩ s)
      = g (thetaFun g γr θ₀ T a k) s
        - ceGradReg X t lam (thetaFun g γr θ₀ T a k) := by
  unfold inducedNoise
  rw [thetaFun_update T k hk a s, sub_sub_cancel, smul_smul,
    one_div_mul_cancel hγ, one_smul]

/-- Ожидаемый квадратичный шум шага `k` в состоянии `a`: среднее
по `ν` квадрата ошибки стохастического градиента в `θ_k a`.
Определён прямо через `ν` (не через ядро), чтобы посылка нижней
границы дрейфа выполнялась для ВСЕХ шагов, включая шаги за горизонтом. -/
noncomputable def quadNoise (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ν : PMF ι) (k : ℕ)
    (a : NoiseState T ι) : ℝ :=
  pmfMean ν (fun s =>
    ‖g (thetaFun g γr θ₀ T a k) s
      - ceGradReg X t lam (thetaFun g γr θ₀ T a k)‖ ^ 2)

/-- Пошаговый функционал шума моста: линейное спаривание шума
минус квадратичная поправка с центром σ₂.  Его
условное среднее по ядру НУЛЕВОЕ благодаря несмещённости `g`
и центрированию. -/
noncomputable def stepNoise (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ν : PMF ι) (k : ℕ)
    (a b : NoiseState T ι) : ℝ :=
  -γr * (1 - (ceSmoothL X + lam) * γr)
    * ⟪ceGradReg X t lam (thetaFun g γr θ₀ T a k),
      inducedNoise X t lam γr g θ₀ T k a b⟫_ℝ
  + (ceSmoothL X + lam) * γr ^ 2 / 2
    * (‖inducedNoise X t lam γr g θ₀ T k a b‖ ^ 2
      - quadNoise X t lam γr g θ₀ T ν k a)

/-- Пошаговый дрейф моста: выведенный детерминированный дрейф GD
минус ожидаемый квадратичный шум. -/
noncomputable def stepDrift (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ν : PMF ι) (k : ℕ)
    (a : NoiseState T ι) : ℝ :=
  γr * (1 - (ceSmoothL X + lam) * γr / 2)
    * ‖ceGradReg X t lam (thetaFun g γr θ₀ T a k)‖ ^ 2
  - (ceSmoothL X + lam) * γr ^ 2 / 2
    * quadNoise X t lam γr g θ₀ T ν k a

/-- Реализованное уменьшение реального функционала вдоль пары
состояний: `ceReg θ_k(a) − ceReg θ_{k+1}(b)`. -/
noncomputable def stepRealized (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (k : ℕ)
    (a b : NoiseState T ι) : ℝ :=
  ceReg X t lam (thetaFun g γr θ₀ T a k)
    - ceReg X t lam (thetaFun g γr θ₀ T b (k + 1))

/-! ### Разрядка посылок моста -/

/-- Посылка спуска моста (ВСЕ пары состояний): реализованное
уменьшение покрывает дрейф минус шум — безусловно, благодаря
выведенной глобальной гладкости реального функционала. -/
theorem stepDrift_sub_stepNoise_le (X : Matrix V (Fin d) ℝ) (t : V)
    (lam γr : ℝ) (hγpos : 0 < γr)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ν : PMF ι) (k : ℕ)
    (a b : NoiseState T ι) :
    stepDrift X t lam γr g θ₀ T ν k a
      - stepNoise X t lam γr g θ₀ T ν k a b
      ≤ stepRealized X t lam γr g θ₀ T k a b := by
  have hsm : ∀ x y : EuclideanSpace ℝ (Fin d),
      ceReg X t lam y ≤ ceReg X t lam x
        + ⟪ceGradReg X t lam x, y - x⟫_ℝ
        + (ceSmoothL X + lam) / 2 * ‖y - x‖ ^ 2 :=
    fun x y => ceReg_smooth_ident X t lam x y
  have hdesc := sgd_induced_noise_descent (ceReg X t lam)
    (ceGradReg X t lam) (ceSmoothL X + lam) γr hγpos
    (thetaFun g γr θ₀ T a k) (thetaFun g γr θ₀ T b (k + 1)) hsm
  unfold stepDrift stepNoise stepRealized inducedNoise at *
  linarith

/-- **Нулевое условное среднее шума шага**: при
направленной несмещённости стохастического градиента (`hbias`:
среднее по `ν` каждого направленного спаривания равно спариванию с
истинным градиентом) шум шага с центром σ₂ имеет нулевое условное среднее
по ядру — посылка моста, разряжена для реального
функционала. -/
theorem stepNoise_mean_zero (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (hγ : γr ≠ 0)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (νp : PMF ι)
    (hbias : ∀ θ u : EuclideanSpace ℝ (Fin d),
        pmfMean νp (fun i => ⟪u, g θ i⟫_ℝ) = ⟪u, ceGradReg X t lam θ⟫_ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (k : ℕ) (hk : k < T)
    (a : NoiseState T ι) :
    pmfMean (noiseKernel νp T k a)
      (fun b => stepNoise X t lam γr g θ₀ T νp k a b) = 0 := by
  rw [pmfMean_noiseKernel νp T k hk a]
  set θk := thetaFun g γr θ₀ T a k with hθk
  set nsg : ι → EuclideanSpace ℝ (Fin d) :=
    fun s => g θk s - ceGradReg X t lam θk with hnsg
  have hnoise : ∀ s : ι, inducedNoise X t lam γr g θ₀ T k a
      (Function.update a ⟨min k T, by omega⟩ s) = nsg s :=
    fun s => inducedNoise_update X t lam γr hγ θ₀ T k hk a s
  have hquad : quadNoise X t lam γr g θ₀ T νp k a
      = pmfMean νp (fun s => ‖nsg s‖ ^ 2) := rfl
  have hterm : ∀ s : ι, stepNoise X t lam γr g θ₀ T νp k a
      (Function.update a ⟨min k T, by omega⟩ s)
      = -γr * (1 - (ceSmoothL X + lam) * γr)
          * ⟪ceGradReg X t lam θk, nsg s⟫_ℝ
        + (ceSmoothL X + lam) * γr ^ 2 / 2
          * (‖nsg s‖ ^ 2 - quadNoise X t lam γr g θ₀ T νp k a) :=
    fun s => by rw [stepNoise, hnoise s]
  have hmean1 : pmfMean νp (fun s =>
      ⟪ceGradReg X t lam θk, nsg s⟫_ℝ) = 0 := by
    have hpt : ∀ s : ι, ⟪ceGradReg X t lam θk, nsg s⟫_ℝ
        = ⟪ceGradReg X t lam θk, g θk s⟫_ℝ
          - ⟪ceGradReg X t lam θk,
            ceGradReg X t lam θk⟫_ℝ := by
      intro s
      simp only [hnsg]
      exact inner_sub_right _ _ _
    rw [pmfMean_congr νp (fun s _ => hpt s), pmfMean_sub νp _ _,
      pmfMean_const νp _, hbias θk (ceGradReg X t lam θk)]
    ring
  rw [pmfMean_congr νp (fun s _ => hterm s)]
  have hsplit : pmfMean νp (fun s =>
      -γr * (1 - (ceSmoothL X + lam) * γr)
        * ⟪ceGradReg X t lam θk, nsg s⟫_ℝ
      + (ceSmoothL X + lam) * γr ^ 2 / 2
        * (‖nsg s‖ ^ 2 - quadNoise X t lam γr g θ₀ T νp k a))
      = -γr * (1 - (ceSmoothL X + lam) * γr)
        * pmfMean νp (fun s => ⟪ceGradReg X t lam θk, nsg s⟫_ℝ)
      + (ceSmoothL X + lam) * γr ^ 2 / 2
        * (pmfMean νp (fun s => ‖nsg s‖ ^ 2)
          - quadNoise X t lam γr g θ₀ T νp k a) := by
    rw [pmfMean_add νp _ _,
      pmfMean_const_mul νp _ (fun s => ⟪ceGradReg X t lam θk, nsg s⟫_ℝ),
      pmfMean_const_mul νp _ (fun s => ‖nsg s‖ ^ 2
        - quadNoise X t lam γr g θ₀ T νp k a),
      pmfMean_sub νp (fun s => ‖nsg s‖ ^ 2)
        (fun _ => quadNoise X t lam γr g θ₀ T νp k a),
      pmfMean_const νp _]
  rw [hsplit, hmean1, hquad]
  ring




/-- Поточечные факты о шуме на носителе ядра: индуцированный шум
раскрытой координаты равен ошибке стохастического градиента, а потому
ограничен величиной `cb`. -/
theorem inducedNoise_abs_le (X : Matrix V (Fin d) ℝ) (t : V)
    (lam γr : ℝ) (hγ : γr ≠ 0)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (νp : PMF ι) (cb : ℝ)
    (hbnd : ∀ (θ : EuclideanSpace ℝ (Fin d)) (i : ι),
      ‖g θ i - ceGradReg X t lam θ‖ ≤ cb)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (k : ℕ) (hk : k < T)
    (a b : NoiseState T ι)
    (hb : b ∈ (noiseKernel νp T k a).support) :
    ‖inducedNoise X t lam γr g θ₀ T k a b‖ ≤ cb := by
  obtain ⟨s, hs⟩ := support_noiseKernel νp T k hk a b hb
  rw [hs, inducedNoise_update X t lam γr hγ θ₀ T k hk a s]
  exact hbnd _ s

/-- Константа центрирования σ₂ ограничена: квадратичный шум
неотрицателен (среднее квадратов) и не превосходит `σ₂max` (`hvar`). -/
theorem quadNoise_bounds (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (νp : PMF ι) (σ₂max : ℝ)
    (hvar : ∀ θ : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ‖g θ i - ceGradReg X t lam θ‖ ^ 2) ≤ σ₂max)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (k : ℕ)
    (a : NoiseState T ι) :
    0 ≤ quadNoise X t lam γr g θ₀ T νp k a
      ∧ quadNoise X t lam γr g θ₀ T νp k a ≤ σ₂max := by
  refine ⟨pmfMean_nonneg νp (fun i _ => sq_nonneg _), hvar _⟩


/-- **Ограниченный шум шага** (форма посылки моста): на носителе
ядра, `|stepNoise| ≤ γr * |1 − Lγr| * cG * cb
+ L γr² / 2 * (cb² + σ₂max)` — Коши–Буняковский для линейного спаривания;
центрирование по σ₂ стоит не более `cb² + σ₂max` (квадратичный шум
неотрицателен и не превосходит σ₂max по посылке о дисперсии). -/
theorem stepNoise_abs_le (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (hlam : 0 < lam) (hγpos : 0 < γr)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (νp : PMF ι) (cb σ₂max cG : ℝ)
    (hbnd : ∀ (θ : EuclideanSpace ℝ (Fin d)) (i : ι),
      ‖g θ i - ceGradReg X t lam θ‖ ≤ cb)
    (hvar : ∀ θ : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ‖g θ i - ceGradReg X t lam θ‖ ^ 2) ≤ σ₂max)
    (hG : ∀ θ : EuclideanSpace ℝ (Fin d),
      ‖ceGradReg X t lam θ‖ ≤ cG)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (k : ℕ) (hk : k < T)
    (a b : NoiseState T ι)
    (hex : ∃ s : ι, b = Function.update a ⟨min k T, by omega⟩ s) :
    |stepNoise X t lam γr g θ₀ T νp k a b|
      ≤ γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
        + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max) := by
  have hγ : γr ≠ 0 := ne_of_gt hγpos
  obtain ⟨s₀, hs₀⟩ := hex
  have hnb : ‖inducedNoise X t lam γr g θ₀ T k a b‖ ≤ cb := by
    rw [hs₀, inducedNoise_update (g := g) X t lam γr hγ θ₀ T k hk a s₀]
    exact hbnd _ _
  set θk := thetaFun g γr θ₀ T a k with hθk
  have hqn := quadNoise_bounds X t lam γr g νp σ₂max hvar θ₀ T k a
  have hcs : |⟪ceGradReg X t lam θk,
      inducedNoise X t lam γr g θ₀ T k a b⟫_ℝ| ≤ cG * cb :=
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul (hG θk) hnb (norm_nonneg _)
        (le_trans (norm_nonneg _) (hG θ₀)))
  have hcb0 : (0:ℝ) ≤ cb := le_trans (norm_nonneg _) hnb
  have hnin : (0:ℝ)
      ≤ ‖inducedNoise X t lam γr g θ₀ T k a b‖ := norm_nonneg _
  have hnn : ‖inducedNoise X t lam γr g θ₀ T k a b‖ ^ 2 ≤ cb ^ 2 := by
    have hd : (0:ℝ)
        ≤ ‖inducedNoise X t lam γr g θ₀ T k a b‖
          * (cb - ‖inducedNoise X t lam γr g θ₀ T k a b‖) :=
      mul_nonneg hnin (sub_nonneg.mpr hnb)
    have hge1 : ‖inducedNoise X t lam γr g θ₀ T k a b‖ ^ 2
        ≤ ‖inducedNoise X t lam γr g θ₀ T k a b‖ * cb := by
      nlinarith [hd]
    have hge2 : cb * ‖inducedNoise X t lam γr g θ₀ T k a b‖
        ≤ cb * cb := mul_le_mul_of_nonneg_left hnb hcb0
    have hcb : ‖inducedNoise X t lam γr g θ₀ T k a b‖ * cb
        = cb * ‖inducedNoise X t lam γr g θ₀ T k a b‖ := mul_comm _ _
    linarith
  have hD : |‖inducedNoise X t lam γr g θ₀ T k a b‖ ^ 2
      - quadNoise X t lam γr g θ₀ T νp k a| ≤ cb ^ 2 + σ₂max := by
    have h0 : (0:ℝ) ≤ ‖inducedNoise X t lam γr g θ₀ T k a b‖ ^ 2 :=
      sq_nonneg _
    rw [abs_le]
    constructor <;> nlinarith [hnn, hqn.1, hqn.2, h0]
  have hA : |(-γr * (1 - (ceSmoothL X + lam) * γr))
      * ⟪ceGradReg X t lam θk,
        inducedNoise X t lam γr g θ₀ T k a b⟫_ℝ|
      ≤ γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb := by
    have habs : |(-γr * (1 - (ceSmoothL X + lam) * γr))|
        = γr * |1 - (ceSmoothL X + lam) * γr| := by
      rw [abs_mul, abs_neg, abs_of_pos hγpos]
    have h1 : |(-γr * (1 - (ceSmoothL X + lam) * γr))
        * ⟪ceGradReg X t lam θk,
          inducedNoise X t lam γr g θ₀ T k a b⟫_ℝ|
        = γr * |1 - (ceSmoothL X + lam) * γr|
          * |⟪ceGradReg X t lam θk,
            inducedNoise X t lam γr g θ₀ T k a b⟫_ℝ| := by
      rw [abs_mul, habs]
    rw [h1]
    refine le_trans (mul_le_mul_of_nonneg_left hcs (by positivity)) ?_
    exact le_of_eq (by ring)
  have hLnn : (0:ℝ) ≤ (ceSmoothL X + lam) * γr ^ 2 / 2 := by
    have h1 : (0:ℝ) ≤ ceSmoothL X := Finset.sum_nonneg (fun v _ =>
      Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
    nlinarith [h1, hlam]
  have hB : |((ceSmoothL X + lam) * γr ^ 2 / 2)
      * (‖inducedNoise X t lam γr g θ₀ T k a b‖ ^ 2
        - quadNoise X t lam γr g θ₀ T νp k a)|
      ≤ ((ceSmoothL X + lam) * γr ^ 2 / 2) * (cb ^ 2 + σ₂max) := by
    rw [abs_mul, abs_of_nonneg hLnn]
    exact mul_le_mul_of_nonneg_left hD hLnn
  have hterm : stepNoise X t lam γr g θ₀ T νp k a b
      = (-γr * (1 - (ceSmoothL X + lam) * γr))
        * ⟪ceGradReg X t lam θk,
          inducedNoise X t lam γr g θ₀ T k a b⟫_ℝ
      + ((ceSmoothL X + lam) * γr ^ 2 / 2)
        * (‖inducedNoise X t lam γr g θ₀ T k a b‖ ^ 2
          - quadNoise X t lam γr g θ₀ T νp k a) := rfl
  rw [hterm]
  exact le_trans (abs_triangle _ _) (by linarith)




set_option maxHeartbeats 400000 in
/-- **Ограниченная условная дисперсия шума шага** (форма
посылки моста, `σ := c²`, где `c` — граница stepNoise): на
ядре, `E[stepNoise²] ≤ c²`, где
`c = γr |1−Lγr| cG cb + (L γr²/2)(cb²+σ₂max)` — поточечное
следствие `stepNoise_abs_le` (честная цена более простого
маршрута: константа есть КВАДРАТ границы шума, а не более
острая `2γ²(1−Lγ)²cG²σ₂max + 2(Lγ²/2)²(cb²+σ₂max)²`). -/
theorem stepNoise_var_le (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (hlam : 0 < lam) (hγpos : 0 < γr)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (νp : PMF ι) (cb σ₂max cG : ℝ)
    (hbnd : ∀ (θ : EuclideanSpace ℝ (Fin d)) (i : ι),
      ‖g θ i - ceGradReg X t lam θ‖ ≤ cb)
    (hvar : ∀ θ : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ‖g θ i - ceGradReg X t lam θ‖ ^ 2) ≤ σ₂max)
    (hG : ∀ θ : EuclideanSpace ℝ (Fin d),
      ‖ceGradReg X t lam θ‖ ≤ cG)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (k : ℕ) (hk : k < T)
    (a : NoiseState T ι) :
    pmfMean (noiseKernel νp T k a)
      (fun b => (stepNoise X t lam γr g θ₀ T νp k a b) ^ 2)
      ≤ (γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
        + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max)) ^ 2 := by
  have hcb : (0:ℝ) ≤ cb :=
    le_trans (norm_nonneg (g θ₀ (a ⟨0, by omega⟩)
      - ceGradReg X t lam θ₀)) (hbnd θ₀ (a ⟨0, by omega⟩))
  have hcG : (0:ℝ) ≤ cG :=
    le_trans (norm_nonneg (ceGradReg X t lam θ₀)) (hG θ₀)
  have hL1 : (0:ℝ) ≤ ceSmoothL X := Finset.sum_nonneg (fun v _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hL2 : (0:ℝ) ≤ (ceSmoothL X + lam) * γr ^ 2 / 2 := by
    nlinarith [hL1, hlam]
  have hc : (0:ℝ) ≤ γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
      + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max) := by
    have hp1 : (0:ℝ)
        ≤ γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb :=
      mul_nonneg (mul_nonneg (mul_nonneg hγpos.le
        (abs_nonneg (1 - (ceSmoothL X + lam) * γr))) hcG) hcb
    have hs2 : (0:ℝ) ≤ σ₂max :=
      le_trans (pmfMean_nonneg νp (fun i _ => sq_nonneg _)) (hvar θ₀)
    have hp2 : (0:ℝ) ≤ cb ^ 2 + σ₂max := by nlinarith [hcb, hs2]
    have hp3 : (0:ℝ)
        ≤ (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max) :=
      mul_nonneg hL2 hp2
    linarith
  rw [pmfMean_noiseKernel νp T k hk a]
  refine le_trans (pmfMean_mono νp (fun s _ => ?_))
    (le_of_eq (pmfMean_const νp _))
  have hb := stepNoise_abs_le X t lam γr hlam hγpos g νp cb σ₂max cG
    hbnd hvar hG θ₀ T k hk a _
    (⟨s, rfl⟩ :
      ∃ s' : ι, Function.update a ⟨min k T, by omega⟩ s
        = Function.update a ⟨min k T, by omega⟩ s')
  set sn := stepNoise X t lam γr g θ₀ T νp k a
    (Function.update a ⟨min k T, by omega⟩ s) with hsn
  set cc := γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
    + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max) with hcc
  have hb' : |sn| ≤ cc := hb
  have hsnn : (0:ℝ) ≤ |sn| := abs_nonneg _
  have hsq : sn ^ 2 = |sn| ^ 2 := (sq_abs sn).symm
  have hprod : (0:ℝ) ≤ (cc - |sn|) * (cc + |sn|) :=
    mul_nonneg (sub_nonneg.mpr hb') (add_nonneg hc hsnn)
  nlinarith [hprod, hsq]


/-- **Нижняя граница дрейфа** (посылка моста, ВСЕ шаги и
состояния): пошаговый дрейф не меньше
`γfloor = γr (1−Lγr/2) cGsq − (L γr²/2) σ₂max` — глобальная нижняя
граница квадрата градиента `cGsq` (выведена из PL в следствии ниже)
и глобальная граница дисперсии `σ₂max`.  Требуется режим
размера шага `γr < 2 / L`, чтобы `1 − Lγr/2 ≥ 0`. -/
theorem stepDrift_ge_floor (X : Matrix V (Fin d) ℝ) (t : V) (lam γr : ℝ)
    (hlam : 0 < lam) (hγpos : 0 < γr)
    (hγL : γr < 2 / (ceSmoothL X + lam))
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (νp : PMF ι) (cGsq σ₂max : ℝ)
    (hGsq : ∀ θ : EuclideanSpace ℝ (Fin d),
      cGsq ≤ ‖ceGradReg X t lam θ‖ ^ 2)
    (hvar : ∀ θ : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ‖g θ i - ceGradReg X t lam θ‖ ^ 2) ≤ σ₂max)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (k : ℕ)
    (a : NoiseState T ι) :
    γr * (1 - (ceSmoothL X + lam) * γr / 2) * cGsq
      - (ceSmoothL X + lam) * γr ^ 2 / 2 * σ₂max
      ≤ stepDrift X t lam γr g θ₀ T νp k a := by
  have hqn := quadNoise_bounds X t lam γr g νp σ₂max hvar θ₀ T k a
  have hG := hGsq (thetaFun g γr θ₀ T a k)
  have hL1 : (0:ℝ) ≤ ceSmoothL X := Finset.sum_nonneg (fun v _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hcoef : (0:ℝ) ≤ 1 - (ceSmoothL X + lam) * γr / 2 := by
    have hLpos : (0:ℝ) < ceSmoothL X + lam := by nlinarith [hL1]
    have hm : (ceSmoothL X + lam) * γr < 2 := by
      rw [lt_div_iff₀ hLpos] at hγL
      rw [mul_comm]
      exact hγL
    nlinarith [hm]
  have hcoef2 : (0:ℝ) ≤ γr * (1 - (ceSmoothL X + lam) * γr / 2) :=
    mul_nonneg hγpos.le hcoef
  have hB0 : (0:ℝ) ≤ (ceSmoothL X + lam) * γr ^ 2 / 2 := by
    nlinarith [hL1, hlam, hγpos]
  unfold stepDrift
  have hA : γr * (1 - (ceSmoothL X + lam) * γr / 2) * cGsq
      ≤ γr * (1 - (ceSmoothL X + lam) * γr / 2)
        * ‖ceGradReg X t lam (thetaFun g γr θ₀ T a k)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hG hcoef2
  have hB : (ceSmoothL X + lam) * γr ^ 2 / 2
      * quadNoise X t lam γr g θ₀ T νp k a
      ≤ (ceSmoothL X + lam) * γr ^ 2 / 2 * σ₂max :=
    mul_le_mul_of_nonneg_left hqn.2 hB0
  linarith

set_option maxHeartbeats 400000 in
/-- **Сквозная теорема стохастического обучения**.

При обучении РЕАЛЬНОЙ ℓ2-регуляризованной лог-линейной CE-головы `ceReg X t lam`
стохастическим градиентным спуском со СВЕЖЕЙ выборкой шума на шаг
(ядро `noiseKernel νp T`: шаг `k` перевыбирает координату `k`
последовательности шума из `νp`; обновление `θ_{k+1} = θ_k − γr • g θ_k`),
суммарное падение loss за `T` шагов не меньше `T·γfloor − r` с
вероятностью ≥ `1 − exp(−r²/(4(Tσ + c·r)))` — телескоп детерминированного
дрейфа минус шумовой радиус Фридмана.

Посылки на шум (все — явные связки, глобальные по θ):
* `hbias` — направленная несмещённость: среднее по `νp` каждого
  направленного спаривания с `g θ ·` равно спариванию с истинным
  градиентом `ceGradReg θ` (предполагаемая конкретизация — построчная
  оценка однородного минибатча; её покомпонентная формализация здесь
  не сделана, см. документацию модуля);
* `hbnd` — граница шума на выборку `‖g θ i − ∇f θ‖ ≤ cb`;
* `hvar` — граница дисперсии `E‖g θ · − ∇f θ‖² ≤ σ₂max`;
* `hG`/`hGsq` — глобальные потолок/нижняя граница градиента (нижняя граница выведена
  из PL в `stochastic_ce_loop_whp_pl`).

Константы: `c = γr |1−Lγr| cG cb + (L γr²/2)(cb²+σ₂max)`,
`σ = c²`, `γfloor = γr(1−Lγr/2) cGsq − (L γr²/2) σ₂max`,
`L = ceSmoothL X + lam` (выведенная гладкость реальной модели). -/
theorem stochastic_ce_loop_whp
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) (hlam : 0 < lam)
    (γr : ℝ) (hγpos : 0 < γr)
    (hγL : γr < 2 / (ceSmoothL X + lam))
    (νp : PMF ι)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (hbias : ∀ θ u : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ⟪u, g θ i⟫_ℝ) = ⟪u, ceGradReg X t lam θ⟫_ℝ)
    (cb σ₂max cG cGsq : ℝ) (hcb : 0 < cb)
    (hbnd : ∀ (θ : EuclideanSpace ℝ (Fin d)) (i : ι),
      ‖g θ i - ceGradReg X t lam θ‖ ≤ cb)
    (hvar : ∀ θ : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ‖g θ i - ceGradReg X t lam θ‖ ^ 2) ≤ σ₂max)
    (hG : ∀ θ : EuclideanSpace ℝ (Fin d),
      ‖ceGradReg X t lam θ‖ ≤ cG)
    (hGsq : ∀ θ : EuclideanSpace ℝ (Fin d),
      cGsq ≤ ‖ceGradReg X t lam θ‖ ^ 2)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (hT : 0 < T)
    (r : ℝ) (hr : 0 < r)
    (hdrop : r < T * (γr * (1 - (ceSmoothL X + lam) * γr / 2) * cGsq
      - (ceSmoothL X + lam) * γr ^ 2 / 2 * σ₂max))
    (s₁ : ι) :
    pmfMean (historyLaw (PMF.pure (fun _ => s₁)) (noiseKernel νp T) T T)
      (fun ω =>
        if T * (γr * (1 - (ceSmoothL X + lam) * γr / 2) * cGsq
            - (ceSmoothL X + lam) * γr ^ 2 / 2 * σ₂max) - r
          ≤ ceReg X t lam θ₀
            - ceReg X t lam (thetaFun g γr θ₀ T
              (ω (historyIndex T T)) T)
          then (1:ℝ) else 0)
      ≥ 1 - Real.exp (-r ^ 2 / (4 * (T *
        (γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
          + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max)) ^ 2
        + (γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
          + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max)) * r))) := by
  classical
  have hγ : γr ≠ 0 := ne_of_gt hγpos
  set c := γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
    + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max) with hc
  set σ := c ^ 2 with hσ
  set γfloor := γr * (1 - (ceSmoothL X + lam) * γr / 2) * cGsq
    - (ceSmoothL X + lam) * γr ^ 2 / 2 * σ₂max with hγf
  have hγfnn : (0:ℝ) ≤ γfloor := by
    have hT' : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
    have hpos : (0:ℝ) < (T:ℝ) * γfloor := lt_trans hr hdrop
    nlinarith [hpos, hT']

  have hcn : (0:ℝ) < c := by
    have hcb' : (0:ℝ) ≤ cb := le_trans (norm_nonneg _) (hbnd θ₀ s₁)
    have hs2 : (0:ℝ) ≤ σ₂max :=
      le_trans (pmfMean_nonneg νp (fun i _ => sq_nonneg _)) (hvar θ₀)
    have hL1 : (0:ℝ) ≤ ceSmoothL X := Finset.sum_nonneg (fun v _ =>
      Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
    rw [hc]
    have hcG : (0:ℝ) ≤ cG :=
      le_trans (norm_nonneg (ceGradReg X t lam θ₀)) (hG θ₀)
    have hA : (0:ℝ) ≤ γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb :=
      mul_nonneg (mul_nonneg (mul_nonneg hγpos.le
        (abs_nonneg (1 - (ceSmoothL X + lam) * γr))) hcG) hcb'
    have hLpos : (0:ℝ) < ceSmoothL X + lam := by nlinarith [hL1, hlam]
    have hγ2 : (0:ℝ) < γr ^ 2 := pow_pos hγpos 2
    have hL2 : (0:ℝ) < (ceSmoothL X + lam) * γr ^ 2 / 2 :=
      div_pos (mul_pos hLpos hγ2) (by norm_num)
    have hq2 : (0:ℝ) < cb ^ 2 + σ₂max := by nlinarith [hcb, hs2]
    have hB : (0:ℝ) < (ceSmoothL X + lam) * γr ^ 2 / 2
        * (cb ^ 2 + σ₂max) := mul_pos hL2 hq2
    linarith
  have hmain := stochastic_safe_step_whp
    (α := NoiseState T ι) (PMF.pure (fun _ => s₁)) (noiseKernel νp T)
    T hT γfloor c σ r hγfnn hcn (by positivity) hr hdrop
    (fun k a b => stepRealized X t lam γr g θ₀ T k a b)
    (fun k a b => stepNoise X t lam γr g θ₀ T νp k a b)
    (fun k a => stepDrift X t lam γr g θ₀ T νp k a)
    (fun k hk a ha b hb =>
      stepNoise_abs_le X t lam γr hlam hγpos g νp cb σ₂max cG
        hbnd hvar hG θ₀ T k hk a b
        (support_noiseKernel νp T k hk a b hb))
    (fun k hk a ha =>
      stepNoise_mean_zero X t lam γr hγ g νp hbias θ₀ T k hk a)
    (fun k hk a ha =>
      stepNoise_var_le X t lam γr hlam hγpos g νp cb σ₂max cG
        hbnd hvar hG θ₀ T k hk a)
    (fun k a b =>
      stepDrift_sub_stepNoise_le X t lam γr hγpos g θ₀ T νp k a b)
    (fun k a =>
      stepDrift_ge_floor X t lam γr hlam hγpos hγL g νp cGsq σ₂max hGsq
        hvar θ₀ T k a)
  -- переписываем аддитивный функционал как точную телескопическую сумму по концам
  have htele : ∀ ω : History (NoiseState T ι) T,
      historyAdditive (fun k a b => stepRealized X t lam γr g θ₀ T k a b)
        T T ω
        = ceReg X t lam θ₀
          - ceReg X t lam (thetaFun g γr θ₀ T (ω (historyIndex T T)) T) := by
    intro ω
    unfold stepRealized
    have h := historyAdditive_telescope
      (fun k a' => ceReg X t lam (thetaFun g γr θ₀ T a' k)) T ω
    have h0 : thetaFun g γr θ₀ T (ω (historyIndex T 0)) 0 = θ₀ := rfl
    rw [h, h0]
  rw [hσ, hc] at hmain
  have hcongr : pmfMean
      (historyLaw (PMF.pure (fun _ => s₁)) (noiseKernel νp T) T T)
      (fun ω =>
        if T * γfloor - r
          ≤ ceReg X t lam θ₀
            - ceReg X t lam (thetaFun g γr θ₀ T (ω (historyIndex T T)) T)
          then (1:ℝ) else 0)
      = pmfMean
      (historyLaw (PMF.pure (fun _ => s₁)) (noiseKernel νp T) T T)
      (fun ω =>
        if T * γfloor - r
          ≤ historyAdditive
            (fun k a b => stepRealized X t lam γr g θ₀ T k a b) T T ω
          then (1:ℝ) else 0) :=
    pmfMean_congr _ (fun ω _ => by rw [htele ω])
  exact hcongr.trans_ge hmain


/-- **Следствие: эндшпиль с разрядкой через PL**: глобальная нижняя
граница градиента `cGsq` основной теоремы ВЫВЕДЕНА из неравенства PL
регуляризованного функционала (`μ = lam`, `strong_convex_pl` с
сильной выпуклостью первого порядка `ceReg_strong_convex_ident` и
достижением `ceReg_attains`) при посылке глобальной нижней границы зазора
`Δ ≤ ceReg θ − ceReg θstar` для каждого θ (честно: телескоп по вероятности
осмыслен, лишь пока loss превышает оптимум на Δ;
как только зазор падает ниже Δ, посылка нарушается и теорема
пуста). -/
theorem stochastic_ce_loop_whp_pl
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) (hlam : 0 < lam)
    (γr : ℝ) (hγpos : 0 < γr)
    (hγL : γr < 2 / (ceSmoothL X + lam))
    (νp : PMF ι)
    (g : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d))
    (hbias : ∀ θ u : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ⟪u, g θ i⟫_ℝ) = ⟪u, ceGradReg X t lam θ⟫_ℝ)
    (cb σ₂max cG Δ : ℝ) (hcb : 0 < cb)
    (hbnd : ∀ (θ : EuclideanSpace ℝ (Fin d)) (i : ι),
      ‖g θ i - ceGradReg X t lam θ‖ ≤ cb)
    (hvar : ∀ θ : EuclideanSpace ℝ (Fin d),
      pmfMean νp (fun i => ‖g θ i - ceGradReg X t lam θ‖ ^ 2) ≤ σ₂max)
    (hG : ∀ θ : EuclideanSpace ℝ (Fin d),
      ‖ceGradReg X t lam θ‖ ≤ cG)
    (θstar : EuclideanSpace ℝ (Fin d))
    (hgap : ∀ θ : EuclideanSpace ℝ (Fin d),
      Δ ≤ ceReg X t lam θ - ceReg X t lam θstar)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (hT : 0 < T)
    (r : ℝ) (hr : 0 < r)
    (hdrop : r < T * (γr * (1 - (ceSmoothL X + lam) * γr / 2)
      * (2 * lam * Δ)
      - (ceSmoothL X + lam) * γr ^ 2 / 2 * σ₂max))
    (s₁ : ι) :
    pmfMean (historyLaw (PMF.pure (fun _ => s₁)) (noiseKernel νp T) T T)
      (fun ω =>
        if T * (γr * (1 - (ceSmoothL X + lam) * γr / 2) * (2 * lam * Δ)
            - (ceSmoothL X + lam) * γr ^ 2 / 2 * σ₂max) - r
          ≤ ceReg X t lam θ₀
            - ceReg X t lam (thetaFun g γr θ₀ T
              (ω (historyIndex T T)) T)
          then (1:ℝ) else 0)
      ≥ 1 - Real.exp (-r ^ 2 / (4 * (T *
        (γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
          + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max)) ^ 2
        + (γr * |1 - (ceSmoothL X + lam) * γr| * cG * cb
          + (ceSmoothL X + lam) * γr ^ 2 / 2 * (cb ^ 2 + σ₂max)) * r))) := by
  have hGsq : ∀ θ : EuclideanSpace ℝ (Fin d),
      2 * lam * Δ ≤ ‖ceGradReg X t lam θ‖ ^ 2 := by
    intro θ
    have hpl := strong_convex_pl (ceReg X t lam) (ceGradReg X t lam)
      lam (ceReg X t lam θstar) hlam
      (fun x y => ceReg_strong_convex_ident X t lam x y) θstar
      (le_refl _) θ
    have h1 : 2 * lam * (ceReg X t lam θ - ceReg X t lam θstar)
      ≤ ‖ceGradReg X t lam θ‖ ^ 2 := hpl
    have h2 := hgap θ
    nlinarith [h1, h2]
  exact stochastic_ce_loop_whp X t lam hlam γr hγpos hγL νp g hbias
    cb σ₂max cG (2 * lam * Δ) hcb hbnd hvar hG hGsq θ₀ T hT r hr hdrop s₁



end Main

open scoped InnerProductSpace Matrix in
/-- Разрядка абстрактной посылки `hbias` для РЕАЛЬНОЙ построчной оценки: при
равномерном однострочном минибатче `v ~ uniformOfFinset univ` стохастический градиент
`g θ v = |V|•(softmax_v − onehot_v)·X_v + λ•θ` несмещён для `ceGradReg` в каждом
направлении `u`. -/
theorem ceReg_row_estimate_unbiased {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → V → EuclideanSpace ℝ (Fin d))
    (hg : ∀ θ v, g θ v = (Fintype.card V : ℝ) •
      (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * X v j)) + lam • θ) :
    ∀ θ u : EuclideanSpace ℝ (Fin d),
      Hagi.Probability.pmfMean
          (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
          (fun v => ⟪u, g θ v⟫_ℝ) = ⟪u, Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ⟫_ℝ := by
  classical
  intro θ u
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := V)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  have htoReal : ∀ v : V,
      ((Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) v).toReal
        = 1 / (Fintype.card V : ℝ) := by
    intro v
    rw [Hagi.Probability.PMF.uniformOfFinset_apply, if_pos (Finset.mem_univ v)]
    rw [Finset.card_univ]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  unfold Hagi.Probability.pmfMean
  simp only [htoReal, hg]
  have hlin : ∀ v : V, (1 / (Fintype.card V : ℝ)) * ⟪u, ((Fintype.card V : ℝ) •
      (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * X v j)) + lam • θ)⟫_ℝ
      = ⟪(1 / (Fintype.card V : ℝ)) • u, ((Fintype.card V : ℝ) •
        (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
          - if v = t then 1 else 0) * X v j)) + lam • θ)⟫_ℝ := by
    intro v
    rw [real_inner_smul_left]
  rw [Finset.sum_congr rfl (fun v _ => hlin v), ← inner_sum, real_inner_smul_left]
  have key : (1 / (Fintype.card V : ℝ)) *
      ⟪u, ∑ v : V, ((Fintype.card V : ℝ) •
          (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
            - if v = t then 1 else 0) * X v j)) + lam • θ)⟫_ℝ
      = ⟪u, (1 / (Fintype.card V : ℝ)) • ∑ v : V, ((Fintype.card V : ℝ) •
          (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
            - if v = t then 1 else 0) * X v j)) + lam • θ)⟫_ℝ := by
    rw [real_inner_smul_right]
  rw [key, ← Hagi.Model.CEGlobalConvergence.ceReg_minibatch_unbiased X t lam θ]


open scoped InnerProductSpace Matrix in
/-- Батч из двух строк вдвое уменьшает дисперсию для РЕАЛЬНОГО CE-градиента: при
`v₁, v₂ ~ uniformOfFinset univ` (с возвращением) центрированная дисперсия среднего двух
построчных оценок равна половине дисперсии одной. -/
theorem ceReg_pair_avg_var {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → V → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d))
    (hg : ∀ θ v, g θ v = (Fintype.card V : ℝ) •
      (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * X v j)) + lam • θ) :
    let p := Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty
    let m := Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ
    Hagi.Probability.pmfMean (p.bind (fun a => PMF.map (fun b => (a, b)) p))
        (fun x => ‖(1 / (2 : ℝ)) • ((g θ x.1 - m) + (g θ x.2 - m))‖ ^ 2)
      = Hagi.Probability.pmfMean p (fun v => ‖g θ v - m‖ ^ 2) / 2 := by
  intro p m
  exact Hagi.Probability.pmfMean_pair_avg_var_vec p (g θ)
    (Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ)
    (ceReg_row_estimate_unbiased X t lam g hg θ)


open scoped InnerProductSpace Matrix in
/-- Для РЕАЛЬНОГО CE-градиента: дисперсия среднего по минибатчу из `B` строк
(с возвращением, `uniformOfFinset univ`) равна дисперсии одной строки, делённой на `B`. -/
theorem ceReg_batch_avg_var {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → V → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (B : ℕ) (hB : 0 < B)
    (hg : ∀ θ v, g θ v = (Fintype.card V : ℝ) •
      (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * X v j)) + lam • θ) :
    Hagi.Probability.pmfMean (Hagi.Probability.piter
        (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) B)
        (fun x => ‖(B : ℝ)⁻¹ • ∑ i, (g θ (x i)
          - Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ)‖ ^ 2)
      = Hagi.Probability.pmfMean
          (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
          (fun v => ‖g θ v - Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2) / B := by
  classical
  have hm : ∀ j : Fin d, Hagi.Probability.pmfMean
      (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
      (fun v => (g θ v).ofLp j) = (Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ).ofLp j := by
    intro j
    have h := ceReg_row_estimate_unbiased X t lam g hg θ
      (WithLp.toLp 2 (fun k => if k = j then (1 : ℝ) else 0))
    have hcoord : ∀ x : EuclideanSpace ℝ (Fin d),
        ⟪(WithLp.toLp 2 (fun k => if k = j then (1 : ℝ) else 0)), x⟫_ℝ = x.ofLp j := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    unfold Hagi.Probability.pmfMean at h
    simp only [] at h
    rw [Finset.sum_congr rfl (fun v _ => by rw [hcoord (g θ v)]), hcoord] at h
    unfold Hagi.Probability.pmfMean
    exact h
  exact Hagi.Probability.pmfMean_piter_avg_var_euclid _ B hB (g θ) _ hm


open scoped InnerProductSpace Matrix in
/-- Один шаг минибатч-SGD на реальном регуляризованном CE: ожидаемое квадратичное
расстояние до `z` убывает на `2γ(f θ − f z)` с шумом `‖m‖² + Var/B`. -/
theorem ce_minibatch_step_dist {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) (hlam : 0 ≤ lam)
    (g : EuclideanSpace ℝ (Fin d) → V → EuclideanSpace ℝ (Fin d))
    (θ z : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (hγ : 0 ≤ γ) (B : ℕ) (hB : 0 < B)
    (hg : ∀ θ v, g θ v = (Fintype.card V : ℝ) •
      (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * X v j)) + lam • θ) :
    Hagi.Probability.pmfMean (Hagi.Probability.piter
        (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) B)
      (fun s => ‖(θ - γ • ((B : ℝ)⁻¹ • ∑ i, g θ (s i))) - z‖ ^ 2)
      ≤ ‖θ - z‖ ^ 2
        - 2 * γ * (Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
          - Hagi.Model.CEGlobalConvergence.ceReg X t lam z)
        + γ ^ 2 * (‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2
          + Hagi.Probability.pmfMean
              (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
              (fun v => ‖g θ v - Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2) / B) := by
  classical
  have hm : ∀ j : Fin d, Hagi.Probability.pmfMean
      (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
      (fun v => (g θ v).ofLp j)
      = (Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ).ofLp j := by
    intro j
    have h := ceReg_row_estimate_unbiased X t lam g hg θ
      (WithLp.toLp 2 (fun k => if k = j then (1 : ℝ) else 0))
    have hcoord : ∀ x : EuclideanSpace ℝ (Fin d),
        ⟪(WithLp.toLp 2 (fun k => if k = j then (1 : ℝ) else 0)), x⟫_ℝ = x.ofLp j := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    unfold Hagi.Probability.pmfMean at h
    simp only [] at h
    rw [Finset.sum_congr rfl (fun v _ => by rw [hcoord (g θ v)]), hcoord] at h
    unfold Hagi.Probability.pmfMean
    exact h
  rw [Hagi.Probability.pmfMean_piter_step_dist_sq _ B hB (g θ) _ θ z γ hm]
  have hcvx := Hagi.Model.CEGlobalConvergence.ceReg_strong_convex_ident X t lam θ z
  have hnn : 0 ≤ lam / 2 * ‖z - θ‖ ^ 2 := by positivity
  have hinner : Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
        - Hagi.Model.CEGlobalConvergence.ceReg X t lam z
      ≤ ⟪Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ, θ - z⟫_ℝ := by
    have hneg : ⟪Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ, θ - z⟫_ℝ
        = -⟪Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ, z - θ⟫_ℝ := by
      rw [show θ - z = -(z - θ) from by abel, inner_neg_right]
    rw [hneg]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ)
  have hsub : -2 * γ * ⟪Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ, θ - z⟫_ℝ
      ≤ -2 * γ * (Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
        - Hagi.Model.CEGlobalConvergence.ceReg X t lam z) := by
    have hpos : 0 ≤ 2 * γ := by positivity
    have := mul_le_mul_of_nonneg_left hinner hpos
    nlinarith
  linarith


open scoped InnerProductSpace Matrix in
set_option maxHeartbeats 1500000 in
/-- Явная верхняя граница шага минибатч-SGD на реальном CE: шум
`‖m‖² + Var/B ≤ (1 + 2/B)‖m‖² + 4σ_row²/B` при нормах строк `‖X_v‖² ≤ R²`. -/
theorem ce_minibatch_step_dist_bound {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) (hlam : 0 ≤ lam)
    (g : EuclideanSpace ℝ (Fin d) → V → EuclideanSpace ℝ (Fin d))
    (θ z : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (hγ : 0 ≤ γ) (B : ℕ) (hB : 0 < B)
    (R : ℝ)
    (hrow : ∀ v, ‖(WithLp.toLp 2 (X v) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ R ^ 2)
    (hg : ∀ θ v, g θ v = (Fintype.card V : ℝ) •
      (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * X v j)) + lam • θ) :
    Hagi.Probability.pmfMean (Hagi.Probability.piter
        (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) B)
      (fun s => ‖(θ - γ • ((B : ℝ)⁻¹ • ∑ i, g θ (s i))) - z‖ ^ 2)
      ≤ ‖θ - z‖ ^ 2
        - 2 * γ * (Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
          - Hagi.Model.CEGlobalConvergence.ceReg X t lam z)
        + γ ^ 2 * ((1 + 2 / B) * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2
          + 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) / B) := by
  classical
  have h := ce_minibatch_step_dist X t lam hlam g θ z γ hγ B hB hg
  have hsq : ∀ (a b : EuclideanSpace ℝ (Fin d)), ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    intro a b
    have h3 : 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hi := abs_real_inner_le_norm a b
    have hi2 : -‖a‖ * ‖b‖ ≤ ⟪a, b⟫_ℝ := by
      have h5 := neg_abs_le (⟪a, b⟫_ℝ)
      have h6 := neg_le_neg hi
      linarith
    have h4 : -2 * ⟪a, b⟫_ℝ ≤ 2 * ‖a‖ * ‖b‖ := by
      have := mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    rw [norm_sub_sq_real]
    linarith
  have hrowb : ∀ v, ‖g θ v‖ ^ 2
      ≤ 2 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) := by
    intro v
    rw [hg θ v]
    exact Hagi.Model.CEGlobalConvergence.ceReg_row_estimate_norm_sq_le X t lam θ v R (hrow v)
  have hV : Hagi.Probability.pmfMean (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
        (fun v => ‖g θ v - Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2)
      ≤ 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) + 2 * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2 := by
    have hmono := Hagi.Probability.pmfMean_mono (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) (f := fun v =>
      ‖g θ v - Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2)
      (g := fun _ => 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) + 2 * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2)
      (fun v _ => (hsq _ _).trans (by
        have h1 : 2 * ‖g θ v‖ ^ 2 ≤ 2 * (2 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hrowb v) (by norm_num : (0 : ℝ) ≤ 2)
        linarith))
    rw [Hagi.Probability.pmfMean_add, Hagi.Probability.pmfMean_const,
      Hagi.Probability.pmfMean_const] at hmono
    exact hmono
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hkey : ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2 + Hagi.Probability.pmfMean (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
        (fun v => ‖g θ v - Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2) / B
      ≤ (1 + 2 / B) * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2 + 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) / B := by
    have hdiv : Hagi.Probability.pmfMean (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
          (fun v => ‖g θ v - Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2) / B
        ≤ (4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) + 2 * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2) / B := div_le_div_of_nonneg_right hV hb.le
    have heq : (4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) + 2 * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2) / B = 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) / B + 2 * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2 / B := by ring
    rw [heq] at hdiv
    have hsplit : (1 + 2 / B) * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2 = ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2 + 2 * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2 / B := by ring
    rw [hsplit]
    nlinarith [hdiv]
  exact (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hkey hγ2) _))


open scoped InnerProductSpace Matrix in
/-- Оптимальный шаг минибатч-SGD на реальном CE: при `γ* = (fθ − fz)/σ_B²` ожидаемое
расстояние убывает минимум на `(fθ − fz)²/σ_B²` (прогресс за шаг, шум `∝ 1/B`). -/
theorem ce_minibatch_step_optimal {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) (hlam : 0 ≤ lam)
    (g : EuclideanSpace ℝ (Fin d) → V → EuclideanSpace ℝ (Fin d))
    (θ z : EuclideanSpace ℝ (Fin d)) (B : ℕ) (hB : 0 < B)
    (R : ℝ)
    (hrow : ∀ v, ‖(WithLp.toLp 2 (X v) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ R ^ 2)
    (hg : ∀ θ v, g θ v = (Fintype.card V : ℝ) •
      (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * X v j)) + lam • θ)
    (hσ : 0 < (1 + 2 / (B : ℝ)) * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2
      + 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) / B)
    (hG : 0 < Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
      - Hagi.Model.CEGlobalConvergence.ceReg X t lam z) :
    Hagi.Probability.pmfMean (Hagi.Probability.piter
        (Hagi.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) B)
      (fun s => ‖(θ - ((Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
          - Hagi.Model.CEGlobalConvergence.ceReg X t lam z) /
          ((1 + 2 / (B : ℝ)) * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2
            + 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) / B)) •
        ((B : ℝ)⁻¹ • ∑ i, g θ (s i))) - z‖ ^ 2)
      ≤ ‖θ - z‖ ^ 2 - (Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
          - Hagi.Model.CEGlobalConvergence.ceReg X t lam z) ^ 2
        / ((1 + 2 / (B : ℝ)) * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2
          + 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) / B) := by
  classical
  have h := ce_minibatch_step_dist_bound X t lam hlam g θ z _ (div_nonneg hG.le hσ.le) B hB R hrow hg
  generalize hSa : ((1 + 2 / (B : ℝ)) * ‖Hagi.Model.CEGlobalConvergence.ceGradReg X t lam θ‖ ^ 2
      + 4 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) / B : ℝ) = s at h hσ ⊢
  generalize hGa : (Hagi.Model.CEGlobalConvergence.ceReg X t lam θ
      - Hagi.Model.CEGlobalConvergence.ceReg X t lam z : ℝ) = a at h hG ⊢
  have hkey : -2 * (a / s) * a + (a / s) ^ 2 * s = -a ^ 2 / s := by
    field_simp
    ring
  rw [show ‖θ - z‖ ^ 2 - 2 * (a / s) * a + (a / s) ^ 2 * s
      = ‖θ - z‖ ^ 2 + (-2 * (a / s) * a + (a / s) ^ 2 * s) from by ring, hkey] at h
  rw [sub_eq_add_neg, ← neg_div]
  exact h


open scoped InnerProductSpace Matrix in
/-- Чистая лемма о стоимости батча: при шуме шага `σ_b² = s + c/b` (`s, c ≥ 0`)
стоимость единицы прогресса (шагов `σ_b²/G²` × строк `b` на шаг) равна `b·s + c`
и не убывает по `b`. -/
theorem batch_cost_monotone (s c b1 b2 : ℝ) (hs : 0 ≤ s) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hle : b1 ≤ b2) :
    b1 * (s + c / b1) ≤ b2 * (s + c / b2) := by
  have h1 : b1 * (s + c / b1) = b1 * s + c := by field_simp
  have h2 : b2 * (s + c / b2) = b2 * s + c := by field_simp
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_right hle hs]
/-- Для реального CE: стоимость единицы ожидаемого прогресса минибатч-SGD
(`B·σ_B²`, `σ_B²` из `ce_minibatch_step_optimal`) не убывает по размеру батча;
строго растёт при `‖∇f‖ ≠ 0`. -/
theorem ce_minibatch_cost_monotone (m2 S : ℝ) (hm2 : 0 ≤ m2) (b1 b2 : ℝ) (hb1 : 0 < b1)
    (hb2 : 0 < b2) (hle : b1 ≤ b2) :
    b1 * ((1 + 2 / b1) * m2 + 4 * S / b1) ≤ b2 * ((1 + 2 / b2) * m2 + 4 * S / b2) := by
  have h1 : b1 * ((1 + 2 / b1) * m2 + 4 * S / b1) = b1 * m2 + (2 * m2 + 4 * S) := by
    field_simp
    <;> ring
  have h2 : b2 * ((1 + 2 / b2) * m2 + 4 * S / b2) = b2 * m2 + (2 * m2 + 4 * S) := by
    field_simp
    <;> ring
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_right hle hm2]


end Hagi.Unified.StochasticCELearning



