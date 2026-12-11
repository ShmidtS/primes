import Mathlib.Tactic
import Hagi.Core.Hadamard

/-!
# Булева решётка Венна: 16 булевых функций двух переменных

Любая функция `Bool → Bool → Bool` есть маска Венна: выборка из
`Fin 4 → Bool`, индексированная атомом (активной конъюнкцией) её входа
(`.vennBool`, `.venn_universal`). Все 16 функций несут структуру решётки
четырёх атомов: гистограмма рангов `1-4-6-4-1` по числу активных атомов
(`.rank_histogram`), инволюция Де Моргана с маской-дополнением на ТЕХ ЖЕ
входах (`.de_morgan`, `.de_morgan_involution` — вариант с инвертированными
входами ЛОЖЕН: индекс атома инвертированных
входов равен `3 - k`, а не `k`)
и ровно 32 ОРИЕНТИРОВАННЫХ ребра покрытия Хассе (расстояние Хэмминга 1 И
строго возрастающий ранг, `.hasse_edges`; наивное неориентированное число
равно 64).

Всё здесь — уровня `decide` на носителе Bool. Реализация той же решётки на
ReLU-нейронах и её сертифицированно точная голова живут в
`Hagi.Model.Logic.VennHead`.

Дополнения: поправка роли `H₄` — отождествление маска ↔ таблица истинности
на четырёх атомах есть ТОЖДЕСТВО (`mask_truth_table_identity`), а матрица
Уолша–Адамара `vennWalsh` (матрица `Hagi.Core.sylvester` порядка четыре,
переиндексированная по атомам) есть преобразование спектра, обратное самому
себе с точностью до множителя четыре (`vennWalsh_sq`), причём
`(1/2) • vennWalshReal` ортонормальна — и блок нижней оценки CE для выбора
одного атома: softmax-вероятность любой маски под лог-линейной головой
одного атома ограничена одной восьмой (`qAtom_le`), поэтому средний CE не
меньше `log 8` для любой параметризации и маски (`singleAtomCE_floor`),
инфимум равен в точности `log 8` (`singleAtomCE_tight`), адверсариальный
худший случай не меньше `log 16` (`singleAtomCE_minimax`), а `sign(θ > 0)`
по-прежнему восстанавливает любую маску (`sign_recover`).
-/

namespace Hagi.Data.BoolVenn

/-- Индекс атома пары входов Bool (порядок: `tt,tt`=0, `tt,ff`=1, `ff,tt`=2,
`ff,ff`=3). -/
def atomIdx (a b : Bool) : Fin 4 :=
  if a then (if b then 0 else 1) else (if b then 2 else 3)

/-- Вычисление по Венну: маска — таблица истинности, вычисление — выборка по индексу
атома. -/
def vennBool (m : Fin 4 → Bool) (a b : Bool) : Bool := m (atomIdx a b)

/-- Универсальность: любая булева функция двух переменных ЕСТЬ маска Венна (16 функций
× 4 входа = 64 случая, на уровне конструкторов). -/
theorem venn_universal (f : Bool → Bool → Bool) :
    ∃ m : Fin 4 → Bool, ∀ a b, vennBool m a b = f a b := by
  refine ⟨![f true true, f true false, f false true, f false false], ?_⟩
  intro a b
  cases a <;> cases b <;> rfl

/-- Ранг маски: число активных атомов. -/
def maskRank (m : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter (fun k => m k)).card

/-- Гистограмма рангов `1-4-6-4-1`: биномиальные количества `C(4,r)` шестнадцати масок
по рангу (перечислены все 16 масок). -/
theorem rank_histogram (r : Fin 5) :
    (Finset.univ.filter (fun m : Fin 4 → Bool => maskRank m = (r : ℕ))).card
      = ![1, 4, 6, 4, 1] r := by
  fin_cases r <;> decide

/-- Дополнение маски (инвертировать каждый атом). -/
def mcomp (m : Fin 4 → Bool) : Fin 4 → Bool := fun k => !m k

/-- Де Морган: дополнение маски отрицает функцию на ТЕХ ЖЕ входах (инволюция решётки;
НЕ вариант с инвертированными входами, он ложен — индекс атома инвертированных входов
равен `3 - k`). -/
theorem de_morgan :
    ∀ (m : Fin 4 → Bool) (a b : Bool),
      vennBool (mcomp m) a b = !(vennBool m a b) := by
  decide

/-- Инволюция Де Моргана: двойное дополнение — тождество. -/
theorem de_morgan_involution :
    ∀ m : Fin 4 → Bool, mcomp (mcomp m) = m := by
  decide

/-- Расстояние Хэмминга между масками. -/
def hamming (m m' : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter (fun k => m k ≠ m' k)).card

/-- Ровно 32 ребра покрытия Хассе: упорядоченные пары масок на расстоянии Хэмминга 1
со строго возрастающим рангом (ориентация существенна — неориентированное число пар на
расстоянии 1 равно 64). -/
theorem hasse_edges :
    (Finset.univ.filter (fun p : (Fin 4 → Bool) × (Fin 4 → Bool) =>
      hamming p.1 p.2 = 1 ∧ maskRank p.1 < maskRank p.2)).card
      = 32 := by
  decide

/-! ## поправка роли `H₄` (тождество против преобразования спектра) -/

open Hagi.Core
open scoped Matrix

/-- Разложение индекса атома по битам (порядок согласован с `atomIdx`). -/
def atomBits (k : Fin 4) : Fin 2 → ZMod 2 :=
  fun i => if i = 0 then ((k.val % 2 : ℕ) : ZMod 2)
    else ((k.val / 2 : ℕ) : ZMod 2)

/-- Пара входов индекса атома (обратное к `atomIdx`). -/
def atomBools : Fin 4 → Bool × Bool :=
  ![(true, true), (true, false), (false, true), (false, false)]

theorem atomIdx_atomBools (k : Fin 4) :
    atomIdx (atomBools k).1 (atomBools k).2 = k := by
  fin_cases k <;> decide

/-- Отождествление маска ↔ таблица истинности на четырёх атомах есть ТОЖДЕСТВО: чтение
маски как таблицы истинности по её собственным атомам возвращает маску (роль `I₄` —
матрица Адамара НЕ есть это отображение, она есть преобразование спектра `vennWalsh`
ниже). -/
theorem mask_truth_table_identity (m : Fin 4 → Bool) :
    (fun k => vennBool m (atomBools k).1 (atomBools k).2) = m := by
  funext k
  simp only [vennBool, atomIdx_atomBools]

/-- Матрица Уолша–Адамара на атомах Венна: `H₄`, индексированная индексом атома, то
есть матрица `Hagi.Core.sylvester` порядка четыре, прочитанная через `atomBits`
(характер `chi2` скалярного произведения битов атомов). Это преобразование таблица
истинности ↔ характерный спектр, а НЕ отождествление маска ↔ таблица истинности (то —
тождество выше). -/
def vennWalsh : Matrix (Fin 4) (Fin 4) ℤ :=
  fun k l => chi2 (∑ i, atomBits k i * atomBits l i)

theorem vennWalsh_symm : vennWalshᵀ = vennWalsh := by
  ext k l
  simp only [Matrix.transpose_apply, vennWalsh]
  exact congrArg chi2
    (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- Обращение преобразования спектра: `H₄ * H₄ = 4 • 1` — преобразование Уолша на
четырёх атомах обратно самому себе с точностью до множителя четыре (удвоенная
ортонормальная матрица `(1/2) • vennWalshReal`). -/
theorem vennWalsh_sq : vennWalsh * vennWalsh = 4 • 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;> decide

/-- `H₄ * H₄ᵀ = 4 • 1` — экземпляр `Hagi.Core.sylvester_mul_transpose` на индексе
атома. -/
theorem vennWalsh_mul_transpose : vennWalsh * vennWalshᵀ = 4 • 1 := by
  rw [vennWalsh_symm]; exact vennWalsh_sq

/-- Вещественный вариант матрицы Адамара атомов. -/
def vennWalshReal : Matrix (Fin 4) (Fin 4) ℝ :=
  vennWalsh.map (algebraMap ℤ ℝ)

theorem vennWalshReal_mul_transpose :
    vennWalshReal * vennWalshRealᵀ = ((4 : ℝ) • 1) := by
  have h1 : vennWalshReal * vennWalshRealᵀ
      = (vennWalsh * vennWalshᵀ).map (algebraMap ℤ ℝ) := by
    rw [vennWalshReal, ← Matrix.transpose_map, ← Matrix.map_mul]
  rw [h1, vennWalsh_mul_transpose]
  ext k l
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

/-- `H₄ / 2` ортонормальна (Core `smul_orthonormal`
при `c = 1/2`, `c * c * 4 = 1`) —
экземпляр `Hagi.Core.hadamardOrthonormal_mul_transpose` на индексе атома. -/
theorem vennWalshOrthonormal :
    ((1 / 2 : ℝ) • vennWalshReal) * ((1 / 2 : ℝ) • vennWalshReal)ᵀ = 1 := by
  exact smul_orthonormal vennWalshReal_mul_transpose (by norm_num)

/-! ## Нижняя оценка CE 16 классов на батчах одного атома

Лог-линейная голова выбора из
`Hagi.Contracts.LogicChoiceCert` на входе с одним атомом
`b` (горяч только атом `b`) оценивает маску-кандидат `m'` логитом `θ b * m'(b)` — по
одному параметру на атом. Утверждения ниже относятся ровно к этой голове;
неограниченные предикторы не покрываются. -/

/-- Значение `{0,1}` элемента маски. -/
def vennBit (m : Fin 4 → Bool) (j : Fin 4) : ℝ := if m j then 1 else 0

/-- Тождество знаменателя: 16 логитов масок `θ b * m'(b)` распадаются на восемь масок
с горячим атомом и восемь с холодным. -/
theorem sum_exp_vennBit (θ : Fin 4 → ℝ) (b : Fin 4) :
    ∑ m' : Fin 4 → Bool, Real.exp (θ b * vennBit m' b)
      = 8 * Real.exp (θ b) + 8 := by
  classical
  have hcardT : (Finset.univ.filter
      (fun m' : Fin 4 → Bool => m' b = true)).card = 8 := by
    fin_cases b <;> decide
  have hcardF : (Finset.univ.filter
      (fun m' : Fin 4 → Bool => ¬m' b = true)).card = 8 := by
    fin_cases b <;> decide
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin 4 → Bool))
    (fun m' : Fin 4 → Bool => m' b = true)
    (fun m' => Real.exp (θ b * vennBit m' b))
  rw [← hsplit]
  have h1 : ∀ m' ∈ Finset.univ.filter
      (fun m' : Fin 4 → Bool => m' b = true),
      Real.exp (θ b * vennBit m' b) = Real.exp (θ b) := by
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    simp only [vennBit, hm'.2, ite_true, mul_one]
  have h2 : ∀ m' ∈ Finset.univ.filter
      (fun m' : Fin 4 → Bool => ¬m' b = true),
      Real.exp (θ b * vennBit m' b) = 1 := by
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    rw [vennBit, ite_eq_right hm'.2, mul_zero]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_const, Finset.sum_const, hcardT, hcardF]
  norm_num

/-- Softmax-вероятность маски `m` на входе с одним атомом `b` под лог-линейной головой
выбора с параметром атома `θ b`. -/
noncomputable def qAtom (θ : Fin 4 → ℝ) (b : Fin 4) (m : Fin 4 → Bool) : ℝ :=
  Real.exp (θ b * vennBit m b) / (8 * Real.exp (θ b) + 8)

/-- Мост: `qAtom` в точности равна softmax логитов масок на входе с одним атомом
(тождество знаменателя `sum_exp_vennBit`). -/
theorem qAtom_smul_denom (θ : Fin 4 → ℝ) (b : Fin 4) (m : Fin 4 → Bool) :
    qAtom θ b m * ∑ m' : Fin 4 → Bool, Real.exp (θ b * vennBit m' b)
      = Real.exp (θ b * vennBit m b) := by
  rw [qAtom, sum_exp_vennBit]
  field_simp

theorem qAtom_pos (θ : Fin 4 → ℝ) (b : Fin 4) (m : Fin 4 → Bool) :
    0 < qAtom θ b m := by
  unfold qAtom
  positivity

/-- Потолок: правильный класс никогда не превышает `1/8` — восемь масок, разделяющих
его сторону атома, имеют одинаковый логит, поэтому в лучшем случае softmax делит массу
этой стороны на семь частей против него. -/
theorem qAtom_le (θ : Fin 4 → ℝ) (b : Fin 4) (m : Fin 4 → Bool) :
    qAtom θ b m ≤ 1 / 8 := by
  have hden : (0 : ℝ) < 8 * Real.exp (θ b) + 8 := by positivity
  have hprod : (1 : ℝ) / 8 * (8 * Real.exp (θ b) + 8)
      = Real.exp (θ b) + 1 := by field_simp
  rw [qAtom, div_le_iff₀ hden, hprod]
  by_cases hm : m b
  · rw [vennBit, ite_eq_left hm, mul_one]
    linarith
  · rw [vennBit, ite_eq_right hm, mul_zero, Real.exp_zero]
    nlinarith [Real.exp_pos (θ b)]

/-- Средний choice-CE одного атома для маски `m` под лог-линейной головой (CE 16
классов для батча из четырёх входов с одним атомом, по одному на атом, все размечены
маской `m`). -/
noncomputable def singleAtomCE (m : Fin 4 → Bool) (θ : Fin 4 → ℝ) : ℝ :=
  -(1 / 4) * ∑ b, Real.log (qAtom θ b m)

/-- Оценка снизу на пример: каждый пример с одним атомом уже сам по себе платит
`log 8`. -/
theorem singleAtomCE_example_floor (θ : Fin 4 → ℝ) (b : Fin 4)
    (m : Fin 4 → Bool) :
    Real.log 8 ≤ -Real.log (qAtom θ b m) := by
  have h1 : Real.log (qAtom θ b m) ≤ Real.log (1 / 8) :=
    Real.log_le_log (qAtom_pos θ b m) (qAtom_le θ b m)
  have h2 : Real.log (1 / 8) = -Real.log 8 := by
    rw [one_div, Real.log_inv]
  linarith

/-- Оценка снизу, проверенная поточечно (сильнее худшего случая): для КАЖДОЙ
параметризации и КАЖДОЙ маски средний CE одного атома не меньше `log 8` — потолок
вероятности `qAtom_le` не оставляет лазейки. -/
theorem singleAtomCE_floor (m : Fin 4 → Bool) (θ : Fin 4 → ℝ) :
    Real.log 8 ≤ singleAtomCE m θ := by
  have h : ∑ b, Real.log (qAtom θ b m) ≤ 4 * Real.log (1 / 8) := by
    have h1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) =>
      Real.log_le_log (qAtom_pos θ b m) (qAtom_le θ b m))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    norm_num at h1
    exact h1
  have hlog8 : Real.log (1 / 8) = -Real.log 8 := by
    rw [one_div, Real.log_inv]
  rw [hlog8] at h
  unfold singleAtomCE
  linarith

/-- Адверсариальная маска: холодна ровно там, где параметр горяч. -/
noncomputable def worstMask (θ : Fin 4 → ℝ) : Fin 4 → Bool :=
  fun b => θ b ≤ 0

theorem vennBit_worstMask (θ : Fin 4 → ℝ) (b : Fin 4) :
    vennBit (worstMask θ) b = if θ b ≤ 0 then 1 else 0 := by
  unfold worstMask vennBit
  by_cases hb : θ b ≤ 0 <;> simp [hb]

theorem qAtom_worst_le (θ : Fin 4 → ℝ) (b : Fin 4) :
    qAtom θ b (worstMask θ) ≤ 1 / 16 := by
  have hden : (0 : ℝ) < 8 * Real.exp (θ b) + 8 := by positivity
  have hprod : (1 : ℝ) / 16 * (8 * Real.exp (θ b) + 8)
      = Real.exp (θ b) / 2 + 1 / 2 := by
    field_simp
    norm_num
  rw [qAtom, vennBit_worstMask, div_le_iff₀ hden, hprod]
  by_cases hb : θ b ≤ 0
  · rw [ite_eq_left hb, mul_one]
    have h1 : Real.exp (θ b) ≤ 1 := by
      have := Real.exp_le_exp.2 hb
      simpa using this
    linarith
  · rw [ite_eq_right hb, mul_zero, Real.exp_zero]
    have h1 : (1 : ℝ) ≤ Real.exp (θ b) := by
      have := Real.exp_le_exp.2 (by linarith : (0 : ℝ) ≤ θ b)
      simpa using this
    linarith

/-- Против адверсариальной маски (холодная
сторона каждого параметра) лог-линейная
голова платит не меньше `log 16` при любой параметризации — `log 8` есть
неснижаемый пол для отдельной маски (без адверсария) `singleAtomCE_floor`, а НЕ
значение минимакса; минимакс достигается на равномерной параметризации и равен
`log 16`. -/
theorem singleAtomCE_minimax (θ : Fin 4 → ℝ) :
    Real.log 16 ≤ singleAtomCE (worstMask θ) θ := by
  have h : ∑ b, Real.log (qAtom θ b (worstMask θ))
      ≤ 4 * Real.log (1 / 16) := by
    have h1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) =>
      Real.log_le_log (qAtom_pos θ b _) (qAtom_worst_le θ b))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    norm_num at h1
    exact h1
  have hlog16 : Real.log (1 / 16) = -Real.log 16 := by
    rw [one_div, Real.log_inv]
  rw [hlog16] at h
  unfold singleAtomCE
  linarith

/-- Согласованные параметры: горяч ровно там, где маска истинна. -/
def thetaAlign (m : Fin 4 → Bool) (t : ℝ) : Fin 4 → ℝ :=
  fun b => if m b then t else -t

theorem qAtom_align (m : Fin 4 → Bool) {t : ℝ} (_ht : 0 < t) (b : Fin 4) :
    qAtom (thetaAlign m t) b m = 1 / (8 * (1 + Real.exp (-t))) := by
  have et : (0 : ℝ) < Real.exp t := Real.exp_pos t
  have he : Real.exp (-t) = (Real.exp t)⁻¹ := by rw [Real.exp_neg]
  rw [qAtom, vennBit]
  by_cases hm : m b
  · rw [ite_eq_left hm, thetaAlign, ite_eq_left hm, mul_one, he]
    field_simp
  · rw [ite_eq_right hm, thetaAlign, ite_eq_right hm, mul_zero, Real.exp_zero, he]
    field_simp
    ring

/-- Точная замкнутая форма на согласованной параметризации: CE ровно на
`log(1 + e^{-t})` выше пола. -/
theorem singleAtomCE_align (m : Fin 4 → Bool) {t : ℝ} (ht : 0 < t) :
    singleAtomCE m (thetaAlign m t)
      = Real.log 8 + Real.log (1 + Real.exp (-t)) := by
  have key : ∀ b : Fin 4, Real.log (qAtom (thetaAlign m t) b m)
      = -(Real.log 8 + Real.log (1 + Real.exp (-t))) := by
    intro b
    rw [qAtom_align m ht b,
      Real.log_div (by norm_num) (by positivity), Real.log_one,
      ← Real.log_mul (by norm_num) (by positivity)]
    ring
  rw [singleAtomCE, Finset.sum_congr rfl (fun b _ => key b),
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

/-- Точность: пол `log 8` для отдельной маски — инфимум — для любого `ε > 0` некоторая
параметризация лучше `log 8 + ε` (согласованная замкнутая форма `singleAtomCE_align`
стремится к полу). -/
theorem singleAtomCE_tight (m : Fin 4 → Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ θ : Fin 4 → ℝ, singleAtomCE m θ < Real.log 8 + ε := by
  by_cases h1 : ε < 1
  · have h2e : (0 : ℝ) < 2 / ε := by positivity
    have hlt : 1 < 2 / ε := by
      rw [lt_div_iff₀ hε, one_mul]
      linarith
    refine ⟨thetaAlign m (Real.log (2 / ε)), ?_⟩
    have ht : 0 < Real.log (2 / ε) := Real.log_pos hlt
    rw [singleAtomCE_align m ht]
    have hexp : Real.exp (-(Real.log (2 / ε))) = ε / 2 := by
      rw [Real.exp_neg, Real.exp_log h2e, inv_div]
    rw [hexp]
    have h2 : Real.log (1 + ε / 2) ≤ Real.log (1 + ε) :=
      Real.log_le_log (by linarith : (0 : ℝ) < 1 + ε / 2)
        (by linarith : (1 : ℝ) + ε / 2 ≤ 1 + ε)
    have h3 : Real.log (1 + ε) < ε := by
      have := Real.log_lt_sub_one_of_pos
        (by linarith : (0 : ℝ) < 1 + ε) (by linarith : (1 : ℝ) + ε ≠ 1)
      linarith
    linarith
  · refine ⟨thetaAlign m (Real.log 2), ?_⟩
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [singleAtomCE_align m ht]
    have hexp : Real.exp (-(Real.log 2)) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      norm_num
    rw [hexp]
    have h3 : Real.log (1 + 1 / 2) < 1 / 2 := by
      have := Real.log_lt_sub_one_of_pos
        (by norm_num : (0 : ℝ) < 1 + 1 / 2)
        (by norm_num : (1 : ℝ) + 1 / 2 ≠ 1)
      linarith
    linarith

/-- Знаковое декодирование параметризации. -/
noncomputable def signDecode (θ : Fin 4 → ℝ) : Fin 4 → Bool :=
  fun b => 0 < θ b

/-- Несмотря на пол CE `singleAtomCE_floor`, `sign(θ > 0)` восстанавливает все
шестнадцать масок на согласованной параметризации — точное восстановление 16/16 при
CE, застрявшем на уровне не ниже `log 8`. -/
theorem sign_recover (m : Fin 4 → Bool) {t : ℝ} (ht : 0 < t) :
    signDecode (thetaAlign m t) = m := by
  funext b
  by_cases hm : m b
  · have hb : signDecode (thetaAlign m t) b = true := by
      simp only [signDecode, thetaAlign, hm, ite_true]
      exact decide_eq_true (by linarith)
    rw [hb, hm]
  · have hm' : m b = false := by simp [hm]
    have hb : signDecode (thetaAlign m t) b = false := by
      rw [signDecode, thetaAlign, hm']
      rw [ite_eq_right (by simp)]
      exact decide_eq_false (by linarith)
    rw [hb, hm']

end Hagi.Data.BoolVenn
