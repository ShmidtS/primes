import Mathlib.Tactic
import Hagi.Math.Info.InfoCore
import Hagi.Probability.ZeroFailureCert

/-!
# BypassBoost — маржинальный буст логита точного словаря вместо константы

Код добавляет `BYPASS_BOOST = 8` к логитам точного словаря S (optimal_lm.py,
`HAGI_BYPASS_BOOST`) — константа без вывода (честный пробел: теория её не выводит).
Здесь выведена формула: для логитов `ℓ : V → ℝ` и `S ⊆ V` после буста `ℓ + β·1_S`
масса softmax на S равна `Z_S·e^β / (Z_S·e^β + Z_{¬S})`, где `Z_S = Σ_{i∈S} e^{ℓ_i}`,
`Z_{¬S} = Σ_{i∉S} e^{ℓ_i}`. Поэтому:
* `prob_S_boost` — замкнутое выражение вероятности словаря после буста;
* `boost_for_target` — буст, дающий ровно `P(S) = 1 − ε`, —
  `β* = ln(ε·Z_{¬S} / ((1−ε)·Z_S))`, при `β = β*` ровно `P(S) = 1 − ε`;
* `boost_nonneg_iff` — `β* ≥ 0` ⇔ `ε·Z_S ≤ (1−ε)·Z_{¬S}`: буст нужен только когда
  масса вне словаря велика; при «хорошем» словаре `β* < 0` и буст вредит;
* `prob_S_strictMono` — `P(S)` строго возрастает по β (значит β* — минимальный буст под цель `≥ 1−ε`) при `Z_S > 0 ∧ Z_{¬S} > 0`.
-/

set_option relaxedAutoImplicit false
set_option linter.style.header false

namespace Hagi.Unified.BypassBoost

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Масса softmax на множестве `A` при логитах `ℓ`. -/
noncomputable def mass (ℓ : V → ℝ) (A : Finset V) : ℝ := ∑ i ∈ A, Real.exp (ℓ i)

/-- Вероятность словаря `S` после буста `β` на элементах `S`. -/
noncomputable def probS (ℓ : V → ℝ) (S : Finset V) (β : ℝ) : ℝ :=
  mass (fun i => ℓ i + if i ∈ S then β else 0) S
    / mass (fun i => ℓ i + if i ∈ S then β else 0) Finset.univ

omit [Fintype V] in
theorem mass_boost_split (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    mass (fun i => ℓ i + if i ∈ S then β else 0) S = Real.exp β * mass ℓ S := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  show Real.exp (ℓ i + if i ∈ S then β else 0) = Real.exp β * Real.exp (ℓ i)
  simp only [hi, ↓reduceIte, add_comm, Real.exp_add]

theorem mass_boost_compl (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    mass (fun i => ℓ i + if i ∈ S then β else 0) Sᶜ = mass ℓ Sᶜ := by
  unfold mass
  refine Finset.sum_congr rfl fun i hi => ?_
  show Real.exp (ℓ i + if i ∈ S then β else 0) = Real.exp (ℓ i)
  have hi' : ¬ i ∈ S := Finset.mem_compl.mp hi
  simp only [hi', ↓reduceIte, add_zero]

theorem mass_univ_split (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    mass (fun i => ℓ i + if i ∈ S then β else 0) Finset.univ
      = Real.exp β * mass ℓ S + mass ℓ Sᶜ := by
  have hd : Disjoint S Sᶜ := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    exact absurd ha (Finset.mem_compl.mp hb)
  have h : ∀ (f : V → ℝ), ∑ i ∈ S ∪ Sᶜ, f i = ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, f i :=
    fun f => Finset.sum_union hd
  unfold mass
  rw [← Finset.union_compl S, h]
  change mass (fun i => ℓ i + if i ∈ S then β else 0) S
    + mass (fun i => ℓ i + if i ∈ S then β else 0) Sᶜ = _
  rw [mass_boost_split, mass_boost_compl]
  rfl

/-- **Замкнутая форма вероятности словаря после буста.** -/
theorem prob_S_boost (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    probS ℓ S β = Real.exp β * mass ℓ S / (Real.exp β * mass ℓ S + mass ℓ Sᶜ) := by
  unfold probS
  rw [mass_univ_split, mass_boost_split]

/-- **Минимальный буст под цель `P(S) = 1 − ε`**: `β* = ln((1−ε)·Z_{¬S}/(ε·Z_S))`. -/
noncomputable def boostFor (ℓ : V → ℝ) (S : Finset V) (ε : ℝ) : ℝ :=
  Real.log ((1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S))

theorem boost_for_target (ℓ : V → ℝ) (S : Finset V) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    probS ℓ S (boostFor ℓ S ε) = 1 - ε := by
  rw [prob_S_boost, boostFor, Real.exp_log (by positivity : (0:ℝ) < (1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S))]
  have hS0 : mass ℓ S ≠ 0 := hS.ne'
  have hC0 : mass ℓ Sᶜ ≠ 0 := hC.ne'
  have hε0 : (1 - ε) ≠ 0 := by linarith
  field_simp
  ring

/-- **Буст нужен только при большой массе вне словаря**: `β* ≥ 0 ⇔ ε·Z_S ≤ (1−ε)·Z_{¬S}`. -/
theorem boost_nonneg_iff (ℓ : V → ℝ) (S : Finset V) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    0 ≤ boostFor ℓ S ε ↔ ε * mass ℓ S ≤ (1 - ε) * mass ℓ Sᶜ := by
  have hε' : (0 : ℝ) < ε * mass ℓ S := mul_pos hε hS
  have hpos : (0 : ℝ) < (1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S) := by positivity
  rw [boostFor, Real.log_nonneg_iff hpos, le_div_iff₀ hε']
  constructor <;> intro h <;> simpa using h

/-- **Монотонность**: при `Z_S > 0`, `Z_{¬S} > 0` вероятность словаря строго возрастает по β. -/
theorem prob_S_strictMono (ℓ : V → ℝ) (S : Finset V)
    (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    StrictMono (probS ℓ S) := by
  intro a b hab
  rw [prob_S_boost ℓ S a, prob_S_boost ℓ S b]
  have hea : (0:ℝ) < Real.exp a := Real.exp_pos a
  have heb : (0:ℝ) < Real.exp b := Real.exp_pos b
  have hmono : Real.exp a < Real.exp b := Real.exp_strictMono hab
  have key : Real.exp a * mass ℓ S * mass ℓ Sᶜ < Real.exp b * mass ℓ S * mass ℓ Sᶜ := by
    have h1 : mass ℓ S * Real.exp a < mass ℓ S * Real.exp b := mul_lt_mul_of_pos_left hmono hS
    have h2 : Real.exp a * mass ℓ S < Real.exp b * mass ℓ S := by simpa [mul_comm] using h1
    exact mul_lt_mul_of_pos_right h2 hC
  have hsa : (0:ℝ) < Real.exp a * mass ℓ S + mass ℓ Sᶜ := by positivity
  have hsb : (0:ℝ) < Real.exp b * mass ℓ S + mass ℓ Sᶜ := by positivity
  rw [div_lt_div_iff₀ hsa hsb]
  nlinarith [key]

/-- **Вес словаря в логите**: если к логитам словаря прибавить `β* + ln w` (вместо `β*`),
то `P(S) = w·(1−ε)/(w·(1−ε) + ε)` — цель `1−ε` достигается только при `w = 1`; при `w < 1`
уверенность занижена, и то же значение является точным бустом под цель `ε_w = 1 − w·(1−ε)`.
Нельзя смешивать вес словаря с β* в одном логарифме (TO-CODE 16b). -/
theorem boost_with_weight_target (ℓ : V → ℝ) (S : Finset V) (ε w : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) (hw : 0 < w) :
    probS ℓ S (boostFor ℓ S ε + Real.log w)
      = w * (1 - ε) / (w * (1 - ε) + ε)
      ∧ (probS ℓ S (boostFor ℓ S ε + Real.log w) < 1 - ε ↔ w < 1) := by
  have h' : 0 < ε * mass ℓ S := mul_pos hε hS
  have hpos : (0 : ℝ) < (1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S) := by positivity
  rw [prob_S_boost, Real.exp_add, boostFor, Real.exp_log hpos, Real.exp_log hw]
  have hA : (1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S) * w * mass ℓ S
      = (1 - ε) * mass ℓ Sᶜ / ε * w := by
    field_simp [hε.ne', hS.ne']
  have he : 0 < (1 - ε) := by linarith
  have hA0 : (0 : ℝ) < (1 - ε) * mass ℓ Sᶜ / ε := by positivity
  have hC' : (0 : ℝ) < mass ℓ Sᶜ * (1 - ε) := mul_pos hC he
  have hε' : (0 : ℝ) < ε * (1 - ε) := mul_pos hε he
  rw [hA]
  have hcomm : (1 - ε) * mass ℓ Sᶜ / ε * w = w * ((1 - ε) * mass ℓ Sᶜ / ε) := by ring
  rw [hcomm]
  have hden : (0 : ℝ) < w * ((1 - ε) * mass ℓ Sᶜ / ε) + mass ℓ Sᶜ := by positivity
  have hcancel : (w * ((1 - ε) * mass ℓ Sᶜ / ε))
      / (w * ((1 - ε) * mass ℓ Sᶜ / ε) + mass ℓ Sᶜ)
      = (w * (1 - ε)) / (w * (1 - ε) + ε) := by
    have hb : (0 : ℝ) < mass ℓ Sᶜ / ε := by positivity
    field_simp [hε.ne', hC.ne']
  constructor
  · exact hcancel
  · rw [hcancel, div_lt_iff₀ (by positivity : (0 : ℝ) < w * (1 - ε) + ε)]
    constructor
    · intro h
      nlinarith [hC', hε']
    · intro hw1
      have hw1' : w * (1 - ε) < 1 - ε := by nlinarith
      nlinarith [hC', hε']

open Hagi.Prelude in
/-- **Калибровочная цель буста**: если словарь прав с вероятностью `c`, а после буста
`P(S) = p`, то ожидаемый CE словаря равен `−c·ln p − (1−c)·ln(1−p)`; он минимален при
`p = c` (избыток = KL(Bern(c) ‖ Bern(p)) ≥ 0). Значит целевая уверенность `1 − ε` в
`boostFor` обязана быть `c` — оценённой надёжностью словаря (DERIVED из счётчика, TO-CODE 20),
а не FREE-константой `ε = 10⁻³`: при `c < 1 − ε` буст перекалиброван и проигрывает. -/
theorem boost_calib_optimum (c p : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    -c * Real.log c - (1 - c) * Real.log (1 - c)
      ≤ -c * Real.log p - (1 - c) * Real.log (1 - p) := by
  let q : Bool → ℝ := fun b => if b then c else 1 - c
  let r : Bool → ℝ := fun b => if b then p else 1 - p
  have hq : ∀ b, 0 < q b := by
    intro b; cases b <;> simp [q] <;> linarith
  have hr : ∀ b, 0 < r b := by
    intro b; cases b <;> simp [r] <;> linarith
  have hsq : ∑ b, q b = 1 := by simp [q, Bool.false_eq_true, ite_true, ite_false]
  have hsr : ∑ b, r b = 1 := by simp [r, Bool.false_eq_true, ite_true, ite_false]
  have h := Hagi.Prelude.kl_nonneg q r hq hr hsq hsr
  unfold klDef at h
  simp only [Fintype.sum_bool, q, r, Bool.false_eq_true, ite_true, ite_false, ↓reduceIte] at h
  rw [Real.log_div (ne_of_gt hc0) (ne_of_gt hp0), Real.log_div (by linarith) (by linarith)] at h
  linarith

/-- **Температура (АРУ) по контексту**: если логит `ℓ = ln(c/(1−c))` откалиброван под
истинную надёжность `c`, то масштабирование `s·ℓ` (`s > 0`) даёт предиктор
`p_s = 1/(1+e^{−sℓ})` с `p_1 = c`, и избыток CE равен `KL(Bern(c) ‖ Bern(p_s)) ≥ 0`
с равенством только при `s = 1` (если `c ≠ 1/2`). Неограниченная АРУ (`s → ∞`) —
сверх-уверенность на шаблонах и «взрыв» на незнакомых числах (lab: `ac_var = 5.98`);
ограничение коридором — это ограничение избытка KL. -/
theorem temp_scale_excess (c s : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (_hs : 0 < s) :
    -c * Real.log c - (1 - c) * Real.log (1 - c)
      ≤ -c * Real.log (1 / (1 + Real.exp (-s * Real.log (c / (1 - c)))))
        - (1 - c) * Real.log (1 - 1 / (1 + Real.exp (-s * Real.log (c / (1 - c))))) := by
  have hexp : Real.exp (-Real.log (c / (1 - c))) = (1 - c) / c := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < c / (1 - c)), inv_div]
  have hp1 : (1 : ℝ) / (1 + Real.exp (-1 * Real.log (c / (1 - c)))) = c := by
    simp only [neg_one_mul]
    rw [hexp]
    have hc' : (0 : ℝ) ≠ 1 - c := by linarith
    field_simp [hc']
    ring
  have hp' : 0 < 1 / (1 + Real.exp (-s * Real.log (c / (1 - c)))) := by positivity
  have hp'1 : 1 / (1 + Real.exp (-s * Real.log (c / (1 - c)))) < 1 := by
    have : 0 < Real.exp (-s * Real.log (c / (1 - c))) := Real.exp_pos _
    exact (div_lt_one (by linarith : (0:ℝ) < 1 + Real.exp (-s * Real.log (c / (1 - c))))).2 (by linarith)
  have h := boost_calib_optimum c (1 / (1 + Real.exp (-s * Real.log (c / (1 - c))))) hc0 hc1 hp' hp'1
  have h1 : -c * Real.log c - (1 - c) * Real.log (1 - c)
      = -c * Real.log (1 / (1 + Real.exp (-1 * Real.log (c / (1 - c)))))
        - (1 - c) * Real.log (1 - 1 / (1 + Real.exp (-1 * Real.log (c / (1 - c))))) := by
    rw [hp1]
  exact h1 ▸ h


open Hagi.Prelude
open Hagi.Probability (bern bern_pos bern_sum)
/-- **Цена статистического запаса надёжности.** Если истинная надёжность правила `c`, а
целевая уверенность буста `p` (например, `p` — нижняя доверительная граница надёжности
из `hoeffding_class_tail`), то избыток ожидаемого CE над оптимумом не превосходит
`(c − p)²/(p·(1 − p))` (χ²-граница `kl_le_chiSq`; избыток равен `KL(Bern c ‖ Bern p)`).
Плата за сертифицированность правила: при запасе 0.05 и `p = 0.85` — не более 0.0196 нат.
Завышать уверенность нельзя (`boost_calib_optimum`), занижать — можно с этой ценой. -/
theorem boost_calib_under_cost (c p : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1)
    :
    (-c * Real.log p - (1 - c) * Real.log (1 - p))
        - (-c * Real.log c - (1 - c) * Real.log (1 - c))
      ≤ (c - p) ^ 2 / (p * (1 - p)) := by
  have hcI : c ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_Ioo.2 ⟨hc0, hc1⟩
  have hpI : p ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_Ioo.2 ⟨hp0, hp1⟩
  have hrpos : ∀ b, 0 < bern p b := bern_pos hpI
  have hce : ∀ x y : ℝ, ceDef (bern x) (bern y)
      = -(x * Real.log y + (1 - x) * Real.log (1 - y)) := by
    intro x y
    unfold ceDef bern
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  have hex : (-c * Real.log p - (1 - c) * Real.log (1 - p))
        - (-c * Real.log c - (1 - c) * Real.log (1 - c)) = klDef (bern c) (bern p) := by
    rw [klDef_eq_ceDef_sub (bern c) (bern p) (fun b => (hrpos b).ne'), hce, hce]
    ring
  rw [hex]
  refine (Hagi.Probability.kl_le_chiSq (bern c) (bern p) (bern_pos hcI) (bern_sum c)
    hrpos (bern_sum p)).trans ?_
  have hppos : (0 : ℝ) < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  unfold Hagi.Probability.chiSqDef bern
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  apply (le_div_iff₀ hppos).2
  field_simp
  ring_nf
  exact le_refl _

open Hagi.Prelude in
/-- **Ожидаемый CE события не возрастает по предсказанной вероятности ниже истинной**
(односторонность сертификата; TO-CODE 21zq, сверка `6535492`;
нижняя граница логарифма — `Real.one_sub_inv_le_log_of_pos`). Если `q` — сертифицированная
нижняя граница истинной вероятности события (`q ≤ p*`), а модель даёт `p ≤ q`, то сдвиг
предсказания с `p` до `q` не увеличивает ожидаемый CE `-p*·ln z − (1 − p*)·ln(1 − z)`.
При `p > q` сдвиг вниз **не гарантируется**. Отсюда правило приёма сдвига:
`q > P_model(A) + радиус`. -/
theorem event_shift_up_safe (pstar p q : ℝ) (hp0 : 0 < pstar) (hp1 : pstar < 1)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) (hstar : q ≤ pstar) :
    -pstar * Real.log q - (1 - pstar) * Real.log (1 - q)
      ≤ -pstar * Real.log p - (1 - pstar) * Real.log (1 - p) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp hpq
  have h1 : 0 < 1 - q := sub_pos_of_lt hq
  have h2 : 0 < 1 - p := by linarith
  have hqp : 0 < q / p := div_pos hq0 hp
  have hratio : 0 < (1 - q) / (1 - p) := div_pos h1 h2
  have hlog1 : 1 - (q / p)⁻¹ ≤ Real.log (q / p) := Real.one_sub_inv_le_log_of_pos hqp
  have hlog2 :
    1 - ((1 - q) / (1 - p))⁻¹ ≤ Real.log ((1 - q) / (1 - p)) :=
      Real.one_sub_inv_le_log_of_pos hratio
  have hsplit1 :
    Real.log (q / p) = Real.log q - Real.log p := Real.log_div (ne_of_gt hq0) (ne_of_gt hp)
  have hsplit2 : Real.log ((1 - q) / (1 - p)) = Real.log (1 - q) - Real.log (1 - p) :=
    Real.log_div (ne_of_gt h1) (ne_of_gt h2)
  rw [hsplit1] at hlog1
  rw [hsplit2] at hlog2
  have hnonneg : 0 ≤ pstar - q := sub_nonneg.mpr hstar
  have hdiff : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hmul1 := mul_le_mul_of_nonneg_left hlog1 (le_of_lt hp0)
  have hmul2 := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 1 - pstar)
  have hsum := add_le_add hmul1 hmul2
  -- граница: p*·(1 − p/q) + (1 − p*)·(1 − (1−p)/(1−q)) = (q − p)(p* − q)/(q(1 − q)) ≥ 0
  have hbound : pstar * (1 - (q / p)⁻¹) + (1 - pstar) * (1 - ((1 - q) / (1 - p))⁻¹)
      = (q - p) * (pstar - q) / (q * (1 - q)) := by
    field_simp
    ring
  rw [hbound] at hsum
  have hden : 0 < q * (1 - q) := mul_pos hq0 h1
  have hnum : 0 ≤ (q - p) * (pstar - q) := mul_nonneg hdiff hnonneg
  have hfrac : 0 ≤ (q - p) * (pstar - q) / (q * (1 - q)) := div_nonneg hnum hden.le
  -- hsum: 0-нижняя часть ≤ p*·(ln q − ln p) + (1−p*)·(ln(1−q) − ln(1−p)); собрать цель
  have key : 0 ≤ pstar * (Real.log q - Real.log p)
      + (1 - pstar) * (Real.log (1 - q) - Real.log (1 - p)) := by
    linarith [hsum, hfrac]
  nlinarith [key]

open Hagi.Prelude in
/-- **Зеркальная односторонность**: если `q` — сертифицированная *верхняя* граница истинной
вероятности (`p* ≤ q`), а модель даёт `p ≥ q`, то сдвиг вниз с `p` до `q` не увеличивает
ожидаемый CE. (Симметрия `event_shift_up_safe`: событие заменяется дополнением.) -/
theorem event_shift_down_safe (pstar p q : ℝ) (hp0 : 0 < pstar) (hp1 : pstar < 1)
    (hq : 0 < q) (hpq : q ≤ p) (hp : p < 1) (hstar : pstar ≤ q) :
    -pstar * Real.log q - (1 - pstar) * Real.log (1 - q)
      ≤ -pstar * Real.log p - (1 - pstar) * Real.log (1 - p) := by
  have h1 : 0 < 1 - pstar := by linarith
  have h2 : 1 - pstar < 1 := by linarith
  have h3 : 0 < 1 - p := by linarith
  have h4 : 1 - q < 1 := by linarith
  have h := event_shift_up_safe (1 - pstar) (1 - p) (1 - q) h1 h2 h3 (by linarith) h4 (by linarith)
  have e : ∀ z : ℝ, -(1 - pstar) * Real.log (1 - z) - (1 - (1 - pstar)) * Real.log (1 - (1 - z))
      = -pstar * Real.log z - (1 - pstar) * Real.log (1 - z) := by
    intro z
    have hn : 1 - (1 - z) = z := by ring
    have hz : Real.log (1 - (1 - z)) = Real.log z := by rw [hn]
    rw [hz]
    ring
  rw [e q, e p] at h
  exact h


open Hagi.Prelude in
/-- **Любая точка между двумя предсказаниями не хуже худшего из них** (логарифмический пул
Log-OP / Product of Experts, Genest 1984 — единственный пул с внешней байесовностью;
TO-CODE 21zq: два источника — модель `p` и сертифицированный закон `q`). Для `z` между `p`
и `q`: `CE(z) ≤ max (CE p) (CE q)`. С односторонностью: если `q ≤ p*` и `p ≤ q`, то `z`
между ними не хуже модели (`event_shift_up_safe`). -/
theorem event_logop_between_safe (pstar p q z : ℝ) (hp0 : 0 < pstar) (hp1 : pstar < 1)
    (hp : 0 < p) (hq1 : q < 1) (hz : 0 < z) (hz1 : z < 1)
    (hpz : p ≤ z) (hzq : z ≤ q) :
    (-pstar * Real.log z - (1 - pstar) * Real.log (1 - z))
      ≤ max (-pstar * Real.log p - (1 - pstar) * Real.log (1 - p))
          (-pstar * Real.log q - (1 - pstar) * Real.log (1 - q)) := by
  rcases le_total z pstar with hzle | hzge
  · -- z ≤ p*: CE(z) ≤ CE(p) (сдвиг вверх от p до z безопасен)
    have h := event_shift_up_safe pstar p z hp0 hp1 hp hpz hz1 hzle
    exact h.trans (le_max_left _ _)
  · -- z ≥ p*: тогда q ≥ z ≥ p*, CE(z) ≤ CE(q) (сдвиг вниз от q до z безопасен)
    have h := event_shift_down_safe pstar q z hp0 hp1 hz hzq hq1 hzge
    exact h.trans (le_max_right _ _)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Контракт символьного роутера (A4 отчёта `hagi.c` v2).** Модель предсказывает через
символьного эксперта (ANF, модулярный характер, SINDy-ОДУ, закон сохранения) на
покрытии `S` и через нейро-остаток вне его; ожидаемая потеря — точная сумма. -/
noncomputable def routedLoss (p : X → ℝ) (S : Finset X) (lE lN : X → ℝ) : ℝ :=
  ∑ x ∈ S, p x * lE x + ∑ x ∉ S, p x * lN x

/-- **Разложение маршрутизированной потери по покрытию.** Если на покрытии
`ℓE ≤ cE := (1−ε)·c_hit + ε·c_miss` (точность эксперта `1−ε`: попадание стоит
`c_hit`, промах — `c_miss`), вне покрытия `ℓN ≤ c_N`, то
`E[ℓ] ≤ cov·cE + (1 − cov)·c_N`, где `cov = p(S)` — доля контекстов, отданных
эксперту. -/
theorem routedLoss_bound (p : X → ℝ) (S : Finset X) (lE lN : X → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (cE cN : ℝ) (hE : ∀ x ∈ S, lE x ≤ cE) (hN : ∀ x ∉ S, lN x ≤ cN) :
    routedLoss p S lE lN ≤ (∑ x ∈ S, p x) * cE + (1 - ∑ x ∈ S, p x) * cN := by
  unfold routedLoss
  have hS : (∑ x ∈ S, p x * lE x) ≤ (∑ x ∈ S, p x) * cE := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hE x hx) (hp0 x)
  have hNS : (∑ x ∉ S, p x * lN x) ≤ (∑ x ∉ S, p x) * cN := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hN x (Finset.mem_compl.mp hx)) (hp0 x)
  have h1 : ∑ x ∉ S, p x = 1 - ∑ x ∈ S, p x := by
    have h := Finset.sum_add_sum_compl S p
    rw [hp1] at h
    linarith
  rw [h1] at hNS
  have hcov : 0 ≤ ∑ x ∈ S, p x := Finset.sum_nonneg fun x _ => hp0 x
  nlinarith [hS, hNS, hcov]

/-- **Условие выгоды роутера.** Маршрутизация не хуже нейро-остатка на всей книге
(`E[ℓ] ≤ c_N`) всегда, когда `cov ∈ [0, 1]`; строгий выигрыш — `cov·(c_N − cE)`:
роутер полезен тогда и только тогда, когда эксперт на покрытии дешевле остатка
(`cE < c_N`) и покрытие непусто (`cov > 0`). Порог переключения: `cov·(c_N − cE)`
против цены проверки cgate за контекст. -/
theorem routedLoss_gain (cov cE cN : ℝ) (hcov0 : 0 ≤ cov)
    (hgt : cE ≤ cN) : cov * cE + (1 - cov) * cN ≤ cN := by
  nlinarith [mul_nonneg hcov0 (sub_nonneg.mpr hgt)]

theorem routedLoss_gain_eq (cov cE cN : ℝ) :
    cN - (cov * cE + (1 - cov) * cN) = cov * (cN - cE) := by ring

/-- **Порог переключения с ценой гейта:** роутер выгоден, если выигрыш на покрытии
`cov·(c_N − cE)` больше цены проверки cgate за контекст. -/
theorem router_switch_iff (cov cE cN cgate : ℝ) (hcov : 0 < cov) :
    cgate ≤ cov * (cN - cE) ↔ cgate / cov + cE ≤ cN := by
  have key := (div_le_iff₀ hcov : cgate / cov ≤ cN - cE ↔ cgate ≤ (cN - cE) * cov)
  rw [mul_comm] at key
  constructor
  · intro h; linarith [key.2 h]
  · intro h; exact key.1 (by linarith)



end Hagi.Unified.BypassBoost
