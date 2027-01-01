/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Core.RoPEMoments

open Finset

namespace Hagi.Core

/-! ## DCRW-мост: квадратичное чтение `Re(z²)`, C₄ и диагональный транспорт

Крошечный алгебраический мост к архитектуре Dual-Coset Rotating Wave
(Desmos-формулы: `k = ±1` полярность и активная подрешётка, `c` — дуальные косеты
шага 2, `θ` — угол поворота, чтение `|Re(z²)|`):

* `reSq_pair`, `imSq_pair` — `Re(z²) = x²−y²`, `Im(z²) = 2xy` для пары `(x,y)`.
* `reSq_rotPair` — тождество `Re((z e^{iθ})²) = (x²−y²)cos 2θ − 2xy sin 2θ`
  (при θ = π/4 читается `|2xy|`, контраст осей становится билинейной корреляцией).
* `reSq_quarterRt` / `abs_reSq_quarterRt_iter` — C₄-инвариантность `|Re(z²)|`
  (`z ↦ iz`: значение не меняется) — шов «фигура ↔ фон» без скачка.
* `diagShift_rot_isometry` — композиция сдвига по перестановке косетов σ и
  поворотов `rotPair (θ i)` — точная ℓ²-изометрия.
-/

/-- `Re(z²)` в координатах пары `(x, y) = (Re z, Im z)`: `x² − y²`. -/
def reSqPair (z : ℝ × ℝ) : ℝ := z.1 ^ 2 - z.2 ^ 2

/-- `Im(z²) = 2xy`. -/
def imSqPair (z : ℝ × ℝ) : ℝ := 2 * z.1 * z.2

/-- Поворот пары на угол θ: умножение на `e^{iθ}` (`(x cosθ − y sinθ, x sinθ + y cosθ)`). -/
noncomputable def rotPair (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cos θ - z.2 * Real.sin θ, z.1 * Real.sin θ + z.2 * Real.cos θ)

/-- Поворот на четверть оборота (умножение на `i`): `(x, y) ↦ (−y, x)`. -/
def quarterRt (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, z.1)

/-- `rotPair (π/2)` — это четверть-поворот `quarterRt`. -/
lemma rotPair_pi_half (z : ℝ × ℝ) :
    rotPair (Real.pi / 2) z = quarterRt z := by
  simp [rotPair, quarterRt, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- **Тождество поворота квадратов**: `Re((z e^{iθ})²) = (x²−y²)·cos 2θ − 2xy·sin 2θ`. -/
theorem reSq_rotPair (θ : ℝ) (z : ℝ × ℝ) :
    reSqPair (rotPair θ z)
      = reSqPair z * Real.cos (2 * θ) - imSqPair z * Real.sin (2 * θ) := by
  have hc : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [show (2 : ℝ) * θ = θ + θ from by ring, Real.cos_add]
    ring
  have hs : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
    rw [show (2 : ℝ) * θ = θ + θ from by ring, Real.sin_add]
    ring
  rw [hc, hs]
  simp only [reSqPair, imSqPair, rotPair]
  ring

/-- Четверть-поворот **меняет знак** `Re(z²)`: `Re((iz)²) = −Re(z²)`. -/
theorem reSq_quarterRt_neg (z : ℝ × ℝ) : reSqPair (quarterRt z) = -reSqPair z := by
  simp [reSqPair, quarterRt]

/-- `|Re(z²)|` не меняется при четверть-повороте (шаг C₄). -/
theorem abs_reSq_quarterRt (z : ℝ × ℝ) :
    |reSqPair (quarterRt z)| = |reSqPair z| := by
  rw [reSq_quarterRt_neg, abs_neg]

/-- **C₄-инвариантность `|Re(z²)|`**: чтение модуля `Re(z²)` не меняется при
    повороте на кратные четверти оборота (шов активная фигура ↔ фон без скачка). -/
theorem abs_reSq_quarterRt_iter (m : ℕ) (z : ℝ × ℝ) :
    |reSqPair (quarterRt^[m] z)| = |reSqPair z| := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', abs_reSq_quarterRt, ih]

/-- Шаг четвёрки: `quarterRt^[4] = id`. -/
theorem quarterRt_pow_four (z : ℝ × ℝ) : quarterRt^[4] z = z := by
  simp [Function.iterate_succ_apply', quarterRt]



/-- Радиальная часть чтения Desmos: `F(z) = |z|² + ||Re(z²)| − 8| − 6`. -/
def dcrwField (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 2 + z.2 ^ 2 + |(|reSqPair z|) - 8| - 6

/-- `F` не меняется при четверть-повороте (норма и `|Re(z²)|` — C₄-инварианты). -/
theorem dcrwField_quarterRt (z : ℝ × ℝ) : dcrwField (quarterRt z) = dcrwField z := by
  simp only [dcrwField, reSqPair, quarterRt]
  rw [show ((-z.2) ^ 2 - z.1 ^ 2) = -(z.1 ^ 2 - z.2 ^ 2) from by ring, abs_neg]
  ring

/-- Чтение с полярностью `k ∈ {±1}`: `S(z, k) = k·F(z)` (в Desmos неравенство
    `|F|·k ≤ 4k`: `k = +1` — фигура, `k = −1` — инверсия фигура ↔ фон). -/
def dcrwRead (z : ℝ × ℝ) (k : ℝ) : ℝ := k * dcrwField z

/-- **Переворот полярности**: `S(iz, −k) + S(z, k) = 0` — смена знака `k` при
    четверть-повороте даёт точную инверсию «фигура ↔ фон» (нулевая величина). -/
theorem dcrwRead_polarity_flip (z : ℝ × ℝ) (k : ℝ) :
    dcrwRead (quarterRt z) (-k) + dcrwRead z k = 0 := by
  simp only [dcrwRead]
  rw [dcrwField_quarterRt]
  ring


/-- Тождественный поворот: `rotPair 0 = id`. -/
lemma rotPair_zero (z : ℝ × ℝ) : rotPair 0 z = z := by
  simp [rotPair]

/-- При `θ = π/4`: `Re((z e^{iπ/4})²) = −Im(z²) = −2xy` — контраст осей
    превращается в билинейную перекрёстную корреляцию. -/
theorem reSq_rotPair_pi_quarter (z : ℝ × ℝ) :
    reSqPair (rotPair (Real.pi / 4) z) = -imSqPair z := by
  rw [reSq_rotPair]
  have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring


/-- Композиция поворотов: `rotPair (θ+φ) = rotPair θ ∘ rotPair φ`. -/
theorem rotPair_add (θ φ : ℝ) (z : ℝ × ℝ) :
    rotPair (θ + φ) z = rotPair θ (rotPair φ z) := by
  simp only [rotPair, Real.cos_add, Real.sin_add]
  ext <;> ring

/-- Поворот коммутирует с четверть-поворотом. -/
theorem rotPair_quarterRt_comm (θ : ℝ) (z : ℝ × ℝ) :
    rotPair θ (quarterRt z) = quarterRt (rotPair θ z) := by
  simp only [rotPair, quarterRt]
  ext <;> ring

/-- Поворот на `θ + π/2` — это четверть-поворот после поворота на `θ`. -/
theorem rotPair_add_pi_half (θ : ℝ) (z : ℝ × ℝ) :
    rotPair (θ + Real.pi / 2) z = quarterRt (rotPair θ z) := by
  rw [rotPair_add, rotPair_pi_half, rotPair_quarterRt_comm]

/-- **`|Re(z²)|` π/2-периодичен по углу поворота** (C₄-симметрия чтения):
    `|Re((z e^{i(θ+π/2)})²)| = |Re((z e^{iθ})²)|`. -/
theorem abs_reSq_rotPair_period (θ : ℝ) (z : ℝ × ℝ) :
    |reSqPair (rotPair (θ + Real.pi / 2) z)| = |reSqPair (rotPair θ z)| := by
  rw [rotPair_add_pi_half, abs_reSq_quarterRt]

/-- **Чтение при `θ = π/4` — не C₄-копия чтения при `θ = 0`**: существует `z`
    (`z = (1, 0)`), где `|Re(z²)|` при `θ = 0` равно `1`, а при `θ = π/4` —
    `|−2xy| = 0`. Значит, поворот на 45° даёт содержательно другое чтение
    (контраст осей → билинейная корреляция), а не перемаркировку C₄. -/
theorem exists_pi_quarter_ne_pi_zero :
    ∃ z : ℝ × ℝ, |reSqPair (rotPair (Real.pi / 4) z)| ≠ |reSqPair z| := by
  refine ⟨(1, 0), ?_⟩
  rw [reSq_rotPair_pi_quarter]
  simp [imSqPair, reSqPair]

/-- Тождество `rotPair 0` и `rotPair (π/2)`: при `θ = 0` и `θ = π/2` чтение
    `|Re(z²)|` одно и то же (шов: переключение активного косета не видно). -/
theorem abs_reSq_rotPair_pi_half_eq (z : ℝ × ℝ) :
    |reSqPair (rotPair (Real.pi / 2) z)| = |reSqPair z| := by
  rw [rotPair_pi_half, abs_reSq_quarterRt]

variable {d : ℕ}

/-- **Изометрия диагонального транспорта**: сдвиг по перестановке косетов `σ`
    (`i ↦ σ i`) вместе с по-канальным поворотом `rotPair (θ i)` сохраняет
    `pairInner` — точная ℓ²-изометрия (вход для `RoPETransfer`-цепочки). -/
theorem diagShift_rot_isometry (θ : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
    (x : Fin d → ℝ × ℝ) :
    pairInner (fun i => rotPair (θ i) (x (σ i)))
      (fun i => rotPair (θ i) (x (σ i))) = pairInner x x := by
  unfold pairInner
  have hterm : ∀ i : Fin d,
      (rotPair (θ i) (x (σ i))).1 ^ 2 + (rotPair (θ i) (x (σ i))).2 ^ 2
        = (x (σ i)).1 ^ 2 + (x (σ i)).2 ^ 2 := by
    intro i
    have hc := Real.cos_sq_add_sin_sq (θ i)
    simp only [rotPair]
    nlinarith [hc]
  rw [Finset.sum_congr rfl (fun i _ => by simpa [pow_two] using hterm i)]
  exact Equiv.sum_comp σ (fun i => (x i).1 * (x i).1 + (x i).2 * (x i).2)


/-! ### Негрупповой кламп фазы (Desmos `median(0, 1, x)`)

Ограничение фазы `θ = median(0, 1, ·)` — тот самый негрупповой скаляр, без которого
групповая фаза (`U(1)`, `F₂`, `SU(2)`) не различает `"()"` и `")("`
(`DyckProductDecomposition.same_depth_diff_minPrefix`): у клампа есть порядок
(монотонность) и насыщение (необратимость) — свойств группы у него нет.
-/

/-- Кламп `median(0, 1, x) = max 0 (min 1 x)` — ограничение фазы в `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Кламп лежит в `[0, 1]`. -/
theorem clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- Кламп идемпотентен. -/
theorem clamp01_idem (x : ℝ) : clamp01 (clamp01 x) = clamp01 x := by
  have h0 : 0 ≤ clamp01 x := (clamp01_mem x).1
  have h1 : clamp01 x ≤ 1 := (clamp01_mem x).2
  have h2 : (min 1 (clamp01 x) : ℝ) = clamp01 x := min_eq_right h1
  change max 0 (min 1 (clamp01 x)) = clamp01 x
  rw [h2]
  exact max_eq_right h0

/-- Кламп — проекция на `[0, 1]`: неподвижные точки — ровно отрезок `[0, 1]`. -/
theorem clamp01_eq_self_iff (x : ℝ) : clamp01 x = x ↔ 0 ≤ x ∧ x ≤ 1 := by
  constructor
  · intro h
    rw [← h]
    exact clamp01_mem x
  · intro h
    change max 0 (min 1 x) = x
    rw [min_eq_right h.2, max_eq_right h.1]

/-- Кламп монотонен (порядок — свойство, которого у групповой фазы нет). -/
theorem clamp01_mono : Monotone clamp01 := by
  intro a b hab
  exact max_le_max (le_refl 0) (min_le_min (le_refl 1) hab)

/-- Кламп = 0 ровно на неположительных. -/
theorem clamp01_eq_zero_iff (x : ℝ) : clamp01 x = 0 ↔ x ≤ 0 := by
  constructor
  · intro h
    have hle : clamp01 x ≤ 0 := le_of_eq h
    have hmin : min 1 x ≤ 0 := (max_le_iff.mp hle).2
    rcases le_total x 1 with hx | hx
    · rwa [min_eq_right hx] at hmin
    · rw [min_eq_left hx] at hmin
      norm_num at hmin
  · intro h
    have h2 : (min 1 x : ℝ) = x := min_eq_right (le_trans h (by norm_num))
    change max 0 (min 1 x) = 0
    rw [h2]
    exact max_eq_left h

/-- Кламп = 1 ровно на `[1, ∞)`. -/
theorem clamp01_eq_one_iff (x : ℝ) : clamp01 x = 1 ↔ 1 ≤ x := by
  constructor
  · intro h
    have hge : (1 : ℝ) ≤ clamp01 x := le_of_eq h.symm
    have hmin : (1 : ℝ) ≤ min 1 x := by
      rcases le_max_iff.mp hge with h0 | h1
      · norm_num at h0
      · exact h1
    exact le_trans hmin (min_le_right _ _)
  · intro h
    change max 0 (min 1 x) = 1
    rw [min_eq_left h]
    exact max_eq_right (by norm_num)

/-- Кламп не инъективен (насыщение: `0` и `−1` клампятся в один `0`). -/
theorem clamp01_not_injective : ¬ Function.Injective clamp01 := by
  intro hinj
  have h : clamp01 0 = clamp01 (-1) := by
    rw [(clamp01_eq_zero_iff 0).mpr (by norm_num : (0:ℝ) ≤ 0),
      (clamp01_eq_zero_iff (-1)).mpr (by norm_num : (-1:ℝ) ≤ 0)]
  have := hinj h
  norm_num at this

/-- Кламп не аддитивен (не гомоморфизм: `clamp 0.6 + clamp 0.6 = 1.2 ≠ 1 = clamp 1.2`). -/
theorem clamp01_not_additive : clamp01 ((3/5 : ℝ) + 3/5) ≠ clamp01 (3/5) + clamp01 (3/5) := by
  have h1 : clamp01 (3/5) = 3/5 := (clamp01_eq_self_iff (3/5)).mpr ⟨by norm_num, by norm_num⟩
  rw [h1]
  have h2 : clamp01 ((3/5 : ℝ) + 3/5) = 1 := (clamp01_eq_one_iff _).mpr (by norm_num)
  rw [h2]
  norm_num


/-! ### Шов по фазе φ: углы косетов как клампы и C₄-неподвижные точки переключения

Абстракция Desmos-фазы: у активного косета `k ∈ {+1, −1}` угол `θ = k·(π/2)·θw`,
где `θw ∈ [0,1]` — окно вращения (`θw = clamp01(φ − сдвиг)`). На швах `φ ∈ {1/2, 5}`
обе фазы лежат в `{0, 1}` — это C₄-неподвижные точки: `|Re(z²)|` при `θw ∈ {0,1}`
не зависит от косета (`abs_reSq_rotUnits_zero/one`), поэтому смена ролей
«фигура ↔ фон» невидима для самого поля.
-/

/-- Обратный четверть-поворот (умножение на `−i`): `(x, y) ↦ (y, −x)`. -/
def quarterRtInv (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -z.1)

/-- `rotPair (−π/2)` — обратный четверть-поворот. -/
lemma rotPair_neg_pi_half (z : ℝ × ℝ) :
    rotPair (-(Real.pi / 2)) z = quarterRtInv z := by
  simp [rotPair, quarterRtInv]

/-- `|Re(z²)|` не меняется при повороте на `−π/2`. -/
lemma abs_reSq_rotPair_neg_pi_half (z : ℝ × ℝ) :
    |reSqPair (rotPair (-(Real.pi / 2)) z)| = |reSqPair z| := by
  rw [rotPair_neg_pi_half]
  simp only [reSqPair, quarterRtInv]
  rw [show (z.2 ^ 2 - (-z.1) ^ 2) = -(z.1 ^ 2 - z.2 ^ 2) from by ring, abs_neg]

/-- Угол активного косета `k ∈ {±1}`: `rotUnits k θ z = rotPair (k·(π/2)·θ) z` —
    в Desmos `θ = median(0,1, …)` (окно вращения), масштаб `π/2`. -/
noncomputable def rotUnits (k θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  rotPair (k * (Real.pi / 2) * θ) z

/-- При `θw = 0` окно вращения выключено: `rotUnits k 0 = id`. -/
lemma rotUnits_zero (k : ℝ) (z : ℝ × ℝ) : rotUnits k 0 z = z := by
  simp [rotUnits, rotPair_zero]

/-- **Шов при `θw = 1`**: для `k ∈ {±1}` `|Re(z²)|` совпадает с исходным —
    C₄-неподвижная точка (поворот на `±π/2` не меняет модуль). -/
lemma abs_reSq_rotUnits_one (k : ℝ) (hk : k = 1 ∨ k = -1) (z : ℝ × ℝ) :
    |reSqPair (rotUnits k 1 z)| = |reSqPair z| := by
  rcases hk with rfl | rfl
  · simp only [rotUnits]
    rw [show (1 : ℝ) * (Real.pi / 2) * 1 = Real.pi / 2 from by norm_num,
      rotPair_pi_half, abs_reSq_quarterRt]
  · simp only [rotUnits]
    rw [show (-1 : ℝ) * (Real.pi / 2) * 1 = -(Real.pi / 2) from by norm_num,
      abs_reSq_rotPair_neg_pi_half]

/-- Окно вращения косета `+1`: `θw = clamp01 (φ − 6)` (вращается только на `φ ∈ [6, 7]`). -/
noncomputable def phaseP (φ : ℝ) : ℝ := clamp01 (φ - 6)

/-- Окно вращения косета `−1`: `θw = clamp01 (φ − 2)` (вращается только на `φ ∈ [2, 3]`). -/
noncomputable def phaseM (φ : ℝ) : ℝ := clamp01 (φ - 2)

/-- **Шов `φ = 1/2`**: обе фазы в `0` (C₄-неподвижны). -/
theorem seam_half : phaseP (1 / 2) = 0 ∧ phaseM (1 / 2) = 0 := by
  constructor
  · unfold phaseP
    exact (clamp01_eq_zero_iff _).mpr (by norm_num)
  · unfold phaseM
    exact (clamp01_eq_zero_iff _).mpr (by norm_num)

/-- **Шов `φ = 5`**: `θ_+ = 0`, `θ_− = 1` — обе в C₄-неподвижных точках. -/
theorem seam_five : phaseP 5 = 0 ∧ phaseM 5 = 1 := by
  constructor
  · unfold phaseP
    exact (clamp01_eq_zero_iff _).mpr (by norm_num)
  · unfold phaseM
    exact (clamp01_eq_one_iff _).mpr (by norm_num)

/-- **Шов невидим для чтения**: в точках переключения (`φ = 1/2` и `φ = 5`) чтение
    `|Re(z²)|` у обоих косетов равно `|Re(z²)|` исходного `z` — смена ролей
    «фигура ↔ фон» не создаёт скачка поля. -/
theorem seam_readout_invisible (φ : ℝ) (hφ : φ = 1 / 2 ∨ φ = 5) (z : ℝ × ℝ) :
    |reSqPair (rotUnits 1 (phaseP φ) z)| = |reSqPair z| ∧
      |reSqPair (rotUnits (-1) (phaseM φ) z)| = |reSqPair z| := by
  rcases hφ with rfl | rfl
  · rw [(seam_half).1, (seam_half).2, rotUnits_zero, rotUnits_zero]
    exact ⟨rfl, rfl⟩
  · rw [(seam_five).1, (seam_five).2]
    exact ⟨by rw [rotUnits_zero], abs_reSq_rotUnits_one (-1) (Or.inr rfl) z⟩


/-! ### Коллапс чтения на C₄-орбите: знак — только `Z₂`, модуль — `C₄` (один класс)

Из Теста 2 (фиксированная частота `ω = π/2`): знаковое чтение `Re(z²)` различает
на орбите `z, iz, −z, −iz` только чётность (`m mod 2`, коллапс `Z₂`), а модуль
`|Re(z²)|` — вообще ничего (коллапс `C₄ → 1`, потолок ~1/4 по классам).
-/

/-- **Знаковое чтение `Re(z²)` на C₄-орбите меняет знак по чётности**:
    `Re((i^m z)²) = (−1)^m · Re(z²)`. -/
theorem reSq_quarterRt_iter_sign (m : ℕ) (z : ℝ × ℝ) :
    reSqPair (quarterRt^[m] z) = ((-1 : ℝ) ^ m) * reSqPair z := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', reSq_quarterRt_neg, ih, pow_succ]
    ring

/-- **Модульное чтение `|Re(z²)|` коллапсирует C₄-орбиту в один класс**: любая
    функция `h` от этого чтения C₄-инвариантна — различить 4 орбитальных класса
    одним `|Re(z²)|` невозможно (коллапс `C₄ → 1`). -/
theorem c4_collapse_readout (h : ℝ → Bool) (z : ℝ × ℝ) :
    ∀ m : ℕ, h |reSqPair (quarterRt^[m] z)| = h |reSqPair z| := by
  intro m
  rw [abs_reSq_quarterRt_iter]

/-- В точке коллапса `ω = π/2` знаковое и модульное чтение совпадают с исходным
    по модулю знака: `|reSq|` исходно, `reSq` — с множителем `(−1)^m`. -/
theorem c4_orbit_readout_summary (m : ℕ) (z : ℝ × ℝ) :
    |reSqPair (quarterRt^[m] z)| = |reSqPair z| ∧
      reSqPair (quarterRt^[m] z) = ((-1 : ℝ) ^ m) * reSqPair z :=
  ⟨abs_reSq_quarterRt_iter m z, reSq_quarterRt_iter_sign m z⟩

end Hagi.Core
