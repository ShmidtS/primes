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

end Hagi.Core
