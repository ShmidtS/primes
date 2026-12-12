/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Model.LawSpace

set_option linter.style.header false

/-!
# 2-адическая инверсия: семейство законов `y = a·z + b (mod 2ⁿ)`

Наблюдение даёт сравнение `a·d ≡ c (mod 2ⁿ)`, `d = z − z₀`. Число совместных
законов — размер слоя умножения на `d`. Если `d` нечётно — решение одно;
если `d = 2ᵏ·u` — решений `2ᵏ` (при условии разрешимости). Запрос в точке с
нечётным `d` (например `z₀ + 1`) выделяет ровно один закон: так большое
семейство неоднозначных законов превращается в один активным наблюдением.

* `two_adic_dvd_iff` — `2ⁿ ∣ a·2ᵏ ↔ 2ⁿ⁻ᵏ ∣ a`.
* `two_adic_kernel_card` — ядро умножения на `2ᵏ` в `ZMod (2ⁿ)` имеет `2ᵏ` элементов.
* `two_adic_fiber_card` — слой `a·2ᵏ = c` (если непуст) имеет `2ᵏ` элементов.
* `two_adic_unit_unique` — при `k = 0` (нечётный шаг) закон ровно один.
* `two_adic_fiber_card_unit` — слой с шагом `2ᵏ·u` (u обратимо) имеет ту же мощность.
* `two_adic_fiber_nonempty_iff` — разрешимость ↔ `c` делится на `2ᵏ`.
* `active_query_collapses` — наблюдение с нечётным шагом выделяет один закон.
-/

namespace Hagi.Model

/-- `2ⁿ ∣ a·2ᵏ ↔ 2ⁿ⁻ᵏ ∣ a`. -/
theorem two_adic_dvd_iff (n k a : ℕ) (hk : k ≤ n) :
    2 ^ n ∣ a * 2 ^ k ↔ 2 ^ (n - k) ∣ a := by
  have h2n : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; exact (Nat.sub_add_cancel hk).symm
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  constructor
  · intro hd
    rcases hd with ⟨t, ht⟩
    have h : a * 2 ^ k = (2 ^ (n - k) * t) * 2 ^ k := by rw [ht, h2n]; ring
    refine ⟨t, Nat.eq_of_mul_eq_mul_left hpow ?_⟩
    calc 2 ^ k * a = a * 2 ^ k := Nat.mul_comm _ _
      _ = 2 ^ (n - k) * t * 2 ^ k := h
      _ = 2 ^ k * (2 ^ (n - k) * t) := Nat.mul_comm (2 ^ (n - k) * t) (2 ^ k)
  · intro hd
    rcases hd with ⟨t, ht⟩
    exact ⟨t, by rw [ht, h2n]; ring⟩

/-- Множество решений `a·2ᵏ = c` в `ZMod (2ⁿ)`. -/
def twoAdicFiber (n k : ℕ) (c : ZMod (2 ^ n)) : Finset (ZMod (2 ^ n)) :=
  Finset.univ.filter (fun a => a * (2 ^ k : ZMod (2 ^ n)) = c)

/-- `a · 2ᵏ` в `ZMod (2ⁿ)` — это `a.val · 2ᵏ`, приведённое по модулю. -/
theorem zmod_mul_two_pow (n k : ℕ) (a : ZMod (2 ^ n)) :
    a * (2 ^ k : ZMod (2 ^ n)) = ((a.val * 2 ^ k : ℕ) : ZMod (2 ^ n)) := by
  have hv : ((a.val : ℕ) : ZMod (2 ^ n)) = a := by simp [ZMod.natCast_val, ZMod.cast_id]
  push_cast
  rw [← hv, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (n := 2 ^ n) a)]

/-- Ядро: `a·2ᵏ = 0` — в точности кратные `2ⁿ⁻ᵏ`. -/
theorem mem_twoAdicKernel_iff (n k : ℕ) (hk : k ≤ n) (a : ZMod (2 ^ n)) :
    a ∈ twoAdicFiber n k 0 ↔ 2 ^ (n - k) ∣ a.val := by
  simp only [twoAdicFiber, Finset.mem_filter, Finset.mem_univ, true_and,
    zmod_mul_two_pow, ZMod.natCast_eq_zero_iff, two_adic_dvd_iff n k a.val hk]

/-- **Ядро умножения на `2ᵏ` имеет `2ᵏ` элементов.** -/
theorem two_adic_kernel_card (n k : ℕ) (hk : k ≤ n) :
    (twoAdicFiber n k 0).card = 2 ^ k := by
  classical
  have hlt : ∀ j ∈ Finset.range (2 ^ k), j * 2 ^ (n - k) < 2 ^ n := by
    intro j hj
    have hj' : j < 2 ^ k := Finset.mem_range.1 hj
    calc j * 2 ^ (n - k) < 2 ^ k * 2 ^ (n - k) :=
          Nat.mul_lt_mul_of_pos_right hj' (Nat.two_pow_pos _)
      _ = 2 ^ ((n - k) + k) := by rw [Nat.mul_comm]; exact (Nat.pow_add 2 (n - k) k).symm
      _ = 2 ^ n := by rw [Nat.sub_add_cancel hk]
  calc (twoAdicFiber n k 0).card = (Finset.range (2 ^ k)).card :=
        (Finset.card_bij
          (i := fun j _ => ((j * 2 ^ (n - k) : ℕ) : ZMod (2 ^ n)))
          (s := Finset.range (2 ^ k)) (t := twoAdicFiber n k 0)) ?_ ?_ ?_ |>.symm
    _ = 2 ^ k := Finset.card_range (2 ^ k)
  · intro j hj
    rw [mem_twoAdicKernel_iff n k hk, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hlt j hj)]
    exact (Nat.mul_comm j (2 ^ (n - k))) ▸ dvd_mul_right (2 ^ (n - k)) j
  · intro j₁ hj₁ j₂ hj₂ hj
    have h := congrArg (fun x : ZMod (2 ^ n) => x.val) hj
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _ hj₁),
      Nat.mod_eq_of_lt (hlt _ hj₂)] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (n - k))
      (by rw [Nat.mul_comm (2 ^ (n - k)) j₁, h, Nat.mul_comm j₂ (2 ^ (n - k))])
  · intro b hb
    have hb' := (mem_twoAdicKernel_iff n k hk b).1 hb
    rcases hb' with ⟨j, hj⟩
    have hbk : b.val < 2 ^ n := ZMod.val_lt b
    refine ⟨j, Finset.mem_range.2 ?_, ?_⟩
    · by_contra hcon
      have h1 : 2 ^ k * 2 ^ (n - k) ≤ j * 2 ^ (n - k) :=
        Nat.mul_le_mul_right _ (not_lt.1 hcon)
      rw [Nat.mul_comm j (2 ^ (n - k)), ← hj, ← Nat.pow_add, Nat.add_comm k (n - k),
        Nat.sub_add_cancel hk] at h1
      exact (not_le.2 hbk) h1
    · have hv : ((b.val : ℕ) : ZMod (2 ^ n)) = b := by simp [ZMod.natCast_val, ZMod.cast_id]
      refine Eq.trans ?_ hv
      rw [hj, Nat.mul_comm j (2 ^ (n - k))]

/-- **Слой `a·2ᵏ = c` — сдвиг ядра; если непуст, в нём `2ᵏ` элементов.** -/
theorem two_adic_fiber_card (n k : ℕ) (hk : k ≤ n) {c : ZMod (2 ^ n)}
    (hne : (twoAdicFiber n k c).Nonempty) : (twoAdicFiber n k c).card = 2 ^ k := by
  classical
  rcases hne with ⟨a₀, ha₀⟩
  have ha₀' : a₀ * (2 ^ k : ZMod (2 ^ n)) = c := (Finset.mem_filter.1 ha₀).2
  calc (twoAdicFiber n k c).card = (twoAdicFiber n k 0).card :=
        (Finset.card_bij
          (i := fun a _ => a₀ + a)
          (s := twoAdicFiber n k 0) (t := twoAdicFiber n k c) ?_ ?_ ?_).symm
    _ = 2 ^ k := two_adic_kernel_card n k hk
  · intro a ha
    have ha' : a * (2 ^ k : ZMod (2 ^ n)) = 0 := (Finset.mem_filter.1 ha).2
    simp only [twoAdicFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    calc (a₀ + a) * (2 ^ k : ZMod (2 ^ n))
        = a₀ * (2 ^ k : ZMod (2 ^ n)) + a * (2 ^ k : ZMod (2 ^ n)) := add_mul _ _ _
      _ = c := by rw [ha₀', ha', add_zero]
  · intro a₁ _ a₂ _ h
    exact add_left_cancel h
  · intro b hb
    have hb' : b * (2 ^ k : ZMod (2 ^ n)) = c := (Finset.mem_filter.1 hb).2
    refine ⟨b - a₀, ?_, ?_⟩
    · simp only [twoAdicFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      calc (b - a₀) * (2 ^ k : ZMod (2 ^ n))
          = b * (2 ^ k : ZMod (2 ^ n)) - a₀ * (2 ^ k : ZMod (2 ^ n)) := sub_mul _ _ _
        _ = 0 := by rw [hb', ha₀', sub_self]
    · rw [add_comm, sub_add_cancel]

/-- **Нечётный шаг: закон ровно один.** Если два наблюдения дают нечётную
разность аргументов (`d = 1`, например запрос в `z₀ + 1`), то коэффициент `a`
определяется однозначно — активный запрос выделяет единственный закон. -/
theorem two_adic_unit_unique (n : ℕ) {c a b : ZMod (2 ^ n)}
    (ha : a ∈ twoAdicFiber n 0 c) (hb : b ∈ twoAdicFiber n 0 c) : a = b := by
  have h₁ : a * (2 ^ 0 : ZMod (2 ^ n)) = c := (Finset.mem_filter.1 ha).2
  have h₂ : b * (2 ^ 0 : ZMod (2 ^ n)) = c := (Finset.mem_filter.1 hb).2
  simp only [pow_zero, mul_one] at h₁ h₂
  exact h₁.trans h₂.symm

/-- Слой с нечётным множителем: `a·(2ᵏ·u) = c` — биективный образ слоя `a·2ᵏ = c`
при `a ↦ a·u`; их мощности равны. -/
theorem two_adic_fiber_card_unit (n k : ℕ) (hk : k ≤ n) (u : (ZMod (2 ^ n))ˣ)
    {c : ZMod (2 ^ n)} (hne : (twoAdicFiber n k c).Nonempty) :
    ((Finset.univ.filter (fun a => a * ((2 ^ k : ZMod (2 ^ n)) * u) = c)).card
      = 2 ^ k) := by
  classical
  calc (Finset.univ.filter (fun a => a * ((2 ^ k : ZMod (2 ^ n)) * u) = c)).card
      = (twoAdicFiber n k c).card := Finset.card_bij
        (i := fun a _ => a * u)
        (s := Finset.univ.filter (fun a => a * ((2 ^ k : ZMod (2 ^ n)) * u) = c))
        (t := twoAdicFiber n k c) ?_ ?_ ?_
    _ = 2 ^ k := two_adic_fiber_card n k hk hne
  · intro a ha
    have h : a * ((2 ^ k : ZMod (2 ^ n)) * u) = c := (Finset.mem_filter.1 ha).2
    simp only [twoAdicFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    calc a * u * (2 ^ k : ZMod (2 ^ n)) = a * ((2 ^ k : ZMod (2 ^ n)) * u) := by ring
      _ = c := h
  · intro a₁ _ a₂ _ h
    have h2 := congrArg (fun x : ZMod (2 ^ n) => x * ↑u⁻¹) h
    simpa [mul_assoc, Units.mul_inv, mul_one] using h2
  · intro b hb
    have h : b * (2 ^ k : ZMod (2 ^ n)) = c := (Finset.mem_filter.1 hb).2
    refine ⟨b * ↑u⁻¹, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      calc b * ↑u⁻¹ * ((2 ^ k : ZMod (2 ^ n)) * u)
          = b * (2 ^ k : ZMod (2 ^ n)) * (↑u⁻¹ * u) := by ring
        _ = c := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, h]
    · rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- **Разрешимость.** Слой `a·2ᵏ = c` непуст тогда и только тогда, когда `c`
делится на `2ᵏ`; в этом случае `c / 2ᵏ` — решение. -/
theorem two_adic_fiber_nonempty_iff (n k : ℕ) (c : ZMod (2 ^ n)) :
    (twoAdicFiber n k c).Nonempty ↔ ∃ c' : ZMod (2 ^ n), (2 ^ k : ZMod (2 ^ n)) * c' = c := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by simpa [mul_comm] using (Finset.mem_filter.1 ha).2⟩
  · rintro ⟨c', hc'⟩
    refine ⟨c', ?_⟩
    simp only [twoAdicFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hc']; ring

/-- **Активный запрос схлопывает семейство.** Если к наблюдению с шагом `2ᵏ`
(семейство из `2ᵏ` законов) добавлено наблюдение с нечётным шагом, то в
пересечении не более одного закона. -/
theorem active_query_collapses (n k : ℕ) {c c' : ZMod (2 ^ n)}
    (a b : ZMod (2 ^ n)) (_ha : a ∈ twoAdicFiber n k c) (_hb : b ∈ twoAdicFiber n k c)
    (ha' : a ∈ twoAdicFiber n 0 c') (hb' : b ∈ twoAdicFiber n 0 c') : a = b :=
  two_adic_unit_unique n ha' hb'

end Hagi.Model
