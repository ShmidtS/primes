/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# SemCache — kNN-прогноз по скрытому состоянию (SEMCACHE, cmix-neif-2.0 §4.1)

Wölk, Hutter Prize 2026: где трансформер не уверен (p_max < 0.95), ключ —
192-мерное состояние последнего слоя (нормированное, случайная проекция ±1 на
128, 4 бита/значение); 16 хэш-таблиц → до 32 соседей с косинус-весом при
температуре 0.02; у каждого соседа читается следующий байт. Память строится
только из уже закодированных байт, поэтому декодер строит её сам и архив
несёт на неё ноль бит (память — функция `f (decode a)`). Замер: −730 КБ S (0.77 %).

Обобщение `LzpExpert` с одного кандидата на распределение по соседям:
`p_cache[b] = Σ_j w_j·1{y_j = b}`, смесь `p' = (1 − λ·s)·p + λ·s·p_cache`,
где `s` — уверенность (максимальный косинус).
-/

namespace Hagi.Information.SemCache

/-- Смесь эксперта `p` с kNN-распределением `q` при весе `λ·s`. -/
noncomputable def mix (p q lam s : ℝ) : ℝ := (1 - lam * s) * p + lam * s * q

/-- Ложный сосед (истинный символ не встретился ни у одного соседа, `q y = 0`):
проигрыш относительно `p` — ровно `−log(1 − λ·s)` nat; с капом `s ≤ 1` —
не более `−log(1 − λ)`. Аналог `LzpExpert.lzp_false_ce` для распределения. -/
theorem false_ce (py lam s : ℝ) (hq0 : 0 ≤ lam * s) (hs : lam * s < 1) (hpy : 0 < py) :
    -Real.log (mix py 0 lam s) = -Real.log py - Real.log (1 - lam * s) := by
  unfold mix; simp only [mul_zero, add_zero]
  rw [mul_comm, Real.log_mul (ne_of_gt hpy) (ne_of_gt (sub_pos.mpr hs))]; ring

/-- Верный прогноз: если доля соседей с верным байтом равна `q y`, смесь даёт
`p y ≥ λ·s·q y` — выигрыш относительно любого `p y < λ·s·q y`. -/
theorem true_ce_lower (py qy lam s : ℝ) (hpy : 0 ≤ py) (hqy : 0 ≤ qy)
    (hl : lam * s ≤ 1) : lam * s * qy ≤ mix py qy lam s := by
  unfold mix; have : 0 ≤ (1 - lam * s) * py := mul_nonneg (sub_nonneg.mpr (by linarith)) hpy
  linarith

/-- Хуже эксперта — не помогает: если сосед даёт верному символу не больше модели
(`q y ≤ p y`), смесь не может превзойти модель по этому символу. Поэтому на
домене без повторяющихся состояний (измерено: случайные байты, Zipf-байты)
любое `λ > 0` вредит: CE +0.13 nat при `λ = 0.3`; порог по косинусу не спасает —
максимальный косинус на случайных данных 0.93 (99 % квантиль) против 0.996 на
периодичных, диапазоны перекрываются. Вес надо калибровать по проверяемой
точности соседей на уже декодированных позициях (scripts/ab_semcache_probe.py):
периодичный домен — −1.18 nat при том же правиле.

Калиброванное правило (измерено): `λ_t = λ·max(acc_kNN − acc_model, 0)·s` по последним
проверенным позициям (декодер знает их байты) даёт −0.76 nat на периодичном
домене и ровно 0.0000 изменения на Zipf/random — вес памяти закрывается сам. -/
theorem worse_never_helps (py qy lam s : ℝ) (hp : 0 < py) (hq : qy ≤ py) (hl : 0 ≤ lam * s)
    (hs : lam * s ≤ 1) : mix py qy lam s ≤ py := by
  unfold mix; nlinarith

/-! ### Инвариантность косинуса при росте ширины (HAGI-Prime SemCache zero-pad)
При росте ширины d₀ → d₁ старый нормированный ключ дополняется нулями;
косинусное сходство со всеми прошлыми воспоминаниями сохраняется. -/

/-- Косинусное сходство без нормировки носителя. -/
noncomputable def cosSim {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  (∑ i, u i * v i) / (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2))

/-- Дополнение нулями до большей длины. -/
noncomputable def zeroPad {n m : ℕ} (u : Fin n → ℝ) : Fin m → ℝ :=
  fun i => if h' : (i : ℕ) < n then u ⟨i, h'⟩ else 0

theorem zeroPad_sum {n m : ℕ} (h : n ≤ m) (g : Fin n → ℝ) : ∑ i, zeroPad (m := m) g i = ∑ i, g i := by
  have e1 := Fin.sum_univ_eq_sum_range (n := m)
    (f := fun i => if h' : (i : ℕ) < n then g ⟨i, h'⟩ else 0)
  have e2 : zeroPad (m := m) g = (fun i : Fin m => if h' : (i : ℕ) < n then g ⟨i, h'⟩ else 0) := rfl
  have e3 := Fin.sum_univ_eq_sum_range (n := n) (f := fun k : ℕ => if h' : k < n then g ⟨k, h'⟩ else 0)
  have e4 : (∑ i, g i) = ∑ i : Fin n, (fun k : ℕ => if h' : k < n then g ⟨k, h'⟩ else 0) ↑i := by
    apply Finset.sum_congr rfl; intro i _; simp
  rw [e2, e1, e4, e3]
  rw [Finset.sum_subset (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) h))]
  intro k _ hk; simp [Finset.mem_range.not.mp hk]

/-- Косинусное сходство ключа и всех прошлых воспоминаний сохраняется при росте
ширины (дополнение нулями). -/
theorem cosSim_zeroPad_invariant {n m : ℕ} (h : n ≤ m) (u v : Fin n → ℝ) :
    cosSim (zeroPad (m := m) u) (zeroPad (m := m) v) = cosSim u v := by
  have hsq (w : Fin n → ℝ) : ∑ i, zeroPad (m := m) w i ^ 2 = ∑ i, w i ^ 2 := by
    unfold zeroPad
    calc ∑ i, zeroPad (m := m) w i ^ 2
        = ∑ i, zeroPad (m := m) (fun k => w k ^ 2) i := by
          apply Finset.sum_congr rfl; intro i _; unfold zeroPad; split <;> simp
      _ = ∑ i, w i ^ 2 := zeroPad_sum h _
  have hdot : ∑ i, zeroPad (m := m) u i * zeroPad (m := m) v i = ∑ i, u i * v i := by
    have e : ∀ i : Fin m, zeroPad (m := m) u i * zeroPad (m := m) v i
        = zeroPad (m := m) (fun k => u k * v k) i := by
      intro i; unfold zeroPad; by_cases hi : (i : ℕ) < n <;> simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    exact zeroPad_sum h _
  unfold cosSim
  rw [hdot, hsq, hsq]

end Hagi.Information.SemCache
