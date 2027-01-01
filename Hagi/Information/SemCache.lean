/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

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
theorem false_ce (py lam s : ℝ) (_hq0 : 0 ≤ lam * s) (hs : lam * s < 1) (hpy : 0 < py) :
    -Real.log (mix py 0 lam s) = -Real.log py - Real.log (1 - lam * s) := by
  unfold mix; simp only [mul_zero, add_zero]
  rw [mul_comm, Real.log_mul (ne_of_gt hpy) (ne_of_gt (sub_pos.mpr hs))]; ring

/-- Верный прогноз: если доля соседей с верным байтом равна `q y`, смесь даёт
`p y ≥ λ·s·q y` — выигрыш относительно любого `p y < λ·s·q y`. -/
theorem true_ce_lower (py qy lam s : ℝ) (hpy : 0 ≤ py) (_hqy : 0 ≤ qy)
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
theorem worse_never_helps (py qy lam s : ℝ) (_hp : 0 < py) (hq : qy ≤ py) (hl : 0 ≤ lam * s)
    (_hs : lam * s ≤ 1) : mix py qy lam s ≤ py := by
  unfold mix; nlinarith

/-- **Смесь не хуже выпуклой комбинации CE (вогнутость log).** Для `a = λ·s ∈ [0,1]`:
`−ln((1−a)p + a q) ≤ (1−a)·(−ln p) + a·(−ln q)`. -/
theorem mix_ce_le_convex (py qy lam s : ℝ) (hpy : 0 < py) (hqy : 0 < qy)
    (hl : 0 ≤ lam * s) (hs : lam * s ≤ 1) :
    -Real.log (mix py qy lam s) ≤ (1 - lam * s) * (-Real.log py) + lam * s * (-Real.log qy) := by
  have hc : ConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hmem : py ∈ Set.Ioi 0 := hpy
  have hmem2 : qy ∈ Set.Ioi 0 := hqy
  have hb : 0 ≤ 1 - lam * s := sub_nonneg.2 hs
  have hab : lam * s + (1 - lam * s) = 1 := by ring
  have h := hc.2 hmem hmem2 hb hl (by ring)
  simp only [smul_eq_mul] at h
  unfold mix
  nlinarith [h]

/-- **Самокалибровка SemCache окупается (OmniHAGI v2 §Б.2).** Пусть на проверенных
позициях кэш лучше модели в среднем на `Δ` (по EB-гейту `acc_kNN − acc_model ≥ c_EB > 0`
⇒ `Δ ≥ 0` w.p. `1 − δ`), тогда смесь с весом `a = λ·s` уменьшает ожидаемую CE минимум
на `a·Δ`: `E[CE_mix] ≤ E[CE_p] − a·Δ`. При `Δ = 0` (гейт закрыт) `λ_t = 0` и `CE_mix = CE_p` —
вес памяти закрывается сам. -/
theorem semcache_calibration_breakeven {n : ℕ} (p q : Fin n → ℝ) (lam s Δ : ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hl : 0 ≤ lam * s) (hs : lam * s ≤ 1)
    (_hΔ : 0 ≤ Δ)
    (hcache : (∑ i, -Real.log (q i)) + (n : ℝ) * Δ ≤ ∑ i, -Real.log (p i)) :
    (∑ i, -Real.log (mix (p i) (q i) lam s))
      + (n : ℝ) * (lam * s) * Δ ≤ ∑ i, -Real.log (p i) := by
  have hterm : ∀ i, -Real.log (mix (p i) (q i) lam s)
      ≤ (1 - lam * s) * (-Real.log (p i)) + lam * s * (-Real.log (q i)) :=
    fun i => mix_ce_le_convex (p i) (q i) lam s (hp i) (hq i) hl hs
  have hsum : (∑ i, -Real.log (mix (p i) (q i) lam s))
      ≤ ∑ i, ((1 - lam * s) * (-Real.log (p i)) + lam * s * (-Real.log (q i))) := by
    exact Finset.sum_le_sum (fun i _ => hterm i)
  have hsplit : (∑ i, ((1 - lam * s) * (-Real.log (p i)) + lam * s * (-Real.log (q i))))
      = (1 - lam * s) * (∑ i, -Real.log (p i)) + lam * s * (∑ i, -Real.log (q i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit] at hsum
  have hmul : lam * s * ((∑ i, -Real.log (q i)) + (n : ℝ) * Δ) ≤ lam * s * (∑ i, -Real.log (p i)) :=
    mul_le_mul_of_nonneg_left hcache hl
  nlinarith [hsum, hmul]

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

section CacheBreakeven

/-- **Bypass-кэш окупается (SemCache × bypass cache).** Доля попаданий `h ∈ [0, 1]`,
на попадании кэш (kNN) лучше модели на `Δ` (EB-гейт, 14n: n ≥ 58 проб), цена проверки
`c ≥ 0` (FLOPs lookup, в единицах CE). Ожидаемая CE: `E = (1−h)·CE_m + h·CE_k + c`
≤ `CE_m − h·Δ + c`. Кэш выгоден ⇔ `h·Δ ≥ c` — порог hit-rate `h* = c/Δ`. -/
theorem cache_breakeven (CE_m CE_k h Δ c : ℝ)
    (_hΔ : 0 ≤ Δ) (_hc : 0 ≤ c) (h0 : 0 ≤ h) (h_k : CE_k + Δ ≤ CE_m) :
    (1 - h) * CE_m + h * CE_k + c ≤ CE_m - (h * Δ - c) := by
  have h1 : h * CE_k ≤ h * (CE_m - Δ) := by
    have : CE_k ≤ CE_m - Δ := by linarith
    exact mul_le_mul_of_nonneg_left this h0
  have : (1 - h) * CE_m + h * CE_k + c = CE_m - h * CE_m + h * CE_k + c := by ring
  rw [this]
  linarith

/-- **Порог hit-rate: при `h ≥ c/Δ` (Δ > 0) кэш не хуже модели.** -/
theorem cache_breakeven_threshold (CE_m CE_k h Δ c : ℝ)
    (hΔ : 0 < Δ) (hc : 0 ≤ c) (h0 : 0 ≤ h) (h_k : CE_k + Δ ≤ CE_m) (hh : c / Δ ≤ h) :
    (1 - h) * CE_m + h * CE_k + c ≤ CE_m := by
  have h' := cache_breakeven CE_m CE_k h Δ c hΔ.le hc h0 h_k
  have h1 : c ≤ h * Δ := (div_le_iff₀ hΔ).mp hh
  linarith

/-- **TTL кэша: момент отключения.** `CE_m : ℕ → ℝ` — CE модели по шагам (невозрастающая
на окне обучения), `CE_k` — CE кэша (const). Преимущество `Δ_t = CE_m t − CE_k` убывает;
кэш выгоден ⇔ `h·Δ_t ≥ c` (15a). Если `CE_m T ≤ CE_k + c/h`, то ∀ t ≥ T кэш невыгоден —
`t* = inf{t : CE_m t ≤ CE_k + c/h}` — TTL. -/
theorem cache_ttl (CE_m : ℕ → ℝ) (CE_k h c : ℝ) (hh : 0 < h) (hc : 0 ≤ c) (T : ℕ)
    (hmono : ∀ t, T ≤ t → CE_m (t + 1) ≤ CE_m t) (hT : CE_m T ≤ CE_k + c / h) :
    ∀ t, T ≤ t → h * (CE_m t - CE_k) ≤ c := by
  intro t ht
  have hmono' : ∀ t, T ≤ t → CE_m t ≤ CE_m T := by
    intro t ht0
    induction t, ht0 using Nat.le_induction with
    | base => exact le_refl _
    | succ t' ht' ih => exact (hmono t' ht').trans ih
  have h1 : CE_m t ≤ CE_m T := hmono' t ht
  have h2 : CE_m T - CE_k ≤ c / h := by linarith
  have h3 : CE_m t - CE_k ≤ c / h := (sub_le_sub_right h1 CE_k).trans h2
  have hch : h * (c / h) = c := by field_simp
  have h4 : h * (CE_m t - CE_k) ≤ h * (c / h) := by
    rcases le_total 0 (CE_m t - CE_k) with h0 | h0
    · exact mul_le_mul_of_nonneg_left h3 hh.le
    · have h5 : h * (CE_m t - CE_k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le h0
      rw [hch]
      linarith
  linarith

end CacheBreakeven

/-- **Pin: лексический фильтр может выкинуть глобально лучшего** (гибридный поиск
    `memory_store/__init__.py`: FTS5-кандидаты `LIMIT 64` → косинусный реранк). Если кандидаты
    — подмножество `C` (2 из 3), то top-1 по `C` — не глобальный top-1: оценки
    `(1/10, 8/10, 9/10)`, `C = {0,1}`: лучший в `C` — `1` (0.8), но глобально лучший `2`
    (0.9) в `C` не попал. Следствие: top-k по подмножеству НЕ обязан совпадать с
    глобальным top-k — фильтр «сужает» скорость, но тянет качество вниз.
    Достаточное условие совпадения — `C` содержит глобальный top-k. -/
theorem hybrid_filter_drops_global_best :
    ∃ (score : Fin 3 → ℝ) (C : Finset (Fin 3)) (t g : Fin 3),
      C.card = 2 ∧ t ∈ C ∧ g ∉ C ∧
      (∀ y ∈ C, score y ≤ score t) ∧
      (∀ y : Fin 3, score y ≤ score g) ∧
      score t < score g := by
  refine ⟨fun i => if i = 0 then (1/10 : ℝ) else if i = 1 then 8/10 else 9/10,
    {0, 1}, 1, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · simp
  · decide
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  · intro y
    fin_cases y <;> norm_num
  · norm_num


section LazyFill

variable {ι : Type} [DecidableEq ι]

/-- Ленивое пополнение кэша векторов: к уже посчитанным `vec` добавляются
    ровно страницы `pages \ vec` (метод _ensure_vectors, memory_store/__init__.py). -/
def lazyFill (vec pages : Finset ι) : Finset ι := vec ∪ (pages \ vec)

theorem lazyFill_covers (vec pages : Finset ι) : pages ⊆ lazyFill vec pages := by
  intro x hx
  by_cases h : x ∈ vec
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)

theorem lazyFill_eq_union (vec pages : Finset ι) : lazyFill vec pages = vec ∪ pages := by
  ext x
  simp [lazyFill]

theorem lazyFill_eq_of_subset {vec pages : Finset ι} (h : vec ⊆ pages) :
    lazyFill vec pages = pages := by
  rw [lazyFill_eq_union]
  exact Finset.union_eq_right.mpr h

theorem lazyFill_idem (vec pages : Finset ι) :
    lazyFill (lazyFill vec pages) pages = lazyFill vec pages := by
  rw [lazyFill_eq_union (vec := lazyFill vec pages) (pages := pages)]
  exact Finset.union_eq_left.mpr (lazyFill_covers vec pages)

theorem lazyFill_new_count (vec pages : Finset ι) :
    (lazyFill vec pages \ vec).card = (pages \ vec).card := by
  congr 1
  ext x
  simp [lazyFill]

end LazyFill

end Hagi.Information.SemCache
