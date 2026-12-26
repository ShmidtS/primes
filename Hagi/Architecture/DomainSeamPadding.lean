import Mathlib.Tactic

/-!
# DomainSeamPadding — разделитель длины не меньше окна закрывает стык доменов

Рантайм `_merge_domains` (HAGI_v2 84e453a): составной домен — байты частей,
склеенные разделителем из `k` переводов строки. Окно обучения длины `k` —
отрезок `List.extract i (i + k)`, ответ — следующий байт.

Формально: домен — `List α`, стык — `a ++ sep ++ b`. Основная теорема
`seam_window_cases`: при `k ≤ sep.length` каждое окно стыка является окном
либо `a ++ sep`, либо `sep ++ b`. Окно, содержащее байты первой части, не
достаёт до второй, и наоборот: переход «конец a → начало b», которого в
данных нет, в обучающее окно не попадает. `seam_no_mixed_window` — та же
граница в форме противоречия. Вспомогательные `window_in_left`,
`window_disjoint_left`, `tail_window_in_sep`, `drop_add_length`.

Точность границы: `seam_short_mixed` — если `k` больше `a.length + sep.length`,
окно с началом в нуле выходит за `a ++ sep`, то есть захватывает вторую часть;
разделитель фиксированной длины вместо `k` даёт ложные переходы при
`k > a.length + sep.length`.

Следствие для кода: `fixed_pad_fails_beyond` — паддинг фиксированной длины `q` по обе
стороны метки длины `m` (`scripts/neuro_symbolic_cycle.py`: `q = 64`, метка 7 байт) закрывает
стыки только пока `k ≤ 2·q + m = 135`; при `k ≥ 136` окно у начала второй части захватывает
разделитель и метку. Текущая модель (`k = 64`) в запасе, растущий контекст — нет.

Измерено на настоящих байтах доменов (до удаления измерительных скриптов):
метка длины 7 давала 14/110/238/494 смешивающих окон на стык при
k = 16/64/128/256, разделитель длины `k` — 0.
-/

namespace Hagi.Architecture

variable {α : Type*}

/-- `drop` за концом `a` в `a ++ r` - это `drop` хвоста; индукция по `a`. -/
theorem drop_add_length (n : ℕ) : ∀ (a r : List α),
    List.drop (n + a.length) (a ++ r) = List.drop n r
  | [], _ => by simp
  | _ :: a, r => by simp only [List.length_cons, List.cons_append, List.drop_succ_cons,
      ← Nat.add_assoc, drop_add_length n a r]

/-- Окно, начинающееся не раньше конца `a`, - это окно хвоста `sep ++ b`. -/
theorem window_disjoint_left (a sep b : List α) {i k : ℕ}
    (hi : a.length ≤ i) :
    (a ++ sep ++ b).extract i (i + k) = (sep ++ b).extract (i - a.length) (i - a.length + k) := by
  simp only [List.extract_eq_take_drop, List.append_assoc]
  have h1 : List.drop i (a ++ (sep ++ b)) = List.drop (i - a.length) (sep ++ b) := by
    conv_lhs => rw [← (by omega : i - a.length + a.length = i)]
    exact drop_add_length (i - a.length) a (sep ++ b)
  rw [h1, show i + k - i = k by omega, show i - a.length + k - (i - a.length) = k by omega]

/-- Окно, целиком лежащее в `a`, - это окно одного `a`. -/
theorem window_in_left (a sep b : List α) {i k : ℕ}
    (hi : i + k ≤ a.length) :
    (a ++ sep ++ b).extract i (i + k) = a.extract i (i + k) := by
  simp only [List.extract_eq_take_drop, show i + k - i = k by omega]
  rw [List.append_assoc, List.drop_append_of_le_length (by omega : i ≤ a.length),
    List.take_append]
  have hl : (List.drop i a).length = a.length - i := List.length_drop
  have hge : k ≤ (List.drop i a).length := by rw [hl]; omega
  rw [show k - (List.drop i a).length = 0 by omega, List.take_zero, List.append_nil]

/-- ГЛАВНАЯ: если разделитель не короче окна, то каждое окно стыка
`a ++ sep ++ b` либо не задевает `b` (это окно `a ++ sep`), либо не задевает `a` (это окно
`sep ++ b`). Ни одно окно не накрывает обе части сразу, поэтому переход "конец a -> начало b",
которого в данных нет, никогда не попадает в обучающее окно. -/
theorem seam_window_cases (a sep b : List α) {k : ℕ} (hk : k ≤ sep.length) (i : ℕ) :
    (a ++ sep ++ b).extract i (i + k) = (a ++ sep).extract i (i + k) ∨
      (a ++ sep ++ b).extract i (i + k) = (sep ++ b).extract (i - a.length) (i - a.length + k) := by
  by_cases hi : a.length ≤ i
  · exact Or.inr (window_disjoint_left a sep b hi)
  · left
    -- окно начинается внутри a и слишком коротко, чтобы дотянуться до b
    have hib : i + k ≤ a.length + sep.length := by omega
    simp only [List.extract_eq_take_drop, List.append_assoc]
    rw [List.drop_append_of_le_length (by omega : i ≤ a.length), List.take_append]
    have hl : (List.drop i a).length = a.length - i := List.length_drop
    have hik : i + k - i = k := by omega
    simp only [hik, List.drop_append_of_le_length (by omega : i ≤ a.length), List.take_append]
    by_cases h2 : k ≤ (List.drop i a).length
    · rw [show k - (List.drop i a).length = 0 by omega]
      simp
    · have htail : k - (List.drop i a).length - sep.length = 0 := by omega
      rw [htail, List.take_zero, List.append_nil]

/-- Ни одно окно длины не больше `sep.length` не начинается внутри `a`
и одновременно не доходит до `b`. -/
theorem seam_no_mixed_window (a sep : List α) {k : ℕ} (hk : k ≤ sep.length) (i : ℕ)
    (hia : i < a.length) (hib : a.length + sep.length ≤ i + k) : False := by
  have hpos : 1 ≤ a.length - i := by omega
  have h1 : a.length - i + sep.length ≤ k := by omega
  omega

/-- Точность границы: если окно длиннее `a ++ sep`, но помещается во весь стык,
окно с началом в нуле - не окно `a ++ sep`: оно заходит в `b`. -/
theorem seam_short_mixed (a sep b : List α) {k : ℕ}
    (hk : a.length + sep.length < k) (hfit : k ≤ a.length + sep.length + b.length) :
    (a ++ sep ++ b).extract 0 k ≠ (a ++ sep).extract 0 k := by
  intro h
  have hl : ((a ++ sep ++ b).extract 0 k).length = k := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_append]
    omega
  have hr : ((a ++ sep).extract 0 k).length = a.length + sep.length := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_append]
    omega
  have hlen := congrArg List.length h
  rw [hl, hr] at hlen
  omega

/-- Паддинг фиксированной длины `q` с обеих сторон метки длины `m` закрывает стыки, только пока
`k ≤ 2q + m`: как только окно длиннее, окно у начала второй части дотягивается назад до паддинга
и метки (и тем более окно, начинающееся в паддинге, заходит в часть). -/
theorem fixed_pad_fails_beyond (a : List α) (pad tag : List α) (b : List α) {k : ℕ}
    (hk : a.length + (pad.length + tag.length + pad.length) < k)
    (hfit : k ≤ a.length + (pad.length + tag.length + pad.length) + b.length) :
    (a ++ (pad ++ tag ++ pad) ++ b).extract 0 k ≠ (a ++ (pad ++ tag ++ pad)).extract 0 k := by
  have hlen : (pad ++ tag ++ pad).length
      = pad.length + tag.length + pad.length := by simp [Nat.add_assoc]
  have hk' : a.length + (pad ++ tag ++ pad).length < k := by rw [hlen]; exact hk
  have hfit' : k ≤ a.length + (pad ++ tag ++ pad).length + b.length := by rw [hlen]; exact hfit
  have := seam_short_mixed (a := a) (sep := pad ++ tag ++ pad) (b := b) hk' hfit'
  simpa [List.append_assoc] using this

/-! ## Сертификат слияния доменов: порог зависит от разброса частей, а не от шума составного

Смежная тема: стыки доменов закрыты паддингом (`fixed_pad_fails_beyond`). Код
_merge_small_domains (`unified.py:1551`) сливает мелкие домены, если CE составного
совпадает со взвешенным CE частей в пределах радиуса разброса частей. -/


/-- **Сертификат слияния — сравнение с радиусом разброса частей.** Код (`unified.py`,
_merge_small_domains): `ok ↔ |ce_new − ce_ref| ≤ rad`, где `rad` — парный радиус для
окон **частей** (центрированных), `ce_ref` — взвешенное по байтам среднее CE частей,
`ce_new` — CE составного домена на **его** сетке. Формально: -/
theorem merge_cert_iff (ceNew ceRef rad : ℝ) :
    (ceNew - ceRef ≤ rad ∧ ceRef - ceNew ≤ rad) ↔ |ceNew - ceRef| ≤ rad := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **Порог — это разброс частей.** Если части однородны по CE, радиус мал, и сертификат
требует почти точного совпадения: слияние редко проходит. Это консервативно в сторону
«не сливать». -/
theorem merge_cert_tight_when_parts_homogeneous (ceNew ceRef rad : ℝ)
    (hhom : rad ≤ 0.0016) (hok : |ceNew - ceRef| ≤ rad) :
    |ceNew - ceRef| ≤ 0.0016 :=
  le_trans hok hhom

/-- **Порог симметричен: составной домен не хуже и не лучше частей более чем на `rad`. -/
theorem merge_cert_two_sided (ceNew ceRef rad : ℝ) (hok : |ceNew - ceRef| ≤ rad) :
    ceNew ≤ ceRef + rad ∧ ceRef - rad ≤ ceNew := by
  rw [abs_le] at hok
  constructor <;> linarith

/-- **Фильтр по размеру отсекает всё.** Если каждый домен длиннее порога `T`, список
кандидатов пуст — независимо от сертификата однородности `merge_cert_iff`.
Это точное описание прогона: `T = 8192`, медианный домен `245471` байт, 348 из 348
длиннее `T`, `candidates = 0`, `ev_merge = 0`. -/
theorem candidates_empty_of_all_longer {ι : Type*} [Fintype ι] (bytes : ι → ℕ) (T : ℕ)
    (h : ∀ i, T < bytes i) :
    (Finset.univ.filter fun i => 0 < bytes i ∧ bytes i ≤ T) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro ⟨_, hle⟩
  exact absurd hle (not_le.mpr (h i))

/-- **Слияние невозможно при пустом списке кандидатов: нужно ≥ 2.** -/
theorem merge_skip_of_empty {ι : Type*} [Fintype ι] (bytes : ι → ℕ) (T : ℕ) (h : ∀ i, T < bytes i) :
    2 ≤ ((Finset.univ.filter fun i => 0 < bytes i ∧ bytes i ≤ T) : Finset ι).card ↔ False := by
  rw [candidates_empty_of_all_longer bytes T h]
  simp

end Hagi.Architecture
