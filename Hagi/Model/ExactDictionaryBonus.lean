import Mathlib
/-! Бонус точного словаря и кросс-энтропия. Измерено на журнале HAGI_v2 (12-24): средняя CE
книги падала СТУПЕНЯМИ по версиям кода - 1.56 → 0.95 (10:23) → 0.70 (11:10) → 0.67, затем ровный
спад до 0.58 за 19 подряд идущих загрузок - сразу после того, как кодовый агент сделал дальний
словарь видимым для выхода (`dc18684`: логиты теперь получают `BYPASS_L = 24` байта; `b6793b6`
для вентиля по волокну). Книга не уменьшилась (161 → 168 доменов), а `params` остались 22250:
`bypass_l` - это `CompactDict`, его нет в `params()`. `exact_bonus_lowers_ce`: неотрицательный
бонус к логиту истинного класса никогда не повышает кросс-энтропию. Свёрнутый вид с
`A = e^{z_j}`, `B = Σ_{k≠j} e^{z_k}`: `log (A + B·e^{−d}) ≤ log (A + B)`. -/
namespace Hagi.Model
/-- Поправка точного словаря: неотрицательный бонус `d` к логиту истинного класса не может
повысить кросс-энтропию. Записано в свёрнутом виде с `A = e^{z_j}`, `B = Σ_{k≠j} e^{z_k}`. -/
theorem exact_bonus_lowers_ce (A B d : ℝ) (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d) :
    Real.log (A + B * Real.exp (-d)) ≤ Real.log (A + B) := by
  have he0 : 0 < Real.exp (-d) := Real.exp_pos (-d)
  have hprod : 0 < B * Real.exp (-d) := mul_pos hB he0
  apply Real.log_le_log (by linarith)
  have he : Real.exp (-d) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have : B * Real.exp (-d) ≤ B * 1 := mul_le_mul_of_nonneg_left he hB.le
  nlinarith

/-! Цена точного словаря (`CompactDict`, `optimal_lm.bypass_save`). Формат, прочитанный по коду:
шапка из 7 байтов, затем одна запись на элемент: ключ (`L` байтов) + предсказание (1) + счётчик
(2) + флаг отказа (1). Измерено на диске 12-24 14:28, формат сверен до байта: bypass_l.bin
18 696 839 B = 7 + 667 744 · 28; t5 2 236 894 B = 7 + 248 543 · 9; t3 275 429 B = 7 + 39 346 · 7;
журнал отказов 2 139 169 B. Итого 22.27 MB против 22 250 параметров · 4 B = 87 KB: словари весят
в 262 раза больше, чем веса. Уменьшение вдвое CE книги (1.56 → 0.58 nat) куплено памятью.
`dictBytes_ge_entries`: каждая запись стоит минимум ключ + 4 байта. `dictBytes_strict_mono`:
больше записей - всегда дороже. -/

/-- Байтов в файле словаря: шапка плюс `n` записей по `L + 4` байта. -/
def dictBytes (L n : ℕ) : ℕ := 7 + n * (L + 4)
/-- Шапка - фиксированная цена; каждая запись стоит минимум свой ключ плюс 4 служебных байта. -/
theorem dictBytes_ge_entries (L n : ℕ) : n * (L + 4) ≤ dictBytes L n := by
  unfold dictBytes; omega
/-- Больше записей стоят строго больше байтов (при непустом ключе). -/
theorem dictBytes_strict_mono (L : ℕ) (hL : 0 < L) : StrictMono (dictBytes L) := by
  unfold dictBytes
  intro a b hab
  have h1 : a * (L + 4) < b * (L + 4) := Nat.mul_lt_mul_of_pos_right hab (by omega)
  linarith

/-! Правило равной цены для записей словаря (каждая запись стоит `key + 4` байтов, см.
`dictBytes`). Множество `S` оставленных записей, оптимальное среди множеств своего размера, не
может содержать оставленную запись `a` с выигрышем меньше, чем у отброшенной записи `b`: обмен
сохраняет размер (`swap_card`, а значит и цену: `swap_keeps_cost`) и повышает общий выигрыш на
`g b − g a` (`swap_gain`). Значит, оптимальное множество размера `N` - это топ-`N` по выигрышу.
В журнале HAGI_v2 выигрыш на запись НЕ записан (`bypass_stat` в 1 из 188 загрузок): применить
правило пока нельзя - оно говорит, что именно нужно измерить. -/

theorem swap_card (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∉ S) :
    (S.erase a ∪ {b}).card = S.card := by
  have hnb : b ∉ S.erase a := fun h => hb (Finset.erase_subset a S h)
  have hdj : Disjoint (S.erase a) {b} := Finset.disjoint_singleton_right.2 hnb
  rw [Finset.card_union_of_disjoint hdj, Finset.card_singleton, Finset.card_erase_of_mem ha]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)
theorem swap_gain (g : ℕ → ℝ) (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∉ S) :
    (∑ i ∈ S.erase a ∪ {b}, g i) = (∑ i ∈ S, g i) - g a + g b := by
  have hnb : b ∉ S.erase a := fun h => hb (Finset.erase_subset a S h)
  have hdj : Disjoint (S.erase a) {b} := Finset.disjoint_singleton_right.2 hnb
  rw [Finset.sum_union hdj, Finset.sum_singleton, ← Finset.insert_erase ha]
  have hna : a ∉ S.erase a := by simp
  rw [Finset.sum_insert hna, Finset.erase_insert hna]
  ring
/-- Одинаковая цена `c` на запись: обмен сохраняет цену в точности. -/
theorem swap_keeps_cost (c : ℝ) (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∉ S) :
    (∑ _i ∈ S.erase a ∪ {b}, c) = (∑ _i ∈ S, c) := by
  rw [Finset.sum_const, Finset.sum_const, swap_card S a b ha hb]
/-- Правило бюджета: множество оставленных записей с парой, которую можно строго улучшить,
не оптимально среди множеств того же размера. -/
theorem no_improvable_pair_of_optimal (g : ℕ → ℝ) (S : Finset ℕ)
    (hopt : ∀ T, T.card = S.card → (∑ i ∈ S, g i) ≥ ∑ i ∈ T, g i) (a b : ℕ)
    (ha : a ∈ S) (hb : b ∉ S) : g b ≤ g a := by
  by_contra h
  have hlt : g a < g b := lt_of_not_ge h
  have h1 := hopt (S.erase a ∪ {b}) (swap_card S a b ha hb)
  rw [swap_gain g S a b ha hb] at h1
  linarith

/-! Усечение словаря по числу голосов. Измерено на HAGI_v2 `bypass_l.bin` (667 744 записи,
21 451 576 голосов, 122 разных предсказанных байта): у 38.2 % записей всего один голос.
Если оставить записи с `count ≥ 4`, останется 46.1 % записей (8.2 MB из 18.7), на которые
приходится 97.68 % голосов; `count ≥ 8`: 36.8 % / 6.6 MB / 96.12 %. Голоса - ВЕРХНЯЯ граница
вклада записи в кросс-энтропию, а не сам вклад: частый контекст может предсказывать и ствол. -/

/-- Если оставить записи минимум с `t` голосами, останется не больше их доли голосов. -/
theorem truncation_votes (S : Finset ℕ) (c : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ S.filter (fun i => t ≤ c i), c i) ≤ ∑ i ∈ S, c i :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
/-- Отброшенное несёт не больше голосов отброшенных записей. -/
theorem truncation_loss (S : Finset ℕ) (c : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ S, c i) = (∑ i ∈ S.filter (fun i => t ≤ c i), c i)
      + (∑ i ∈ S.filter (fun i => ¬ t ≤ c i), c i) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => t ≤ c i)]

/-! Линейный рост дальнего словаря, измерено на HAGI_v2 (P2-22): 667 744 записи при ~46 MB
книги, 782 821 запись при 55.9 MB (232 файла доменов на диске) - около 14 K записей на MB, то
есть около 0.39 MB словаря на MB данных. Размер книги - это размер
`checkpoints/domains`; `sum(bytes)` журнала его занижает (незагруженные домены в него не входят).
`dictBytes_linear_bound`: постоянная плотность записей на байт ограничивает словарь линейной
функцией книги - он никогда не насыщается, значит бюджет записей должен быть задан явно. -/

/-- Закон линейного роста словаря: если книга из `B` байтов даёт не более `c·B` записей,
словарь занимает не более `7 + 28·c·B` байтов - он никогда не насыщается. -/
theorem dictBytes_linear_bound (c B : ℝ) (n : ℕ) (hdens : (n : ℝ) ≤ c * B) :
    (dictBytes 24 n : ℝ) ≤ 7 + c * B * 28 := by
  have h1 : (dictBytes 24 n : ℝ) = 7 + (n : ℝ) * 28 := by
    unfold dictBytes; push_cast; ring
  have h2 : ((n : ℝ)) * 28 ≤ (c * B) * 28 := by
    exact mul_le_mul_of_nonneg_right hdens (by norm_num)
  linarith

/-! ПОПРАВКА к чтению о постоянной плотности (P2-22). Третья точка, 18:43: 1 170 196 записей
на книгу 61.0 MB - накопленно 19.2 K на MB, а ПРИРОСТНАЯ плотность скакнула с 10.8 K/MB
(14:31-16:02) до 75.7 K/MB (16:02-18:43) - одна новая запись на 13.9 новых байтов. Код словаря
не менялся с 16:00, загрузки только обычные, через ствол. Изменились сами ДАННЫЕ: байтовая
энтропия `h1` загруженных кусков выросла с ~2.13 до ~2.58 nat/B за последние два окна по 20
загрузок. Данные с высокой энтропией реже повторяют 24-байтовые ключи внутри куска, зато почти
каждая позиция становится НОВЫМ ключом. Значит, плотность - свойство данных, а не константа:
`dictBytes_var_density` ограничивает словарь взвешенной суммой `Σ c i · B i` по доменам, а
`dictBytes_linear_bound` - частный случай `c i = c`. Числа записей на загрузку в журнале нет,
поэтому связь плотности с энтропией - гипотеза с двумя точками во времени, а не измерение. -/

/-- Рост при переменной плотности: если книга - это список доменов и `i`-й из `B i` байтов даёт
не более `c i · B i` записей, словарь ограничен величиной `7 + 28·Σ c i·B i` - взвешенной
суммой, в которой доминируют домены с высокой энтропией (большое `c`). -/
theorem dictBytes_var_density (doms : Finset ℕ) (B : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ)
    (hdens : (n : ℝ) ≤ ∑ i ∈ doms, c i * (B i : ℝ)) :
    (dictBytes 24 n : ℝ) ≤ 7 + 28 * ∑ i ∈ doms, c i * (B i : ℝ) := by
  have h1 : (dictBytes 24 n : ℝ) = 7 + (n : ℝ) * 28 := by
    unfold dictBytes; push_cast; ring
  rw [h1]
  have h2 : ((n : ℝ)) * 28 ≤ (∑ i ∈ doms, c i * (B i : ℝ)) * 28 := by
    exact mul_le_mul_of_nonneg_right hdens (by norm_num)
  linarith

/-! Точность дальнего словаря, измерено по файлам (18:51; `bypass_l.bin` даёт успехи на ключ,
`bypass_fail.bin` - отказы: счётчик 4 байта, затем длина ключа + ключ + счётчик отказов 2 байта).
1 187 529 записей, 40 816 182 успеха, 3 726 135 отказов: точность по голосам 0.9878; записи
хотя бы с одним отказом - 2.2 %. Точность слабо зависит от числа голосов (0.9941 у записей с
одним голосом, 0.9864 у 64+), при этом 88.3 % всех отказов сидят в 9.6 % самых частых записей -
потому что они отдают 79.1 % голосов. Значит, усечение по числу голосов не теряет точности
(отброшенные записи, если что, точнее), но и отказы не убирает. `kept_accuracy_num`: успехи
множества - сумма точностей его записей с весами по голосам. `dropped_le_kept_acc`: отброшенная
запись не точнее оставленной точности, если она не точнее каждой оставленной записи.
`truncation_keeps_accuracy`: отбрасывание таких записей не может понизить точность. -/

/-- Числитель точности - сумма точностей записей с весами по голосам. -/
theorem kept_accuracy_num {ι : Type*} (S : Finset ι) (s f : ι → ℝ)
    (hpos : ∀ i ∈ S, 0 < s i + f i) :
    (∑ i ∈ S, s i) = ∑ i ∈ S, (s i + f i) * (s i / (s i + f i)) := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hp : s i + f i ≠ 0 := ne_of_gt (hpos i hi)
  field_simp
/-- Атом: каждая отброшенная запись не точнее оставленной точности - потому что она не точнее
каждой ОСТАВЛЕННОЙ записи, а оставленная точность - взвешенное среднее их точностей. -/
theorem dropped_le_kept_acc {ι : Type*} (K : Finset ι) (s f : ι → ℝ) (hne : K.Nonempty)
    (hnn : ∀ i, 0 ≤ s i) (hfn : ∀ i, 0 ≤ f i)
    (hK : ∀ i ∈ K, 0 < s i + f i) (b : ι)
    (hord : ∀ a ∈ K, s b / (s b + f b) ≤ s a / (s a + f a)) :
    s b / (s b + f b) ≤ (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) := by
  classical
  have hW : 0 < ∑ i ∈ K, (s i + f i) := Finset.sum_pos (fun i hi => hK i hi) hne
  rw [le_div_iff₀ hW]
  have hnum : (∑ i ∈ K, s i) = ∑ i ∈ K, (s i + f i) * (s i / (s i + f i)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hp : s i + f i ≠ 0 := ne_of_gt (hK i hi); field_simp
  rw [hnum]
  calc s b / (s b + f b) * ∑ i ∈ K, (s i + f i)
      = ∑ i ∈ K, (s i + f i) * (s b / (s b + f b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i ∈ K, (s i + f i) * (s i / (s i + f i)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        exact mul_le_mul_of_nonneg_left (hord i hi) (add_nonneg (hnn i) (hfn i))
/-- Отбрасывание записей из `D` не может понизить точность по голосам, если каждая отброшенная
запись не точнее каждой оставленной: полная точность - взвешенное среднее `acc K` и точностей
отброшенных, а каждая отброшенная точность не больше `acc K`. -/
theorem truncation_keeps_accuracy {ι : Type*} [DecidableEq ι] (K D : Finset ι) (s f : ι → ℝ)
    (hdj : Disjoint K D) (hne : K.Nonempty)
    (hnn : ∀ i, 0 ≤ s i) (hfn : ∀ i, 0 ≤ f i)
    (hK : ∀ i ∈ K, 0 < s i + f i) (hD : ∀ i ∈ D, 0 < s i + f i)
    (hord : ∀ a ∈ K, ∀ b ∈ D, s b / (s b + f b) ≤ s a / (s a + f a)) :
    (∑ i ∈ K ∪ D, s i) / (∑ i ∈ K ∪ D, (s i + f i))
      ≤ (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) := by
  have hWK : 0 < ∑ i ∈ K, (s i + f i) := Finset.sum_pos hK hne
  have hWD : 0 ≤ ∑ i ∈ D, (s i + f i) := Finset.sum_nonneg (fun i _ => le_of_lt (hD i ‹i ∈ D›))
  have hsplitS : (∑ i ∈ K ∪ D, s i) = (∑ i ∈ K, s i) + (∑ i ∈ D, s i) := Finset.sum_union hdj
  have hsplitW : (∑ i ∈ K ∪ D, (s i + f i))
      = (∑ i ∈ K, (s i + f i)) + (∑ i ∈ D, (s i + f i)) := Finset.sum_union hdj
  have hDnum : (∑ i ∈ D, s i) = ∑ i ∈ D, (s i + f i) * (s i / (s i + f i)) :=
    kept_accuracy_num D s f hD
  have hDle : (∑ i ∈ D, s i)
      ≤ (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ D, (s i + f i)) := by
    rw [hDnum]
    have hmul : (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ D, (s i + f i))
        = ∑ i ∈ D, (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (s i + f i) := by rw [Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hnn b) (hfn b))
    exact dropped_le_kept_acc K s f hne hnn hfn hK b (fun a ha => hord a ha b hb)
  rw [hsplitS, hsplitW, le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have hDle' : (∑ i ∈ D, s i) * (∑ i ∈ K, (s i + f i))
      ≤ (∑ i ∈ K, s i) * (∑ i ∈ D, (s i + f i)) := by
    have hacc := hDle
    have hmul : (∑ i ∈ K, s i) = (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i))
        * (∑ i ∈ K, (s i + f i)) := by field_simp
    rw [hmul]
    calc (∑ i ∈ D, s i) * (∑ i ∈ K, (s i + f i))
      ≤ ((∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ D, (s i + f i)))
            * (∑ i ∈ K, (s i + f i)) := mul_le_mul_of_nonneg_right hacc hWK.le
      _ = ((∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ K, (s i + f i)))
            * (∑ i ∈ D, (s i + f i)) := by ring
  nlinarith

/-! Чем ЯВЛЯЮТСЯ отказы (19:00; 1 226 450 записей, 526 743 отказа). Код уже взвешивает голос по
нижней границе Клоппера-Пирсона (`bypass_rel`) и помечает запись мёртвой при `f >= n`, так что
правило «понижать отказные записи» дублировало бы его. Отказы - не шум: у 97.7 % записей их нет
(78.7 % голосов); 58.4 % всех отказов дают 6 048 контекстов с долей отказов 25-50 % - ключ, за
которым идут ДВА примерно равновероятных байта (первый из них: 19 359 успехов против 13 732
отказов). Запись хранит один байт, поэтому развилка оставляет одну ветвь и платит `-log p` на
другой. `branch_gain`: для хранимого байта вероятности `p` выигрыш от хранения обеих ветвей равен
`h p + log p = (1 - p) log (p / (1 - p))`; `branch_gain_pos`: строго положителен тогда и только
тогда, когда хранимый байт - мода (`p > 1/2`) - поправка к моей первой арифметике, где
положительность заявлялась при любом `p`. Измерено по файлам: 0.0139 nat на голос (2.5 % от 0.556
книги), 0.186 nat на голос на строго неоднозначных контекстах. -/

/-- Выигрыш от хранения обеих ветвей развилки, у которой хранимый байт имеет вероятность `p`:
запись с одной догадкой платит `-log p` на символ, запись с двумя ветвями платит энтропию `h p`. -/
theorem branch_gain {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    -p * Real.log p - (1 - p) * Real.log (1 - p) + Real.log p
      = (1 - p) * Real.log (p / (1 - p)) := by
  have hp : p ≠ 0 := ne_of_gt h0
  have hq : 1 - p ≠ 0 := sub_ne_zero.mpr h1.ne.symm
  rw [Real.log_div hp hq]
  ring
theorem branch_gain_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hm : 1 / 2 < p) :
    0 < -p * Real.log p - (1 - p) * Real.log (1 - p) + Real.log p := by
  rw [branch_gain h0 h1]
  have hq : 0 < 1 - p := by linarith
  have hr : 1 < p / (1 - p) := (one_lt_div hq).mpr (by linarith)
  have hlog : 0 < Real.log (p / (1 - p)) := (Real.log_pos_iff (by positivity)).mpr hr
  exact mul_pos (by linarith) hlog

/-! ПОПРАВКА к абзацу выше (P2-23). `h p + log p = (1 - p) log (p / (1 - p))` - верное
тождество, но это НЕ выигрыш второй ветви: его посылка «запись с одной догадкой платит `-log p` на
символ» не определена (догадка с весом 1 платит 0 или бесконечность). Числа 0.0139 и 0.186 nat на
голос, выведенные из него, сняты. Просмотр книги на 39 крупнейших неоднозначных контекстов
подтверждает развилки (третий кандидат: в среднем 4 % массы, но у нескольких по 5-20 продолжений).
Верное утверждение: голос за ОДИН байт не различает альтернативы, поэтому на стволе, который
ничего не знает, он стоит минимум `h p + (1 - p) log (m - 1)` (`oneByteVote_cost_floor`, 3.0 nat
при p = 0.585, m = 256), где запись с двумя ветвями платит `h p`. На стволе, который уже знает
второй байт, выигрыш равен 0. Значит, выигрыш второй ветви лежит в `[0, (1 - p) log 255]`, и файлы
его не локализуют: для этого нужна цена ствола на позициях развилок, то есть прогон с абляцией. -/

/-! ИТОГ этой абляции (HAGI_v2 29dddbf и 7c1d04b, 20:34-20:42). Шаг 1: ствол НЕ знает вторую
ветвь - его CE на позициях развилок выше на +0.555 nat на свежих доменах (1.70 против 1.14),
на +0.789 на старых (2.45 против 1.66), на +1.010 на средних (2.32 против 1.31): порог «< 0.3 =>
закрыто» превышен везде, так что шаг 2 был обоснован. Шаг 2, измерено на 6 отложенных доменах до
всяких изменений модели: развилки строго бинарны (93 % отказов уходят в одну альтернативу), но
занимают 1.12 % позиций (1 075 из 96 000); словарь на них уже помогает (-0.216 nat на позицию
против -0.307 в остальных местах); их доля общего выигрыша словаря - 0.8 % (-0.0024 nat). Верхняя
граница второй ветви: около 0.01 nat, против новой формулы усиления с двумя целями, для которой
нет формализации. НЕ принято (YAGNI); альтернативный байт накапливается на будущее. Итак, интервал
[0, (1 - p) log 255] выше решён на нижнем конце - не потому, что ствол знает ветвь, а потому что
развилки редки. -/

/-- Кросс-энтропия Бернулли минимальна при истинной вероятности: `CE p r - h p` равно
`p·D(r/p) + (1-p)·D((1-r)/(1-p))`, где `D x = x - 1 - Real.log x ≥ 0`. -/
theorem crossEntropy_ge_entropy {p r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) :
    -p * Real.log p - (1 - p) * Real.log (1 - p)
      ≤ -p * Real.log r - (1 - p) * Real.log (1 - r) := by
  have key : ∀ x > 0, (0:ℝ) ≤ x - 1 - Real.log x := fun x hx => by
    linarith [Real.log_le_sub_one_of_pos hx]
  have hrp : 0 < r / p := div_pos hr.1 hp.1
  have hq : 0 < (1 - r) / (1 - p) := div_pos (sub_pos.mpr hr.2) (sub_pos.mpr hp.2)
  have d1 := key _ hrp
  have d2 := key _ hq
  rw [Real.log_div (ne_of_gt hr.1) (ne_of_gt hp.1)] at d1
  rw [Real.log_div (sub_ne_zero.mpr hr.2.ne.symm)
      (sub_ne_zero.mpr hp.2.ne.symm)] at d2
  have hpnn : (0:ℝ) ≤ p := hp.1.le
  have hqnn : (0:ℝ) ≤ 1 - p := (sub_pos.mpr hp.2).le
  have s1 := mul_nonneg hpnn d1
  have s2 := mul_nonneg hqnn d2
  have e : (-p * Real.log r - (1 - p) * Real.log (1 - r))
      - (-p * Real.log p - (1 - p) * Real.log (1 - p))
      = p * (r / p - 1 - (Real.log r - Real.log p)) + (1 - p) * ((1 - r) / (1 - p) - 1
          - (Real.log (1 - r) - Real.log (1 - p))) := by
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne.symm
    field_simp [ne_of_gt hp.1, h1p]
    ring
  have hsub : (-p * Real.log r - (1 - p) * Real.log (1 - r))
      - (-p * Real.log p - (1 - p) * Real.log (1 - p)) ≥ 0 := by
    rw [e]
    exact add_nonneg s1 s2
  have := sub_nonneg.mp hsub
  linarith
/-- Голос за ОДИН байт не различает альтернативы: какую вероятность `r` он ни ставит на свой
байт, остальное равномерно размазывается по другим `m - 1` байтам, так что его ожидаемая цена
равна `CE p r + (1 - p) Real.log (m - 1)` и не меньше `h p + (1 - p) Real.log (m - 1)`. -/
theorem oneByteVote_cost_floor {p r m : ℝ} (hp : p ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (hm : 1 < m) :
    -p * Real.log r - (1 - p) * Real.log ((1 - r) / (m - 1))
      ≥ -p * Real.log p - (1 - p) * Real.log (1 - p) + (1 - p) * Real.log (m - 1) := by
  have hrp : 0 < 1 - r := sub_pos.mpr hr.2
  have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm.ne.symm
  rw [Real.log_div hrp.ne' hm1]
  have h := crossEntropy_ge_entropy hp hr
  linarith

/-! Ответ кодового агента на P2-20/21/22 (b18ee9f, 19:08) и что он меняет здесь. (а) Усечение
по числу голосов ОТВЕРГНУТО измерением: точность на отложенных данных не зависит от счётчика
(0.968 при n~10, 0.972 при n~20, 0.976 при n~30); 88 % записей с одним голосом встречаются снова
в других доменах, а 50 315 из 438 796 (11.5 %) ожили за четыре загрузки. `truncation_keeps_accuracy`
была верна, но отвечала не на тот вопрос: отбрасывание записей стоит ПОКРЫТИЯ, а не точности.
На 19:38 отбрасывание n = 1 освободило бы 14.22 MB (40 % файла), а с ним и каждое будущее
попадание по этим ключам. (б) `bypass_stat` теперь пишется (дефект is_new глушил его во всех
208 из 208 загрузок): на свежих доменах дальний словарь отвечает на 27-39 % позиций с точностью
0.96-0.98. -/

/-- Покрытие отвечающего множества: доля всех голосов, которую оно отдаёт. Отбрасывание записей,
несущих голоса, понижает покрытие, какова бы ни была их точность, - о рычаге
`truncation_keeps_accuracy` здесь ничего не сказано. (HAGI_v2: 88 % записей с одним голосом
встречаются снова; 11.5 % ожили.) -/
theorem truncation_loses_coverage {ι : Type*} [DecidableEq ι] (K D : Finset ι) (s f : ι → ℝ)
    (hdj : Disjoint K D) (hnn : ∀ i, 0 ≤ s i) (hfn : ∀ i, 0 ≤ f i)
    (hD : 0 < ∑ i ∈ D, (s i + f i)) :
    (∑ i ∈ K, (s i + f i)) / (∑ i ∈ K ∪ D, (s i + f i)) < 1 := by
  have e : (∑ i ∈ K ∪ D, (s i + f i)) = (∑ i ∈ K, (s i + f i)) + ∑ i ∈ D, (s i + f i) :=
    Finset.sum_union hdj
  have hk : 0 ≤ ∑ i ∈ K, (s i + f i) := Finset.sum_nonneg (fun i _ => add_nonneg (hnn i) (hfn i))
  rw [e, div_lt_one (by linarith)]
  linarith

/-! Продолжение по P2-24, с прогнозом, записанным ДО измерения. Гипотеза (б) «повтор не считает
успехи, поэтому старые домены сохраняют записи с n = 1»: ПРОГНОЗ - доля n = 1 минимум на 5
пунктов выше на старшем квартиле; ИЗМЕРЕНО 11.5 / 5.1 / 3.8 / 11.7 % по квартилям возраста -
ОТВЕРГНУТО, повтор считает успехи (optimal_lm.py:780). Ключи средних квартилей просто
отсутствуют в словаре (0.27-0.33 от разных ключей против 0.52 на новейших), а не мертвы.
Далее механизм, который важен: BYPASS_L_MIN = 3 - запись голосует только при n >= 3, поэтому
мои прежние доли ответов считали и записи, которые не отвечают. ЗАМОРОЖЕННЫЙ прогноз: доли
падают примерно на пятую часть с сохранением порядка квартилей; ИЗМЕРЕНО 0.38 / 0.31 / 0.41 /
0.49 (было 0.45 / 0.34 / 0.43 / 0.58): порядок сохранён, старший почти не сдвинулся, новейший
потерял шестую часть. Разрыв старых и новых сужается до 0.49 против 0.38.
`threshold_shrinks_coverage`: повышение порога никогда не отвечает на большем числе позиций.
`threshold_drops_the_marginal`: оно отвечает на строго меньшем, как только одна запись стоит
ровно на старом пороге. Ничто из этого не говорит, что точность растёт. -/

/-- Порог по числу голосов меняет покрытие на уверенность. Повышение порога с `k` до `k + 1`
никогда не отвечает на большем числе позиций, а на строго меньшем - как только какая-то запись
стоит ровно на `k`. Здесь ничего не сказано, что точность растёт, - это отдельное утверждение.
(HAGI_v2: BYPASS_L_MIN = 3; по квартилям возраста доменов доля отвечающих при n >= 1 равна
0.45/0.34/0.43/0.58, при n >= 3 равна 0.38/0.31/0.41/0.49 - старший почти не сдвинулся, новейший
потерял шестую часть.) -/
theorem threshold_shrinks_coverage {ι : Type*} (E : Finset ι) (s : ι → ℕ) (k : ℕ) :
    (E.filter (fun i => k + 1 ≤ s i) : Finset ι) ⊆ E.filter (fun i => k ≤ s i) := by
  intro i hi
  rw [Finset.mem_filter] at hi
  obtain ⟨_, hi⟩ := hi
  exact Finset.mem_filter.mpr ⟨by assumption, le_trans (Nat.le_succ k) hi⟩
theorem threshold_drops_the_marginal {ι : Type*} [DecidableEq ι] (E : Finset ι) (s : ι → ℕ) (k : ℕ)
    (h : ∃ i ∈ E, s i = k) :
    (E.filter (fun i => k + 1 ≤ s i) : Finset ι) ≠ E.filter (fun i => k ≤ s i) := by
  obtain ⟨i, hiE, hi⟩ := h
  intro heq
  have hm : i ∈ E.filter (fun j => k ≤ s j) := by simp [hiE, hi]
  have : i ∈ E.filter (fun j => k + 1 ≤ s j) := by rw [heq]; exact hm
  rw [Finset.mem_filter] at this
  obtain ⟨_, h2⟩ := this
  rw [hi] at h2
  exact Nat.not_succ_le_self k h2

/-! **Короткий словарь инертен, когда длинный покрывает все его позиции.**

Измерено (`docs/PRIORITY-FIXES.md` P2-249): обнуление `bypass_t3` (39 346 записей,
ключ `3` Б) даёт **ровно `0.0000`** бит/байт на **5** доменах, а `bypass_t5`
(635 342, ключ `5` Б) **необходим** (`+0.0027…+0.3734` — на позициях `19…22` дальнего
контекста ещё нет). Причина инертности `t3` структурная: в `bypass_apply`
(`optimal_lm.py:1113`) дальний словарь `bypass_l` спрашивается **первым** и на
попадании делает `continue`; `t3` доходит только до позиций, где `bypass_l`
промахнулся, а для `t3` таких нет. Память `CompactDict` (`слотов × (L+1+2+1+4)`
байт): `t3` — `1.4` МБ, удаляется бесплатно.

**ОТЗЫВ.** Прежняя редакция этого абзаца утверждала то же про `t5` по замеру P2-248;
замер был неверен (мутация **CPU-копии** `_cpu_model` и утечка через `_CPU_CACHE`),
для `t5` покрытие **не** полное, гипотеза о его инертности отвергнута.

`shorter_dict_contribution` — при приоритете длинного словаря вклад короткого равен
сумме весов только на позициях, которые длинный **не** покрыл.
`shorter_dict_inert_of_covered` — если множество попаданий короткого содержится в
множестве попаданий длинного, вклад короткого равен **нулю**.

**Область.** Теорема — о покрытии позиций, а не о точности: она говорит, что короткий
словарь не может **добавить** голосов, если длинный уже ответил. Про качество самих
голосов (`BYPASS_T5_W` против `BYPASS_L_W`) здесь ничего не сказано. -/

/-- **Вклад короткого словаря при приоритете длинного.** Позиции `S` (попадания
    короткого), из которых вычтены позиции `Lgt` (попадания длинного), — только там
    короткий успевает ответить; его вклад равен сумме весов на остатке. -/
theorem shorter_dict_contribution {ι : Type*} [DecidableEq ι] (S Lgt : Finset ι)
    (w : ι → ℝ) :
    (∑ i ∈ S \ Lgt, w i) = (∑ i ∈ S, w i) - (∑ i ∈ S ∩ Lgt, w i) := by
  have h := Finset.sum_sdiff (f := w) (s₁ := S ∩ Lgt) (h := Finset.inter_subset_left)
  have e : S \ (S ∩ Lgt) = S \ Lgt := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [e] at h
  linarith

/-- **Короткий словарь инертен, если длинный покрывает все его позиции.** При
    `S ⊆ Lgt` вклад короткого равен нулю — каковы бы ни были его веса. -/
theorem shorter_dict_inert_of_covered {ι : Type*} [DecidableEq ι] (S Lgt : Finset ι)
    (w : ι → ℝ) (h : S ⊆ Lgt) :
    (∑ i ∈ S \ Lgt, w i) = 0 := by
  rw [Finset.sdiff_eq_empty_iff_subset.mpr h, Finset.sum_empty]

end Hagi.Model
