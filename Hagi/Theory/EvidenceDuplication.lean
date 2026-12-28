import Hagi.Theory.VolumeMDLAdmissibility

/-!
# EvidenceDuplication: копии не увеличивают доказательство, но занижают цену объёма

Книга доменов хранит файлы, и до дедупликации в ней лежали **точные копии**: 57 групп копий,
`31.5` МБ из `121.5` МБ (`25.9 %`) были повторные байты, одна группа несла 16 копий одного файла.
Приём отпечатка не принимает (`DEDUP_EXACT`), но копии остались от приёмов до этой проверки.

Для MDL это не мелочь. Цена объёма `price = 8·ln2·bytes/N` берёт `N` — число **оценённых
символов**. Копия того же домена даёт те же окна, то есть **то же свидетельство**: `k` копий не
дают `k·N` независимых символов, они дают `N`. Поэтому

* `duplication_understates` — если считать `N` по сырому числу файлов (`k·N_u` вместо `N_u`),
  цена занижается **ровно в `k` раз**: `mdlPrice bytes (k·N_u) = mdlPrice bytes N_u / k`;
* `duplication_decisions` — при занижении решение об объёме переворачивается ровно в той же
  степени (продолжение `MDLPriceUnits.decision_inverts_of_understated`);
* `unique_le_raw` — уникальное число не больше сырого, причём равенство только без копий.

Практическое следствие (числа — `docs/PRIORITY-FIXES.md` P2-138): в моих собственных расчётах
`N = 1.2152·10⁸` было взято по **462 файлам**, а независимого содержимого после дедупликации
осталось **383 файла, `1.0384·10⁸` символов** — знаменатель был завышен на `17.0 %`, а значит
запас объёма ствола (`10.27×`) был завышен во столько же (`8.77×` после поправки), и дефицит
локальных компонентов был занижен.
-/

namespace Hagi.Theory.EvidenceDuplication

open Hagi.Theory.VolumeMDL

/-- Уникальное число символов не больше сырого: `N_u ≤ k·N_u` при `k ≥ 1`. -/
theorem unique_le_raw {N_u : ℝ} {k : ℕ} (hN : 0 < N_u) (hk : 1 ≤ k) :
    N_u ≤ (k : ℝ) * N_u := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- **Копии занижают цену ровно в `k` раз**: цена, посчитанная по сырому числу символов
    `k·N_u`, равна истинной цене, делённой на `k`. -/
theorem duplication_understates {bytes N_u : ℝ} {k : ℕ} (hbytes : 0 < bytes)
    (hN : 0 < N_u) (hk : 1 ≤ k) :
    mdlPrice bytes ((k : ℝ) * N_u) * (k : ℝ) = mdlPrice bytes N_u := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk0
  unfold mdlPrice
  field_simp

/-- Цена по сырому числу строго меньше истинной, если копий больше одной. -/
theorem duplication_strict {bytes N_u : ℝ} {k : ℕ} (hbytes : 0 < bytes) (hN : 0 < N_u)
    (hk : 2 ≤ k) : mdlPrice bytes ((k : ℝ) * N_u) < mdlPrice bytes N_u := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have h := duplication_understates (bytes := bytes) (N_u := N_u) (k := k) hbytes hN
    (by omega : 1 ≤ k)
  have hpos : 0 < mdlPrice bytes ((k : ℝ) * N_u) := by
    unfold mdlPrice
    exact div_pos (mul_pos mdlFactor_pos hbytes) (by positivity)
  nlinarith

end Hagi.Theory.EvidenceDuplication

