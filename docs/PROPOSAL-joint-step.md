# PROPOSAL 4 — одновременный сертифицированный шаг ствол+head

> Назначение: дать сертификат одновременному шагу (ствол, head) вместо чередования по циклам.
> Источник истины: доказательства Hagi.Training.JointTrunkHead (модуль `Hagi/Training/JointTrunkHead.lean`), якоря заморожены Freeze.

## Постановка

### Контекст

HAGI_v2 чередует фазы с замороженным экстрактором и фазы только head
(двойник в primes: `Hagi.Training.AlternatingJoint`,
`alternating_trajectory_bound_derived`): ствол двигается только на границах
приёма. У ОДНОВРЕМЕННОГО шага (ствол, head) сертификата не было (метка
`crmsm_joint_separation`).

## Формулы и якоря Lean

Главная теорема (`Hagi.Training.JointTrunkHead`):

- `joint_head_trunk_step_le` — для совместного хода
  `m' = jointUpdate m bs' x t tgt` (новые блоки ствола bs' И новый
  head θ' за ОДИН переход):

  `CE(t, lm m') ≤ CE(t, lm m) − 2A²/R² + 2·HL·dd`

  где −2A²/R² — сертифицированное снижение head на СТАРЫХ признаках
  (`Hagi.Model.ceOneHot_safeStep_le_residual`, где
  A = `Hagi.Model.ceAlignment`, R = `Hagi.Model.ceStepRange`), а
  2·HL·dd — канал повреждения от ствола: липшицевость CE по логитам 2
  (`ce_head_lipschitz_in_logits`) × сдвиг логитов ≤ `headLip`·dd
  (`trunk_disp_logit_le`, `Hagi.Model.LMCompose.headLip`), где dd —
  ИЗМЕРЕННОЕ смещение ствола
  (`∀ v, |lmTrunk bs' − lmTrunk m.blocks| ≤ dd` — связанная переменная, не
  выводимая величина).
- `joint_step_commit_strict` — если `2·HL·dd < 2A²/R²`, совместный шаг
  СТРОГО уменьшает CE: критерий приёмки drop>0 для
  `commit_drop_checked` (интерфейс не меняется).
- Параметрические константы смещения ствола (выводимы для приведённых ниже
  атомов; формулы для произвольных стволов нет):
  - `rms_gain_param_disp` / `provenTrunk_gain_param_disp` — ход усиления
    RMSNorm: смещение ≤ √n·Σ|Δg| (насыщение
    `rmsN_coord_le`: нормированный выход ≤ √n на координату);
  - `mlp_param_lip` / `certifiedMLP_param_dPre` /
    `provenTrunk_mlp_param_disp` — ход весов MLP:
    ≤ n·Z·(F₁‖ΔW₂‖ + F₂‖ΔW₁‖) на позицию (Z = норма входа,
    F₁,F₂ = нормы Фробениуса СТАРОЙ/НОВОЙ матриц весов).
- Компромисс — `joint_bound_beats_alternating_bound`: за k шагов
  совместная гарантия `L0 − k(2A²/R²) + k·2·HL·dd` бьёт гарантию
  чередования `L0 − k·Δh + damageB` ровно когда
  `k·(2A²/R² − 2·HL·dd) > k·Δh − damageB` (Δh = снижение head за шаг
  в режиме замороженного экстрактора, damageB = повреждение на границе
  при чередовании, ср. `alternating_trajectory_bound_derived`).
  Обе сравниваемые величины — ВЕРХНИЕ оценки гарантий, а не траектории.

## Ссылки на код

Минимальный diff на Python

```python
def joint_certified_step(self, batch, trunk_upd, head_upd):
    # 1) head part on OLD features (existing certified head step):
    A, R = self._alignment_range(batch)          # ceAlignment, ceStepRange
    eta = 4 * A / (R * R) if R > 0 else 1.0      # safeStepSize
    cert_head = 2 * A * A / (R * R)              # ceOneHot_safeStep_le_residual
    # 2) MEASURE the trunk displacement dd (do NOT derive it):
    HL = self.head_lip(head_upd)                 # sum |headW * theta| per token
    logits_old = self.forward_trunk(self.blocks, batch)
    logits_new = self.forward_trunk(trunk_upd, batch)
    dd = (logits_new - logits_old).abs().amax().item() / HL   # logit shift <= HL*dd
    # 3) joint certificate:
    damage = 2.0 * HL * dd
    if damage < cert_head:                       # joint_step_commit_strict
        self.blocks, self.head = trunk_upd, head_upd
        return cert_head - damage                # certified joint drop > 0
    return 0.0                                   # HOLD: keep alternating this cycle
```

## Измерения

Контрольные числа

Игрушечная LM, head по словарю из 4 токенов над 2 признаками, измеренное
смещение ствола (сдвигает признак 2 на 1/20):

- R = 0.9261, A = 0.5932 ⇒ cert_head = 0.820609 (η = 2.767);
- измеренный сдвиг логитов ⇒ damage = 2·HL·dd = 0.100000;
- совместная оценка: CE_joint = −2.210826 ≤ bound = −0.124713 (верно);
- строгая фиксация срабатывает: damage 0.100 < cert 0.8206 ⇒
  сертифицированное совместное снижение 0.7206 > 0;
- «совместно против чередования» за k = 8 циклов (чередование: Δh =
  0.7·cert_head — снижения head при замороженном экстракторе, повреждение на
  границе damageB = 8·damage): совместный итог 5.765 > итог чередования
  3.795 — в точности арифметика `joint_bound_beats_alternating_bound`.

### Критерий проверки

На каждую попытку совместного шага измерять РЕАЛЬНОЕ изменение CE и
требовать `real_drop ≥ cert_head − damage` на КАЖДОМ зафиксированном шаге
полного прогона. Дополнительно логировать ветку HOLD: как только
`damage ≥ cert_head`, шаг нужно пропустить (HOLD) и использовать путь
чередования — считать HOLD; если HOLD доминируют (>50% циклов), совместный
режим на этой нагрузке себя не окупает (см. границы).

## Границы

- dd — ИЗМЕРЕННАЯ связанная переменная, а не выводимая величина:
  параметрической формулы смещения ствола для произвольных стволов нет (метка
  `crmsm_joint_separation` остаётся); выведенные константы есть только для
  атомов усиления RMSNorm и весов MLP — и они выводимы, но не точны.
- Перекрёстный член (взаимодействие шага head и хода ствола) ПОГЛОЩАЕТСЯ
  в 2·HL·dd через неравенство треугольника, а не сокращается: повреждение
  платится на КАЖДОМ совместном шаге, тогда как чередование платит своё
  пограничное повреждение один раз за k-цикл — совместный режим выигрывает
  только внутри окна `joint_bound_beats_alternating_bound` (большое A/R²,
  малое dd).
- Теорема сравнения сравнивает ГАРАНТИИ (верхние оценки), а не траектории:
  проигрывающий прогон с чередованием в реальности может быть лучше; арбитр —
  цикл (e).
- Измерение смещения ствола требует одного лишнего forward на шаг (логиты
  старого и нового ствола) — двойная стоимость forward ствола на батчах
  совместного шага.
- Якоря заморожены в primes; перепроверить перед переносом.

## Статус и условия повторного одобрения

Только теория (PENDING).
