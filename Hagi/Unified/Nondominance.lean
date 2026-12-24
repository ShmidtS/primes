/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Information.MixWeights
import Hagi.Unified.IdealModel4

/-!
# Nondominance: пер-позиционная смесь «словарь ∨ ствол» и три альтернативы

Без нижней границы по классу единственный достижимый вид утверждения об оптимальности
архитектуры — недоминируемость по именованному списку альтернатив (UNIFIED-THEORY, O3).
Позиции `s`; на позиции `i` словарь даёт вероятность `Q i`, ствол — `P i`. Конфигурации:
`pos` — пер-позиционный выбор лучшего (HAGI), `sym` — чистый словарь (`W = 0`), `neu` — чистый
ствол (`W = 1`), `glob` — глобальная смесь с одним весом на все позиции. Оси `IdealModel4`:
obj = суммарная CE (меньше лучше), risk = 0, bytes, flops — параметры цены.

Аудит (1.1.5): `pos` — oracle-выбор лучшего по истинным `P i`, `Q i`; это верхняя граница
достижимого качества, а не конфигурация HAGI. Цена ошибки селектора — в `pos_le_selector`,
`pos_lt_selector_of_mistake`, `selector_eq_pos_of_le`.

Результаты: `pos_strictly_better` — при расщеплении знаков (где-то лучше словарь, где-то ствол)
`pos` строго лучше каждой из трёх альтернатив по качеству; `pos_nondominated` — тогда ни одна из
них не доминирует `pos`, если её цена не меньше цены `pos` (цена универсальности — явная посылка);
`glob_dominated_by_pos` — глобальная смесь доминируется `pos`, если цена `pos` не больше её цены;
`sym_dominates_without_split` — без расщепления знаков чистый словарь доминирует `pos` при
меньшей цене (граница результата: утверждение верно только для смешанных данных).
-/

namespace Hagi.Unified.Nondominance

open Hagi.Information.MixWeights Hagi.Unified.IdealModel4

variable {ι : Type*} (P Q : ι → ℝ) (s : Finset ι)

/-- Четыре конфигурации. -/
inductive Conf where
  | pos : Conf
  | sym : Conf
  | neu : Conf
  | glob : Conf

/-- Качество конфигурации: суммарная CE. У `pos` — лучший из двух на каждой позиции;
у остальных — глобальный вес `0` (словарь), `1` (ствол), `W` (смесь). -/
noncomputable def objConf (W : ℝ) : Conf → ℝ
  | Conf.pos => ∑ i ∈ s, mixlossBest (P i) (Q i)
  | Conf.sym => mixsum 0 P Q s
  | Conf.neu => mixsum 1 P Q s
  | Conf.glob => mixsum W P Q s

/-- Оси `IdealModel4`: качество — CE конфигурации (при глобальном весе `W` для `glob`),
риск — 0, байты и FLOPs — из таблицы цены `cost`. -/
noncomputable def axes (W : ℝ) (cost : Conf → ℝ × ℝ) : Axes4 Conf where
  obj := objConf P Q s W
  risk := fun _ => 0
  bytes := fun c => (cost c).1
  flops := fun c => (cost c).2

/-- **Пер-позиционный выбор строго лучше всех трёх альтернатив по качеству** при расщеплении
знаков: есть позиция, где словарь строго лучше, и позиция, где строго лучше ствол.

Аудит (1.1.5): `pos` выбирает лучшего по ИСТИННЫМ `P i`, `Q i` — это oracle-верхняя
граница, а не реализуемая HAGI конфигурация (HAGI выбирает по оценкам вероятности и
платит за ошибки селектора). Реализуемая версия с явной ценой ошибки — `pos_le_selector`,
`pos_lt_selector_of_mistake`, `selector_eq_pos_of_le` ниже; при обучении на одной и той же
выборке селектор на базе `P`, `Q` реализуем только если они оценены честно (hold-out). -/
theorem pos_strictly_better (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (i₀ j₀ : ι) (hi₀ : i₀ ∈ s) (hj₀ : j₀ ∈ s) (hi : P i₀ < Q i₀) (hj : Q j₀ < P j₀)
    (W : ℝ) (hW : 0 < W) (hW1 : W < 1) (c : Conf) (hc : c ≠ Conf.pos) :
    objConf P Q s W Conf.pos < objConf P Q s W c := by
  have hsplit : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ∑ i ∈ s, mixlossBest (P i) (Q i) < mixsum w P Q s :=
    fun w hw hw1 => mixsum_strict_of_split_signs P Q s hP hQ i₀ j₀ hi₀ hj₀ hj hi w hw hw1
  cases c with
  | pos => exact absurd rfl hc
  | sym => exact hsplit 0 (by norm_num) (by norm_num)
  | neu => exact hsplit 1 (by norm_num) (by norm_num)
  | glob => exact hsplit W hW.le hW1.le

/-- **Недомоминируемость `pos` при равной или большей цене альтернатив** (цена универсальности:
пер-позиционный выбор хранит и исполняет обоих экспертов). -/
theorem pos_nondominated (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (i₀ j₀ : ι) (hi₀ : i₀ ∈ s) (hj₀ : j₀ ∈ s) (hi : P i₀ < Q i₀) (hj : Q j₀ < P j₀)
    (W : ℝ) (hW : 0 < W) (hW1 : W < 1) (cost : Conf → ℝ × ℝ)
    (hcost : ∀ c, c ≠ Conf.pos → (cost Conf.pos).1 ≤ (cost c).1 ∧ (cost Conf.pos).2 ≤ (cost c).2) :
    ∀ c, ¬ Dominates4 Conf (axes P Q s W cost) Conf.pos c := by
  intro c hdom
  rcases hdom with ⟨hobj, hrisk, hbytes, hflops, hstrict⟩
  by_cases hc : c = Conf.pos
  · subst hc
    rcases hstrict with h | h | h | h
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
  · have hlt := pos_strictly_better P Q s hP hQ i₀ j₀ hi₀ hj₀ hi hj W hW hW1 c hc
    exact absurd hobj (not_le_of_gt hlt)

/-- **Несравнимость с более дешёвой чистой альтернативой** — рабочий случай: чистый словарь
дешевле по байтам, но строго хуже по качеству. Тогда ни одна конфигурация не доминирует другую:
`pos` не доминируется (качество), альтернатива не доминируется (цена). -/
theorem pos_incomparable_with_cheaper (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (i₀ j₀ : ι) (hi₀ : i₀ ∈ s) (hj₀ : j₀ ∈ s) (hi : P i₀ < Q i₀) (hj : Q j₀ < P j₀)
    (W : ℝ) (hW : 0 < W) (hW1 : W < 1) (cost : Conf → ℝ × ℝ) (c : Conf) (hc : c ≠ Conf.pos)
    (hb : (cost c).1 < (cost Conf.pos).1) :
    ¬ Dominates4 Conf (axes P Q s W cost) Conf.pos c ∧ ¬ Dominates4 Conf (axes P Q s W cost) c Conf.pos := by
  have hlt := pos_strictly_better P Q s hP hQ i₀ j₀ hi₀ hj₀ hi hj W hW hW1 c hc
  constructor
  · intro ⟨hobj, _⟩; exact absurd hobj (not_le_of_gt hlt)
  · intro ⟨_, _, hbytes, _⟩
    have hb' : (axes P Q s W cost).bytes c < (axes P Q s W cost).bytes Conf.pos := hb
    exact absurd hbytes (not_le_of_gt hb')

/-- **Глобальная смесь доминируется `pos`**, если `pos` не дороже: `pos` строго лучше по
качеству и не хуже по байтам и FLOPs. -/
theorem glob_dominated_by_pos (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (i₀ j₀ : ι) (hi₀ : i₀ ∈ s) (hj₀ : j₀ ∈ s) (hi : P i₀ < Q i₀) (hj : Q j₀ < P j₀)
    (W : ℝ) (hW : 0 < W) (hW1 : W < 1) (cost : Conf → ℝ × ℝ)
    (hb : (cost Conf.pos).1 ≤ (cost Conf.glob).1) (hf : (cost Conf.pos).2 ≤ (cost Conf.glob).2) :
    Dominates4 Conf (axes P Q s W cost) Conf.glob Conf.pos := by
  unfold axes Dominates4
  have hlt : objConf P Q s W Conf.pos < objConf P Q s W Conf.glob :=
    pos_strictly_better P Q s hP hQ i₀ j₀ hi₀ hj₀ hi hj W hW hW1 Conf.glob (by intro h; exact Conf.noConfusion h)
  exact ⟨hlt.le, le_refl _, hb, hf, Or.inl hlt⟩

/-- **Граница результата: без расщепления знаков чистый словарь доминирует `pos`**, если он
строго дешевле по байтам и не дороже по FLOPs. Утверждение о недоминируемости верно только для
смешанных данных — там, где всюду лучше один эксперт, универсальная модель проигрывает. -/
theorem sym_dominates_without_split (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hle : ∀ i ∈ s, P i ≤ Q i) (cost : Conf → ℝ × ℝ)
    (hb : (cost Conf.sym).1 < (cost Conf.pos).1) (hf : (cost Conf.sym).2 ≤ (cost Conf.pos).2) :
    Dominates4 Conf (axes P Q s W cost) Conf.pos Conf.sym := by
  have hbest : ∀ i ∈ s, mixlossBest (P i) (Q i) = mixloss 0 (P i) (Q i) := by
    intro i hi'
    unfold mixlossBest
    apply min_eq_left
    exact mixloss_le_of_p_le_q 1 (P i) (Q i) (hP i hi') (hQ i hi') (hle i hi') (by norm_num) (by norm_num)
  unfold Dominates4
  have hobj : mixsum 0 P Q s ≤ ∑ i ∈ s, mixlossBest (P i) (Q i) := by
    calc mixsum 0 P Q s = ∑ i ∈ s, mixlossBest (P i) (Q i) :=
          Finset.sum_congr rfl (fun i hi' => (hbest i hi').symm)
      _ ≤ _ := le_refl _
  have hb' : (axes P Q s W cost).bytes Conf.sym < (axes P Q s W cost).bytes Conf.pos := hb
  exact ⟨hobj, le_refl _, hb'.le, hf, Or.inr (Or.inr (Or.inl hb'))⟩

/-! ### Жёсткий селектор (top-1 MoE с двумя экспертами)

Селектор `σ : ι → Bool` на каждой позиции выбирает эксперта: `true` — ствол (`P`), `false` — словарь
(`Q`). Это top-1 маршрутизация с двумя экспертами; `pos` — идеальный селектор (лучший по позиции). -/

/-- CE жёсткого селектора: сумма по позициям CE выбранного эксперта. -/
noncomputable def objSel (σ : ι → Bool) : ℝ :=
  ∑ i ∈ s, if σ i then mixloss 1 (P i) (Q i) else mixloss 0 (P i) (Q i)

/-- **Идеальный селектор не хуже любого жёсткого**: на каждой позиции выбранный не лучше лучшего. -/
theorem pos_le_selector (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i) (σ : ι → Bool)
    (W : ℝ) : objConf P Q s W Conf.pos ≤ objSel P Q s σ := by
  have h : ∀ i ∈ s, mixlossBest (P i) (Q i) ≤ if σ i then mixloss 1 (P i) (Q i) else mixloss 0 (P i) (Q i) := by
    intro i hi'
    cases hb : σ i with
    | true => exact (mixlossBest_le 1 (P i) (Q i) (hP i hi') (hQ i hi') (by norm_num) (by norm_num)).trans_eq rfl
    | false => exact (mixlossBest_le 0 (P i) (Q i) (hP i hi') (hQ i hi') (by norm_num) (by norm_num)).trans_eq rfl
  simp only [objConf, objSel]
  exact Finset.sum_le_sum h

/-- **Один ошибочный маршрут — строго хуже идеального селектора**: если на позиции `i₀` ствол
строго лучше словаря, а селектор выбрал словарь, то `pos` строго лучше `σ` по качеству. -/
theorem pos_lt_selector_of_mistake (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hj : Q i₀ < P i₀) (σ : ι → Bool) (hσ : σ i₀ = false) (W : ℝ) :
    objConf P Q s W Conf.pos < objSel P Q s σ := by
  have hterm : ∀ i ∈ s, mixlossBest (P i) (Q i) ≤ if σ i then mixloss 1 (P i) (Q i) else mixloss 0 (P i) (Q i) := by
    intro i hi'
    cases hb : σ i with
    | true => exact (mixlossBest_le 1 (P i) (Q i) (hP i hi') (hQ i hi') (by norm_num) (by norm_num)).trans_eq rfl
    | false => exact (mixlossBest_le 0 (P i) (Q i) (hP i hi') (hQ i hi') (by norm_num) (by norm_num)).trans_eq rfl
  have hstrict : mixlossBest (P i₀) (Q i₀) < if σ i₀ then mixloss 1 (P i₀) (Q i₀) else mixloss 0 (P i₀) (Q i₀) := by
    rw [hσ]
    have h1 : mixloss 1 (P i₀) (Q i₀) < mixloss 0 (P i₀) (Q i₀) :=
      mixloss_lt_of_lt_right 0 (P i₀) (Q i₀) (hP i₀ hi₀) (hQ i₀ hi₀) hj (by norm_num) (by norm_num)
    exact (min_le_right _ _).trans_lt h1
  simp only [objConf, objSel]
  exact Finset.sum_lt_sum hterm ⟨i₀, hi₀, hstrict⟩

/-- **Жёсткий селектор догоняет `pos` по качеству только совпадением**: если его CE не хуже,
он равен CE `pos` (идеальный роутер). Вместе с `pos_lt_selector_of_mistake`: любой ошибочный
маршрут строго хуже, поэтому top-1 MoE не доминирует `pos`, а `pos` доминирует его при
не большей цене. -/
theorem selector_eq_pos_of_le (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (σ : ι → Bool) (W : ℝ) (hobj : objSel P Q s σ ≤ objConf P Q s W Conf.pos) :
    objSel P Q s σ = objConf P Q s W Conf.pos :=
  le_antisymm hobj (pos_le_selector P Q s hP hQ σ W)


/-- **O3 для произвольных попозиционных смесей (внимание, плотная маршрутизация, любая
обученная схема).** Любая модель, чей ответ на позиции `i` есть смесь словаря и ствола с каким-то
весом `w i` — попозиционный вентиль, голова внимания, маршрутизируемый FFN над теми же двумя
экспертами — имеет суммарную ошибку не меньше, чем `pos`. Значит, ни одна такая модель не
доминирует `pos` по качеству; обыграть её можно только по цене. Это закрывает O3 для
оставшихся альтернатив в рамках «двух экспертов»: плотный FFN и внимание — это вентили над
экспертами, а вентиль не может обыграть выбор лучшего эксперта на каждой позиции. -/
theorem pos_le_any_positional_mixture (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    objConf P Q s 0 Conf.pos ≤ ∑ i ∈ s, mixloss (w i) (P i) (Q i) := by
  unfold objConf
  exact Finset.sum_le_sum fun i hi => mixlossBest_le (w i) (P i) (Q i) (hP i hi) (hQ i hi)
    (hw i hi).1 (hw i hi).2
end Hagi.Unified.Nondominance
