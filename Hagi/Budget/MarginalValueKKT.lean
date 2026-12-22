import Mathlib.Tactic
import Hagi.Budget.DesignOpt
import Hagi.Budget.WaterFilling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MarginalValueKKT — закон предельной ценности как необходимое условие оптимума

Сепарабельная задача `max ∑ e_j(x_j)` при `x ≥ 0`, `∑ c_j x_j ≤ B` (`c_j > 0`). Если `x*` —
максимум, `x_k* > 0` (активный механизм), `x_j* = 0` (неактивный), то предельная ценность на
единицу цены у неактивного не превосходит таковую у активного: `d_j / c_j ≤ d_k / c_k`.
Односторонние производные заданы в ε-форме. Иначе перенос малого `ε` бюджета из `k` в `j`
строго улучшает цель. Внутренний случай даёт равенство отношений —
`DesignOpt.shadow_price_sum_identity` при `λ = d_k / c_k`. -/

namespace Hagi.Budget.MarginalValueKKT

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Правая производная в `0` в ε-форме. -/
def RightDeriv0 (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → |f ε - f 0 - ε * d| ≤ η * ε

/-- Правая производная в точке `a` в ε-форме (по шагу `+ε`). -/
def RightDerivAt (f : ℝ → ℝ) (a d : ℝ) : Prop :=
  ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → |f (a + ε) - f a - ε * d| ≤ η * ε

/-- Левая производная в точке `a` в ε-форме (по шагу `−ε`). -/
def LeftDerivAt (f : ℝ → ℝ) (a d : ℝ) : Prop :=
  ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → |f (a - ε) - f a + ε * d| ≤ η * ε

theorem RightDeriv0_eq (f : ℝ → ℝ) (d : ℝ) : RightDeriv0 f d ↔ RightDerivAt f 0 d := by
  unfold RightDeriv0 RightDerivAt
  simp [zero_add]

/-- Перенос `ε` бюджета из `k` в `j`: стоимость сохраняется точно. -/
noncomputable def transfer (c : ι → ℝ) (x : ι → ℝ) (j k : ι) (ε : ℝ) : ι → ℝ :=
  fun i => if i = j then x i + ε / c j else if i = k then x i - ε / c k else x i

omit [Fintype ι] in
theorem transfer_apply (c : ι → ℝ) (x : ι → ℝ) (j k : ι) (ε : ℝ) (hjk : j ≠ k) :
    transfer c x j k ε j = x j + ε / c j ∧ transfer c x j k ε k = x k - ε / c k := by
  simp [transfer, Ne.symm hjk]

theorem transfer_cost (c : ι → ℝ) (x : ι → ℝ) (j k : ι) (ε : ℝ) (hjk : j ≠ k) (hcj : c j ≠ 0) (hck : c k ≠ 0) :
    ∑ i, c i * transfer c x j k ε i = ∑ i, c i * x i := by
  classical
  have hsplitj (F : ι → ℝ) : ∑ i, F i = F j + ∑ i ∈ Finset.univ.erase j, F i := by
    exact (Finset.sum_erase_add _ F (Finset.mem_univ j)).symm.trans (add_comm _ _)
  have ht := transfer_apply c x j k ε hjk
  rw [hsplitj (fun i => c i * transfer c x j k ε i), hsplitj (fun i => c i * x i), ht.1]
  have hsplitk (F : ι → ℝ) : ∑ i ∈ Finset.univ.erase j, F i
      = F k + ∑ i ∈ (Finset.univ.erase j).erase k, F i := by
    exact (Finset.sum_erase_add _ F (Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_univ k⟩)).symm.trans (add_comm _ _)
  rw [hsplitk (fun i => c i * transfer c x j k ε i), hsplitk (fun i => c i * x i), ht.2]
  have hrest : ∀ i ∈ (Finset.univ.erase j).erase k,
      c i * transfer c x j k ε i = c i * x i := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, Ne] at hi
    simp [transfer, hi.2, hi.1]
  rw [Finset.sum_congr rfl hrest]
  field_simp; ring

omit [Fintype ι] in
theorem transfer_nonneg (c : ι → ℝ) (x : ι → ℝ) (j k : ι) (ε : ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (_hk : 0 < x k) (hε : 0 ≤ ε)
    (hεk : ε ≤ x k * c k) : ∀ i, 0 ≤ transfer c x j k ε i := by
  intro i
  unfold transfer
  split_ifs with hij hik
  · have h1 := hx j; have h2 : 0 ≤ ε / c j := div_nonneg hε (hc j).le
    rw [hij]; linarith
  · have h1 := (div_le_iff₀ (hc k)).2 hεk
    rw [hik]
    linarith
  · exact hx i

omit [DecidableEq ι] in
/-- **Закон предельной ценности**: если `k` активен (`x_k > 0`), то у любого `j ≠ k`
предельная ценность на единицу цены (правая производная в `x_j`) не больше, чем у `k`
(левая производная в `x_k`). Перенос `ε` из `k` в `j` сохраняет стоимость и не выводит
из `x ≥ 0`. -/
theorem marginal_value_le_of_active
    (e : ι → ℝ → ℝ) (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) (j k : ι) (dj dk : ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) → (∑ i, e i (y i)) ≤ ∑ i, e i (x i))
    (hk : 0 < x k) (hjk : j ≠ k)
    (hdj : RightDerivAt (e j) (x j) dj) (hdk : LeftDerivAt (e k) (x k) dk) :
    dj / c j ≤ dk / c k := by
  by_contra hcon
  have hlt : dk / c k < dj / c j := lt_of_not_ge hcon
  have hcj : 0 < c j := hc j
  have hck : 0 < c k := hc k
  have hcj : 0 < c j := hc j
  have hck : 0 < c k := hc k
  have hgap : 0 < dj / c j - dk / c k := sub_pos.mpr hlt
  have hinv : 0 < (1:ℝ) / c j + 1 / c k := by positivity
  set η : ℝ := (dj / c j - dk / c k) / (2 * ((1:ℝ) / c j + 1 / c k)) with hη
  have hηpos : 0 < η := by positivity
  -- η·(1/c_j + 1/c_k) = g/2, поэтому (dj−η)/c_j − (dk+η)/c_k = g/2 > 0
  have hηval : η * ((1:ℝ) / c j + 1 / c k) = (dj / c j - dk / c k) / 2 := by
    rw [hη]; field_simp
  have hkey : (dk + η) / c k < (dj - η) / c j := by
    have h1 : (dj - η) / c j - (dk + η) / c k = (dj / c j - dk / c k) - η * ((1:ℝ) / c j + 1 / c k) := by
      field_simp; ring
    have h2 : 0 < (dj / c j - dk / c k) - (dj / c j - dk / c k) / 2 := by linarith
    refine lt_of_sub_pos (by rw [h1, hηval]; linarith)
  obtain ⟨ε₁, hε₁, hε₁pos⟩ := hdj η hηpos
  obtain ⟨ε₂, hε₂, hε₂pos⟩ := hdk η hηpos
  set ε : ℝ := min (min (ε₁ * c j) (ε₂ * c k)) (x k * c k) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hmin : min (min (ε₁ * c j) (ε₂ * c k)) (x k * c k) ≤ min (ε₁ * c j) (ε₂ * c k) :=
    min_le_left _ _
  have hεdiv (i : ι) : ε / c i = min (min (ε₁ * c j) (ε₂ * c k)) (x k * c k) / (2 * c i) := by
    rw [hε]; ring
  have hεj : ε / c j < ε₁ := by
    have h1 : min (min (ε₁ * c j) (ε₂ * c k)) (x k * c k) ≤ ε₁ * c j :=
      le_trans hmin (min_le_left _ _)
    have h2 : ε / c j ≤ ε₁ * c j / (2 * c j) := by
      rw [hεdiv j]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : ε₁ * c j / (2 * c j) = ε₁ / 2 := by field_simp
    rw [h3] at h2; linarith
  have hεk' : ε / c k < ε₂ := by
    have h1 : min (min (ε₁ * c j) (ε₂ * c k)) (x k * c k) ≤ ε₂ * c k :=
      le_trans hmin (min_le_right _ _)
    have h2 : ε / c k ≤ ε₂ * c k / (2 * c k) := by
      rw [hεdiv k]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : ε₂ * c k / (2 * c k) = ε₂ / 2 := by field_simp
    rw [h3] at h2; linarith
  have hεk : ε ≤ x k * c k := by
    rw [hε]; exact (div_le_iff₀ (by norm_num)).2 (by nlinarith [min_le_right (min (ε₁ * c j) (ε₂ * c k)) (x k * c k)])
  have hj1 : |e j (x j + ε / c j) - e j (x j) - (ε / c j) * dj| ≤ η * (ε / c j) :=
    hε₁pos _ (div_pos hεpos hcj) hεj
  have hk1 : |e k (x k - ε / c k) - e k (x k) + (ε / c k) * dk| ≤ η * (ε / c k) :=
    hε₂pos _ (div_pos hεpos hck) hεk'
  classical
  -- сворачиваем сумму при передаче к двум слагаемым
  have hsplitj (F : ι → ℝ) : ∑ i, F i = F j + ∑ i ∈ Finset.univ.erase j, F i :=
    (Finset.sum_erase_add _ F (Finset.mem_univ j)).symm.trans (add_comm _ _)
  have hsplitk (F : ι → ℝ) : ∑ i ∈ Finset.univ.erase j, F i
      = F k + ∑ i ∈ (Finset.univ.erase j).erase k, F i :=
    (Finset.sum_erase_add _ F (Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_univ k⟩)).symm.trans
      (add_comm _ _)
  have hrest : ∀ i ∈ (Finset.univ.erase j).erase k, e i (transfer c x j k ε i) = e i (x i) := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, Ne] at hi
    simp [transfer, hi.2, hi.1]
  have hsplit : ∑ i, e i (transfer c x j k ε i) - ∑ i, e i (x i)
      = (e j (x j + ε / c j) - e j (x j)) + (e k (x k - ε / c k) - e k (x k)) := by
    rw [hsplitj, hsplitj, hsplitk, hsplitk]
    have ht := transfer_apply c x j k ε hjk
    rw [Finset.sum_congr rfl hrest, ht.1, ht.2]
    ring
  have hjlow : (ε / c j) * dj - η * (ε / c j) ≤ e j (x j + ε / c j) - e j (x j) := by
    have := hj1; rw [abs_le] at this; linarith
  have hkup : -(ε / c k) * dk - η * (ε / c k) ≤ e k (x k - ε / c k) - e k (x k) := by
    have := hk1; rw [abs_le] at this; linarith
  have hkey' : (ε / c k) * (dk + η) < (ε / c j) * (dj - η) := by
    have h1 : ε / c k * (dk + η) = ε * ((dk + η) / c k) := by ring
    have h2 : ε / c j * (dj - η) = ε * ((dj - η) / c j) := by ring
    rw [h1, h2]; exact mul_lt_mul_of_pos_left hkey hεpos
  have hpos : 0 < (e j (x j + ε / c j) - e j (x j)) + (e k (x k - ε / c k) - e k (x k)) := by
    have h4 := sub_pos.mpr hkey'
    have h5 : ε / c j * (dj - η) = (ε / c j) * dj - η * (ε / c j) := by ring
    have h6 : ε / c k * (dk + η) = (ε / c k) * dk + η * (ε / c k) := by ring
    rw [h5, h6] at h4
    linarith
  have hsum : ∑ i, e i (transfer c x j k ε i) > ∑ i, e i (x i) :=
    lt_of_sub_pos (by rw [hsplit]; exact hpos)
  exact (not_le_of_gt hsum) (hmax (transfer c x j k ε)
    (transfer_nonneg c x j k ε hc hx hk hεpos.le hεk)
    ((transfer_cost c x j k ε hjk (hc j).ne' (hc k).ne') ▸ hcost))


omit [DecidableEq ι] in
/-- Случай неактивного `j` (`x_j = 0`): правая производная в `0` — это `RightDeriv0`. -/
theorem marginal_value_inactive_le_active
    (e : ι → ℝ → ℝ) (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) (j k : ι) (dj dk : ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) → (∑ i, e i (y i)) ≤ ∑ i, e i (x i))
    (hk : 0 < x k) (hj : x j = 0) (hjk : j ≠ k)
    (hdj : RightDeriv0 (e j) dj) (hdk : LeftDerivAt (e k) (x k) dk) :
    dj / c j ≤ dk / c k :=
  marginal_value_le_of_active e c B x j k dj dk hc hx hcost hmax hk hjk (hj ▸ (RightDeriv0_eq _ _).1 hdj) hdk

omit [DecidableEq ι] in
/-- **Внутренний оптимум ⇒ равные предельные ценности на единицу цены** для всех пар
`j ≠ k`. Взяв `λ = d k / c k` получаем `∀ i, d i = λ c i` — в точности посылку
`DesignOpt.shadow_price_sum_identity` / `WaterFilling.marginalValue_law`. -/
theorem marginal_value_interior_eq
    (e : ι → ℝ → ℝ) (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) (d : ι → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) → (∑ i, e i (y i)) ≤ ∑ i, e i (x i))
    (hpos : ∀ i, 0 < x i)
    (hd : ∀ i, RightDerivAt (e i) (x i) (d i))
    (hdl : ∀ i, LeftDerivAt (e i) (x i) (d i)) (j k : ι) (hjk : j ≠ k) :
    d j / c j = d k / c k :=
  le_antisymm
    (marginal_value_le_of_active e c B x j k (d j) (d k) hc hx hcost hmax (hpos k) hjk (hd j) (hdl k))
    (marginal_value_le_of_active e c B x k j (d k) (d j) hc hx hcost hmax (hpos j) hjk.symm (hd k) (hdl j))

omit [DecidableEq ι] in
/-- **Теневая цена существует**: во внутреннем оптимуме `λ = d k / c k` удовлетворяет
`∀ i, d i = λ * c i` — посылка закона предельной ценности. -/
theorem shadow_price_exists_interior
    (e : ι → ℝ → ℝ) (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) (d : ι → ℝ) (k : ι)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) → (∑ i, e i (y i)) ≤ ∑ i, e i (x i))
    (hpos : ∀ i, 0 < x i)
    (hd : ∀ i, RightDerivAt (e i) (x i) (d i))
    (hdl : ∀ i, LeftDerivAt (e i) (x i) (d i)) :
    ∀ i, d i = (d k / c k) * c i := by
  intro i
  have h := marginal_value_interior_eq e c B x d hc hx hcost hmax hpos hd hdl i k
  by_cases hik : i = k
  · rw [hik]; exact (div_mul_cancel₀ _ (hc k).ne').symm
  · have h' := h hik
    have hck : c k ≠ 0 := (hc k).ne'
    have hci : c i ≠ 0 := (hc i).ne'
    have h1 : d i * c k = d k * c i := (div_eq_div_iff hci hck).1 h'
    field_simp [hck, hci] at h1 ⊢
    linarith


/-- **Мост к `shadow_price_sum_identity`**: во внутреннем оптимуме суммарная
предельная ценность равна λ · ∑ c_i — тождество, которое раньше требовало посылку
`∀ j, marg j = λ c j`, теперь выведено из условия оптимальности. -/
theorem shadow_price_sum_of_interior
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ → ℝ) (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) (d : ι → ℝ) (k : ι)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) → (∑ i, e i (y i)) ≤ ∑ i, e i (x i))
    (hpos : ∀ i, 0 < x i)
    (hd : ∀ i, RightDerivAt (e i) (x i) (d i))
    (hdl : ∀ i, LeftDerivAt (e i) (x i) (d i)) :
    ∑ i, d i = (d k / c k) * ∑ i, c i :=
  Hagi.Budget.shadow_price_sum_identity ι d c (d k / c k)
    (shadow_price_exists_interior e c B x d k hc hx hcost hmax hpos hd hdl)


/-- **Мост к `WaterFilling.marginalValue_law`** (universe-polymorphic): во внутреннем
оптимуме `∑ d j = λ · ∑ c j`, λ = d k / c k. -/
theorem shadow_price_law_of_interior
    (e : ι → ℝ → ℝ) (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) (d : ι → ℝ) (k : ι)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, c i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, c i * y i ≤ B) → (∑ i, e i (y i)) ≤ ∑ i, e i (x i))
    (hpos : ∀ i, 0 < x i)
    (hd : ∀ i, RightDerivAt (e i) (x i) (d i))
    (hdl : ∀ i, LeftDerivAt (e i) (x i) (d i)) :
    ∑ i, d i = (d k / c k) * ∑ i, c i :=
  Hagi.Budget.marginalValue_law d c (d k / c k)
    (shadow_price_exists_interior e c B x d k hc hx hcost hmax hpos hd hdl)


section Interference

/-- **Интерференция механизма `j`** с остальными доменами: суммарный вес `I i j` того, как
бюджет `x j` ухудшает ценность домена `i ≠ j`. -/
noncomputable def interfSum (I : ι → ι → ℝ) (j : ι) : ℝ := ∑ i, I i j

/-- **Линейная (касательная) цель интерференции:** `Σ e_i(x_i) − Σ_j (Σ_i I i j) x_j` —
сепарабельна.
Аудит: билинейная цель `Σ e_i(x_i) − Σ_i Σ_j I_ij x_i x_j`
несепарабельна;
эта модель —
её первая производная в точке (см. `InterferenceKKT.pairObjective_tangent`). -/
noncomputable def trueObjective (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, e i (x i) - ∑ j, interfSum I j * x j

/-- **Перенос `j → k` (бюджет из `k` в `j`) меняет истинную цель ровно на сепарабельную
разность минус `ε·(interfSum j / c j − interfSum k / c k)`.** -/
theorem true_obj_transfer_delta (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (c : ι → ℝ) (x : ι → ℝ)
    (j k : ι) (ε : ℝ) (hjk : j ≠ k) (hcj : c j ≠ 0) (hck : c k ≠ 0) :
    trueObjective e I (transfer c x j k ε) - trueObjective e I x
      = ((∑ i, e i (transfer c x j k ε i)) - ∑ i, e i (x i))
        - ε * (interfSum I j / c j - interfSum I k / c k) := by
  have hsplitj (F : ι → ℝ) : ∑ i, F i = F j + ∑ i ∈ Finset.univ.erase j, F i :=
    (Finset.sum_erase_add _ F (Finset.mem_univ j)).symm.trans (add_comm _ _)
  have hsplitk (F : ι → ℝ) : ∑ i ∈ Finset.univ.erase j, F i
      = F k + ∑ i ∈ (Finset.univ.erase j).erase k, F i :=
    (Finset.sum_erase_add _ F (Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_univ k⟩)).symm.trans (add_comm _ _)
  have ht := transfer_apply c x j k ε hjk
  have hlin : ∑ j', interfSum I j' * transfer c x j k ε j'
      = ∑ j', interfSum I j' * x j' + ε * (interfSum I j / c j - interfSum I k / c k) := by
    have hrest : ∀ i ∈ (Finset.univ.erase j).erase k,
        interfSum I i * transfer c x j k ε i = interfSum I i * x i := by
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, Ne] at hi
      simp [transfer, hi.2, hi.1]
    rw [hsplitj (fun i => interfSum I i * transfer c x j k ε i),
      hsplitj (fun i => interfSum I i * x i), ht.1,
      hsplitk (fun i => interfSum I i * transfer c x j k ε i),
      hsplitk (fun i => interfSum I i * x i), ht.2]
    rw [Finset.sum_congr rfl hrest]
    field_simp
    ring
  simp only [trueObjective, hlin]
  ring

/-- **Наивный KKT с собственным забыванием вместо интерференции субоптимален.** Пусть
сепарабельная модель считает перенос `k → j` (увеличение `x j` на `ε/c j`) **точно
нейтральным**: `Σ e_i(y_i) = Σ e_i(x_i)` (KKT-равенство `dj / c j = dk / c k` в линейной
модели). Если механизм `j` интерферирует (`interfSum I j > 0`), а `k` — нет
(`interfSum I k = 0`), то истинная цель **строго падает**: `trueObjective y < trueObjective x`.
Собственное забывание `d_j` как вес переноса — систематически завышает ценность
интерферирующих механизмов. -/
theorem naive_kkt_suboptimal_of_interf (e : ι → ℝ → ℝ) (I : ι → ι → ℝ) (c : ι → ℝ)
    (x : ι → ℝ) (j k : ι) (ε : ℝ) (hjk : j ≠ k) (hcj : 0 < c j) (hck : 0 < c k)
    (hε : 0 < ε)
    (hnaive : (∑ i, e i (transfer c x j k ε i)) - ∑ i, e i (x i) = 0)
    (hIj : 0 < interfSum I j) (hIk : interfSum I k = 0) :
    trueObjective e I (transfer c x j k ε) < trueObjective e I x := by
  have h := true_obj_transfer_delta e I c x j k ε hjk hcj.ne' hck.ne'
  rw [hIk] at h
  have hz : interfSum I j / c j - 0 / c k = interfSum I j / c j := by ring
  rw [hz] at h
  have hneg : ε * (interfSum I j / c j) > 0 := by positivity
  linarith

end Interference

end Hagi.Budget.MarginalValueKKT
