/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Core.Concat

/-!
# Градиент перекрёстной энтропии в конечномерном случае

Производная перекрёстной энтропии с one-hot на логитах `X *ᵥ θ` — это
невязка с транспонированными признаками `Xᵀ (softmax (Xθ) - oneHot t)`.
Этот файл доказывает её форму направленной производной Фреше для
произвольных конечных словарей и конечных размерностей признаков.

Поиск ссылок не нашёл существующей производной one-hot CE ни в проекте,
ни в этом снимке Mathlib.  Конструкция использует комбинаторные API
из зафиксированного коммита Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`:
`FDeriv/Add.lean`, `FDeriv/Prod.lean`, `FDeriv/Linear.lean`,
`ExpDeriv.lean` и `Log/Deriv.lean`.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Model.CEGradient

/-- `HasFDerivAt` с явными каноническими инстансами нормированных пространств.
Фиксация обобщает производные на топологические векторные пространства;
использование этой приватной аббревиатуры держит все комбинаторы нормированных
пространств на одном дефинициональном пути к инстансу. -/
private abbrev HasFDerivAtNormed
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (f' : E →L[𝕜] F) (x : E) : Prop :=
  @HasFDerivAt 𝕜 _ E NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
    NormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    F NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
    NormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    f f' x

/-- Линейное отображение признаков `w ↦ X *ᵥ w.ofLp`, упакованное как
непрерывное линейное отображение.  Непрерывность следует из конечномерности
пространства параметров, без предположений об элементах `X`. -/
private noncomputable def featureCLM {V : Type*} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (V → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => X *ᵥ w.ofLp
      map_add' := by
        intro w₁ w₂
        change X *ᵥ (w₁.ofLp + w₂.ofLp) =
          X *ᵥ w₁.ofLp + X *ᵥ w₂.ofLp
        exact Matrix.mulVec_add X w₁.ofLp w₂.ofLp
      map_smul' := by
        intro c w
        change X *ᵥ (c • w.ofLp) = c • (X *ᵥ w.ofLp)
        exact Matrix.mulVec_smul X c w.ofLp }

private theorem featureCLM_apply {V : Type*} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    featureCLM X w = X *ᵥ w.ofLp := rfl

private theorem hasFDerivAt_feature {V : Type*} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAtNormed (fun w : EuclideanSpace ℝ (Fin d) => X *ᵥ w.ofLp)
      (featureCLM X) θ := by
  exact (featureCLM X).hasFDerivAt

/-- Производная log-sum-exp: обратный нормировочный множитель, умноженный
на сумму функционалов координат с экспоненциальными весами. -/
private noncomputable def lseDeriv {V : Type*} [Fintype V] (z : V → ℝ) :
    (V → ℝ) →L[ℝ] ℝ :=
  (∑ v, Real.exp (z v))⁻¹ •
    ∑ v, Real.exp (z v) •
      (ContinuousLinearMap.proj v : (V → ℝ) →L[ℝ] ℝ)

private theorem hasFDerivAt_lse {V : Type*} [Fintype V] [Nonempty V]
    (z : V → ℝ) : HasFDerivAtNormed Hagi.lse (lseDeriv z) z := by
  have hexp (v : V) : HasFDerivAtNormed (fun y : V → ℝ => Real.exp (y v))
      (Real.exp (z v) •
        (ContinuousLinearMap.proj v : (V → ℝ) →L[ℝ] ℝ)) z :=
    (hasFDerivAt_apply v z).exp
  have hsum0 := HasFDerivAt.sum (u := Finset.univ)
    (A := fun v (y : V → ℝ) => Real.exp (y v))
    (A' := fun v => Real.exp (z v) •
      (ContinuousLinearMap.proj v : (V → ℝ) →L[ℝ] ℝ))
    (fun v _ => hexp v)
  have hfun : (∑ v, fun y : V → ℝ => Real.exp (y v)) =
      (fun y => ∑ v, Real.exp (y v)) := by
    ext y
    simp only [Finset.sum_apply]
  rw [hfun] at hsum0
  have hlog := hsum0.log (ne_of_gt (Hagi.Core.exp_sum_pos z))
  change HasFDerivAtNormed (fun y : V → ℝ => Real.log (∑ v, Real.exp (y v)))
    (lseDeriv z) z
  simpa only [lseDeriv] using hlog

private theorem hasFDerivAt_ceOneHot {V : Type*} [Fintype V] [Nonempty V]
    (t : V) (z : V → ℝ) :
    HasFDerivAtNormed (Hagi.ceOneHot t)
      (lseDeriv z -
        (ContinuousLinearMap.proj t : (V → ℝ) →L[ℝ] ℝ)) z := by
  have h := (hasFDerivAt_lse z).sub (hasFDerivAt_apply t z)
  change HasFDerivAtNormed (Hagi.lse - fun y : V → ℝ => y t)
    (lseDeriv z - (ContinuousLinearMap.proj t : (V → ℝ) →L[ℝ] ℝ)) z
  exact h

private theorem hasFDerivAt_ceOneHot_mulVec {V : Type*} [Fintype V]
    [Nonempty V] {d : ℕ} (X : Matrix V (Fin d) ℝ) (t : V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAtNormed (fun w : EuclideanSpace ℝ (Fin d) =>
      Hagi.ceOneHot t (X *ᵥ w.ofLp))
      ((lseDeriv (X *ᵥ θ.ofLp) -
        (ContinuousLinearMap.proj t : (V → ℝ) →L[ℝ] ℝ)).comp
        (featureCLM X)) θ := by
  have h := (hasFDerivAt_ceOneHot t (X *ᵥ θ.ofLp)).comp θ
    (hasFDerivAt_feature X θ)
  simpa only [Function.comp_def] using h

private theorem ceDeriv_apply {V : Type*} [Fintype V] [DecidableEq V]
    (t : V) (z u : V → ℝ) :
    (lseDeriv z - (ContinuousLinearMap.proj t : (V → ℝ) →L[ℝ] ℝ)) u =
      ∑ v, (Hagi.Prelude.softDef z v - if v = t then 1 else 0) * u v := by
  have hnormalized : (∑ v, Real.exp (z v))⁻¹ * (∑ v, Real.exp (z v) * u v) =
      ∑ v, Hagi.Prelude.softDef z v * u v := by
    calc
      (∑ v, Real.exp (z v))⁻¹ * (∑ v, Real.exp (z v) * u v) =
          (∑ v, Real.exp (z v) * u v) / ∑ v, Real.exp (z v) := by
            rw [div_eq_inv_mul]
      _ = ∑ v, (Real.exp (z v) / ∑ b, Real.exp (z b)) * u v := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun v _ => by ring)
      _ = ∑ v, Hagi.Prelude.softDef z v * u v := rfl
  have hone : u t = ∑ v, (if v = t then 1 else 0) * u v := by simp
  simp only [lseDeriv, sub_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hnormalized, hone, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun v _ => by ring)

/-- Направленная производная Фреше конечной перекрёстной энтропии с one-hot
на линейных признаках.  Правая часть — это действие
`Xᵀ (softmax (Xθ) - oneHot t)` на `h`. -/
theorem fderiv_ceOneHot_mulVec
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V)
    (θ h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      Hagi.ceOneHot t (X *ᵥ w.ofLp)) θ h =
      ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        - if v = t then 1 else 0) * (X *ᵥ h.ofLp) v := by
  rw [(hasFDerivAt_ceOneHot_mulVec X t θ).fderiv]
  simp only [ContinuousLinearMap.comp_apply, featureCLM_apply]
  exact ceDeriv_apply t (X *ᵥ θ.ofLp) (X *ᵥ h.ofLp)

/-- Категориальная CE остаётся дифференцируемой после любого дифференцируемого отображения логитов. -/
theorem differentiableAt_ceOneHot_comp
    {V : Type} [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → (V → ℝ)) (θ : E) (t : V)
    (hg : DifferentiableAt ℝ g θ) :
    DifferentiableAt ℝ (fun w => Hagi.ceOneHot t (g w)) θ := by
  exact ((hasFDerivAt_ceOneHot t (g θ)).comp θ hg.hasFDerivAt).differentiableAt

/-- Композиция категориальной CE с произвольным дифференцируемым отображением логитов.
Результат — существующая невязка one-hot в паре с фактическим якобианом
этого отображения.  Теорема для линейной головы — прямая специализация,
а не замещающая производная и не новая эмпирическая посылка. -/
theorem fderiv_ceOneHot_comp_apply
    {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → (V → ℝ)) (g' : E →L[ℝ] (V → ℝ)) (θ h : E) (t : V)
    (hg : HasFDerivAt g g' θ) :
    fderiv ℝ (fun w => Hagi.ceOneHot t (g w)) θ h =
      ∑ v, (Hagi.Prelude.softDef (g θ) v -
        if v = t then 1 else 0) * (g' h) v := by
  change HasFDerivAtNormed g g' θ at hg
  have hc := (hasFDerivAt_ceOneHot t (g θ)).comp θ hg
  simp only [Function.comp_def] at hc
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  exact ceDeriv_apply t (g θ) (g' h)

/-- Публичная форма производной Фреше категориальной CE на линейных логитах. -/
theorem hasFDerivAt_ceOneHot_linear {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAtNormed (fun w : EuclideanSpace ℝ (Fin d) => Hagi.ceOneHot t (X *ᵥ w.ofLp))
      ((lseDeriv (X *ᵥ θ.ofLp) - (ContinuousLinearMap.proj t : (V → ℝ) →L[ℝ] ℝ)).comp
        (featureCLM X)) θ := hasFDerivAt_ceOneHot_mulVec X t θ

end Hagi.Model.CEGradient
