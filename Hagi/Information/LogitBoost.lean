/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# LogitBoost — оптимальный буст логитов словаря под целевую уверенность

Словарь `S ⊆ V`, `Z_S = ∑_{v∈S} e^{z_v}`, `Z_¬S = ∑_{v∉S} e^{z_v}`. Буст `z + β·1_S` даёт
массу словаря `P_β(S) = e^β Z_S / (e^β Z_S + Z_¬S)`, строго возрастающую по `β` от `0` к `1`.
Для целевой уверенности `1 − ε`, `ε ∈ (0,1)`, единственное решение `P_β(S) = 1 − ε` —
замкнутая формула `β* = ln((1−ε)·Z_¬S / (ε·Z_S))`.
-/

namespace Hagi.Information.LogitBoost

/-- Масса словаря при бусте `β`. -/
noncomputable def dictMass (ZS ZN β : ℝ) : ℝ := Real.exp β * ZS / (Real.exp β * ZS + ZN)

theorem dictMass_pos (ZS ZN β : ℝ) (hS : 0 < ZS) (hN : 0 < ZN) : 0 < dictMass ZS ZN β := by
  unfold dictMass; positivity

theorem dictMass_lt_one (ZS ZN β : ℝ) (hS : 0 < ZS) (hN : 0 < ZN) : dictMass ZS ZN β < 1 := by
  unfold dictMass
  rw [div_lt_one (by positivity)]
  linarith

/-- Строгая монотонность по `β`. -/
theorem dictMass_strictMono (ZS ZN : ℝ) (hS : 0 < ZS) (hN : 0 < ZN) :
    StrictMono (dictMass ZS ZN) := by
  intro β₁ β₂ h
  unfold dictMass
  have he : Real.exp β₁ < Real.exp β₂ := Real.exp_lt_exp.mpr h
  have he1 : 0 < Real.exp β₁ := Real.exp_pos β₁
  have he2 : 0 < Real.exp β₂ := Real.exp_pos β₂
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left he hS, mul_pos he1 hN, mul_pos he2 hN]

/-- **Замкнутая формула**: при `β* = ln((1−ε)·Z_¬S / (ε·Z_S))` масса словаря равна `1 − ε`. -/
theorem dictMass_at_boost (ZS ZN ε : ℝ) (hS : 0 < ZS) (hN : 0 < ZN) (hε1 : 0 < ε)
    (hε2 : ε < 1) :
    dictMass ZS ZN (Real.log ((1 - ε) * ZN / (ε * ZS))) = 1 - ε := by
  unfold dictMass
  have harg : 0 < (1 - ε) * ZN / (ε * ZS) := by positivity
  have hexp : Real.exp (Real.log ((1 - ε) * ZN / (ε * ZS))) = (1 - ε) * ZN / (ε * ZS) :=
    Real.exp_log harg
  rw [hexp]
  have hεS : 0 < ε * ZS := mul_pos hε1 hS
  have h1 : 0 < (1 - ε) * ZN := by positivity
  have hY : 0 < (1 - ε) * ZN / (ε * ZS) * ZS + ZN := by positivity
  refine (div_eq_iff hY.ne').2 ?_
  have hcancel : (1 - ε) * ZN / (ε * ZS) * ZS = (1 - ε) * ZN / ε := by
    rw [div_mul_eq_mul_div]
    field_simp
  rw [hcancel]
  field_simp
  ring

/-- **Единственность**: любое `β` с массой `1 − ε` равно формуле. -/
theorem boost_eq_of_dictMass (ZS ZN ε β : ℝ) (hS : 0 < ZS) (hN : 0 < ZN) (hε1 : 0 < ε)
    (hε2 : ε < 1) (h : dictMass ZS ZN β = 1 - ε) :
    β = Real.log ((1 - ε) * ZN / (ε * ZS)) :=
  (dictMass_strictMono ZS ZN hS hN).injective
    (h.trans (dictMass_at_boost ZS ZN ε hS hN hε1 hε2).symm)

end Hagi.Information.LogitBoost
