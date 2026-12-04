import json, subprocess, sys
rows=json.load(open(".tmp/table3.json"))
def fr(s):
    from fractions import Fraction as F
    f=F(s); return f"({f.numerator}/{f.denominator}:{REAL})" if False else f"({f.numerator}/{f.denominator})"
REAL="ℝ"
def q(s): return fr(s)
def coeff(name, s):
    from fractions import Fraction as F
    f=F(s); return f"({f.numerator}/{f.denominator} : ℝ)"
L=["import Mathlib.Tactic","import Hagi.Optimization.NewtonSchulzCompose","import Hagi.Optimization.PolarExpressCert","","open Hagi.Optimization","","namespace Hagi.Optimization.Table3Cert","","/-!","# Table3Cert — 10-шаговый Muon (MiniMax-M4, Table 3): формальный сертификат","","Коэффициенты `(a_k, b_k, c_k)` взяты как точные рациональные числа из Table 3","(десятичная запись → `Fraction`). Все шаги в режиме `polar_express_step_bound_up`;","интервалы и breakpoints вычислены скриптом `scripts/table3_cert.py` (адаптивный","знаменатель `BL`: при фиксированном 4096 `BL` обнуляется уже на шаге 1).","Итог: `σ ∈ [1/100000, 1] ↦ [0.99687, 1.002]` — закрывает HONEST-GAP малых σ.","-/","","set_option maxHeartbeats 1000000 in","noncomputable def steps : List (ℝ × ℝ × ℝ) :=","  [" + ", ".join(f"({coeff('a',r['a'])}, {coeff('b',r['b'])}, {coeff('c',r['c'])})" for r in rows) + "]",""]
# per-step theorems: use polar_express_step_bound_up with norm_num1 proofs
for r in rows:
    k=r['k']; a,b,c=coeff('a',r['a']),coeff('b',r['b']),coeff('c',r['c'])
    lo,hi,e1,c1,e2,d1,BL,BH=[q(r[x]) for x in ("lo","hi","e1","c1","e2","d1","BL","BH")]
    lo=f"({lo} : ℝ)"; hi=("(1 : ℝ)" if k==1 else f"({hi} : ℝ)"); e1=f"({e1} : ℝ)"; c1=f"({c1} : ℝ)"; e2=f"({e2} : ℝ)"; d1=f"({d1} : ℝ)"; BL=f"({BL} : ℝ)"; BH=f"({BH} : ℝ)"
    L.append(f"theorem step{k}_bound {{x : ℝ}} (hx1 : {lo} ≤ x) (hx2 : x ≤ {hi}) :")
    L.append(f"    {BL} ≤ p5 {a} {b} {c} x ∧ p5 {a} {b} {c} x ≤ {BH} := by")
    L.append(f"  refine polar_express_step_bound_up {a} {b} {c} {lo} {hi} {e1} {c1} {e2} {d1} {BL} {BH}")
    P="(by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)"
    L.append("    "+" ".join([P]*25))
    L.append("    hx1 hx2")
    L.append("")
BL0=q(rows[-1]["BL"]); BH0=q(rows[-1]["BH"])
L+=["/-- **Полный сертификат Table 3**: `σ ∈ [1/100000, 1] ↦ [0.99687, 1.002]`. -/",
    f"theorem table3_cert : PolarChainCert (1/100000) 1 steps ({BL0} : ℝ) ({BH0} : ℝ) := by",
    "  refine .cons (fun h1 h2 => step1_bound h1 h2) (.cons (fun h1 h2 => step2_bound h1 h2) (",
    "    .cons (fun h1 h2 => step3_bound h1 h2) (.cons (fun h1 h2 => step4_bound h1 h2) (",
    "    .cons (fun h1 h2 => step5_bound h1 h2) (.cons (fun h1 h2 => step6_bound h1 h2) (",
    "    .cons (fun h1 h2 => step7_bound h1 h2) (.cons (fun h1 h2 => step8_bound h1 h2) (",
    "    .cons (fun h1 h2 => step9_bound h1 h2) (.cons (fun h1 h2 => step10_bound h1 h2) (.nil le_rfl le_rfl))))))))))",
    "",
    "/-- Итоговая теорема: для любого `x ∈ [1e-5, 1]` десятишаговая композиция лежит в `[0.99687, 1.002]`. -/",
    f"theorem table3_sigma {{x : ℝ}} (hx1 : (1/100000 : ℝ) ≤ x) (hx2 : x ≤ 1) :",
    f"    ({BL0} : ℝ) ≤ p5Chain steps x ∧ p5Chain steps x ≤ ({BH0} : ℝ) :=",
    "  polar_express_compose_cert table3_cert hx1 hx2",
    "",
    "end Hagi.Optimization.Table3Cert"]
open("Hagi/Optimization/Table3Cert.lean","w",encoding='utf-8',newline='\n').write("\n".join(L)+"\n")
print("written", len(L), "lines")
