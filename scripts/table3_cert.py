from fractions import Fraction as F
import math, json

CO=[("4.732508849","-12.335020239","8.796253262"),("4.471004450","-7.504230597","3.612792015"),
    ("3.545602705","-4.209203492","1.447531864"),("3.640357367","-4.583299393","1.733817117"),
    ("3.640357367","-4.583299393","1.733817117"),("3.640357367","-4.583299393","1.733817117"),
    ("3.640357367","-4.583299393","1.733817117"),("3.087466682","-3.887196433","1.470488208"),
    ("2.379997469","-2.344821481","0.926746169"),("2.000000000","-1.500000000","0.500000000")]
CO=[tuple(F(x) for x in t) for t in CO]

def p5(a,b,c,x): return a*x+b*x**3+c*x**5
def Q(a,b,c,y): return a+3*b*y+5*c*y**2
def fl(v,d): q=v*d; return F(q.numerator//q.denominator,d)
def ce(v,d): q=v*d; return F(q.numerator//q.denominator+(1 if q.numerator%q.denominator else 0),d)
def br(x,d):
    kl,kr=math.floor(x*d),math.ceil(x*d)
    if kl==kr: kl-=1; kr+=1
    return F(kl,d),F(kr,d)

def certify(coeffs, lo=F(1,100000), hi=F(1)):
    out=[]
    for idx,(a,b,c) in enumerate(coeffs,1):
        af,bf,cf=float(a),float(b),float(c)
        disc=9*bf**2-20*af*cf
        x1=math.sqrt((-3*bf-math.sqrt(disc))/(10*cf)); x2=math.sqrt((-3*bf+math.sqrt(disc))/(10*cf))
        dg=16384 if idx>=9 else 4096
        e1,c1=br(x1,dg); e2,d1=br(x2,dg)
        while not (Q(a,b,c,e1*e1)>=0 and 3*b+10*c*(e1*e1)<=0): e1-=F(1,dg)
        while not (Q(a,b,c,c1*c1)<=0): c1+=F(1,dg)
        while not (Q(a,b,c,e2*e2)<=0): e2-=F(1,dg)
        while not (Q(a,b,c,d1*d1)>=0 and 3*b+10*c*(d1*d1)>=0): d1+=F(1,dg)
        lows=[p5(a,b,c,lo),p5(a,b,c,e2),p5(a,b,c,d1),a*e1+b*c1**3+c*e1**5,a*e2+b*d1**3+c*e2**5]
        highs=[p5(a,b,c,e1),p5(a,b,c,c1),p5(a,b,c,hi),a*c1+b*e1**3+c*c1**5,a*d1+b*e2**3+c*d1**5]
        m=float(min(lows)); bd=max(10000,10**(4-math.floor(math.log10(max(m,1e-12)))))
        BL=fl(min(lows),bd); BH=ce(max(highs),10000)
        assert e1<=c1<=e2<=d1, (idx,e1,c1,e2,d1)
        out.append(dict(k=idx,a=a,b=b,c=c,lo=lo,hi=hi,e1=e1,c1=c1,e2=e2,d1=d1,BL=BL,BH=BH,
                        true_lo=float(p5(a,b,c,lo)),true_hi=float(max(highs[:3]))))
        lo,hi=BL,BH
    return out

rows=certify(CO)
for r in rows:
    print(f"step{r['k']:>2} [{float(r['lo']):.6f},{float(r['hi']):.6f}] -> BL={float(r['BL']):.6f} BH={float(r['BH']):.6f}  true[{r['true_lo']:.6f},{r['true_hi']:.6f}]")
json.dump([{k:(str(v) if isinstance(v,F) else v) for k,v in r.items()} for r in rows], open(".tmp/table3.json","w"), indent=1)
print("FINAL", float(rows[-1]["BL"]), float(rows[-1]["BH"]))
