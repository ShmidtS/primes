import numpy as np, math
c=1.0;B=1.0;delta2=0.025
rng=np.random.default_rng(7)
def mix_u(zsum,t,lams,w):
    h=np.expm1(lams*B)/B
    return max(0.0, float(np.max((lams*zsum-np.log(1/(w*delta2)))/(t*h))))
def cur_u(x):
    n=len(x); return min(x.var()*(1+2/math.sqrt(n))+c*c/n,c*c)
print("K  Lmax | p: meanU/mix  medU/mix  cover | cur meanU cov")
for K,Lmax in [(24,3.0),(36,30.0),(48,300.0)]:
    lams=np.geomspace(2e-3,Lmax,K); w=np.full(K,1.0/K); out=[]
    for p in [0.5,0.05,0.01]:
        sig2=p*(1-p); n=512
        x=np.where(rng.random((3000,n))<p,1-p,-p); z=x*x
        um=np.array([mix_u(z[i].sum(),n,lams,w) for i in range(len(z))])
        uc=np.array([cur_u(d) for d in x])
        out.append((p,round(float(um.mean()/sig2),2),round(float(np.median(um/sig2)),2),round(float((um>=sig2).mean()),3),round(float(uc.mean()/sig2),2),round(float((uc>=sig2).mean()),3)))
    print(K,Lmax,out)

# anytime coverage over a grid of t (mixture upper CS, negative-exponent chord bound)
lams=np.geomspace(2e-3,30.0,36); w=np.full(36,1.0/36); hm=-np.expm1(-lams*B)/B; L=np.log(1/(w*delta2))
def mix_u_vec(S,t): return np.min((1-np.exp(-(np.outer(S,lams)+L)/t))/hm,axis=1)
for p in [0.5,0.05,0.01]:
    sig2=p*(1-p); x=np.where(rng.random((2000,4096))<p,1-p,-p); cs=np.cumsum(x*x,axis=1)
    v=max((mix_u_vec(cs[:,t-1],t)<sig2).mean() for t in range(128,4097,128))
    w_=[round(float((mix_u_vec(cs[:,t-1],t)/sig2).mean()),2) for t in (128,512,2048,4096)]
    print("anytime p",p,"max viol %.4f"%v,"width",w_)
