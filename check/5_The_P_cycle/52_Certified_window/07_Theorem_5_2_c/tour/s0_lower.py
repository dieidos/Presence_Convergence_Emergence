"""Certified lower bound of S_0(c) at c = H + L (S_0 decreases in c): one certifies in balls that the bracket
of theorem W is < 0 at a dyadic point s_j = floor(a 2^j)/2^j, a the lower end of the bisection; the head of B
is in balls (lower bound), the tail (>= 0), eps_kappa (>= 0) and the poles are omitted: this can only raise the bracket."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import numpy as np, math, json, sys, time
from common_tour import *
fn=sys.argv[1]; H=int(sys.argv[2]); Lw=float(sys.argv[3]); mode=sys.argv[4]
d=np.load(fn); Lg=d['L']; Lam=d['Lam']; n=d['n']; N=len(Lg); X0=int(n.max())
psiX_low=float(d['psiX'])*(1-(N+2)*E52); th=theta(X0,mode); apsi=a_psi(); cf=H+Lw; c=arb(H)+arb(Lw); A0=(c/(2*arb.pi())).log()
sq=np.sqrt(n.astype(float))
def bracket_float(S):
    B=float((Lam/sq*np.exp(-(S*Lg)**2/4)).sum())+tails(S,X0,psiX_low,th,0)[0]
    k=kappa_for(S,cf,apsi,A0); cm=cf-k*S
    return math.log(cm/(2*math.pi))-2*B-2/cm
a,b=0.0,1.0
while True:
    m=(a+b)/2
    if m in (a,b): break
    if bracket_float(m)>0: b=m
    else: a=m
print("bisection S0(H+L) in",(a,b),flush=True)
p=np.rint(np.exp(Lam)).astype(np.int64); logp={}
def upper(s):
    S=arb(s); q=S*S/4; Bh=arb(0)
    for i in range(N):
        pi=int(p[i]); lp=logp.get(pi)
        if lp is None: lp=arb(pi).log(); logp[pi]=lp
        ln=arb(int(n[i])).log()
        Bh+=lp*arb(int(n[i])).rsqrt()*(-(q*ln*ln)).exp()
    k=kappa_for(s,cf,apsi,A0); cm=c-k*S
    return (cm/(2*arb.pi())).log()-2*Bh-2/cm, k
for j in range(48,0,-4):
    s=math.floor(a*2**j)/2**j; t=time.time(); u,k=upper(s); print(j,s,u,round(time.time()-t),flush=True)
    if u<0:
        json.dump(dict(S0_lower=s,j=j,bracket_upper=str(u),kappa=k,bisection=[a,b],c=f"H+{Lw}",X0=X0),open('s0_lower.json','w'),indent=1); break
