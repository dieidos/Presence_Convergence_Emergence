"""S_0(H) inferred, with no posited constant: python3 s0_tour.py PHASES H mu theta_mode
mu: the margin of theorem V (one certifies at c = H - mu); theta, kappa, a_psi computed as in common_tour.
1. bisection in double until the interval no longer splits in double;
2. certification in balls (weights and sum in Arb, tail in closed form) at the smallest dyadic rational
   s_j = ceil(b*2^j)/2^j that passes, j decreasing from 52."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import numpy as np, math, json, sys, time
from common_tour import *
fn=sys.argv[1]; H=int(sys.argv[2]); mu=float(sys.argv[3]); mode=sys.argv[4]
d=np.load(fn); Lg=d['L']; Lam=d['Lam']; n=d['n']; N=len(Lg); X0=int(n.max())
psiX_low=float(d['psiX'])*(1-(N+2)*E52); th=theta(X0,mode); apsi=a_psi(); c=arb(H)-arb(mu); cf=H-mu; A0=(c/(2*arb.pi())).log()
sq=np.sqrt(n.astype(float))
def bracket_float(S):
    B=float((Lam/sq*np.exp(-(S*Lg)**2/4)).sum())+tails(S,X0,psiX_low,th,0)[0]
    k=kappa_for(S,cf,apsi,A0); cm=cf-k*S
    return math.log(cm/(2*math.pi))-2*B-2/cm
a,b=0.0,1.0
while bracket_float(b)<=0: b*=2
while True:
    m=(a+b)/2
    if m in (a,b): break
    if bracket_float(m)>0: b=m
    else: a=m
print("bisection: S0 in",(a,b),flush=True)
p=np.rint(np.exp(Lam)).astype(np.int64)
logp={}
def certify(s):
    S=arb(s); q=S*S/4; Bh=arb(0)
    for i in range(N):
        pi=int(p[i]); lp=logp.get(pi)
        if lp is None: lp=arb(pi).log(); logp[pi]=lp
        ln=arb(int(n[i])).log()
        Bh+=lp*arb(int(n[i])).rsqrt()*(-(q*ln*ln)).exp()
    T=arb(tails(s,X0,psiX_low,th,0)[0])
    k=kappa_for(s,cf,apsi,A0); cm=c-k*S
    m=(cm/(2*arb.pi())).log()-2*(Bh+T)-2/cm-eps_kappa(k,s,cf,apsi)-4*arb.pi().sqrt()/S*((arb('0.25')-c**2)/(S*S)).exp()
    return m,k,Bh,T
res=None
for j in range(52,0,-4):
    s=math.ceil(b*2**j)/2**j; t=time.time()
    m,k,Bh,T=certify(s); print(j,s,m,round(time.time()-t),flush=True)
    if m>0: res=dict(S_W=s,j=j,margin=str(m),kappa=k,head=str(Bh),tail=str(T),theta=float(th.upper()),a_psi=float(apsi.upper()),
                     bisection=[a,b],X0=X0,N=N,c=f"H-{mu!r}",theta_mode=mode); break
json.dump(res,open(f's0_{fn[:-4]}_{mode}.json','w'),indent=1); print(res)
