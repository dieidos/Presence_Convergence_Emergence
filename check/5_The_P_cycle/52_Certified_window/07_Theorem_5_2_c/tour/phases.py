"""Step 1: the prime powers n <= X, Lambda(n), log n and the phase H*log n mod 2pi, computed in balls (Arb, 128 bits)."""
import numpy as np, math, time, flint
from flint import arb, ctx
ctx.prec=128
X=10**8; H=3000175332800
s=np.ones(X+1,bool); s[:2]=False
for i in range(2,int(X**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]; del s
ns=[];ps=[]
for p in P.tolist():
    v=p
    while v<=X: ns.append(v); ps.append(p); v*=p
ns=np.array(ns,np.int64); ps=np.array(ps,np.int64); o=np.argsort(ns); ns=ns[o]; ps=ps[o]
print(len(ns),"terms"); t=time.time()
twopi=2*arb.pi(); Ha=arb(H)
L=np.empty(len(ns)); Lam=np.empty(len(ns)); ph=np.empty(len(ns)); rad=0.0
logp={}
for i,(n,p) in enumerate(zip(ns.tolist(),ps.tolist())):
    ln=arb(n).log()
    if p not in logp: logp[p]=arb(p).log()
    x=Ha*ln; x=x-(x/twopi).floor()*twopi
    L[i]=float(ln.mid()); Lam[i]=float(logp[p].mid()); ph[i]=float(x.mid())
    r=float(x.rad()); rad=max(rad,r)
print("max radius of the phases",rad,"time",time.time()-t)
np.savez('phases.npz',n=ns,L=L,Lam=Lam,ph=ph,psiX=sum(float(logp[p].mid()) for p in ps.tolist()),rad=rad,H=H,X=X)
