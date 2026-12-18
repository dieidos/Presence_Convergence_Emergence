"""Phases in balls by slices [A, A + B): segmented sieve, prime powers, Lambda(n), log n, H*log n mod 2pi (Arb).
Usage: python3 phases_seg.py X H B  -> seg_{X}_H{H}_{i}.npz; memory bounded by the slice size B (a letter, not a constant of the proof)."""
import numpy as np, sys, time, math, os
from flint import arb, ctx
ctx.prec=128
X=int(float(sys.argv[1])); H=int(sys.argv[2]); Bsz=int(float(sys.argv[3]))
r=math.isqrt(X); s=np.ones(r+1,bool); s[:2]=False
for i in range(2,math.isqrt(r)+1):
    if s[i]: s[i*i::i]=False
base=np.flatnonzero(s)                                  # primes <= sqrt(X)
twopi=2*arb.pi(); Ha=arb(H); logp={int(p):arb(int(p)).log() for p in base}
for i,A in enumerate(range(0,X+1,Bsz)):
    out=f'seg_{X:.0e}_H{H}_{i}.npz'
    if os.path.exists(out): continue
    Bn=min(A+Bsz,X+1); t=time.time()
    seg=np.ones(Bn-A,bool)
    if A<2: seg[:2-A]=False
    for p in base.tolist():
        st=max(p*p,((A+p-1)//p)*p)
        if st<Bn: seg[st-A::p]=False
    P=np.flatnonzero(seg)+A                            # primes of the slice
    pw=[];pb=[]
    for p in base.tolist():                             # powers p^k, k >= 2, in the slice
        v=p*p
        while v<Bn:
            if v>=A: pw.append(v); pb.append(p)
            v*=p
    ns=np.concatenate([P,np.array(pw,np.int64)]).astype(np.int64); ps=np.concatenate([P,np.array(pb,np.int64)]).astype(np.int64)
    N=len(ns); L=np.empty(N); Lam=np.empty(N); ph=np.empty(N); rad=0.0
    for j in range(N):
        n=int(ns[j]); p=int(ps[j])
        ln=arb(n).log(); lp=ln if p==n else logp[p]
        x=Ha*ln; x=x-(x/twopi).floor()*twopi
        L[j]=float(ln.mid()); Lam[j]=float(lp.mid()); ph[j]=float(x.mid()); rr=float(x.rad())
        if rr>rad: rad=rr
    np.savez(out,n=ns,L=L,Lam=Lam,ph=ph,rad=rad,H=H,X=X,A=A,B=Bn)
    print(i,A,N,"radius",rad,"time",round(time.time()-t),flush=True)
print("done",flush=True)
