# (C) Double Cauchy test for Q(n,X): n = wheels eliminated before the target interface, X = prime cutoff.
# Entries of the 3-band from the explicit formula with primes <= X (float, not certified); X=inf := zero side.
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import json, os, sys, numpy as np, time
from lib import *
here=os.path.dirname(os.path.abspath(__file__))
Xs=[10,30,100,300,1e3,1e4,1e5,1e6,1e7]
q,lp=prime_powers(1e7)
def schur_last2(M):
    A=M[:-2,:-2]; Bm=M[:-2,-2:]; return M[-2:,-2:]-Bm.T@np.linalg.solve(A,Bm)
def Qn(B,K,n):
    """eliminate wheels K-1-n..K-2 (n wheels) by the Riccati recursion; None if a pivot <= 0."""
    M=B[K-1-n:K+1,K-1-n:K+1]; Q=M[:2,:2].copy()
    for k in range(2,len(M)):
        Q,p=step(Q,M[k-2][k],M[k-1][k],M[k][k])
        if p<=0 or Q[0,0]<=0: return None
    return Q
out=[]
for T in [100,300,1000,3000,10000]:
    f=os.path.join(here,'zeros','%g.json'%T)
    if not os.path.exists(f): continue
    d=json.load(open(f)); C=np.array(d['centres'][:60]); Sw=Sloc(C); t0=time.time()
    Bs={X:W_primes_band(C,Sw,q,lp,X) for X in Xs}; Bs[np.inf]=band(W_zeros(C,d['zeros'],Sw))
    entry_err={str(X):float(abs(Bs[X]-Bs[np.inf]).max()) for X in Xs}
    Ks=[59,50,40]; ns=list(range(1,38))
    rows=[]
    for K in Ks:
        Qref=Qn(Bs[np.inf],K,37); nr=np.linalg.norm(Qref)
        tab={}
        for X in Xs+[np.inf]:
            tab[X]=[Qn(Bs[X],K,n) for n in ns]
        # Cauchy in n at fixed X: c_n(X)=||Q(n,X)-Q(37,X)||
        cn={}; cx={}; fail={}
        for X in Xs+[np.inf]:
            L=tab[X]; fail[str(X)]=[n for n,Q in zip(ns,L) if Q is None]
            if L[-1] is None: cn[str(X)]=None; continue
            cn[str(X)]=[float(np.linalg.norm(Q-L[-1])/nr) if Q is not None else None for Q in L]
        for X in Xs:
            cx[str(X)]=[float(np.linalg.norm(a-b)/nr) if (a is not None and b is not None) else None for a,b in zip(tab[X],tab[np.inf])]
        rows.append(dict(K=K,cauchy_n=cn,dist_to_Xinf=cx,pivot_failures=fail))
    # uniformity summaries at K=59
    r=rows[0]
    def supn(X):
        v=r['dist_to_Xinf'][str(X)]; return None if any(x is None for x in v) else max(v)
    def supX_at_n(n):
        vals=[r['cauchy_n'][str(X)][n-1] for X in Xs+[np.inf] if r['cauchy_n'][str(X)] is not None and r['cauchy_n'][str(X)][n-1] is not None]
        return max(vals) if vals else None
    summary=dict(T=T,S0=float(Sw[0]),entry_err=entry_err,
                 sup_over_n_dist_X_to_inf={str(X):supn(X) for X in Xs},
                 sup_over_valid_X_cauchy_n={n:supX_at_n(n) for n in (2,4,8,12,16,24)},
                 X_with_pivot_failure=[X for X in r['pivot_failures'] if r['pivot_failures'][X]],
                 seconds=round(time.time()-t0))
    print(json.dumps(summary),flush=True)
    out.append(dict(summary=summary,rows=rows))
json.dump(out,open(os.path.join(here,'results_C.json'),'w'))
