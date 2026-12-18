# Library of the certificates, with NO assumption on the libm: log in balls (Arb) then rounded (u),
# exp and cos by rtrig (Taylor + Lagrange, errors bounded by the IEEE 754 rules alone),
# tail with θ_X computed (Erdős). Γ term and integrals in balls.
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
from rtrig import rcos, rexp_neg, err_trig, err_weight
import numpy as np, json, time
from flint import arb, acb, ctx
ctx.prec=96
X=10**7; u=2.0**-53; S=0.5
t0=time.time()
def sieve(N):
    v=np.ones(N+1,bool); v[:2]=False
    for i in range(2,int(N**.5)+1):
        if v[i]: v[i*i::i]=False
    return np.nonzero(v)[0]
P=sieve(X); q=[];lp=[]
for p in P:
    w=int(p)
    lpa=float(arb(int(p)).log().mid())
    while w<=X: q.append(w); lp.append(lpa); w*=int(p)
qi=list(q); q=np.array(q,float); lp=np.array(lp); LQ=np.array([float(arb(int(x)).log().mid()) for x in qi])
ARG=(S*LQ)**2/4; WQ=lp/np.sqrt(q)*rexp_neg(ARG); n=len(q)
relL=u                                       # log q: in balls then rounded
relW=err_weight(float(ARG.max()))           # Λ, √, ÷, argument, exp, products
# prime tail, closed form: Σ_{n>X} Λ(n)φ(n) ≤ θ_X·[Xφ(X) + ∫_X^∞ φ],  φ(x)=x^{-1/2}e^{-S²log²x/4}
Sa=arb(S); lX=arb(X).log()
phiX=arb(X)**arb(-0.5)*(-(Sa*lX)**2/4).exp()
# ∫_X^∞ φ = ∫_{log X}^∞ e^{t/2 - S²t²/4} dt = (√π/S) e^{1/(4S²)} · erfc(S log X/2 - 1/(2S))
intphi=(arb.pi().sqrt()/Sa)*(1/(4*Sa*Sa)).exp()*((Sa*lX/2-1/(2*Sa)).erfc())
THETA=arb(4).log()*(1+arb(X).log()/arb(2).log()/arb(X).sqrt())   # θ_X computed
TAIL=THETA*(arb(X)*phiX+intphi)
g0f=Sa/(2*arb.pi().sqrt())
def arch_ball(m):
    # (1/2π)∫ e^{-((r-m)/S)²} Re ψ(1/4+ir/2) dr, on [m-10S, m+10S] in balls + bounded tail
    mm=arb(m)
    f=lambda z,an: (-( (z-mm)/Sa)**2).exp()*((acb(0.25)+acb(0,0.5)*z).digamma()+(acb(0.25)-acb(0,0.5)*z).digamma())/2
    I=acb.integral(f,mm-10*Sa,mm+10*Sa,rel_tol=2.0**-60)
    # tail: |ψ(1/4+ir/2)| ≤ log(2+|r|)+7 (Binet + recurrence); ∫_{|r-m|>10S} e^{-((r-m)/S)²}(log(2+|r|)+7) dr
    tail=arb(S)*arb.pi().sqrt()*(arb(-100).exp())*(arb(2+abs(m)+20*S).log()+8)
    return arb(I.real.mid(), I.real.rad()+tail.upper())/(2*arb.pi())
def pair_ball(a,b):
    A=(-(arb(a)-arb(b))**2/(4*Sa*Sa)).exp(); m=(a+b)/2
    hpi=2*((-((acb(0,0.5)-acb(m))/acb(Sa))**2).exp()).real
    ar=arch_ball(m)
    x=np.abs(m*LQ); EC,_=err_trig(float(x.max())*(1+4*u)+1)
    prim_f=float(np.sum(WQ*rcos(x)))
    e_terms=float(np.sum(WQ*relW))+float(np.sum(WQ*(abs(m)*LQ*(relL+u)+EC)))
    e_sum=(n-1)*u*float(np.sum(WQ))*1.01
    prim=arb(prim_f, e_terms+e_sum)+arb(0,1)*TAIL     # the tail added as a ball centred at 0
    return A*(hpi+ar)-A*g0f*arb.pi().log()-2*A*g0f*prim
def mirror_bound(a,b):
    # pairs (a,-b) and (-a,b): factor e^{-(a+b)²/4S²}; |bracket| ≤ 2e^{1/4S²} (poles) + |arch| + (S/2√π)(log π + 2Σ WQ + 2 TAIL)
    A=(-(arb(a)+arb(b))**2/(4*Sa*Sa)).exp()
    br=2*(1/(4*Sa*Sa)).exp()+(arb(2)+abs(arb(a)-arb(b))/2).log()+5+g0f*(arb.pi().log()+2*arb(float(WQ.sum())*1.01)+2*TAIL)
    return 2*A*br
def window(C):
    k=len(C); M=[[None]*k for _ in range(k)]
    for i in range(k):
        for j in range(i,k):
            v=2*pair_ball(C[i],C[j])                # (a,b) and (-a,-b): equal
            mb=mirror_bound(C[i],C[j])
            v=arb(v.mid(),v.rad()+mb.upper())
            M[i][j]=M[j][i]=v
    return M
def chol_ok(M,mu):
    k=len(M); L=[[arb(0)]*k for _ in range(k)]
    for i in range(k):
        for j in range(i+1):
            s_=M[i][j]-(arb(mu) if i==j else arb(0))
            for t in range(j): s_-=L[i][t]*L[j][t]
            if i==j:
                if not s_>0: return False
                L[i][i]=s_.sqrt()
            else: L[i][j]=s_/L[j][j]
    return True
