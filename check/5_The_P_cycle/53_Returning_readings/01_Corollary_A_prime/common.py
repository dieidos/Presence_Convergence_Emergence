# Shared helpers for measure_delta_squared_law.py. Note: _ps below interpolates Re ψ(¼ + ir/2) with step 0.04; its error (~1e-8 relative)
# is the whole primes − zeros "noise" of the T6 field of T46.json. Those thresholds are superseded by
# explicit_formula_threshold.py, which evaluates ψ directly; they are kept as the "old computation" series.
# The T4 field (zeros side only) does not use ψ.
import os
import numpy as np, mpmath as mp, json, time
mp.mp.dps=20
G=np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "data", "gammas.npy"))
def sieve(N):
    s=np.ones(N+1,bool); s[:2]=False
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
def primepowers(X):
    P=sieve(X); q=[];lp=[]
    for p in P:
        v=p
        while v<=X: q.append(v); lp.append(np.log(p)); v*=p
    q=np.array(q,float); lp=np.array(lp); o=np.argsort(q); return q[o],lp[o]
_r=np.arange(-900,900,0.01)
_ps=np.interp(_r,_r[::4],np.array([float(mp.re(mp.digamma(0.25+0.5j*x))) for x in _r[::4]]))   # interpolated ψ (step 0.04); see the header
QN,LN=primepowers(10**6); LQ=np.log(QN)
def weil_pair(a,b,S):
    """primes side of the explicit formula for h(r)=exp(-((r-m)/S)^2)·A, term (a,b) of a product of Gaussians"""
    A=np.exp(-(a-b)**2/(4*S*S)); m=(a+b)/2
    g0=A*S/(2*np.sqrt(np.pi))
    hpi=2*np.real(np.exp(-((0.5j-m)/S)**2))
    arch=np.trapezoid(np.exp(-((_r-m)/S)**2)*_ps,_r)/(2*np.pi)
    prim=np.sum(LN/np.sqrt(QN)*np.exp(-(S*LQ)**2/4)*np.cos(m*LQ))
    return A*(hpi+arch)-g0*np.log(np.pi)-2*g0*prim
def weil_matrix_primes(C,S):
    k=len(C); W=np.zeros((k,k))
    for i in range(k):
        for j in range(i,k):
            W[i,j]=W[j,i]=sum(weil_pair(a,b,S) for a in (C[i],-C[i]) for b in (C[j],-C[j]))
    return W
def Fv(z,C,S): return np.exp(-(z-C)**2/(2*S*S))+np.exp(-(z+C)**2/(2*S*S))
def weil_matrix_zeros(C,S,extra=()):
    W=sum(2*np.real(np.outer(Fv(g,C,S),Fv(g,C,S))) for g in G)
    for z in extra: W=W+np.real(np.outer(Fv(z,C,S),Fv(z,C,S)))
    return W
def fake(t0,d): return [complex(sg*t0,sd*d) for sg in (1,-1) for sd in (1,-1)]
