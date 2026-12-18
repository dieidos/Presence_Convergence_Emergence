# The Scale: wheels of adapted width S_T = s*Delta_T (Delta_T = 2*pi/log(T/2*pi), mean gap between zeros),
# one wheel per zero (centres at the Gram midpoints), Weil matrix on the PRIMES side.
# Measures: absolute and relative lambda_min, Toeplitz symbol, non-Toeplitz part, zeros-side probes.
import os
import numpy as np, mpmath as mp, json, time, sys
from scipy.special import psi
HERE=os.path.dirname(os.path.abspath(__file__))
mp.mp.dps=20
s=0.55; X=10**7; K=24
t0=time.time()
def sieve(N):
    v=np.ones(N+1,bool); v[:2]=False
    for i in range(2,int(N**.5)+1):
        if v[i]: v[i*i::i]=False
    return np.nonzero(v)[0]
P=sieve(X); q=[];lp=[]
for p in P:
    v=int(p)
    while v<=X: q.append(v); lp.append(np.log(p)); v*=int(p)
q=np.array(q,float); lp=np.array(lp); LQ=np.log(q)
def Wprime(C,S):
    WQ=lp/np.sqrt(q)*np.exp(-(S*LQ)**2/4); g0f=S/(2*np.sqrt(np.pi))
    u=np.linspace(-12,12,1601)
    def pair(a,b):
        A=np.exp(-(a-b)**2/(4*S*S))
        if A<1e-300: return 0.0
        m=(a+b)/2; g0=A*g0f
        hpi=2*np.real(np.exp(-((0.5j-m)/S)**2))
        r=m+S*u; arch=np.trapezoid(np.exp(-u**2)*np.real(psi(0.25+0.5j*r)),r)/(2*np.pi)
        prim=np.sum(WQ*np.cos(m*LQ))
        return A*(hpi+arch)-g0*np.log(np.pi)-2*g0*prim
    k=len(C); M=np.zeros((k,k))
    for i in range(k):
        for j in range(i,k):
            M[i,j]=M[j,i]=sum(pair(a,b) for a in (C[i],-C[i]) for b in (C[j],-C[j]))
    return M
def prime_tail(S):   # bound on the tail beyond X (psi(x) <= 1.04x), per entry
    phi=lambda x: x**-0.5*mp.exp(-S**2*mp.log(x)**2/4)
    B=1.04*X*phi(X)+1.04*mp.quad(phi,[X,mp.inf])
    return float(4*2*(S/(2*mp.sqrt(mp.pi)))*B)
def toeplitz(M):
    k=len(M); t=np.array([np.mean(np.diag(M,d)) for d in range(k)])
    T=np.array([[t[abs(i-j)] for j in range(k)] for i in range(k)])
    th=np.linspace(0,np.pi,2001); f=t[0]+2*np.sum(t[1:,None]*np.cos(np.arange(1,k)[:,None]*th),axis=0)
    return t,T,f.min()
heights=[float(x) for x in np.geomspace(100,10000,13)]
out=[]
for T in heights:
    D=2*np.pi/np.log(T/(2*np.pi)); S=s*D
    n0=int(mp.floor(mp.nzeros(T)))           # starting Gram index
    gram=[float(mp.grampoint(n)) for n in range(n0-1,n0+K)]
    C=[(gram[i]+gram[i+1])/2 for i in range(K)]
    M=Wprime(C,S); ev=np.linalg.eigvalsh(M); E=prime_tail(S)
    t,Tm,fmin=toeplitz(M); ET=np.linalg.norm(M-Tm,2)
    rec=dict(T=T,S=S,Delta=D,lam_min=float(ev[0]),lam_max=float(ev[-1]),diag=float(np.mean(np.diag(M))),
             rel=float(ev[0]/np.mean(np.diag(M))),tail=E,margin=float(K*E+K*np.finfo(float).eps*np.abs(M).max()*10),
             sym_min=float(fmin),nonToeplitz=float(ET),t=[float(x) for x in t[:6]])
    out.append(rec); print({k:(round(v,5) if isinstance(v,float) else v) for k,v in rec.items() if k!='t'},flush=True)
json.dump(dict(s=s,X=X,K=K,windows=out,seconds=round(time.time()-t0)),open(os.path.join(HERE,'scale.json'),'w'),indent=1)
