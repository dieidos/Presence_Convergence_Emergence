# Shared tools: prime side (float, X=1e7) and zero side (python-flint zeros) for Gaussian test functions.
import numpy as np, mpmath as mp, flint, json
from scipy.special import psi
X=10**7
def _sieve(N):
    v=np.ones(N+1,bool); v[:2]=False
    for i in range(2,int(N**.5)+1):
        if v[i]: v[i*i::i]=False
    return np.nonzero(v)[0]
_P=None
def primes():
    global _P
    if _P is None:
        q=[];lp=[]
        for p in _sieve(X):
            w=int(p)
            while w<=X: q.append(w); lp.append(np.log(p)); w*=int(p)
        q=np.array(q,float); _P=(np.log(q), np.array(lp)/np.sqrt(q))
    return _P
GH_x,GH_w=np.polynomial.hermite.hermgauss(80)
def prime_val(A,m,sig):
    """Sum over gamma>0 of A*exp(-((gamma-m)/sig)^2), by the explicit formula (prime side, X=1e7).
       m, A arrays of same shape, sig scalar."""
    LQ,WQ0=primes(); WQ=WQ0*np.exp(-(sig*LQ)**2/4)
    m=np.atleast_1d(np.asarray(m,float)); A=np.atleast_1d(np.asarray(A,float))
    hpi=2*np.real(np.exp(-((0.5j-m)/sig)**2))
    r=m[:,None]+sig*GH_x[None,:]
    arch=(np.real(psi(0.25+0.5j*r))*GH_w[None,:]).sum(1)*sig/(2*np.pi)
    g0=sig/(2*np.sqrt(np.pi))
    prim=np.array([np.dot(WQ,np.cos(mm*LQ)) for mm in m])
    return A*(hpi+arch-g0*np.log(np.pi)-2*g0*prim)
def gram_centres(T,N):
    n0=int(mp.floor(mp.siegeltheta(T)/mp.pi))+1
    g=[float(mp.grampoint(k)) for k in range(n0-1,n0+N)]
    return np.array([(g[i]+g[i+1])/2 for i in range(N)]), n0
def zeros_around(n0,N,lo,hi):
    a=max(1,n0-40); zs=[float(z.imag.mid()) for z in flint.acb.zeta_zeros(a,N+80)]
    zs=np.array(zs); assert zs[0]<lo and zs[-1]>hi, (zs[0],lo,zs[-1],hi)
    return zs[(zs>lo)&(zs<hi)]
def setup(T,N,s=0.55):
    S=s*2*np.pi/np.log(T/(2*np.pi)); C,n0=gram_centres(T,N)
    zs=zeros_around(n0,N,C[0]-14*S,C[-1]+14*S)
    return S,C,zs
def W_zero(C,S,zs):
    F=np.exp(-(zs[:,None]-C[None,:])**2/(2*S*S)); return 2*F.T@F, F
def W_prime(C,S):
    n=len(C); I,J=np.triu_indices(n)
    a,b=C[I],C[J]; A=np.exp(-(a-b)**2/(4*S*S)); keep=A>1e-18
    v=np.zeros(len(I)); v[keep]=2*prime_val(A[keep],((a+b)/2)[keep],S)
    W=np.zeros((n,n)); W[I,J]=v; W[J,I]=v; return W
def band(W,k=3):
    n=len(W); I,J=np.indices((n,n)); return np.where(abs(I-J)<k,W,0.0)
