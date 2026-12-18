# Shared tools: Weil matrix of wheels from zeros or from primes; Riccati interface recursion on the band.
import numpy as np
from scipy.special import psi as digamma

def Sloc(C,s=0.55):
    return s*2*np.pi/np.log(np.asarray(C)/(2*np.pi))
def W_zeros(C, zs, S, mirror=True):
    """S scalar or one width per wheel (height-adapted family)."""
    C=np.asarray(C); zs=np.asarray(zs); S=np.broadcast_to(np.asarray(S,float),C.shape)[None,:]
    F=np.exp(-(zs[:,None]-C[None,:])**2/(2*S*S))
    if mirror: F=F+np.exp(-(zs[:,None]+C[None,:])**2/(2*S*S))   # even wheels (negligible for c>>S)
    return 2*F.T@F

# ---- prime side: k(m) = pole + arch - (S/2sqrtpi) log pi - 2 (S/2sqrtpi) P_X(m)
_gh_x,_gh_w=np.polynomial.hermite.hermgauss(80)
def arch(m,S):
    m=np.atleast_1d(m); r=m[:,None]+S*_gh_x[None,:]
    val=digamma(0.25+0.5j*r).real
    return S*(val@_gh_w)/(2*np.pi)
def prime_powers(X):
    X=int(X); v=np.ones(X+1,bool); v[:2]=False
    for i in range(2,int(X**.5)+1):
        if v[i]: v[i*i::i]=False
    P=np.nonzero(v)[0]; q=[];lp=[]
    for p in P:
        w=int(p); l=np.log(p)
        while w<=X: q.append(w); lp.append(l); w*=int(p)
    q=np.array(q,float); o=np.argsort(q); return q[o],np.array(lp)[o]
def kprime(m,S,q,lp,X):
    m=np.atleast_1d(np.asarray(m,float)); sel=q<=X; LQ=np.log(q[sel]); WQ=lp[sel]/np.sqrt(q[sel])*np.exp(-(S*LQ)**2/4)
    P=np.zeros(len(m))
    for a in range(0,len(LQ),200000):
        P+=np.cos(np.outer(m,LQ[a:a+200000]))@WQ[a:a+200000]
    g0=S/(2*np.sqrt(np.pi))
    pole=2*np.exp(-((0.5j-m)/S)**2).real
    return pole+arch(m,S)-g0*np.log(np.pi)-2*g0*P
def W_primes(C,S,q,lp,X):
    C=np.asarray(C); n=len(C); I,J=np.indices((n,n))
    M=(C[I]+C[J])/2; A=np.exp(-(C[I]-C[J])**2/(4*S*S))
    iu=np.triu_indices(n); k=np.zeros((n,n)); k[iu]=kprime(M[iu],S,q,lp,X); k=k+np.triu(k,1).T
    return 2*A*k     # (a,b) and (-a,-b); mirror pairs (a,-b) negligible for c>>S

def band(W,w=3):
    n=len(W); I,J=np.indices((n,n)); return np.where(abs(I-J)<w,W,0.0)

# ---- Riccati interface recursion on the 3-band
def step(Q,c0,c1,d):
    piv=d-np.array([c0,c1])@np.linalg.solve(Q,np.array([c0,c1]))
    a,b,e=Q[0,0],Q[0,1],Q[1,1]
    Qn=np.array([[e-b*b/a, c1-b*c0/a],[c1-b*c0/a, d-c0*c0/a]])
    return Qn,piv
def jac(Q,c0):
    a,b,e=Q[0,0],Q[0,1],Q[1,1]
    # coordinates x=(Q00, sqrt2*Q01, Q11) (Frobenius-isometric)
    J=np.array([[b*b/a**2, -2*b/a, 1.0],[b*c0/a**2, -c0/a, 0.0],[c0*c0/a**2, 0.0, 0.0]])
    D=np.diag([1,np.sqrt(2),1]); return D@J@np.linalg.inv(D)
def run(B,Q0,k0=2):
    n=len(B); Q=np.array(Q0,float); traj=[Q.copy()]; piv=[]; jacs=[]
    for k in range(k0,n):
        jacs.append(jac(Q,B[k-2][k]))
        Q,p=step(Q,B[k-2][k],B[k-1][k],B[k][k]); piv.append(p); traj.append(Q.copy())
        if not np.all(np.isfinite(Q)) or Q[0,0]<=0: break
    return np.array(piv),traj,jacs
def thompson(A,B):
    ev=np.linalg.eigvals(np.linalg.solve(A,B)).real
    if np.any(ev<=0): return np.inf
    return float(np.max(np.abs(np.log(ev))))

def W_primes_band(C,Sw,q,lp,X,w=3):
    """Band |i-j|<w of the Weil matrix from the primes, per-wheel widths Sw.
    g_a g_b = A exp(-(r-m)^2/sig^2), 1/sig^2=(1/Sa^2+1/Sb^2)/2, m weighted, A=exp(-(a-b)^2/(2(Sa^2+Sb^2)))."""
    C=np.asarray(C,float); Sw=np.broadcast_to(np.asarray(Sw,float),C.shape); n=len(C); W=np.zeros((n,n))
    for i in range(n):
        for j in range(i,min(n,i+w)):
            a,b,Sa,Sb=C[i],C[j],Sw[i],Sw[j]; ia,ib=1/Sa**2,1/Sb**2
            sig=np.sqrt(2/(ia+ib)); m=(a*ia+b*ib)/(ia+ib); A=np.exp(-(a-b)**2/(2*(Sa*Sa+Sb*Sb)))
            W[i,j]=W[j,i]=2*A*kprime([m],sig,q,lp,X)[0]
    return W
def whiten(Q):
    w,V=np.linalg.eigh(Q); return V@np.diag(w**-0.5)@V.T
def sym3(M):   # 2x2 symmetric -> R^3, Frobenius isometric
    return np.array([M[0,0],np.sqrt(2)*M[0,1],M[1,1]])
def unsym3(x):
    return np.array([[x[0],x[1]/np.sqrt(2)],[x[1]/np.sqrt(2),x[2]]])
def dstep(Q,dQ,c0):
    a,b,e=Q[0,0],Q[0,1],Q[1,1]; da,db,de=dQ[0,0],dQ[0,1],dQ[1,1]
    x00=de-2*b*db/a+b*b*da/a**2; x01=-c0*db/a+b*c0*da/a**2; x11=c0*c0*da/a**2
    return np.array([[x00,x01],[x01,x11]])
def riem_lip(traj,B,s0,p,k0=2):
    """Exact operator norm of the p-step linearised Riccati map in the affine-invariant
    (Riemannian) metric |Q^{-1/2} dQ Q^{-1/2}|_F, along the trajectory starting at traj[s0]."""
    Q0=traj[s0]; Hq=np.linalg.inv(whiten(Q0)); Hp=whiten(traj[s0+p]); M=np.zeros((3,3))
    for c in range(3):
        e=np.zeros(3); e[c]=1; dQ=Hq@unsym3(e)@Hq; Q=Q0
        for k in range(s0+k0,s0+k0+p):
            dQ=dstep(Q,dQ,B[k-2][k]); Q,_=step(Q,B[k-2][k],B[k-1][k],B[k][k])
        M[:,c]=sym3(Hp@dQ@Hp)
    return float(np.linalg.norm(M,2))
