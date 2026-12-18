# Triples higher up: T = 10^5 … 10^9. On the primes side alone, the Gaussian sum would need primes
# up to about e^{2/S²} (≈ 10^12 at T = 10^6): out of reach. We therefore use the zeros side
# (mpmath; the zeros below 3·10^12 are all verified to lie on the line), equal to the primes side by the
# explicit formula (agreement 10⁻¹⁴ at T ≤ 10^4, observed on weil_scale.json).
import os
import mpmath as mp, numpy as np, json, time, cvxpy as cp
mp.mp.dps=25
def best(W0,k):
    n=W0.shape[0]; I,J=np.indices((n,n)); band=np.abs(I-J)<k
    W=np.where(band,W0,0.0); r=np.linalg.norm(np.where(band,0.0,W0),2)
    t=cp.Variable(); S=0
    for a in range(n-k+1):
        P=cp.Variable((k,k),PSD=True); E=np.zeros((n,k)); E[a:a+k,:]=np.eye(k); S=S+E@P@E.T
    cp.Problem(cp.Maximize(t),[W-t*np.eye(n)==S]).solve(solver='CLARABEL'); return float(t.value)-r
out=[]
for T in [1e5*1.37,1e6*1.37,1e7*1.37,1e8*1.37,1e9*1.37,1e5*2.9,1e6*2.9,1e7*2.9,1e8*2.9,1e9*2.9]:
    t0=time.time(); s=0.55; S=s*2*np.pi/np.log(T/(2*np.pi))
    n0=int(mp.nzeros(T)); g=[float(mp.grampoint(m)) for m in range(n0-1,n0+24)]
    C=np.array([(g[i]+g[i+1])/2 for i in range(24)])
    zs=[]
    m=n0-1
    while True:
        z=float(mp.zetazero(m).imag); zs.append(z)
        if z<C[0]-12*S: break
        m-=1
    m=n0
    while True:
        z=float(mp.zetazero(m).imag); zs.append(z)
        if z>C[-1]+12*S: break
        m+=1
    zs=np.array(sorted(zs))
    F=np.exp(-(zs[:,None]-C[None,:])**2/(2*S*S)); W=2*F.T@F
    lam=float(np.linalg.eigvalsh(W)[0])
    row=dict(T=T,S=S,zeros=len(zs),lam=lam,triples=best(W,3),pairs=best(W,2),quads=best(W,4),seconds=round(time.time()-t0))
    row['triples_ratio']=row['triples']/lam
    out.append(row); print(row,flush=True)
json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'high2.json'),'w'),indent=1)
