# Best squares on a band: 24 wheels; for each window, the best band certificate for k = 2, 3, 4, 6, 8, 12 and λ_min.
import os
import json, numpy as np, cvxpy as cp
s=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'weil_scale.json')))
def best(W0,k):
    n=W0.shape[0]; I,J=np.indices((n,n)); band=np.abs(I-J)<k
    W=np.where(band,W0,0.0); R=np.where(band,0.0,W0); r=np.linalg.norm(R,2)
    t=cp.Variable(); Ps=[]; S=0
    for a in range(n-k+1):
        P=cp.Variable((k,k),PSD=True); Ps.append(P)
        E=np.zeros((n,k)); E[a:a+k,:]=np.eye(k); S=S+E@P@E.T
    prob=cp.Problem(cp.Maximize(t),[W-t*np.eye(n)==S])
    prob.solve(solver='CLARABEL'); return (t.value - r) if t.value is not None else float('nan')
res=[]
for w in s['windows']:
    W=np.array(w['w']); lam=np.linalg.eigvalsh(W)[0]
    row=[round(w['T'])]+[round(best(W,k),4) for k in (2,3,4,6,8,12)]+[round(lam,4)]
    print(row,flush=True); res.append(row)
json.dump(res,open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'band.json'),'w'))
